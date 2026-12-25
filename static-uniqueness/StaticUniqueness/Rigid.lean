import StaticUniqueness.Lapse
import StaticUniqueness.FlatEndgame
import StaticUniqueness.RigidD

/-!
# If `γ₊` is Euclidean, the static vacuum black hole is Schwarzschild
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Unconditional core of the uniqueness theorem: if `(M, ((1+V)/2)⁴ γ)` embeds isometrically in
Euclidean space then the horizon is connected and `(M, γ, V)` is Schwarzschild. -/
theorem isSchwarzschildSlice_of_flat (S : StaticVacuumBlackHole M) {Φ : M → E3}
    (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ) (hinj : Function.Injective Φ)
    (hiso : ∀ (p : M) (v w : TangentSpace (𝓡∂ 3) p), S.gPlus.inner p v w =
      inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3)) :
    IsConnected ((𝓡∂ 3).boundary M) ∧ IsSchwarzschildSlice S.γ S.V S.m := by
  obtain ⟨e, he, hsrc, heΦ, hflat⟩ := exists_coord_of_isometry S.gPlus hΦ hinj hiso
  obtain ⟨x₀, a, ha, hsol⟩ := rigid_solution S he hsrc hflat
  have hm := rigid_mass S he hsrc hflat ha hsol
  have hVc : Continuous S.V := S.V_smooth.continuous
  have hΦc : Continuous Φ := hΦ.continuous
  -- the algebraic relation
  have hrel : ∀ p, S.V p * (‖Φ p - x₀‖ + a) = ‖Φ p - x₀‖ - a := by
    have h1 : (fun p => S.V p * (‖Φ p - x₀‖ + a)) = fun p => ‖Φ p - x₀‖ - a := by
      refine Continuous.ext_on (dense_interior (M := M)) (by fun_prop) (by fun_prop) fun p hp => ?_
      have hp' : p ∈ e.source := hsrc ▸ hp
      obtain ⟨h1, h2⟩ := hsol _ (e.map_source hp')
      rw [e.left_inv hp', heΦ] at h2
      rw [heΦ] at h1
      have h3 : 0 < ‖Φ p - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
      have h4 := S.V_pos p hp
      rw [div_eq_div_iff (by linarith) h3.ne'] at h2
      show S.V p * (‖Φ p - x₀‖ + a) = ‖Φ p - x₀‖ - a
      linarith
    exact fun p => congrFun h1 p
  have hle : ∀ p, a ≤ ‖Φ p - x₀‖ := fun p => by
    have h1 := hrel p
    have h2 : 0 ≤ S.V p * (‖Φ p - x₀‖ + a) := mul_nonneg (S.V_nonneg p) (by positivity)
    linarith
  have hlt : ∀ p, p ∈ (𝓡∂ 3).interior M ↔ a < ‖Φ p - x₀‖ := fun p => by
    rw [S.mem_interior_iff]
    have h1 := hrel p
    have h2 : 0 < ‖Φ p - x₀‖ + a := by positivity
    rw [← mul_pos_iff_of_pos_right h2, h1, sub_pos]
  have hcpt : ∀ L : ℝ, IsCompact {p | ‖Φ p - x₀‖ ≤ L} := fun L => by
    have hL : 0 < |L| + a := by positivity
    refine (S.isCompact_sublevel (δ := 2 * a / (|L| + a)) (by positivity)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_
    have h1 := hrel p
    have h2 : ‖Φ p - x₀‖ ≤ |L| := le_trans hp (le_abs_self L)
    have h3 := S.V_lt_one p
    show S.V p ≤ 1 - 2 * a / (|L| + a)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hL]
    nlinarith
  have hopen : IsOpen ((fun p => Φ p - x₀) '' (𝓡∂ 3).interior M) := by
    have h1 : (fun p => Φ p - x₀) '' (𝓡∂ 3).interior M = (fun x => x + x₀) ⁻¹' e.target := by
      rw [← e.image_source_eq_target, hsrc]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, by simp [heΦ]⟩
      · rintro ⟨p, hp, h⟩
        refine ⟨p, hp, ?_⟩
        have h' : e p = x + x₀ := h
        show Φ p - x₀ = x
        rw [← heΦ, h', add_sub_cancel_right]
    rw [h1]
    exact e.open_target.preimage (by fun_prop)
  have : Nonempty M := ConnectedSpace.toNonempty
  obtain ⟨hemb, hrange, hconn⟩ := rigid_topology (Φ := fun p => Φ p - x₀) (by fun_prop)
    (fun p q h => hinj (sub_left_injective h)) ha (dense_interior (M := M)).nonempty hopen hle hlt
    hcpt
  have hbd : ((𝓡∂ 3).interior M)ᶜ = (𝓡∂ 3).boundary M := by
    ext p
    have h1 := S.V_nonneg p
    rw [mem_compl_iff, S.mem_interior_iff, S.mem_boundary_iff]
    exact ⟨fun h => le_antisymm (not_lt.mp h) h1, fun h => by rw [h]; exact lt_irrefl _⟩
  rw [hbd] at hconn
  refine ⟨hconn, fun p => Φ p - x₀, ?_, hemb, ?_, ?_, ?_⟩
  · exact hΦ.sub contMDiff_const
  · rw [hrange, hm]; simp
  · intro p
    have h1 := hrel p
    have h2 : 0 < ‖Φ p - x₀‖ := lt_of_lt_of_le ha (hle p)
    rw [hm]
    field_simp
    linarith
  · intro p v w
    have h1 := hrel p
    have h2 : 0 < ‖Φ p - x₀‖ := lt_of_lt_of_le ha (hle p)
    have h5 : inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun q => Φ q - x₀) p v : E3)
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun q => Φ q - x₀) p w : E3) = S.gPlus.inner p v w := by
      rw [hiso]
      exact congrArg₂ (fun x y : E3 => inner ℝ x y) (rigid_mfderiv_sub hΦ x₀ p v)
        (rigid_mfderiv_sub hΦ x₀ p w)
    have h3 : S.gPlus.inner p v w = ((1 + S.V p) / 2) ^ 4 * S.γ.inner p v w :=
      conformalMetric_inner _ _ _ _ p v w
    have h4 : (1 + S.m / (2 * ‖Φ p - x₀‖)) * ((1 + S.V p) / 2) = 1 := by
      rw [hm]
      field_simp
      linarith
    refine Eq.trans ?_ (congrArg (fun t => (1 + S.m / (2 * ‖Φ p - x₀‖)) ^ 4 * t) h5.symm)
    show _ = (1 + S.m / (2 * ‖Φ p - x₀‖)) ^ 4 * S.gPlus.inner p v w
    rw [h3, ← mul_assoc, ← mul_pow, h4, one_pow, one_mul]

end StaticUniqueness
