import StaticUniqueness.Lapse
import StaticUniqueness.FlatEndgame
import StaticUniqueness.RigidB
import StaticUniqueness.RigidC

/-! The solution `(1-V)/(1+V) = a/|Φ - x₀|` and `a = m/2`, for `Rigid.lean`. -/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- In coordinates in which `γ₊ = δ`, the metric `γ` is `(1+w)⁴ δ`, `w = (1-V)/(1+V)`. -/
theorem rigid_metricIn (S : StaticVacuumBlackHole M) {e : OpenPartialHomeomorph M E3}
    (hflat : ∀ x ∈ e.target, metricIn S.gPlus e x = 1) {x : E3} (hx : x ∈ e.target) :
    metricIn S.γ e x = confM
      (fun y => 1 + (1 - S.V (e.symm y)) / (1 + S.V (e.symm y))) (fun _ => 1) x := by
  have h1 : metricIn S.gPlus e
      = confM ((fun p => (1 + S.V p) / 2) ∘ e.symm) (metricIn S.γ e) :=
    metricIn_conformal S.γ _ _ _ e
  have h2 := hflat x hx
  rw [h1] at h2
  have h3 : ((1 + S.V (e.symm x)) / 2) ^ 4 • metricIn S.γ e x = 1 := h2
  have hV := S.V_nonneg (e.symm x)
  have hu : (1 + S.V (e.symm x)) / 2 ≠ 0 := by positivity
  have h4 : 1 + (1 - S.V (e.symm x)) / (1 + S.V (e.symm x)) = ((1 + S.V (e.symm x)) / 2)⁻¹ := by
    field_simp; ring
  show metricIn S.γ e x = (1 + (1 - S.V (e.symm x)) / (1 + S.V (e.symm x))) ^ 4 • 1
  rw [h4, ← h3, smul_smul, ← mul_pow, inv_mul_cancel₀ hu, one_pow, one_smul]

theorem rigid_V_of_w {V : ℝ} (hV : 0 ≤ V) :
    (1 - (1 - V) / (1 + V)) / (1 + (1 - V) / (1 + V)) = V := by
  have : 1 + V ≠ 0 := by positivity
  field_simp; ring

/-- The function `V` along the end is not constant on the interior. -/
theorem rigid_not_const [ConnectedSpace M] (S : StaticVacuumBlackHole M) (c : ℝ)
    (h : ∀ p ∈ (𝓡∂ 3).interior M, (1 - S.V p) / (1 + S.V p) = c) : False := by
  obtain ⟨R, hR, -, hint, -⟩ := S.exists_radius
  have hV : ∀ p ∈ (𝓡∂ 3).interior M, S.V p = (1 - c) / (1 + c) := fun p hp => by
    rw [← h p hp, rigid_V_of_w (S.V_nonneg p)]
  have hev : ∀ᶠ x : E3 in cocompact E3, R < ‖x‖ :=
    tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)
  have hlim : Tendsto (fun x => S.V (S.e.symm x)) (cocompact E3) (𝓝 ((1 - c) / (1 + c))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with x hx using (hV _ (hint x hx)).symm
  have h1 : (1 - c) / (1 + c) = 1 := tendsto_nhds_unique hlim S.tendsto_V
  obtain ⟨x, hx⟩ := hev.exists
  have h2 := S.V_lt_one (S.e.symm x)
  rw [hV _ (hint x hx), h1] at h2
  exact lt_irrefl _ h2

/-- The solution `w = a/|Φ - x₀|`. -/
theorem rigid_solution [ConnectedSpace M] (S : StaticVacuumBlackHole M)
    {e : OpenPartialHomeomorph M E3} (he : IsCoord e) (hsrc : e.source = (𝓡∂ 3).interior M)
    (hflat : ∀ x ∈ e.target, metricIn S.gPlus e x = 1) :
    ∃ (x₀ : E3) (a : ℝ), 0 < a ∧ ∀ x ∈ e.target, x ≠ x₀ ∧
      (1 - S.V (e.symm x)) / (1 + S.V (e.symm x)) = a / ‖x - x₀‖ := by
  set w : E3 → ℝ := fun x => (1 - S.V (e.symm x)) / (1 + S.V (e.symm x)) with hw
  have hVs : ContDiffOn ℝ ∞ (S.V ∘ e.symm) e.target := he.contDiffOn_comp S.V_smooth
  have hV0 : ∀ x ∈ e.target, 0 < S.V (e.symm x) := fun x hx =>
    S.V_pos _ (hsrc ▸ e.map_target hx)
  have hws : ContDiffOn ℝ ∞ w e.target := by
    refine (contDiffOn_const.sub hVs).div (contDiffOn_const.add hVs) fun x hx => ?_
    have := hV0 x hx
    exact ne_of_gt (by simpa using by linarith : (0:ℝ) < 1 + (S.V ∘ e.symm) x)
  have hw0 : ∀ x ∈ e.target, 0 < w x := fun x hx =>
    div_pos (by linarith [S.V_lt_one (e.symm x)]) (by linarith [hV0 x hx])
  have hw1 : ∀ x ∈ e.target, w x < 1 := fun x hx => by
    have := hV0 x hx
    rw [hw]; simp only
    rw [div_lt_one (by linarith)]; linarith
  have hVw : (fun y => (1 - w y) / (1 + w y)) = S.V ∘ e.symm := by
    funext y; exact rigid_V_of_w (S.V_nonneg _)
  have hG : ∀ x ∈ e.target, metricIn S.γ e =ᶠ[𝓝 x] confM (fun y => 1 + w y) (fun _ => 1) :=
    fun x hx => by
      filter_upwards [e.open_target.mem_nhds hx] with y hy using rigid_metricIn S hflat hy
  have hpde := flat_static_pde e.open_target hws hw0 hw1
    (fun x hx => by
      rw [hVw, ← laplacian_congr (hG x hx) (EventuallyEq.refl _ _)]
      exact S.harmonic e he hsrc.subset x hx)
    (fun x hx i j => by
      rw [hVw, ← hessian_congr (hG x hx) (EventuallyEq.refl _ _), ← ricci_congr (hG x hx)]
      have h1 : (1 - w x) / (1 + w x) = S.V (e.symm x) := rigid_V_of_w (S.V_nonneg _)
      rw [h1]
      exact S.static e he hsrc.subset x hx i j)
  have himg : e '' ((𝓡∂ 3).interior M) = e.target := by rw [← hsrc, e.image_source_eq_target]
  have hconn : IsPreconnected e.target := by
    rw [← himg]
    exact isPreconnected_interior.image _ (hsrc ▸ e.continuousOn)
  have hne : e.target.Nonempty := by
    rw [← himg]
    have : Nonempty M := ConnectedSpace.toNonempty
    exact dense_interior.nonempty.image _
  rcases pde_solution e.open_target hconn hne hws hw0 hpde with ⟨c, hc⟩ | h
  · exfalso
    refine rigid_not_const S c fun p hp => ?_
    have hp' : p ∈ e.source := hsrc ▸ hp
    have h1 : (1 - S.V (e.symm (e p))) / (1 + S.V (e.symm (e p))) = c :=
      hc (e p) (e.map_source hp')
    rwa [e.left_inv hp'] at h1
  · exact h

/-- Comparison of `|∇V|²/(1-V²)⁴` in the two coordinate systems: `a = m/2`. -/
theorem rigid_mass [ConnectedSpace M] (S : StaticVacuumBlackHole M)
    {e : OpenPartialHomeomorph M E3} (he : IsCoord e) (hsrc : e.source = (𝓡∂ 3).interior M)
    (hflat : ∀ x ∈ e.target, metricIn S.gPlus e x = 1) {x₀ : E3} {a : ℝ} (ha : 0 < a)
    (hsol : ∀ x ∈ e.target, x ≠ x₀ ∧
      (1 - S.V (e.symm x)) / (1 + S.V (e.symm x)) = a / ‖x - x₀‖) : S.m = 2 * a := by
  have hQ : ∀ p ∈ (𝓡∂ 3).interior M, gradSq univ (metricIn S.γ e) (S.V ∘ e.symm) (e p)
      / (1 - S.V p ^ 2) ^ 4 = 1 / (64 * a ^ 2) := fun p hp => by
    have hp' : p ∈ e.source := hsrc ▸ hp
    have hx := e.map_source hp'
    have hVe : (S.V ∘ e.symm) (e p) = S.V p := by simp [e.left_inv hp']
    rw [← hVe]
    refine rigid_Q_flat ha (hsol _ hx).1 ?_ ?_
    · rw [rigid_metricIn S hflat hx, ← (hsol _ hx).2]; rfl
    · filter_upwards [e.open_target.mem_nhds hx] with y hy
      rw [← (hsol _ hy).2, rigid_V_of_w (S.V_nonneg _)]; rfl
  obtain ⟨R, hR, htgt, hint, -, hsm, -⟩ := S.exists_radius
  have hlim := rigid_ray_Q (G := metricIn S.γ S.e) (f := S.V ∘ S.e.symm) (R₀ := R) S.mass_pos
    S.metric_asymptotic (fun x hx => (hsm x hx).differentiableAt (by simp)) S.V_asymptotic
  have hlim2 : Tendsto (fun r : ℝ => gradSq univ (metricIn S.γ S.e) (S.V ∘ S.e.symm) (r • bv 0)
      / (1 - (S.V ∘ S.e.symm) (r • bv 0) ^ 2) ^ 4) atTop (𝓝 (1 / (64 * a ^ 2))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop R] with r hr hrR
    have hn : R < ‖r • bv 0‖ := by rwa [rigid_norm_ray hr]
    have hp := hint _ hn
    have hs : S.e.symm (r • bv 0) ∈ S.e.source := S.e.map_target (htgt hn)
    have hx : S.e (S.e.symm (r • bv 0)) = r • bv 0 := S.e.right_inv (htgt hn)
    have h1 := gradSq_coord_invariant S.γ he S.isEnd.isCoord (hsrc ▸ hp) hs S.V_smooth
    rw [hx] at h1
    rw [← h1]
    exact (hQ _ hp).symm
  have h := tendsto_nhds_unique hlim hlim2
  have hm := S.mass_pos
  have h2 : (S.m - 2 * a) * (S.m + 2 * a) = 0 := by
    field_simp at h
    linarith
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> linarith

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem rigid_mfderiv_sub {Φ : M → E3} (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ) (x₀ : E3) (p : M)
    (v : TangentSpace (𝓡∂ 3) p) :
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (fun q => Φ q - x₀) p v : E3)
      = (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) := by
  have h1 : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E3) Φ p := (hΦ p).mdifferentiableAt (by simp)
  have h2 := h1.hasMFDerivAt.sub (hasMFDerivAt_const (I := 𝓡∂ 3) (I' := 𝓘(ℝ, E3)) x₀ p)
  exact (congrArg (fun L : TangentSpace (𝓡∂ 3) p →L[ℝ] E3 => L v) h2.mfderiv).trans (sub_zero _)

end StaticUniqueness
