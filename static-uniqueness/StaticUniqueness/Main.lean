import StaticUniqueness.Boundary
import StaticUniqueness.Rigid
import StaticUniqueness.Decay
import StaticUniqueness.ADM
import StaticUniqueness.Areal
import StaticUniqueness.Spacetime
import StaticUniqueness.Model

/-!
# The Israel–Bunting–Masood-ul-Alam theorem, from the rigidity case of the positive mass theorem

* `StaticVacuumBlackHole.mass_pos` (in `Lapse.lean`): `m > 0`, unconditionally.
* `gPlus_asymptotic`, `gPlus_hasADMMass_zero`, `gMinus_asymptotic`, and
  `isScalarFlat_gPlus`, `isScalarFlat_gMinus`, `secondFundamentalForm_opposite` (in `Boundary.lean`):
  the conformal metrics `γ± = ((1 ± V)/2)⁴ γ` have all the properties used by Bunting and
  Masood-ul-Alam, unconditionally.
* `isSchwarzschildSlice_of_flat` (in `Rigid.lean`): if `γ₊` is Euclidean, the solution is
  Schwarzschild, unconditionally.
* `static_black_hole_uniqueness`: the theorem, with the rigidity case of the positive mass theorem
  (for the glued and compactified manifolds of Bunting and Masood-ul-Alam) as the explicit hypothesis
  `pmt`; `static_black_hole_uniqueness_areal` and `static_spacetime_uniqueness` restate the
  conclusion with the areal radius, for the slice and for the spacetime.
* `ricciFlat_staticMetric_iff` (in `Spacetime.lean`) and `exists_schwarzschild` (in `Model.lean`)
  check the definitions: the static equations are `Ric(-V² dt² + γ) = 0`, and Schwarzschild is an
  example.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace StaticVacuumBlackHole

variable (S : StaticVacuumBlackHole M)

/-- `γ₊ = ((1+V)/2)⁴ γ` is asymptotically flat. -/
theorem gPlus_asymptotic : AsymptoticTo 1 (metricIn S.gPlus S.e) := by
  obtain ⟨R, -, -, -, hG, hv, -, -⟩ := S.exists_radius
  have h : metricIn S.gPlus S.e
      = confM (fun x => (1 + S.V (S.e.symm x)) / 2) (metricIn S.γ S.e) :=
    metricIn_conformal _ _ _ _ _
  rw [h]; exact asymptotic_plus hG hv S.metric_asymptotic S.V_asymptotic

/-- `γ₊ = ((1+V)/2)⁴ γ` has zero ADM mass. -/
theorem gPlus_hasADMMass_zero : HasADMMass (metricIn S.gPlus S.e) 0 := by
  obtain ⟨R, -, -, -, hG, hv, hharm, hstat⟩ := S.exists_radius
  have h : metricIn S.gPlus S.e
      = confM (fun x => (1 + S.V (S.e.symm x)) / 2) (metricIn S.γ S.e) :=
    metricIn_conformal _ _ _ _ _
  refine hasADMMass_zero_of_ricci_decay (R := R) ?_ S.gPlus_asymptotic ?_
  · intro x hx
    rw [h]
    exact smoothMetricAt_conformal (hG x hx) ((contDiffAt_const.add (hv x hx)).div_const 2)
      (by have := S.V_nonneg (S.e.symm x); linarith)
  · rw [h]
    exact ricci_plus_decay hG hv S.metric_asymptotic S.V_asymptotic hharm hstat

/-- The end of `γ₋ = ((1-V)/2)⁴ γ` closes up at one point: `|x|⁴ γ₋ → (m/2)⁴ δ`. -/
theorem gMinus_asymptotic [ConnectedSpace M] :
    AsymptoticTo ((S.m / 2) ^ 4) (fun x => ‖x‖ ^ 4 • metricIn S.gMinus S.e x) := by
  obtain ⟨R, -, -, -, hG, hv, -, -⟩ := S.exists_radius
  have h : metricIn S.gMinus S.e
      = confM (fun x => (1 - S.V (S.e.symm x)) / 2) (metricIn S.γ S.e) :=
    metricIn_conformal _ _ _ _ _
  rw [h]; exact asymptotic_minus hG hv S.metric_asymptotic S.V_asymptotic

end StaticVacuumBlackHole

variable [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]

/-- **Static vacuum black hole uniqueness** (Israel; Bunting–Masood-ul-Alam), deduced from the
rigidity case of the positive mass theorem, which is the explicit hypothesis `pmt`: the mass is
positive, the horizon is connected, and `(M, γ, V)` is the exterior Schwarzschild slice of mass `m`
(isotropic form, smooth up to the horizon). -/
theorem static_black_hole_uniqueness (pmt : PositiveMassRigidity.{u})
    (S : StaticVacuumBlackHole M) :
    0 < S.m ∧ IsConnected ((𝓡∂ 3).boundary M) ∧ IsSchwarzschildSlice S.γ S.V S.m := by
  refine ⟨S.mass_pos, ?_⟩
  obtain ⟨Φ, hΦ, hinj, hiso⟩ := pmt M S.gPlus S.gMinus S.e (S.m / 2) S.compact_boundary
    (fun p hp => S.gPlus_eq_gMinus_boundary hp)
    (fun φ hφ x hx hx0 a b ha hb => S.secondFundamentalForm_opposite hφ hx hx0 ha hb)
    S.isScalarFlat_gPlus S.isScalarFlat_gMinus S.isEnd S.gPlus_asymptotic S.gPlus_hasADMMass_zero
    (half_pos S.mass_pos) S.gMinus_asymptotic
  exact isSchwarzschildSlice_of_flat S hΦ hinj hiso

/-- The same theorem in the form in which it is usually stated: `M ≅ [2m, ∞) × S²` with
`γ = (1 - 2m/r)⁻¹ dr² + r² dΩ²` and `V = √(1 - 2m/r)`. -/
theorem static_black_hole_uniqueness_areal (pmt : PositiveMassRigidity.{u})
    (S : StaticVacuumBlackHole M) :
    0 < S.m ∧ IsConnected ((𝓡∂ 3).boundary M) ∧ IsSchwarzschildAreal S.γ S.V S.m := by
  obtain ⟨hm, hc, h⟩ := static_black_hole_uniqueness pmt S
  exact ⟨hm, hc, h.areal hm S.V_pos⟩

/-- The static spacetime metric `g = -V² dt² + γ` on `ℝ × M`, at a point `(t, p)`, evaluated on
tangent vectors `(τ, v)` and `(σ, w)`. (It does not depend on `t`.) -/
def spacetimeMetric (γ : Metric M) (V : M → ℝ) (p : M) (τ σ : ℝ)
    (v w : TangentSpace (𝓡∂ 3) p) : ℝ :=
  -(V p) ^ 2 * (τ * σ) + γ.inner p v w

/-- The static domain of outer communications `ℝ × int M` is isometric to the exterior Schwarzschild
region `ℝ × (2m, ∞) × S²`, through a map `(t, p) ↦ (t, r p, n p)`:
`g = -(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr² + r² dΩ²`. -/
theorem static_spacetime_uniqueness (pmt : PositiveMassRigidity.{u})
    (S : StaticVacuumBlackHole M) :
    ∃ (r : M → ℝ) (n : M → E3), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ n ∧
      BijOn (fun p => (r p, n p)) ((𝓡∂ 3).interior M)
        (Ioi (2 * S.m) ×ˢ Metric.sphere (0 : E3) 1) ∧
      ∀ p ∈ (𝓡∂ 3).interior M, ∀ (τ σ : ℝ) (v w : TangentSpace (𝓡∂ 3) p),
        spacetimeMetric S.γ S.V p τ σ v w = -(1 - 2 * S.m / r p) * (τ * σ)
          + (1 - 2 * S.m / r p)⁻¹ * (dReal r p v * dReal r p w)
          + r p ^ 2 * inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) n p v : E3)
              (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) n p w : E3) := by
  obtain ⟨hm, -, Ψ, r, n, hΨ, hr, hn, hV, hγ⟩ := static_black_hole_uniqueness_areal pmt S
  refine ⟨r, n, hr, hn, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    refine ⟨(hγ p hp).1, ?_⟩
    have h := (Ψ p).2.2
    rwa [(hΨ p).2] at h
  · intro p _ q _ hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
    apply Ψ.injective
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [(hΨ p).1, (hΨ q).1]; exact h1
    · rw [(hΨ p).2, (hΨ q).2]; exact h2
  · rintro ⟨ρ, ω'⟩ ⟨h1, h2⟩
    have h1' : 2 * S.m < ρ := h1
    refine ⟨Ψ.symm (⟨ρ, h1'.le⟩, ⟨ω', h2⟩), ?_, ?_⟩
    · have h3 := (hΨ (Ψ.symm (⟨ρ, h1'.le⟩, ⟨ω', h2⟩))).1
      rw [Ψ.apply_symm_apply] at h3
      rw [S.mem_interior_iff, hV, ← h3]
      apply Real.sqrt_pos.2
      have h4 : 2 * S.m / ρ < 1 := (div_lt_one (by linarith)).2 h1'
      simpa using h4
    · have h3 := hΨ (Ψ.symm (⟨ρ, h1'.le⟩, ⟨ω', h2⟩))
      rw [Ψ.apply_symm_apply] at h3
      exact Prod.ext h3.1.symm h3.2.symm
  · intro p hp τ σ v w
    obtain ⟨h1, h2⟩ := hγ p hp
    have h3 : 0 ≤ 1 - 2 * S.m / r p := by
      have : 2 * S.m / r p < 1 := (div_lt_one (by linarith)).2 h1
      linarith
    rw [spacetimeMetric, h2 v w, hV p, Real.sq_sqrt h3]
    ring

end StaticUniqueness
