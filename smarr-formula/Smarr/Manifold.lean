import Smarr.ManifoldForm
import Smarr.ManifoldHorizon
/-!
# The Smarr formula on an arbitrary four-dimensional spacetime manifold

The definitions are in `Smarr.ManifoldDefs`.  The proof has three steps: the Komar form of a Killing
field pulls back to a smooth closed two-form on the slice (`Mfd.exists_twoForm`), so its flux does
not depend on the radius (`flux_eq_of_closed`), and on the horizon the form of `ξ + Ω ψ` is
`-2κ` times the area element (`Mfd.komar_horizon`).
-/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff Manifold
noncomputable section
namespace Smarr
namespace Mfd

lemma sph_sq (r θ φ : ℝ) : sph r θ φ 0 ^ 2 + sph r θ φ 1 ^ 2 + sph r θ φ 2 ^ 2 = r ^ 2 := by
  simp only [sph, Matrix.cons_val]
  linear_combination r ^ 2 * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ
    + r ^ 2 * Real.sin_sq_add_cos_sq θ

lemma sph_mem_Ext {r : ℝ} (hr : 1 ≤ r) (θ φ : ℝ) : sph r θ φ ∈ Ext := by
  change 1 ≤ sph r θ φ 0 ^ 2 + sph r θ φ 1 ^ 2 + sph r θ φ 2 ^ 2
  rw [sph_sq]; nlinarith

lemma sph_mem_S2 (θ φ : ℝ) : sph 1 θ φ ∈ S2 := by
  change sph 1 θ φ 0 ^ 2 + sph 1 θ φ 1 ^ 2 + sph 1 θ φ 2 ^ 2 = 1
  rw [sph_sq, one_pow]

lemma sph_dot_eθ (θ φ : ℝ) : sph 1 θ φ ⬝ᵥ eθ 1 θ φ = 0 := by
  simp only [sph, eθ, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  linear_combination Real.sin θ * Real.cos θ * Real.sin_sq_add_cos_sq φ

lemma sph_dot_eφ (θ φ : ℝ) : sph 1 θ φ ⬝ᵥ eφ 1 θ φ = 0 := by
  simp only [sph, eφ, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  ring

lemma det_sph (θ φ : ℝ) : (Matrix.of ![sph 1 θ φ, eθ 1 θ φ, eφ 1 θ φ]).det = Real.sin θ := by
  simp only [sph, eθ, eφ, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  linear_combination (Real.sin θ ^ 3 + Real.sin θ * Real.cos θ ^ 2) * Real.sin_sq_add_cos_sq φ
    + Real.sin θ * Real.sin_sq_add_cos_sq θ

lemma continuous_sph : Continuous fun q : ℝ × ℝ => sph 1 q.1 q.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [sph] <;> fun_prop

lemma continuous_eθ : Continuous fun q : ℝ × ℝ => eθ 1 q.1 q.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [eθ] <;> fun_prop

lemma continuous_eφ : Continuous fun q : ℝ × ℝ => eφ 1 q.1 q.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [eφ] <;> fun_prop

/-- The integrand over the unit sphere is continuous. -/
lemma continuous_integrand {N : Set R3} (hExt : Ext ⊆ N) {β : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ContDiffOn ℝ ∞ β N) :
    Continuous fun q : ℝ × ℝ => β (sph 1 q.1 q.2) ![eθ 1 q.1 q.2, eφ 1 q.1 q.2] :=
  continuous_twoForm_apply
    (hβ.continuousOn.comp_continuous continuous_sph fun q => hExt (sph_mem_Ext le_rfl q.1 q.2))
    continuous_eθ continuous_eφ

lemma integral_add_mul_one {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h) (Ω c d : ℝ) :
    ∫ φ in c..d, (f φ + Ω * h φ) = (∫ φ in c..d, f φ) + Ω * ∫ φ in c..d, h φ := by
  have h2 : Continuous fun φ => Ω * h φ := continuous_const.mul hh
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

/-- Linearity of the double integral. -/
lemma integral_add_mul {f h : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (hh : Continuous (Function.uncurry h)) (Ω a b c d : ℝ) :
    ∫ θ in a..b, ∫ φ in c..d, (f θ φ + Ω * h θ φ)
      = (∫ θ in a..b, ∫ φ in c..d, f θ φ) + Ω * ∫ θ in a..b, ∫ φ in c..d, h θ φ := by
  have h1 : ∀ θ, ∫ φ in c..d, (f θ φ + Ω * h θ φ)
      = (∫ φ in c..d, f θ φ) + Ω * ∫ φ in c..d, h θ φ := fun θ =>
    integral_add_mul_one (hf.comp (Continuous.prodMk_right θ))
      (hh.comp (Continuous.prodMk_right θ)) Ω c d
  simp only [h1]
  exact integral_add_mul_one
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf c d)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hh c d) Ω a b

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold 𝓘(ℝ, R4) ∞ M]

/-- The flux of the Komar form as the integral of a two-form on the slice, and its independence of
the radius. -/
lemma exists_flux_form {S : OrientedSpacetime M} {ζ : VField M}
    (hζ : OrientedSpacetime.IsSmoothField ζ) (hK : S.IsKilling ζ) {N : Set R3} {Φ : R3 → M}
    (hN : IsOpen N) (hExt : Ext ⊆ N) (hΦ : ContMDiffOn 𝓘(ℝ, R3) 𝓘(ℝ, R4) ∞ Φ N)
    (hvac : ∀ x ∈ Ext, S.IsRicciFlatAt (Φ x)) :
    ∃ f : ℝ → ℝ → ℝ, Continuous (Function.uncurry f) ∧
      (∀ θ φ, f θ φ = S.komar ζ (Φ (sph 1 θ φ)) (OrientedSpacetime.push Φ (sph 1 θ φ) (eθ 1 θ φ))
        (OrientedSpacetime.push Φ (sph 1 θ φ) (eφ 1 θ φ))) ∧
      ∀ r, 1 ≤ r → S.flux ζ Φ r
        = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ := by
  obtain ⟨β, hβ, hβv, hβc⟩ := exists_twoForm S hζ hK hN hExt hΦ hvac
  refine ⟨fun θ φ => β (sph 1 θ φ) ![eθ 1 θ φ, eφ 1 θ φ], continuous_integrand hExt hβ,
    fun θ φ => hβv _ (hExt (sph_mem_Ext le_rfl θ φ)) _ _, fun r hr => ?_⟩
  rw [← flux_eq_of_closed N hN hExt β hβ hβc r hr]
  simp only [OrientedSpacetime.flux]
  congr 1
  ext1 θ
  congr 1
  ext1 φ
  exact (hβv _ (hExt (sph_mem_Ext hr θ φ)) _ _).symm

end Mfd

namespace OrientedSpacetime

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R4 M]

/-- **Smarr's mass formula** (Bardeen–Carter–Hawking 1973).  Let `(M, g)` be a spacetime with
Killing fields `ξ, ψ`, and `Φ : {|x| ≥ 1} → M` a slice that starts at a cross-section of a Killing
horizon of `χ = ξ + Ω_H ψ` and along which `Ric = 0`.  The limits are taken as `r = |x| → ∞`.  Then the Komar mass and the Komar angular momentum
`M_K = lim -(1/8π) ∮_{S_r} ⋆dξ♭`, `J_K = lim (1/16π) ∮_{S_r} ⋆dψ♭` exist, and
`M_K = 2 Ω_H J_K + κ A / 4π`. -/
theorem smarr_formula [IsManifold 𝓘(ℝ, R4) ∞ M] {S : OrientedSpacetime M} {ξ ψ : VField M}
    {N : Set R3} {Φ : R3 → M} {Ω κ : ℝ} (h : S.IsVacuumBlackHole ξ ψ N Φ Ω κ) :
    ∃ MK JK : ℝ, Tendsto (fun r => -(1 / (8 * Real.pi)) * S.flux ξ Φ r) atTop (𝓝 MK) ∧
      Tendsto (fun r => 1 / (16 * Real.pi) * S.flux ψ Φ r) atTop (𝓝 JK) ∧
      MK = 2 * Ω * JK + κ * S.horizonArea Φ / (4 * Real.pi) := by
  obtain ⟨f, hf, hfk, hfl⟩ := Mfd.exists_flux_form h.smooth_ξ h.killing_ξ h.isOpen_N h.ext_subset
    h.smooth_Φ h.vacuum
  obtain ⟨k, hk, hkk, hkl⟩ := Mfd.exists_flux_form h.smooth_ψ h.killing_ψ h.isOpen_N h.ext_subset
    h.smooth_Φ h.vacuum
  set I₁ := ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ with hI₁
  set I₂ := ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), k θ φ with hI₂
  have hsum : I₁ + Ω * I₂ = -2 * κ * S.horizonArea Φ := by
    rw [hI₁, hI₂, ← Mfd.integral_add_mul hf hk, horizonArea,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    simp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [hfk, hkk]
    refine Mfd.komar_horizon h (Mfd.sph_mem_S2 θ φ) (Mfd.sph_dot_eθ θ φ) (Mfd.sph_dot_eφ θ φ) ?_
    rw [Mfd.det_sph]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  refine ⟨-(1 / (8 * Real.pi)) * I₁, 1 / (16 * Real.pi) * I₂, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [hfl r hr]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [hkl r hr]
  · have hpi := Real.pi_ne_zero
    have h1 : I₁ = -2 * κ * S.horizonArea Φ - Ω * I₂ := by linarith
    rw [h1]
    field_simp
    ring

end OrientedSpacetime
end Smarr
