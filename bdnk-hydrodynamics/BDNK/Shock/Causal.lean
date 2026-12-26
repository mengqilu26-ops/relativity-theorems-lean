import BDNK.Shock.Defs
import BDNK.Causality

/-! # The fluid `sharpFluid` is causal, and its fastest signal has exactly the speed of light -/

noncomputable section
namespace BDNK.Shock
open BDNK

/-- The coefficients at energy density `E`, with `H = η(E)`. -/
private lemma sharp_quads {e η₀ E : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hη : 0 < η₀) (hE : 0 < E) :
    ∃ H > 0, ((sharpFluid e η₀).coef E).η = H ∧
      ((sharpFluid e η₀).coef E).ρ = 4 * E / 3 ∧
      ((sharpFluid e η₀).coef E).τε = 3 * H / (e * E) ∧
      ((sharpFluid e η₀).coef E).τQ = 9 * H / ((4 - e) * E) ∧
      ((sharpFluid e η₀).coef E).quadA = 36 * H ^ 2 / (e * (4 - e) * E) ∧
      ((sharpFluid e η₀).coef E).quadB = 36 * H ^ 2 / (e * (4 - e) * E) * (1 + (1 - e) / 9) ∧
      ((sharpFluid e η₀).coef E).quadD = 36 * H ^ 2 / (e * (4 - e) * E) * ((1 - e) / 9) := by
  have h4 : 0 < 4 - e := by linarith
  have h4' : 4 - e ≠ 0 := h4.ne'
  refine ⟨η₀ * E ^ (3 / 4 : ℝ), mul_pos hη (Real.rpow_pos_of_pos hE _), rfl, ?_, ?_, ?_, ?_, ?_,
    ?_⟩ <;>
  simp only [Coef.quadA, Coef.quadB, Coef.quadD, Coef.visc, Fluid.coef, sharpFluid] <;>
  generalize η₀ * E ^ (3 / 4 : ℝ) = H <;>
  field_simp <;> ring

theorem sharpFluid_basic {e η₀ E : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hη : 0 < η₀) (hE : 0 < E) :
    ((sharpFluid e η₀).coef E).Basic := by
  obtain ⟨H, hH, h1, h2, h3, h4, -⟩ := sharp_quads he he1 hη hE
  have h5 : 0 < 4 - e := by linarith
  exact ⟨by rw [h2]; positivity, by rw [h3]; positivity, by rw [h4]; positivity,
    by rw [h1]; positivity⟩

theorem sharpFluid_causalIneq {e η₀ E : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hη : 0 < η₀) (hE : 0 < E) :
    ((sharpFluid e η₀).coef E).CausalIneq := by
  obtain ⟨H, hH, h1, h2, -, h4, hA, hB, hD⟩ := sharp_quads he he1 hη hE
  have h5 : 0 < 4 - e := by linarith
  have hk : 0 < 36 * H ^ 2 / (e * (4 - e) * E) := by positivity
  generalize 36 * H ^ 2 / (e * (4 - e) * E) = k at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1, h2, h4]
    have : 4 * E / 3 * (9 * H / ((4 - e) * E)) = 12 * H / (4 - e) := by field_simp; ring
    rw [this, le_div_iff₀ h5]
    nlinarith
  · rw [hA, hB, hD]; nlinarith [sq_nonneg (k * (1 - (1 - e) / 9))]
  · rw [hD]; exact mul_nonneg hk.le (by linarith)
  · rw [hB]; exact mul_nonneg hk.le (by linarith)
  · rw [hA, hB]; nlinarith
  · rw [hA, hB, hD]; linarith

/-- The sound-channel polynomial `A X² - B X + D`, whose roots are the squared characteristic speeds,
is a positive multiple of `(X - 1) (X - (1-e)/9)`. -/
theorem sharpFluid_quad {e η₀ E : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hη : 0 < η₀) (hE : 0 < E) :
    0 < ((sharpFluid e η₀).coef E).quadA ∧ ∀ X : ℝ,
      ((sharpFluid e η₀).coef E).quadA * X ^ 2 - ((sharpFluid e η₀).coef E).quadB * X
        + ((sharpFluid e η₀).coef E).quadD
      = ((sharpFluid e η₀).coef E).quadA * ((X - 1) * (X - (1 - e) / 9)) := by
  obtain ⟨H, hH, -, -, -, -, hA, hB, hD⟩ := sharp_quads he he1 hη hE
  have h5 : 0 < 4 - e := by linarith
  refine ⟨by rw [hA]; positivity, fun X => ?_⟩
  rw [hA, hB, hD]; ring

/-- The shear-channel squared speed `η / (ρ τ_Q)` is `(4-e)/12 < 1`. -/
theorem sharpFluid_shear {e η₀ E : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hη : 0 < η₀) (hE : 0 < E) :
    ((sharpFluid e η₀).coef E).η / (((sharpFluid e η₀).coef E).ρ * ((sharpFluid e η₀).coef E).τQ)
      = (4 - e) / 12 := by
  obtain ⟨H, hH, h1, h2, -, h4, -⟩ := sharp_quads he he1 hη hE
  have h5 : 4 - e ≠ 0 := by linarith
  rw [h1, h2, h4]; field_simp; norm_num

end BDNK.Shock
