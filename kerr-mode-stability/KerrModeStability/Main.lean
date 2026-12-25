import KerrModeStability.Angular
import KerrModeStability.Radial
import KerrModeStability.SpinFlip
import KerrModeStability.Laplace
import KerrModeStability.Transform
import KerrModeStability.Energy
import KerrModeStability.Separation

/-!
# Whiting's mode stability theorem for subextremal Kerr black holes
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

/-- Vanishing for nonpositive spin `s = -σ`. -/
theorem sol_eq_zero_of_nonpos {d rm μ : ℝ} {ω Lam : ℂ} {σ : ℕ} {F : ℕ → ℝ → ℂ} {v : ℝ → ℂ}
    (hd : 0 < d) (hrm : 0 ≤ rm) (hω : 0 < ω.im)
    (hLam : ((starRingEnd ℂ) ω * Lam).im ≤ ((d + rm) * rm) * ‖ω‖ ^ 2 * ω.im)
    (hF : IsSol d rm ω (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) Lam (-(σ : ℤ)) F)
    (hv : IsWeight d rm ω (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) v) (h0 : PolyBdd v (F 0)) :
    ∀ z, d < z → F 0 z = 0 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcre : (2 * Complex.I * ω / d).re = -(2 * ω.im / d) := by
    have : 2 * Complex.I * ω / d = ((d⁻¹ : ℝ) : ℂ) * (2 * Complex.I * ω) := by
      push_cast; field_simp
    rw [this, Complex.re_ofReal_mul]
    simp
    ring
  have hc : (2 * Complex.I * ω / d).re < 0 := by
    rw [hcre]; have := div_pos (mul_pos two_pos hω) hd; linarith
  have h1 := polyBdd_all hd hF hv h0 1
  have hWc := wfun_continuousOn hF hv
  obtain ⟨C, N, hWb⟩ := wfun_bound hd hF hv h0
  have hint := fun (j : ℕ) (y : ℝ) (hy : 0 < y) => lap_integrable hd hc hWc hWb j hy
  have hexp : ∀ y : ℝ, (2 * Complex.I * ω / d).re * d * y = -(2 * ω.im * y) := by
    intro y; rw [hcre]; field_simp
  have hvan : ∀ y, d < y → Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 0 y = 0 := by
    refine energy_vanishing (H1 := fun y => (2 * Complex.I * ω / d) *
        Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 1 y)
      (H2 := fun y => (2 * Complex.I * ω / d) ^ 2 *
        Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 2 y) (σ := σ) (μ := μ)
      hd hrm hω hLam ?_ ?_ ?_ ?_ ?_
    · intro y hy
      exact lap_hasDerivAt hd hc hWc hWb 0 (hd.trans hy)
    · intro y hy
      have := (lap_hasDerivAt hd hc hWc hWb 1 (hd.trans hy)).const_mul (2 * Complex.I * ω / d)
      convert this using 1
      ring
    · obtain ⟨B, hB⟩ := lap_bound hd hc hWc hWb 0
      exact ⟨B, fun y hy => by simpa only [hexp] using hB y hy⟩
    · obtain ⟨B, hB⟩ := lap_bound hd hc hWc hWb 1
      refine ⟨‖2 * Complex.I * ω / d‖ * B, fun y hy => ?_⟩
      have := hB y hy
      rw [hexp] at this
      calc ‖(2 * Complex.I * ω / d) * Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 1 y‖
          = ‖2 * Complex.I * ω / d‖ * ‖Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 1 y‖ :=
            norm_mul _ _
        _ ≤ ‖2 * Complex.I * ω / d‖ * (B * Real.exp (-(2 * ω.im * y))) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = _ := by ring
    · intro y hy
      exact lap_ode hd hω hF hv h0 h1 hint (hd.trans hy)
  have hW := lap_injective hd hc hWc hWb hvan
  intro z hz
  have h := hW z hz
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast (hd.trans hz).ne'
  have hzd : (z : ℂ) - d ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact_mod_cast (sub_pos.2 hz).ne'
  simpa [Wfun, hz0, hzd, hv.ne_zero z hz] using h

/-- Vanishing for every integer spin. -/
theorem sol_eq_zero {d rm μ : ℝ} {ω Lam : ℂ} {s : ℤ} {F : ℕ → ℝ → ℂ} {v : ℝ → ℂ}
    (hd : 0 < d) (hrm : 0 ≤ rm) (hω : 0 < ω.im)
    (hLam : ((starRingEnd ℂ) ω * Lam).im ≤ ((d + rm) * rm) * ‖ω‖ ^ 2 * ω.im)
    (hF : IsSol d rm ω (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) Lam s F)
    (hv : IsWeight d rm ω (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) v) (h0 : PolyBdd v (F 0)) :
    ∀ z, d < z → F 0 z = 0 := by
  rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
  · have hall := polyBdd_all hd hF hv h0
    have hflip := spinFlip hF
    have hz := sol_eq_zero_of_nonpos hd hrm hω hLam hflip hv (by simpa using hall (0 + 2 * n))
    exact eq_zero_of_iterate_eq_zero hω hF hv hall (0 + 2 * n) hz
  · exact sol_eq_zero_of_nonpos hd hrm hω hLam hF hv h0

/-- Radial form, for every integer spin weight: a radial mode function whose separation constant
belongs to a nontrivial regular spheroidal harmonic vanishes identically. -/
theorem radialMode_eq_zero {M a : ℝ} (ha : |a| < M) {s m : ℤ} {ω lam : ℂ} (hω : 0 < ω.im)
    {S R : ℝ → ℂ} (hS : IsSpheroidalHarmonic a s ω m lam S)
    (hne : ∃ θ ∈ Ioo 0 Real.pi, S θ ≠ 0) (hR : IsRadialMode M a s ω m lam R) :
    ∀ r, rPlus M a < r → R r = 0 := by
  have hM : 0 < M := (abs_nonneg a).trans_lt ha
  have hpos : 0 < M ^ 2 - a ^ 2 := by
    have := sq_lt_sq' (by linarith [abs_nonneg a]) ha
    rw [sq_abs] at this; linarith
  have hsq := Real.sq_sqrt hpos.le
  have hsp := Real.sqrt_pos.2 hpos
  have hd : 0 < rPlus M a - rMinus M a := by unfold rPlus rMinus; linarith
  have hrm : 0 ≤ rMinus M a := by
    unfold rMinus
    nlinarith [sq_nonneg a]
  have hprod : (rPlus M a - rMinus M a + rMinus M a) * rMinus M a = a ^ 2 := by
    unfold rPlus rMinus; nlinarith
  have hsum : ((rPlus M a - rMinus M a : ℝ) : ℂ) + 2 * (rMinus M a : ℂ) = 2 * (M : ℂ) := by
    have : (rPlus M a - rMinus M a) + 2 * rMinus M a = 2 * M := by unfold rPlus rMinus; ring
    exact_mod_cast this
  obtain ⟨F, v, hF, hv, h0, hback⟩ := exists_sol_of_radialMode ha hω hR
  have hκ : 2 * (M : ℂ) * (rMinus M a : ℂ) * ω - (a : ℂ) * (m : ℂ) =
      (((rPlus M a - rMinus M a : ℝ) : ℂ) + 2 * (rMinus M a : ℂ)) * (rMinus M a : ℂ) * ω -
        ((a * m : ℝ) : ℂ) := by
    rw [hsum]; push_cast; ring
  rw [hκ] at hF hv
  have hLam := angular_bound hω hS hne
  rw [← hprod] at hLam
  intro r hr
  exact hback r hr (sol_eq_zero hd hrm hω hLam hF hv h0 _ (by linarith))

/-- **Mode stability, all integer spins.** -/
theorem mode_stability {M a : ℝ} (ha : |a| < M) (s : ℤ) {m : ℤ} {ω : ℂ} (hω : 0 < ω.im)
    {ψ : ℝ → ℝ → ℝ → ℝ → ℂ} (hψ : IsModeSolution M a s ω m ψ) :
    ∀ t r θ φ : ℝ, rPlus M a < r → θ ∈ Ioo 0 Real.pi → ψ t r θ φ = 0 := by
  obtain ⟨lam, S, R, hS, hR, hform⟩ := hψ
  intro t r θ φ hr hθ
  rw [hform t r θ φ hr hθ]
  by_cases h : S θ = 0
  · simp [h]
  · simp [radialMode_eq_zero ha hω hS ⟨θ, hθ, h⟩ hR r hr]

/-- **Whiting's mode stability theorem (1989).**  For a subextremal Kerr black hole,
`0 ≤ |a| < M`, and spin weight `s ∈ {0, ±1, ±2}`, the Teukolsky equation has no nontrivial mode
solution with `Im ω > 0`. -/
theorem whiting_mode_stability {M a : ℝ} (ha : |a| < M) {s : ℤ}
    (_hs : s ∈ ({0, 1, -1, 2, -2} : Set ℤ)) :
    ¬ ∃ (m : ℤ) (ω : ℂ) (ψ : ℝ → ℝ → ℝ → ℝ → ℂ), 0 < ω.im ∧ IsModeSolution M a s ω m ψ ∧
      ∃ t r θ φ : ℝ, rPlus M a < r ∧ θ ∈ Ioo 0 Real.pi ∧ ψ t r θ φ ≠ 0 := by
  rintro ⟨m, ω, ψ, hω, hψ, t, r, θ, φ, hr, hθ, hne⟩
  exact hne (mode_stability ha s hω hψ t r θ φ hr hθ)

end KerrModeStability
