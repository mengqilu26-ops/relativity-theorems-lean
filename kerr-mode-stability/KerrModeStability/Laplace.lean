import KerrModeStability.Core

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

variable {d : ℝ} {c : ℂ} {W : ℝ → ℂ} {C : ℝ} {N : ℕ}

theorem laplace_poly_exp_integrable (M : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z : ℝ => (1 + z) ^ M * Real.exp (-b * z)) (Ioi d) := by
  have hb2 : 0 < b / 2 := by positivity
  refine integrable_of_isBigO_exp_neg hb2 (by fun_prop) ?_
  have h1 : (fun z : ℝ => (1 + z) ^ M) =O[atTop] fun z : ℝ => z ^ M := by
    refine Asymptotics.IsBigO.of_bound (2 ^ M) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    have hz0 : 0 ≤ z := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) M
  have h2 := (h1.trans (isLittleO_pow_exp_pos_mul_atTop M hb2).isBigO).mul
    (Asymptotics.isBigO_refl (fun z : ℝ => Real.exp (-b * z)) atTop)
  refine h2.congr_right fun z => ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- Pointwise bound for the integrand. -/
theorem laplace_norm_le (hd : 0 < d)
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N) (j : ℕ) (ζ : ℂ) {b : ℝ} (hb : b ≤ ζ.re)
    {z : ℝ} (hz : d < z) :
    ‖(z : ℂ) ^ j * Complex.exp (-ζ * z) * W z‖ ≤
      C * ((1 + z) ^ (j + N) * Real.exp (-b * z)) := by
  have hz0 : 0 < z := hd.trans hz
  have h1 : ‖(z : ℂ) ^ j‖ ≤ (1 + z) ^ j := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hz0.le]
    exact pow_le_pow_left₀ hz0.le (by linarith) j
  have h2 : ‖Complex.exp (-ζ * z)‖ ≤ Real.exp (-b * z) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith
  rw [norm_mul, norm_mul]
  calc ‖(z : ℂ) ^ j‖ * ‖Complex.exp (-ζ * z)‖ * ‖W z‖
      ≤ (1 + z) ^ j * Real.exp (-b * z) * (C * (1 + z) ^ N) :=
        mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (hWb z hz)
          (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem laplace_aesm (hWc : ContinuousOn W (Ioi d)) (j : ℕ) (ζ : ℂ) :
    AEStronglyMeasurable (fun z : ℝ => (z : ℂ) ^ j * Complex.exp (-ζ * z) * W z)
      (volume.restrict (Ioi d)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  exact ContinuousOn.mul (by fun_prop) hWc

theorem laplace_integrable (hd : 0 < d) (hWc : ContinuousOn W (Ioi d))
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N) (j : ℕ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    IntegrableOn (fun z : ℝ => (z : ℂ) ^ j * Complex.exp (-ζ * z) * W z) (Ioi d) := by
  refine Integrable.mono' ((laplace_poly_exp_integrable (j + N) hζ).const_mul C)
    (laplace_aesm hWc j ζ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  exact laplace_norm_le hd hWb j ζ le_rfl hz

/-- The transform as a function of a complex parameter. -/
def laplaceG (d : ℝ) (W : ℝ → ℂ) (j : ℕ) (ζ : ℂ) : ℂ :=
  ∫ z in Ioi d, (z : ℂ) ^ j * Complex.exp (-ζ * z) * W z

theorem laplace_hasDerivAt (hd : 0 < d) (hWc : ContinuousOn W (Ioi d))
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N) (j : ℕ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    HasDerivAt (laplaceG d W j) (-laplaceG d W (j + 1) ζ) ζ := by
  have hb : 0 < ζ.re / 2 := by positivity
  have hs : {w : ℂ | ζ.re / 2 < w.re} ∈ 𝓝 ζ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi d))
    (F := fun (w : ℂ) (z : ℝ) => (z : ℂ) ^ j * Complex.exp (-w * z) * W z)
    (F' := fun (w : ℂ) (z : ℝ) => -((z : ℂ) ^ (j + 1) * Complex.exp (-w * z) * W z))
    (bound := fun z : ℝ => C * ((1 + z) ^ (j + 1 + N) * Real.exp (-(ζ.re / 2) * z)))
    hs (Eventually.of_forall fun w => laplace_aesm hWc j w)
    (laplace_integrable hd hWc hWb j hζ) (laplace_aesm hWc (j + 1) ζ).neg ?_
    ((laplace_poly_exp_integrable (j + 1 + N) hb).const_mul C) ?_
  · have h := key.2
    rw [integral_neg] at h
    exact h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz w hw
    rw [norm_neg]
    exact laplace_norm_le hd hWb (j + 1) w (le_of_lt hw) hz
  · refine Eventually.of_forall fun z w _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * z) (-1 * z) w :=
      ((hasDerivAt_id w).neg).mul_const (z : ℂ)
    have h2 := ((h1.cexp).const_mul ((z : ℂ) ^ j)).mul_const (W z)
    refine h2.congr_deriv ?_
    ring

theorem laplace_Lap_eq (j : ℕ) (y : ℝ) : Lap d c W j y = laplaceG d W j (-c * y) := by
  unfold Lap laplaceG
  simp only [neg_mul, neg_neg]

theorem laplace_re_pos (hc : c.re < 0) {y : ℝ} (hy : 0 < y) : 0 < (-c * (y : ℂ)).re := by
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
  nlinarith

/-- The integrands are integrable for `y > 0`. -/
theorem lap_integrable (hd : 0 < d) (hc : c.re < 0) (hWc : ContinuousOn W (Ioi d))
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun z : ℝ => (z : ℂ) ^ j * Complex.exp (c * y * z) * W z) (Ioi d) := by
  have h := laplace_integrable hd hWc hWb j (laplace_re_pos hc hy)
  simpa only [neg_mul, neg_neg] using h

theorem lap_hasDerivAt (hd : 0 < d) (hc : c.re < 0) (hWc : ContinuousOn W (Ioi d))
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N) (j : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Lap d c W j) (c * Lap d c W (j + 1) y) y := by
  have h := laplace_hasDerivAt hd hWc hWb j (laplace_re_pos hc hy)
  have h1 : HasDerivAt (fun w : ℂ => -c * w) (-c * 1) (y : ℂ) :=
    (hasDerivAt_id (y : ℂ)).const_mul (-c)
  have h2 := (HasDerivAt.comp (y : ℂ) h h1).comp_ofReal
  have h3 : Lap d c W j = fun y : ℝ => (laplaceG d W j ∘ fun w : ℂ => -c * w) (y : ℂ) := by
    funext x
    exact laplace_Lap_eq j x
  rw [h3, laplace_Lap_eq]
  refine h2.congr_deriv ?_
  ring

theorem lap_bound (hd : 0 < d) (hc : c.re < 0) (hWc : ContinuousOn W (Ioi d))
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N) (j : ℕ) :
    ∃ B : ℝ, ∀ y, d ≤ y → ‖Lap d c W j y‖ ≤ B * Real.exp (c.re * d * y) := by
  have hb : 0 < -c.re * d := mul_pos (by linarith) hd
  have hint := (laplace_poly_exp_integrable (d := d) (j + N) hb).const_mul C
  refine ⟨Real.exp (-(c.re * d ^ 2)) *
    ∫ z in Ioi d, C * ((1 + z) ^ (j + N) * Real.exp (-(-c.re * d) * z)), fun y hy => ?_⟩
  rw [laplace_Lap_eq, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz' : d < z := hz
  have hre : (-c * (y : ℂ)).re = -c.re * y := by simp
  refine (laplace_norm_le hd hWb j (-c * y) le_rfl hz').trans ?_
  have hC : 0 ≤ C * (1 + z) ^ N := (norm_nonneg _).trans (hWb z hz')
  have hz0 : 0 < z := hd.trans hz'
  have hexp : Real.exp (-(-c * (y : ℂ)).re * z) ≤
      Real.exp (-(c.re * d ^ 2)) * Real.exp (c.re * d * y) * Real.exp (-(-c.re * d) * z) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hre]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ -c.re) (sub_nonneg.2 hy))
      (sub_nonneg.2 hz'.le)]
  calc C * ((1 + z) ^ (j + N) * Real.exp (-(-c * (y : ℂ)).re * z))
      = (C * (1 + z) ^ N * (1 + z) ^ j) * Real.exp (-(-c * (y : ℂ)).re * z) := by
        rw [pow_add]; ring
    _ ≤ (C * (1 + z) ^ N * (1 + z) ^ j) * (Real.exp (-(c.re * d ^ 2)) *
          Real.exp (c.re * d * y) * Real.exp (-(-c.re * d) * z)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hC (by positivity))
    _ = _ := by rw [pow_add]; ring

/-- The complex transform vanishes on the right half plane. -/
theorem laplace_G_eq_zero (hd : 0 < d) (hc : c.re < 0) (hWc : ContinuousOn W (Ioi d))
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N)
    (h0 : ∀ y, d < y → Lap d c W 0 y = 0) {ζ : ℂ} (hζ : 0 < ζ.re) : laplaceG d W 0 ζ = 0 := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (laplaceG d W 0) {w : ℂ | 0 < w.re} := fun w hw =>
    (laplace_hasDerivAt hd hWc hWb 0 hw).differentiableAt.differentiableWithinAt
  have hconn : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hy : (0 : ℝ) < d + 1 := by linarith
  have hc0 : -c ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    simp [h] at hc
  have htend : Tendsto (fun y : ℝ => -c * (y : ℂ)) (𝓝[≠] (d + 1))
      (𝓝[≠] (-c * ((d + 1 : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun y : ℝ => -c * (y : ℂ) := by fun_prop
      exact (this.tendsto (d + 1)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy h
      exact hy (by exact_mod_cast mul_left_cancel₀ hc0 h)
  have hfreq : ∃ᶠ w in 𝓝[≠] (-c * ((d + 1 : ℝ) : ℂ)), laplaceG d W 0 w = 0 := by
    refine htend.frequently (Eventually.frequently ?_)
    have : ∀ᶠ y : ℝ in 𝓝 (d + 1), d < y := lt_mem_nhds (by linarith)
    filter_upwards [this.filter_mono nhdsWithin_le_nhds] with y hy
    rw [← laplace_Lap_eq]
    exact h0 y hy
  exact (hdiff.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hconn
    (laplace_re_pos hc hy) hfreq hζ

open FourierTransform in
/-- Injectivity of the transform. -/
theorem lap_injective (hd : 0 < d) (hc : c.re < 0) (hWc : ContinuousOn W (Ioi d))
    (hWb : ∀ z, d < z → ‖W z‖ ≤ C * (1 + z) ^ N)
    (h0 : ∀ y, d < y → Lap d c W 0 y = 0) : ∀ z, d < z → W z = 0 := by
  intro z hz
  set g : ℝ → ℂ := (Ioi d).indicator fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp (-1 * x) * W x
    with hg
  have hgint : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (laplace_integrable hd hWc hWb 0 (ζ := 1) (by simp))
  have hF : 𝓕 g = 0 := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 := laplace_G_eq_zero hd hc hWc hWb h0
      (ζ := 1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) (by simp)
    rw [Pi.zero_apply, ← h1, laplaceG, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Ioi d
    · simp only [hg, indicator_of_mem hx, smul_eq_mul]
      rw [pow_zero, one_mul, one_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp only [hg, indicator_of_notMem hx, smul_zero]
  have hcont : ContinuousAt g z := by
    have h1 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ 0 * Complex.exp (-1 * x) * W x) z :=
      ContinuousAt.mul (by fun_prop) (hWc.continuousAt (Ioi_mem_nhds hz))
    refine h1.congr ?_
    filter_upwards [Ioi_mem_nhds hz] with x hx
    rw [hg, indicator_of_mem hx]
  have hinv := hgint.fourierInv_fourier_eq (by rw [hF]; exact integrable_zero _ _ _) hcont
  have hgz : g z = 0 := by
    rw [← hinv, hF, Real.fourierInv_eq']
    simp
  rw [hg, indicator_of_mem (show z ∈ Ioi d from hz), pow_zero, one_mul] at hgz
  exact (mul_eq_zero.1 hgz).resolve_left (Complex.exp_ne_zero _)

end KerrModeStability
