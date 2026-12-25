import KerrModeStability.Core
open Set Filter Topology MeasureTheory
noncomputable section
namespace KerrModeStability

/-- Abstract energy current argument. -/
lemma energy_current {d δ : ℝ} {ω : ℂ} {X Y V : ℝ → ℂ} {D : ℝ → ℝ} (hω : 0 < ω.im) (hδ : 0 < δ)
    (hD : ∀ y, d < y → 0 < D y)
    (hX : ∀ y, d < y → HasDerivAt X (Y y / (D y : ℂ)) y)
    (hY : ∀ y, d < y → HasDerivAt Y (-(V y) * X y) y)
    (hV : ∀ y, d < y → δ ≤ ((starRingEnd ℂ) ω * V y).im)
    (hXd : Tendsto X (𝓝[>] d) (𝓝 0)) (hYd : Tendsto Y (𝓝[>] d) (𝓝 0))
    (hXi : Tendsto X atTop (𝓝 0)) (hYi : Tendsto Y atTop (𝓝 0)) :
    ∀ y, d < y → X y = 0 := by
  set J : ℝ → ℝ := fun y => ((starRingEnd ℂ) ω * (Y y * (starRingEnd ℂ) (X y))).im with hJ
  have hlim : ∀ l : Filter ℝ, Tendsto X l (𝓝 0) → Tendsto Y l (𝓝 0) → Tendsto J l (𝓝 0) := by
    intro l h1 h2
    have h3 : Tendsto (fun y => (starRingEnd ℂ) (X y)) l (𝓝 0) := by
      have h := (Complex.continuous_conj.tendsto 0).comp h1
      rw [map_zero] at h
      exact h
    have h4 := (h2.mul h3).const_mul ((starRingEnd ℂ) ω)
    have h5 := (Complex.continuous_im.tendsto _).comp h4
    simp only [mul_zero, Complex.zero_im] at h5
    exact h5
  have hder : ∀ y, d < y → HasDerivAt J
      (-((starRingEnd ℂ) ω * V y).im * Complex.normSq (X y)
        - ω.im * Complex.normSq (Y y) / D y) y := by
    intro y hy
    have h1 := (hY y hy).mul (hX y hy).star
    have h2 := (h1.const_mul ((starRingEnd ℂ) ω))
    have h3 := (Complex.imCLM.hasFDerivAt (x := (starRingEnd ℂ) ω * (Y y * (starRingEnd ℂ) (X y)))).comp_hasDerivAt y h2
    have hDy := (hD y hy).ne'
    refine h3.congr_deriv ?_
    simp only [Complex.imCLM_apply, Complex.star_def, map_div₀, Complex.conj_ofReal]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.neg_re,
      Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply]
    ring
  have hnonpos : ∀ y, d < y → (-((starRingEnd ℂ) ω * V y).im * Complex.normSq (X y)
        - ω.im * Complex.normSq (Y y) / D y) ≤ -(δ * Complex.normSq (X y)) := by
    intro y hy
    have h1 := mul_le_mul_of_nonneg_right (hV y hy) (Complex.normSq_nonneg (X y))
    have h2 : 0 ≤ ω.im * Complex.normSq (Y y) / D y :=
      div_nonneg (mul_nonneg hω.le (Complex.normSq_nonneg _)) (hD y hy).le
    linarith
  have hanti : AntitoneOn J (Ioi d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi d)
      (fun y hy => (hder y hy).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun y hy => (hder y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro y hy
      rw [(hder y hy).deriv]
      have := mul_nonneg hδ.le (Complex.normSq_nonneg (X y))
      linarith [hnonpos y hy]
  have hzero : ∀ y, d < y → J y = 0 := by
    intro y hy
    apply le_antisymm
    · refine ge_of_tendsto (hlim _ hXd hYd) ?_
      filter_upwards [Ioo_mem_nhdsGT hy] with z hz
      exact hanti hz.1 hy hz.2.le
    · refine le_of_tendsto (hlim _ hXi hYi) ?_
      filter_upwards [eventually_ge_atTop y] with z hz
      exact hanti hy (lt_of_lt_of_le hy hz) hz
  intro y hy
  have h0 : HasDerivAt J 0 y := by
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact hzero z hz
  have h1 := (hder y hy).unique h0
  have h2 := hnonpos y hy
  rw [h1] at h2
  have h3 := Complex.normSq_nonneg (X y)
  have h4 : Complex.normSq (X y) = 0 := by nlinarith
  exact Complex.normSq_eq_zero.mp h4

/-- The transformed second order equation. -/
lemma energy_alg {y d rm ω κ Lam S H0 H1 H2 N : ℂ} (hy : y ≠ 0) (hyd : y - d ≠ 0)
    (hN : N = -Complex.I * ω * y * (y + 2 * rm) + S * (y - d))
    (hode : y * (y - d) * H2 +
      (-(2 * Complex.I * ω) * y ^ 2 + (2 * (1 + S) - 4 * Complex.I * ω * rm) * y -
          (2 * S + 1) * d) * H1 +
      (-(2 * Complex.I * ω) * y * (1 + S) + 4 * ω * y * κ / d -
          2 * Complex.I * (2 * S + 1) * ω * rm - Lam + S) * H0 = 0) :
    N / (y * (y - d)) * (y * (y - d) * H1 + N * H0) +
      ((2 * y - d) * H1 + y * (y - d) * H2 +
        ((-Complex.I * ω * (2 * y + 2 * rm) + S) * H0 + N * H1)) =
    -(ω ^ 2 * y * (y + 2 * rm) ^ 2 / (y - d) + 4 * ω * κ * y / d - S ^ 2 * (y - d) / y - Lam)
      * H0 := by
  have e1 : N / (y * (y - d)) * (y * (y - d) * H1 + N * H0) = N * H1 +
      (N ^ 2 / (y * (y - d))) * H0 := by field_simp
  have e2 : N ^ 2 / (y * (y - d)) = -(ω ^ 2 * y * (y + 2 * rm) ^ 2 / (y - d))
      - 2 * Complex.I * ω * S * (y + 2 * rm) + S ^ 2 * (y - d) / y := by
    rw [hN]
    field_simp
    linear_combination (ω ^ 2 * y ^ 2 * (y + 2 * rm) ^ 2) * Complex.I_sq
  rw [e1, e2, hN]
  linear_combination hode

/-- Sign estimate for the potential. -/
lemma energy_sign {d rm μ y : ℝ} {ω Lam : ℂ} (S : ℝ) (hd : 0 < d) (hrm : 0 ≤ rm) (hω : 0 < ω.im)
    (hLam : ((starRingEnd ℂ) ω * Lam).im ≤ ((d + rm) * rm) * ‖ω‖ ^ 2 * ω.im) (hy : d < y) :
    ω.im * ‖ω‖ ^ 2 * d ^ 2 ≤ ((starRingEnd ℂ) ω *
      (ω ^ 2 * y * ((y : ℂ) + 2 * rm) ^ 2 / ((y : ℂ) - d) +
        4 * ω * (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) * y / d
        - (S : ℂ) ^ 2 * ((y : ℂ) - d) / y - Lam)).im := by
  have hy0 : 0 < y := hd.trans hy
  have hyd : 0 < y - d := sub_pos.mpr hy
  have key : ((starRingEnd ℂ) ω *
      (ω ^ 2 * y * ((y : ℂ) + 2 * rm) ^ 2 / ((y : ℂ) - d) +
        4 * ω * (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) * y / d
        - (S : ℂ) ^ 2 * ((y : ℂ) - d) / y - Lam)).im =
      ω.im * ‖ω‖ ^ 2 * (y * (y + 2 * rm) ^ 2 / (y - d)) +
      ω.im * ‖ω‖ ^ 2 * (4 * ((d + 2 * rm) * rm) * (y / d)) +
      ω.im * (S ^ 2 * (y - d) / y) - ((starRingEnd ℂ) ω * Lam).im := by
    have e1 : (ω ^ 2 * y * ((y : ℂ) + 2 * rm) ^ 2 / ((y : ℂ) - d)) =
        ω ^ 2 * ((y * (y + 2 * rm) ^ 2 / (y - d) : ℝ) : ℂ) := by push_cast; ring
    have e2 : 4 * ω * (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) * y / d =
        4 * ω * (((d + 2 * rm) * rm : ℝ) * ω - (μ : ℂ)) * ((y / d : ℝ) : ℂ) := by push_cast; ring
    have e3 : (S : ℂ) ^ 2 * ((y : ℂ) - d) / y = ((S ^ 2 * (y - d) / y : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, e3, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    generalize y * (y + 2 * rm) ^ 2 / (y - d) = A
    generalize (d + 2 * rm) * rm = B
    generalize y / d = E
    generalize S ^ 2 * (y - d) / y = F
    simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [key]
  have hW : 0 < ω.im * ‖ω‖ ^ 2 := by
    have : ω ≠ 0 := fun h => by simp [h] at hω
    positivity
  have h1 : (d + 2 * rm) ^ 2 ≤ y * (y + 2 * rm) ^ 2 / (y - d) := by
    rw [le_div_iff₀ hyd]
    have a1 : (d + 2 * rm) ^ 2 ≤ (y + 2 * rm) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    calc (d + 2 * rm) ^ 2 * (y - d) ≤ (y + 2 * rm) ^ 2 * y := by
          apply mul_le_mul a1 (by linarith) hyd.le (by positivity)
      _ = _ := by ring
  have h2 : 0 ≤ 4 * ((d + 2 * rm) * rm) * (y / d) := by positivity
  have h3 : 0 ≤ S ^ 2 * (y - d) / y := by positivity
  have h4 := mul_le_mul_of_nonneg_left h1 hW.le
  have h5 := mul_nonneg hW.le h2
  have h6 := mul_nonneg hω.le h3
  have h7 : ω.im * ‖ω‖ ^ 2 * (d ^ 2 + (d + rm) * rm) ≤ ω.im * ‖ω‖ ^ 2 * (d + 2 * rm) ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hW.le
    nlinarith [mul_nonneg hd.le hrm, mul_nonneg hrm hrm]
  linarith

/-- Integrating factor `exp(-iωy - i c ω log(y-d)) y^σ`. -/
def energyG (d c : ℝ) (ω : ℂ) (σ : ℕ) (y : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ω) * y - Complex.I * c * ω * (Real.log (y - d) : ℂ)) * (y : ℂ) ^ σ

lemma energyG_ne_zero {d c : ℝ} {ω : ℂ} {σ : ℕ} {y : ℝ} (hy : 0 < y) :
    energyG d c ω σ y ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hy.ne'))

lemma energyG_norm {d c : ℝ} {ω : ℂ} {σ : ℕ} {y : ℝ} (hy : 0 < y) :
    ‖energyG d c ω σ y‖ = Real.exp (ω.im * y + c * ω.im * Real.log (y - d)) * y ^ σ := by
  rw [energyG, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le, Complex.norm_exp]
  congr 2
  simp

lemma energyG_deriv {d rm : ℝ} {ω : ℂ} {σ : ℕ} {y : ℝ} (hd : 0 < d) (hy : d < y) :
    HasDerivAt (energyG d (d + 2 * rm) ω σ) (energyG d (d + 2 * rm) ω σ y *
      ((-Complex.I * ω * y * ((y : ℂ) + 2 * rm) + (σ : ℂ) * ((y : ℂ) - d)) /
        ((y : ℂ) * ((y : ℂ) - d)))) y := by
  have hy0 : 0 < y := hd.trans hy
  have hyd : 0 < y - d := sub_pos.mpr hy
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
  have hydc : (y : ℂ) - d ≠ 0 := by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr hyd.ne'
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun y : ℝ => ((Real.log (y - d) : ℝ) : ℂ)) (((1 / (y - d) : ℝ)) : ℂ) y :=
    (((hasDerivAt_id y).sub_const d).log hyd.ne').ofReal_comp
  have h3 := (((h1.const_mul (-(Complex.I * ω))).sub
    (h2.const_mul (Complex.I * ((d + 2 * rm : ℝ) : ℂ) * ω))).cexp).mul (h1.pow σ)
  refine h3.congr_deriv ?_
  rw [energyG]
  push_cast
  simp only [Pi.sub_apply, Pi.pow_apply]
  have e : (σ : ℂ) * (y : ℂ) ^ (σ - 1) * 1 = (y : ℂ) ^ σ * ((σ : ℂ) / y) := by
    rcases σ with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [e]
  have e' : ((-Complex.I * ω * y * ((y : ℂ) + 2 * rm) + (σ : ℂ) * ((y : ℂ) - d)) /
        ((y : ℂ) * ((y : ℂ) - d))) =
      (-(Complex.I * ω) * 1 - Complex.I * (d + 2 * rm) * ω * (1 / ((y : ℂ) - d))) + σ / y := by
    field_simp
    ring
  rw [e']
  ring

lemma energyG_tendsto_left {d c : ℝ} {ω : ℂ} {σ : ℕ} (hd : 0 < d) (hc : 0 < c) (hω : 0 < ω.im) :
    Tendsto (fun y => ‖energyG d c ω σ y‖) (𝓝[>] d) (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => y - d) (𝓝[>] d) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun y : ℝ => y - d) (𝓝 d) (𝓝 (d - d)) :=
        (continuous_id.sub continuous_const).tendsto d
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.mpr (show d < y from hy)
  have h2 : Tendsto (fun y : ℝ => c * ω.im * Real.log (y - d)) (𝓝[>] d) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp h1).const_mul_atBot (mul_pos hc hω)
  have h3 : Tendsto (fun y : ℝ => ω.im * y) (𝓝[>] d) (𝓝 (ω.im * d)) :=
    ((continuous_const.mul continuous_id).tendsto d).mono_left nhdsWithin_le_nhds
  have h4 := Real.tendsto_exp_atBot.comp (h3.add_atBot h2)
  have h5 : Tendsto (fun y : ℝ => y ^ σ) (𝓝[>] d) (𝓝 (d ^ σ)) :=
    ((continuous_id.pow σ).tendsto d).mono_left nhdsWithin_le_nhds
  have h6 := h4.mul h5
  rw [zero_mul] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [energyG_norm (hd.trans hy)]
  rfl

lemma energyG_tendsto_top {d c : ℝ} {ω : ℂ} {σ : ℕ} (hd : 0 < d) (hc : 0 < c) (hω : 0 < ω.im) :
    Tendsto (fun y => ‖energyG d c ω σ y‖ * (y ^ 2 * Real.exp (-(2 * ω.im * y)))) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun y : ℝ => y ^ (c * ω.im + ((σ + 2 : ℕ) : ℝ)) * Real.exp (-ω.im * y))
    (Eventually.of_forall fun y => by positivity) ?_
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hω)
  filter_upwards [eventually_gt_atTop d] with y hy
  have hy0 : 0 < y := hd.trans hy
  have hyd : 0 < y - d := sub_pos.mpr hy
  rw [energyG_norm hy0, Real.rpow_add hy0, Real.rpow_natCast]
  have h1 : Real.exp (c * ω.im * Real.log (y - d)) ≤ y ^ (c * ω.im) := by
    rw [Real.rpow_def_of_pos hy0, mul_comm (Real.log y)]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hyd (by linarith)) (mul_pos hc hω).le
  have h2 : Real.exp (ω.im * y + c * ω.im * Real.log (y - d)) * y ^ σ *
      (y ^ 2 * Real.exp (-(2 * ω.im * y))) =
      Real.exp (c * ω.im * Real.log (y - d)) * (y ^ (σ + 2) * Real.exp (-ω.im * y)) := by
    have : Real.exp (ω.im * y + c * ω.im * Real.log (y - d)) * Real.exp (-(2 * ω.im * y)) =
        Real.exp (c * ω.im * Real.log (y - d)) * Real.exp (-ω.im * y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [pow_add]
    linear_combination (y ^ σ * y ^ 2) * this
  rw [h2]
  calc _ ≤ y ^ (c * ω.im) * (y ^ (σ + 2) * Real.exp (-ω.im * y)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- Boundary limits. -/
lemma energy_limits {d c : ℝ} {ω : ℂ} {σ : ℕ} {H : ℝ → ℂ} {q : ℝ → ℂ} {C : ℝ}
    (hd : 0 < d) (hc : 0 < c) (hω : 0 < ω.im) (hq : Continuous q)
    (hqC : ∀ y, 1 ≤ y → ‖q y‖ ≤ C * y ^ 2)
    (hb : ∃ B : ℝ, ∀ y, d ≤ y → ‖H y‖ ≤ B * Real.exp (-(2 * ω.im * y))) :
    Tendsto (fun y => energyG d c ω σ y * (q y * H y)) (𝓝[>] d) (𝓝 0) ∧
    Tendsto (fun y => energyG d c ω σ y * (q y * H y)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hb
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (hB d le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun y => ‖q y‖ * B) (𝓝[>] d) (𝓝 (‖q d‖ * B)) :=
      ((hq.norm.mul continuous_const).tendsto d).mono_left nhdsWithin_le_nhds
    have h2 := (energyG_tendsto_left (σ := σ) hd hc hω).mul h1
    rw [zero_mul] at h2
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h2
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy : d < y := hy
    rw [norm_mul, norm_mul]
    have : ‖H y‖ ≤ B := by
      refine (hB y hy.le).trans ?_
      refine mul_le_of_le_one_right hB0 (Real.exp_le_one_iff.mpr ?_)
      have := mul_pos hω (hd.trans hy)
      linarith
    gcongr
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 := (energyG_tendsto_top (σ := σ) hd hc hω).mul_const (C * B)
    rw [zero_mul] at h2
    refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop d, eventually_ge_atTop 1] with y hy hy1
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖q y‖ * ‖H y‖ ≤ (C * y ^ 2) * (B * Real.exp (-(2 * ω.im * y))) :=
          mul_le_mul (hqC y hy1) (hB y hy) (norm_nonneg _) ((norm_nonneg _).trans (hqC y hy1))
      _ = _ := by ring

lemma energy_q_bounds {d rm : ℝ} {ω : ℂ} {σ : ℕ} (hd : 0 < d) (hrm : 0 ≤ rm) :
    (∀ y : ℝ, 1 ≤ y → ‖(1 : ℂ)‖ ≤ 1 * y ^ 2) ∧
    (∀ y : ℝ, 1 ≤ y → ‖(y : ℂ) * ((y : ℂ) - d)‖ ≤ (1 + d) * y ^ 2) ∧
    (∀ y : ℝ, 1 ≤ y → ‖-Complex.I * ω * y * ((y : ℂ) + 2 * rm) + (σ : ℂ) * ((y : ℂ) - d)‖ ≤
      (‖ω‖ * (1 + 2 * rm) + σ * (1 + d)) * y ^ 2) := by
  have hn : ∀ y : ℝ, 1 ≤ y → ‖(y : ℂ) - d‖ ≤ (1 + d) * y := by
    intro y hy
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ y),
      Real.norm_of_nonneg hd.le]
    nlinarith
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [norm_one]; nlinarith
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ y)]
    nlinarith [hn y hy]
  · have hy0 : (0:ℝ) ≤ y := by linarith
    have h1 : ‖(y : ℂ) + 2 * rm‖ ≤ (1 + 2 * rm) * y := by
      have : (y : ℂ) + 2 * rm = ((y + 2 * rm : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      nlinarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hy0, Complex.norm_natCast, one_mul, add_mul]
    refine add_le_add ?_ ?_
    · calc _ ≤ ‖ω‖ * y * ((1 + 2 * rm) * y) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    · calc _ ≤ (σ : ℝ) * ((1 + d) * y) := mul_le_mul_of_nonneg_left (hn y hy) (by positivity)
        _ ≤ (σ : ℝ) * ((1 + d) * y ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          nlinarith
        _ = _ := by ring

lemma energyN_deriv {d rm : ℝ} {ω : ℂ} {σ : ℕ} (y : ℝ) :
    HasDerivAt (fun y : ℝ => -Complex.I * ω * y * ((y : ℂ) + 2 * rm) + (σ : ℂ) * ((y : ℂ) - d))
      (-Complex.I * ω * (2 * y + 2 * rm) + σ) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  refine (((h1.const_mul (-Complex.I * ω)).mul (h1.add_const (2 * (rm : ℂ)))).add
    ((h1.sub_const (d : ℂ)).const_mul (σ : ℂ))).congr_deriv ?_
  ring

lemma energyD_deriv {d : ℝ} (y : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) * ((y : ℂ) - d)) (2 * y - d) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
  refine (h1.mul (h1.sub_const (d : ℂ))).congr_deriv ?_
  ring

/-- The transformed equation admits a definite energy current, so it has no nontrivial solution
with the transformed boundary behaviour when `Im ω > 0`. -/
theorem energy_vanishing {d rm μ : ℝ} {ω Lam : ℂ} {σ : ℕ} {H0 H1 H2 : ℝ → ℂ}
    (hd : 0 < d) (hrm : 0 ≤ rm) (hω : 0 < ω.im)
    (hLam : ((starRingEnd ℂ) ω * Lam).im ≤ ((d + rm) * rm) * ‖ω‖ ^ 2 * ω.im)
    (h01 : ∀ y, d < y → HasDerivAt H0 (H1 y) y) (h12 : ∀ y, d < y → HasDerivAt H1 (H2 y) y)
    (hb0 : ∃ B : ℝ, ∀ y, d ≤ y → ‖H0 y‖ ≤ B * Real.exp (-(2 * ω.im * y)))
    (hb1 : ∃ B : ℝ, ∀ y, d ≤ y → ‖H1 y‖ ≤ B * Real.exp (-(2 * ω.im * y)))
    (hode : ∀ y, d < y →
      (y : ℂ) * ((y : ℂ) - d) * H2 y +
      (-(2 * Complex.I * ω) * (y : ℂ) ^ 2 + (2 * (1 + (σ : ℂ)) - 4 * Complex.I * ω * rm) * y -
          (2 * (σ : ℂ) + 1) * d) * H1 y +
      (-(2 * Complex.I * ω) * y * (1 + (σ : ℂ)) +
          4 * ω * y * (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) / d -
          2 * Complex.I * (2 * (σ : ℂ) + 1) * ω * rm - Lam + σ) * H0 y = 0) :
    ∀ y, d < y → H0 y = 0 := by
  set G := energyG d (d + 2 * rm) ω σ with hG
  set N : ℝ → ℂ := fun y =>
    -Complex.I * ω * y * ((y : ℂ) + 2 * rm) + (σ : ℂ) * ((y : ℂ) - d) with hN
  have hc : 0 < d + 2 * rm := by linarith
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  have hydc : ∀ y : ℝ, d < y → (y : ℂ) - d ≠ 0 := fun y hy => by
    rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hy).ne'
  have hyc : ∀ y : ℝ, d < y → (y : ℂ) ≠ 0 := fun y hy =>
    Complex.ofReal_ne_zero.mpr (hd.trans hy).ne'
  obtain ⟨q1, q2, q3⟩ := energy_q_bounds (ω := ω) (σ := σ) hd hrm
  have l1 := energy_limits (σ := σ) (H := H0) (q := fun _ => 1) hd hc hω continuous_const q1 hb0
  have l2 := energy_limits (σ := σ) (H := H1) (q := fun y => (y : ℂ) * ((y : ℂ) - d)) hd hc hω
    (by fun_prop) q2 hb1
  have l3 := energy_limits (σ := σ) (H := H0) (q := N) hd hc hω (by fun_prop) q3 hb0
  have l4 := l2.1.add l3.1
  have l5 := l2.2.add l3.2
  simp only [one_mul, ← mul_add, add_zero] at l1 l4 l5
  have main := energy_current (d := d) (δ := ω.im * ‖ω‖ ^ 2 * d ^ 2) (ω := ω)
    (X := fun y => G y * H0 y)
    (Y := fun y => G y * ((y : ℂ) * ((y : ℂ) - d) * H1 y + N y * H0 y))
    (V := fun y => ω ^ 2 * y * ((y : ℂ) + 2 * rm) ^ 2 / ((y : ℂ) - d) +
        4 * ω * (((d : ℂ) + 2 * rm) * rm * ω - (μ : ℂ)) * y / d
        - (σ : ℂ) ^ 2 * ((y : ℂ) - d) / y - Lam)
    (D := fun y => y * (y - d)) hω (by positivity)
    (fun y hy => mul_pos (hd.trans hy) (sub_pos.mpr hy)) ?_ ?_ ?_ l1.1 l4 l1.2 l5
  · intro y hy
    exact (mul_eq_zero.mp (main y hy)).resolve_left (energyG_ne_zero (hd.trans hy))
  · intro y hy
    refine ((energyG_deriv hd hy).mul (h01 y hy)).congr_deriv ?_
    have a := hyc y hy
    have b := hydc y hy
    push_cast
    simp only [hN, hG]
    field_simp
    ring
  · intro y hy
    refine ((energyG_deriv hd hy).mul (((energyD_deriv y).mul (h12 y hy)).add
      ((energyN_deriv y).mul (h01 y hy)))).congr_deriv ?_
    have key := energy_alg (N := N y) (hyc y hy) (hydc y hy) rfl (hode y hy)
    simp only [hN, hG, Pi.add_apply, Pi.mul_apply] at key ⊢
    generalize -Complex.I * ω * y * ((y : ℂ) + 2 * rm) + (σ : ℂ) * ((y : ℂ) - d) = n at key ⊢
    generalize energyG d (d + 2 * rm) ω σ y = g
    linear_combination g * key
  · intro y hy
    have := energy_sign (μ := μ) (Lam := Lam) (σ : ℝ) hd hrm hω hLam hy
    simpa using this

end KerrModeStability
