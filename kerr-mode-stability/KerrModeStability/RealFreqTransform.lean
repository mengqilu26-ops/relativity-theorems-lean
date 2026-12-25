import KerrModeStability.RealFreqAsymp
import KerrModeStability.Laplace
import KerrModeStability.Transform
import KerrModeStability.SpinFlip

/-!
# Real frequencies: Whiting's transform up to the real axis

For `Re ζ > 0` put `h(ζ) = e^{dζ} ∫_d^∞ e^{-ζz} W dz`, `W = v f`, and
`g(ζ) = e^{dζ} ∫_d^∞ e^{-ζz} ((z-d) W)' dz`.  Since `((z-d) W)'` is integrable, `g` extends
continuously to `Re ζ ≥ 0`, and `h` extends continuously to `Re ζ ≥ 0`, `ζ ≠ 0`; the pair
solves a first order system.  The points `ζ = -2iωy/d`, `y > 0`, on the imaginary axis carry the
transform at the real frequency `ω`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

variable {d rm : ℝ} {ω κ Lam : ℂ} {F : ℕ → ℝ → ℂ} {v : ℝ → ℂ}

lemma rf_integrable {φ : ℝ → ℂ} {C : ℝ} (hd : 0 < d) (hc : ContinuousOn φ (Ioi d))
    (hb : ∀ z, d < z → ‖φ z‖ ≤ C / z ^ 2) : IntegrableOn φ (Ioi d) := by
  have h1 := (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hd).const_mul C
  refine Integrable.mono' h1 (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  refine (hb z hz).trans (le_of_eq ?_)
  have hz0 : 0 < z := hd.trans hz
  rw [Real.rpow_neg hz0.le, div_eq_mul_inv]
  norm_cast

/-- The transform of an integrable function is continuous up to the imaginary axis. -/
lemma rf_lap_cont {φ : ℝ → ℂ} (hd : 0 < d) (hc : ContinuousOn φ (Ioi d))
    (hi : IntegrableOn φ (Ioi d)) : ContinuousOn (laplaceG d φ 0) {ζ : ℂ | 0 ≤ ζ.re} := by
  unfold laplaceG
  refine continuousOn_of_dominated (bound := fun z => ‖φ z‖) (fun ζ _ => laplace_aesm hc 0 ζ)
    (fun ζ hζ => ?_) hi.norm (Eventually.of_forall fun z => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := hd.trans hz
    rw [pow_zero, one_mul, norm_mul, Complex.norm_exp]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : (-ζ * (z : ℂ)).re = -(ζ.re * z) := by simp
    rw [this]
    exact neg_nonpos.2 (mul_nonneg hζ hz0.le)
  · fun_prop

/-- Integration by parts. -/
lemma rf_lap_ibp {P P' : ℝ → ℂ} {C C' : ℝ} (hd : 0 < d)
    (hP : ∀ z, d < z → HasDerivAt P (P' z) z) (hc' : ContinuousOn P' (Ioi d))
    (hb : ∀ z, d < z → ‖P z‖ ≤ C) (hb0 : ∀ z, d < z → ‖P z‖ ≤ C * (z - d))
    (hb' : ∀ z, d < z → ‖P' z‖ ≤ C') {ζ : ℂ} (hζ : 0 < ζ.re) :
    laplaceG d P' 0 ζ = ζ * laplaceG d P 0 ζ := by
  have hc : ContinuousOn P (Ioi d) := fun z hz => (hP z hz).continuousAt.continuousWithinAt
  have i1 := laplace_integrable (N := 0) hd hc (by simpa using hb) 0 hζ
  have i2 := laplace_integrable (N := 0) hd hc' (by simpa using hb') 0 hζ
  have hexp : ∀ z, d < z → ‖Complex.exp (-ζ * z) * P z‖ ≤ ‖P z‖ := by
    intro z hz
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have : (-ζ * (z : ℂ)).re = -(ζ.re * z) := by simp
    rw [this]
    exact neg_nonpos.2 (mul_nonneg hζ.le (hd.trans hz).le)
  have key := transform_ftc (a := d) (f := fun z : ℝ => Complex.exp (-ζ * z) * P z)
    (f' := fun z : ℝ => (z : ℂ) ^ 0 * Complex.exp (-ζ * z) * P' z -
      ζ * ((z : ℂ) ^ 0 * Complex.exp (-ζ * z) * P z)) ?_ ?_ (i2.sub (i1.const_mul ζ)) ?_
  · rw [integral_sub i2 (i1.const_mul ζ), integral_const_mul] at key
    exact sub_eq_zero.1 key
  · refine squeeze_zero_norm' (a := fun z => C * (z - d)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hexp z hz).trans (hb0 z hz)
    · have : Continuous fun z : ℝ => C * (z - d) := by fun_prop
      simpa using (this.tendsto d).mono_left (nhdsWithin_le_nhds (s := Ioi d))
  · intro z hz
    refine ((((rf_ofReal z).const_mul (-ζ)).cexp).fun_mul (hP z hz)).congr_deriv ?_
    ring
  · have h1 := transform_exp_tendsto (b := -ζ) (by simpa using hζ) 0
    have h2 := h1.norm.mul_const C
    rw [norm_zero, zero_mul] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop d] with z hz
    rw [norm_mul, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)

/-- The transformed equation in the variable `ζ`. -/
lemma rf_lap_ode (hd : 0 < d) (hF : IsSol d rm ω κ Lam 0 F) (hv : IsWeight d rm ω κ v)
    (h0 : PolyBdd v (F 0)) {ζ : ℂ} (hζ : 0 < ζ.re) :
    (ζ ^ 2 + 2 * Complex.I * ω * ζ) * laplaceG d (fun z => v z * F 0 z) 2 ζ +
      (-d * ζ ^ 2 + (4 * Complex.I * ω * rm - 2) * ζ - 2 * Complex.I * ω) *
        laplaceG d (fun z => v z * F 0 z) 1 ζ +
      (ζ * (d + 2 * Complex.I * κ) - 2 * Complex.I * ω * rm - Lam) *
        laplaceG d (fun z => v z * F 0 z) 0 ζ = 0 := by
  have hF' : IsSol d rm ω κ Lam (-((0 : ℕ) : ℤ)) F := by simpa using hF
  have hW : Wfun d 0 v F = fun z => v z * F 0 z := by funext z; simp [Wfun]
  have hWc := wfun_continuousOn hF' hv
  obtain ⟨C, N, hWb⟩ := wfun_bound hd hF' hv h0
  have h1 := polyBdd_all hd hF hv h0 1
  have hint : ∀ j : ℕ, IntegrableOn
      (fun z : ℝ => (z : ℂ) ^ j * Complex.exp (-ζ * (1 : ℝ) * z) * Wfun d 0 v F z) (Ioi d) := by
    intro j
    simpa using laplace_integrable hd hWc hWb j hζ
  obtain ⟨hi, hI⟩ := transform_integral (c := -ζ) (y := 1) hint
    (ζ * (d + 2 * Complex.I * κ) - 2 * Complex.I * ω * rm - Lam)
    (-d * ζ ^ 2 + (4 * Complex.I * ω * rm - 2) * ζ - 2 * Complex.I * ω)
    (ζ ^ 2 + 2 * Complex.I * ω * ζ)
  have hB : ∀ z : ℝ, d < z → HasDerivAt (transformB d 0 (-ζ) v F 1)
      (((ζ ^ 2 + 2 * Complex.I * ω * ζ) * (z : ℂ) ^ 2 +
        (-d * ζ ^ 2 + (4 * Complex.I * ω * rm - 2) * ζ - 2 * Complex.I * ω) * z +
        (ζ * (d + 2 * Complex.I * κ) - 2 * Complex.I * ω * rm - Lam)) *
          (Complex.exp (-ζ * (1 : ℝ) * z) * Wfun d 0 v F z)) z := by
    intro z hz
    refine (transform_hasDerivAt hd hF' hv (-ζ) 1 hz).congr_deriv ?_
    congr 1
    simp only [Pz, Qz, KK]
    push_cast
    ring
  have h := transform_ftc (transform_tendsto_d hF' hv (-ζ) 1) hB hi
    (transform_tendsto_atTop (-ζ) 1 (by simpa using hζ) h0 h1)
  rw [hI] at h
  simpa only [laplace_Lap_eq, neg_neg, Complex.ofReal_one, mul_one, hW] using h

/-- The continuous extensions of the transform and of its companion, and the system they solve. -/
theorem rf_transform (hd : 0 < d) (hF : IsSol d rm ω κ Lam 0 F) (hv : IsWeight d rm ω κ v)
    (hv1 : ∀ z, d < z → ‖v z‖ = 1) (h0 : PolyBdd v (F 0)) {C : ℝ} (hC : 0 ≤ C)
    (hdec : ∀ z, d < z → ‖F 0 z‖ ≤ C / z ∧ ‖rfX d rm ω κ F z‖ ≤ C / z ^ 2) :
    ∃ h g : ℂ → ℂ,
      ContinuousOn h {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} ∧ ContinuousOn g {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} ∧
      (∀ ζ : ℂ, 0 < ζ.re → HasDerivAt h (-g ζ / ζ) ζ) ∧
      (∀ ζ : ℂ, 0 < ζ.re → HasDerivAt (fun ζ => (ζ + 2 * Complex.I * ω) * g ζ)
        ((d * ζ + 4 * Complex.I * ω * (d + rm)) * g ζ +
          (ζ * (2 * Complex.I * ω * d ^ 2 - d + 4 * Complex.I * ω * rm * d + 2 * Complex.I * κ)
            - 2 * Complex.I * ω * (d + rm) - Lam) * h ζ) ζ) ∧
      (∀ ζ : ℂ, 0 < ζ.re → h ζ = Complex.exp (d * ζ) * laplaceG d (fun z => v z * F 0 z) 0 ζ) ∧
      Tendsto (fun t : ℝ => g (t * Complex.I)) (cocompact ℝ) (𝓝 0) := by
  -- the functions
  set W : ℝ → ℂ := fun z => v z * F 0 z with hWdef
  set U : ℝ → ℂ := fun z => v z * (rfX d rm ω κ F z + d / z * F 0 z) with hUdef
  have hPd : ∀ z, d < z → HasDerivAt (fun z : ℝ => ((z : ℂ) - d) * W z) (U z) z :=
    fun z hz => rfU_deriv hd hF hv.deriv hz
  have hWc : ContinuousOn W (Ioi d) := transform_vF_continuousOn hF hv 0
  have hvc : ContinuousOn v (Ioi d) := fun z hz =>
    (hv.deriv z hz).continuousAt.continuousWithinAt
  have hzc : ContinuousOn (fun z : ℝ => (z : ℂ)) (Ioi d) := Complex.continuous_ofReal.continuousOn
  have hzne : ∀ z ∈ Ioi d, (z : ℂ) ≠ 0 := fun z hz => (rf_ne hd hz).1
  have hXc : ContinuousOn (rfX d rm ω κ F) (Ioi d) := fun z hz =>
    (rfX_deriv hd hF hz).continuousAt.continuousWithinAt
  have hF0c : ContinuousOn (F 0) (Ioi d) := (hF.cont 0).mono Ioi_subset_Ici_self
  have hUc : ContinuousOn U (Ioi d) :=
    hvc.mul (hXc.add ((continuousOn_const.div hzc hzne).mul hF0c))
  have hWb : ∀ z, d < z → ‖W z‖ ≤ C / z := fun z hz => by
    rw [hWdef]; simp only [norm_mul, hv1 z hz, one_mul]; exact (hdec z hz).1
  have hn : ∀ z, d < z → ‖(z : ℂ)‖ = z ∧ ‖(z : ℂ) - d‖ = z - d := fun z hz => by
    constructor
    · rw [Complex.norm_real, Real.norm_of_nonneg (hd.trans hz).le]
    · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hUb : ∀ z, d < z → ‖U z‖ ≤ (C + d * C) / z ^ 2 := fun z hz => by
    have hz0 := hd.trans hz
    rw [hUdef]; simp only [norm_mul, hv1 z hz, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [add_div]
    refine add_le_add (hdec z hz).2 ?_
    rw [norm_mul, norm_div, (hn z hz).1, Complex.norm_real, Real.norm_of_nonneg hd.le]
    calc d / z * ‖F 0 z‖ ≤ d / z * (C / z) := by gcongr; exact (hdec z hz).1
      _ = _ := by field_simp
  set W1 : ℝ → ℂ := fun z => (d : ℂ) / z * W z with hW1def
  set W2 : ℝ → ℂ := fun z => U z / z - ((z : ℂ) - d) * W z / (z : ℂ) ^ 2 with hW2def
  have hW1c : ContinuousOn W1 (Ioi d) := (continuousOn_const.div hzc hzne).mul hWc
  have hW2c : ContinuousOn W2 (Ioi d) :=
    (hUc.div hzc hzne).sub (((hzc.sub continuousOn_const).mul hWc).div (hzc.pow 2)
      fun z hz => pow_ne_zero 2 (hzne z hz))
  have hW1b : ∀ z, d < z → ‖W1 z‖ ≤ (d * C) / z ^ 2 := fun z hz => by
    have hz0 := hd.trans hz
    rw [hW1def]
    simp only [norm_mul, norm_div, (hn z hz).1]
    rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
    calc d / z * ‖W z‖ ≤ d / z * (C / z) := by gcongr; exact hWb z hz
      _ = _ := by field_simp
  have hW2b : ∀ z, d < z → ‖W2 z‖ ≤ ((C + d * C) / d + C) / z ^ 2 := fun z hz => by
    have hz0 := hd.trans hz
    refine (norm_sub_le _ _).trans ?_
    rw [add_div]
    refine add_le_add ?_ ?_
    · rw [norm_div, (hn z hz).1]
      calc ‖U z‖ / z ≤ (C + d * C) / z ^ 2 / d := by
            have := hUb z hz
            gcongr
        _ = _ := by field_simp
    · rw [norm_div, norm_mul, norm_pow, (hn z hz).1, (hn z hz).2]
      have : (z - d) * ‖W z‖ ≤ C := by
        calc (z - d) * ‖W z‖ ≤ z * (C / z) := by
              have := hWb z hz
              gcongr
              linarith
          _ = C := by field_simp
      gcongr
  have hUi := rf_integrable hd hUc hUb
  have hW1i := rf_integrable hd hW1c hW1b
  have hW2i := rf_integrable hd hW2c hW2b
  have hsq : ∀ (K : ℝ) (z : ℝ), 0 ≤ K → d < z → K / z ^ 2 ≤ K / d ^ 2 := fun K z hK hz => by
    gcongr
  have hWb0 : ∀ z, d < z → ‖W z‖ ≤ C / d := fun z hz => (hWb z hz).trans (by gcongr)
  have hPb : ∀ z, d < z → ‖((z : ℂ) - d) * W z‖ ≤ C + C / d := fun z hz => by
    have hz0 := hd.trans hz
    rw [norm_mul, (hn z hz).2]
    have : (z - d) * ‖W z‖ ≤ C := by
      calc (z - d) * ‖W z‖ ≤ z * (C / z) := by
            have := hWb z hz
            gcongr
            linarith
        _ = C := by field_simp
    have : 0 ≤ C / d := by positivity
    linarith
  have hPb0 : ∀ z, d < z → ‖((z : ℂ) - d) * W z‖ ≤ (C + C / d) * (z - d) := fun z hz => by
    rw [norm_mul, (hn z hz).2, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hWb0 z hz).trans (by linarith)) (by linarith)
  -- interior identities
  have hG : ∀ ζ : ℂ, 0 < ζ.re → laplaceG d U 0 ζ = ζ * (laplaceG d W 1 ζ - d * laplaceG d W 0 ζ) := by
    intro ζ hζ
    rw [rf_lap_ibp hd hPd hUc hPb hPb0 (fun z hz => (hUb z hz).trans (hsq _ z (by positivity) hz))
      hζ]
    congr 1
    have i1 := laplace_integrable (N := 0) hd hWc (by simpa using hWb0) 1 hζ
    have i0 := laplace_integrable (N := 0) hd hWc (by simpa using hWb0) 0 hζ
    unfold laplaceG
    rw [← integral_const_mul, ← integral_sub i1 (i0.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only []
    ring
  have hH : ∀ ζ : ℂ, 0 < ζ.re → laplaceG d W1 0 ζ + laplaceG d W2 0 ζ / ζ = laplaceG d W 0 ζ := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
    have hQd : ∀ z, d < z → HasDerivAt (fun z : ℝ => ((z : ℂ) - d) * W z / z) (W2 z) z := by
      intro z hz
      have hz0 := (rf_ne hd hz).1
      refine ((hPd z hz).fun_div (rf_ofReal z) hz0).congr_deriv ?_
      simp only [hW2def]
      field_simp
    have hQb : ∀ z, d < z → ‖((z : ℂ) - d) * W z / z‖ ≤ (C + C / d) / d := fun z hz => by
      rw [norm_div, (hn z hz).1]
      have := hPb z hz
      gcongr
    have hQb0 : ∀ z, d < z → ‖((z : ℂ) - d) * W z / z‖ ≤ (C + C / d) / d * (z - d) := fun z hz => by
      rw [norm_div, (hn z hz).1, div_mul_eq_mul_div]
      have := hPb0 z hz
      gcongr
    rw [rf_lap_ibp hd hQd hW2c hQb hQb0
      (fun z hz => (hW2b z hz).trans (hsq _ z (by positivity) hz)) hζ, mul_div_cancel_left₀ _ hζ0]
    have hQc : ContinuousOn (fun z : ℝ => ((z : ℂ) - d) * W z / z) (Ioi d) := fun z hz =>
      (hQd z hz).continuousAt.continuousWithinAt
    have i1 := laplace_integrable (N := 0) hd hW1c
      (by simpa using fun z hz => (hW1b z hz).trans (hsq _ z (by positivity) hz)) 0 hζ
    have i2 := laplace_integrable (N := 0) hd hQc (by simpa using hQb) 0 hζ
    unfold laplaceG
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz0 := (rf_ne hd hz).1
    simp only [hW1def]
    field_simp
    ring
  have hWpoly : ∀ z, d < z → ‖W z‖ ≤ C / d * (1 + z) ^ 0 := by simpa using hWb0
  have hopen : ∀ ζ : ℂ, 0 < ζ.re → ∀ᶠ w in 𝓝 ζ, 0 < w.re := fun ζ hζ =>
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hζ
  have hE : ∀ ζ : ℂ, HasDerivAt (fun ζ : ℂ => Complex.exp (d * ζ)) (Complex.exp (d * ζ) * d) ζ :=
    fun ζ => by simpa using ((hasDerivAt_id ζ).const_mul (d : ℂ)).cexp
  have hEc : Continuous (fun ζ : ℂ => Complex.exp (d * ζ)) := by fun_prop
  refine ⟨fun ζ => Complex.exp (d * ζ) * (laplaceG d W1 0 ζ + laplaceG d W2 0 ζ / ζ),
    fun ζ => Complex.exp (d * ζ) * laplaceG d U 0 ζ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hEc.continuousOn.mul (((rf_lap_cont hd hW1c hW1i).mono fun ζ hζ => hζ.1).add
      (((rf_lap_cont hd hW2c hW2i).mono fun ζ hζ => hζ.1).div continuousOn_id fun ζ hζ => hζ.2))
  · exact hEc.continuousOn.mul ((rf_lap_cont hd hUc hUi).mono fun ζ hζ => hζ.1)
  · intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζ
    have h1 := (hE ζ).fun_mul (laplace_hasDerivAt hd hWc hWpoly 0 hζ)
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
    · beta_reduce
      rw [hG ζ hζ]; field_simp; ring
    · filter_upwards [hopen ζ hζ] with w hw
      rw [hH w hw]
  · intro ζ hζ
    have h1 := (((hasDerivAt_id ζ).add_const (2 * Complex.I * ω)).fun_mul
      ((hE ζ).fun_mul ((hasDerivAt_id ζ).fun_mul
        ((laplace_hasDerivAt hd hWc hWpoly 1 hζ).fun_sub
          ((laplace_hasDerivAt hd hWc hWpoly 0 hζ).const_mul (d : ℂ))))))
    refine (h1.congr_deriv ?_).congr_of_eventuallyEq ?_
    · beta_reduce
      rw [hG ζ hζ, hH ζ hζ]
      have hode := rf_lap_ode hd hF hv h0 hζ
      simp only [id, zero_add, Nat.reduceAdd]
      linear_combination (-Complex.exp (d * ζ)) * hode
    · filter_upwards [hopen ζ hζ] with w hw
      rw [hG w hw]; simp only [id]
  · intro ζ hζ
    simp only []
    rw [hH ζ hζ]
  · have hRL := Real.tendsto_integral_exp_smul_cocompact ((Ioi d).indicator U)
    have hscale : Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * t) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.mulLeft₀ ((2 * Real.pi)⁻¹) (by positivity)).isClosedEmbedding.tendsto_cocompact
    have h2 := hRL.comp hscale
    rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
    refine h2.congr fun t => ?_
    rw [norm_mul, Complex.norm_exp]
    have e1 : ((d : ℂ) * (t * Complex.I)).re = 0 := by simp
    rw [e1, Real.exp_zero, one_mul]
    congr 1
    simp only [Function.comp]
    unfold laplaceG
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Ioi d
    · simp only [indicator_of_mem hz, pow_zero, one_mul]
      rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    · simp only [indicator_of_notMem hz, smul_zero]

/-- A complex derivative in the open right half plane which extends continuously to a boundary
point is a one-sided derivative there. -/
lemma rf_boundary {f φ : ℂ → ℂ} (hf : ContinuousOn f {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0})
    (hφ : ContinuousOn φ {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0})
    (hd : ∀ ζ : ℂ, 0 < ζ.re → HasDerivAt f (φ ζ) ζ) {ζ₀ : ℂ} (h0 : 0 ≤ ζ₀.re) (h1 : ζ₀ ≠ 0) :
    HasDerivWithinAt f (φ ζ₀) {ζ : ℂ | 0 ≤ ζ.re} ζ₀ := by
  set r := ‖ζ₀‖ / 2 with hr
  have hr0 : 0 < r := by have := norm_pos_iff.2 h1; positivity
  set s : Set ℂ := Metric.ball ζ₀ r ∩ {ζ : ℂ | 0 < ζ.re} with hs
  have hHo : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcl : closure s ⊆ {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} := by
    intro ζ hζ
    have a1 : ζ ∈ closure (Metric.ball ζ₀ r) := closure_mono inter_subset_left hζ
    have a2 : ζ ∈ closure {ζ : ℂ | 0 < ζ.re} := closure_mono inter_subset_right hζ
    have a3 : ζ ∈ {ζ : ℂ | 0 ≤ ζ.re} :=
      closure_minimal (show {ζ : ℂ | 0 < ζ.re} ⊆ {ζ : ℂ | 0 ≤ ζ.re} from
        fun x (hx : 0 < x.re) => show 0 ≤ x.re from hx.le) (isClosed_le continuous_const Complex.continuous_re) a2
    refine ⟨a3, ?_⟩
    rintro rfl
    have a4 := Metric.closure_ball_subset_closedBall a1
    rw [Metric.mem_closedBall, dist_comm, dist_zero_right] at a4
    linarith
  have hsub : ∀ x : ℂ, x ∈ Metric.ball ζ₀ r → 0 ≤ x.re → x ∈ closure s := by
    intro x hx hx0
    have hc : Tendsto (fun t : ℝ => x + (t : ℂ)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + (t : ℂ) := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine mem_closure_of_tendsto hc ?_
    filter_upwards [hc (Metric.isOpen_ball.mem_nhds hx), self_mem_nhdsWithin] with t ht ht0
    refine ⟨ht, ?_⟩
    have ht0 : 0 < t := ht0
    change 0 < (x + (t : ℂ)).re
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  have hmem : ζ₀ ∈ {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} := ⟨h0, h1⟩
  have hder : ∀ ζ ∈ s, HasFDerivAt f
      ((ContinuousLinearMap.toSpanSingleton ℂ (φ ζ)).restrictScalars ℝ) ζ := fun ζ hζ =>
    ((hd ζ hζ.2).hasFDerivAt).restrictScalars ℝ
  have key := hasFDerivWithinAt_closure_of_tendsto_fderiv (f := f) (s := s) (x := ζ₀)
    (f' := (ContinuousLinearMap.toSpanSingleton ℂ (φ ζ₀)).restrictScalars ℝ)
    (fun ζ hζ => (hder ζ hζ).differentiableAt.differentiableWithinAt)
    ((convex_ball _ _).inter (convex_halfSpace_re_gt 0)) (Metric.isOpen_ball.inter hHo)
    (fun y hy => (hf y (hcl hy)).mono (subset_closure.trans hcl)) ?_
  · have k2 : HasFDerivWithinAt f (ContinuousLinearMap.toSpanSingleton ℂ (φ ζ₀)) (closure s) ζ₀ :=
      HasFDerivWithinAt.of_isLittleO key.isLittleO
    refine HasDerivWithinAt.mono_of_mem_nhdsWithin (k2.hasDerivWithinAt.congr_deriv (by simp)) ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ζ₀ hr0)] with x hx hxb
    exact hsub x hxb hx
  · have h2 : Tendsto φ (𝓝[s] ζ₀) (𝓝 (φ ζ₀)) :=
      (hφ ζ₀ hmem).mono_left (nhdsWithin_mono _ (subset_closure.trans hcl))
    have h3 : Continuous fun w : ℂ =>
        (ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ := by
      have : (fun w : ℂ => (ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ) =
        fun w : ℂ => w • ((ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) := by
        funext w; ext; simp [mul_comm]
      rw [this]; fun_prop
    refine ((h3.tendsto _).comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    exact (hder ζ hζ).fderiv.symm

end KerrModeStability
