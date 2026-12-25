import Hawking.Defs

/-! # Stationary scattering for a short-range potential -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

variable {V : ℝ → ℝ}

/-- The parameter domain `ω > 0`. -/
private abbrev dom : Set (ℝ × ℝ) := Ioi 0 ×ˢ univ

private lemma dom_nhds {z : ℝ × ℝ} (hz : z ∈ dom) : ∀ᶠ w : ℝ × ℝ in 𝓝 z, z.1 / 2 ≤ w.1 := by
  have h0 : 0 < z.1 := hz.1
  exact (continuous_fst.tendsto z).eventually (Ici_mem_nhds (by linarith))

private lemma isOpen_dom : IsOpen dom := isOpen_Ioi.prod isOpen_univ

private lemma slice_cont {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F dom) {ω : ℝ} (hω : 0 < ω) :
    Continuous (fun x => F (ω, x)) := by
  rw [← continuousOn_univ]
  exact hF.comp (by fun_prop) (fun x _ => ⟨hω, mem_univ _⟩)

private lemma param_cont {F : ℝ × ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (dom ×ˢ univ)) {z : ℝ × ℝ} (hz : z ∈ dom)
    (y : ℝ) : ContinuousAt (fun w => F w y) z := by
  have h1 : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (z, y) :=
    hF.continuousAt ((isOpen_dom.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
  exact ContinuousAt.comp (f := fun w : ℝ × ℝ => (w, y)) h1 (by fun_prop)

private lemma param_cont' {F : ℝ × ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (dom ×ˢ univ)) {z : ℝ × ℝ} (hz : z ∈ dom) :
    Continuous (F z) := by
  rw [← continuousOn_univ]
  exact hF.comp (f := fun y : ℝ => (z, y)) (by fun_prop) (fun x _ => ⟨hz, mem_univ _⟩)

/-- Joint continuity of `∫_{-∞}^x F(ω,x,y) dy` by dominated convergence. -/
private lemma continuousOn_integral_Iic (hV : ShortRange V) {F : ℝ × ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => F p.1 p.2) (dom ×ˢ univ))
    (hb : ∀ ω₀ > 0, ∃ C, 0 ≤ C ∧ ∀ z : ℝ × ℝ, ω₀ ≤ z.1 → ∀ y ≤ z.2, ‖F z y‖ ≤ C * V y) :
    ContinuousOn (fun z : ℝ × ℝ => ∫ y in Iic z.2, F z y) dom := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have h0 : 0 < z.1 := hz.1
  obtain ⟨C, hC, hCb⟩ := hb (z.1 / 2) (by linarith)
  have : (fun z : ℝ × ℝ => ∫ y in Iic z.2, F z y)
      = fun z : ℝ × ℝ => ∫ y, (Iic z.2).indicator (F z) y := by
    funext w; rw [integral_indicator measurableSet_Iic]
  rw [this]
  apply continuousAt_of_dominated (bound := fun y => C * V y)
  · filter_upwards [isOpen_dom.mem_nhds hz] with w hw
    exact ((param_cont' hF hw).aestronglyMeasurable).indicator measurableSet_Iic
  · filter_upwards [dom_nhds hz] with w hw
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ≤ w.2
    · rw [indicator_of_mem (by exact hy)]; exact hCb w hw y hy
    · rw [indicator_of_notMem (by exact hy), norm_zero]; exact mul_nonneg hC (hV.nonneg y)
  · exact hV.integrable.const_mul C
  · have hae : ∀ᵐ y : ℝ, y ≠ z.2 := by simp [ae_iff, measure_singleton]
    filter_upwards [hae] with y hy
    rcases lt_or_gt_of_ne hy with h | h
    · refine (param_cont hF hz y).congr ?_
      filter_upwards [(continuous_snd.tendsto z).eventually (Ioi_mem_nhds h)] with w hw
      rw [indicator_of_mem]; exact le_of_lt hw
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [(continuous_snd.tendsto z).eventually (Iio_mem_nhds h)] with w hw
      rw [indicator_of_notMem]; exact not_le.mpr hw

/-- Continuity in `ω` of `∫ F(ω,y) dy` by dominated convergence. -/
private lemma continuousOn_integral_univ (hV : ShortRange V) {F : ℝ × ℝ → ℂ}
    (hF : ContinuousOn F dom)
    (hb : ∀ ω₀ > 0, ∃ C, ∀ ω, ω₀ ≤ ω → ∀ y, ‖F (ω, y)‖ ≤ C * V y) :
    ContinuousOn (fun ω : ℝ => ∫ y, F (ω, y)) (Ioi 0) := by
  intro ω hω
  apply ContinuousAt.continuousWithinAt
  have h0 : 0 < ω := hω
  obtain ⟨C, hCb⟩ := hb (ω / 2) (by linarith)
  apply continuousAt_of_dominated (bound := fun y => C * V y)
  · filter_upwards [Ioi_mem_nhds h0] with w hw
    exact (slice_cont hF hw).aestronglyMeasurable
  · filter_upwards [Ici_mem_nhds (show ω / 2 < ω by linarith)] with w hw
    exact Eventually.of_forall fun y => hCb w hw y
  · exact hV.integrable.const_mul C
  · refine Eventually.of_forall fun y => ?_
    have h1 : ContinuousAt F (ω, y) := hF.continuousAt (isOpen_dom.mem_nhds ⟨hω, mem_univ _⟩)
    exact ContinuousAt.comp (f := fun w : ℝ => (w, y)) h1 (by fun_prop)

/-- Fundamental theorem of calculus on `(-∞, x]`. -/
private lemma hasDerivAt_integral_Iic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (fun x => ∫ y in Iic x, f y) (f x) x := by
  have h1 : (fun x => ∫ y in Iic x, f y)
      = fun x => (∫ y in Iic (0 : ℝ), f y) + ∫ y in (0 : ℝ)..x, f y := by
    funext t
    rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]; abel
  rw [h1]
  exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add _

private lemma tendsto_integral_Iic_atBot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    Tendsto (fun x => ∫ y in Iic x, f y) atBot (𝓝 0) :=
  tendsto_integral_Iic_zero tendsto_id

private lemma tendsto_integral_Iic_atTop {f : ℝ → ℝ} (hi : Integrable f) :
    Tendsto (fun x => ∫ y in Iic x, f y) atTop (𝓝 (∫ y, f y)) :=
  (aecover_Iic tendsto_id).integral_tendsto_of_countably_generated hi

private lemma integral_Iic_add_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hi : Integrable f) (x : ℝ) :
    (∫ y in Iic x, f y) + ∫ y in Ioi x, f y = ∫ y, f y := by
  rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hi.integrableOn hi.integrableOn,
    Iic_union_Ioi, setIntegral_univ]

/-! ### Picard iterates -/

private lemma norm_two_I_mul {ω : ℝ} (hω : 0 < ω) : ‖(2 * I * ω : ℂ)‖ = 2 * ω := by
  simp [abs_of_pos hω]

private lemma two_I_ne {ω : ℝ} (hω : 0 < ω) : (2 * I * ω : ℂ) ≠ 0 := by
  simp [hω.ne']

private lemma norm_e1 (ω x : ℝ) : ‖cexp (I * ω * x)‖ = 1 := by
  rw [show (I * ω * x : ℂ) = ((ω * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_e2 (ω x : ℝ) : ‖cexp (-(I * ω * x))‖ = 1 := by
  rw [show (-(I * ω * x) : ℂ) = ((-(ω * x) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma kernel_bound {ω : ℝ} (hω : 0 < ω) (x y : ℝ) :
    ‖(1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω)‖ ≤ 1 / ω := by
  rw [norm_div, norm_two_I_mul hω, div_le_div_iff₀ (by positivity) hω]
  have h1 : ‖cexp (-(2 * I * ω * (x - y)))‖ = 1 := by
    rw [show (-(2 * I * ω * (x - y)) : ℂ) = ((-(2 * ω * (x - y)) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 := norm_sub_le (1 : ℂ) (cexp (-(2 * I * ω * (x - y))))
  rw [h1, norm_one] at h2
  nlinarith

/-- `E(x) = ∫_{-∞}^x V`. -/
private def cumV (V : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Iic x, V y

private lemma cumV_nonneg (hV : ShortRange V) (x : ℝ) : 0 ≤ cumV V x :=
  setIntegral_nonneg measurableSet_Iic fun y _ => hV.nonneg y

private lemma cumV_le (hV : ShortRange V) (x : ℝ) : cumV V x ≤ ∫ y, V y :=
  setIntegral_le_integral hV.integrable (Eventually.of_forall hV.nonneg)

private lemma cumV_deriv (hV : ShortRange V) (x : ℝ) : HasDerivAt (cumV V) (V x) x :=
  hasDerivAt_integral_Iic hV.cont hV.integrable x

private lemma cumV_cont (hV : ShortRange V) : Continuous (cumV V) :=
  continuous_iff_continuousAt.mpr fun x => (cumV_deriv hV x).continuousAt

private lemma integrable_V_mul (hV : ShortRange V) {f : ℝ → ℂ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ x, ‖f x‖ ≤ C) : Integrable (fun y => (V y : ℂ) * f y) := by
  refine (hV.integrable.mul_const C).mono'
    ((continuous_ofReal.comp hV.cont).mul hf).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hV.nonneg y)]
  exact mul_le_mul_of_nonneg_left (hb y) (hV.nonneg y)

private lemma integrable_V_pow (hV : ShortRange V) (n : ℕ) :
    Integrable (fun y => V y * cumV V y ^ n) := by
  refine (hV.integrable.mul_const ((∫ y, V y) ^ n)).mono'
    (hV.cont.mul ((cumV_cont hV).pow n)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hV.nonneg y) (pow_nonneg (cumV_nonneg hV y) n))]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cumV_nonneg hV y) (cumV_le hV y) n) (hV.nonneg y)

private lemma integral_V_pow (hV : ShortRange V) (n : ℕ) (x : ℝ) :
    ∫ y in Iic x, V y * cumV V y ^ n = cumV V x ^ (n + 1) / (n + 1) := by
  have h1 : ∀ y ∈ Iic x, HasDerivAt (fun y => cumV V y ^ (n + 1) / (n + 1)) (V y * cumV V y ^ n) y := by
    intro y _
    have := ((cumV_deriv hV y).pow (n + 1)).div_const ((n : ℝ) + 1)
    convert this using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have h2 : Tendsto (fun y => cumV V y ^ (n + 1) / (n + 1)) atBot (𝓝 0) := by
    have := ((tendsto_integral_Iic_atBot V).pow (n + 1)).div_const ((n : ℝ) + 1)
    simpa [cumV] using this
  rw [integral_Iic_of_hasDerivAt_of_tendsto' h1 (integrable_V_pow hV n).integrableOn h2, sub_zero]

private lemma picard_main (hV : ShortRange V) (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => picard V z.1 n z.2) dom ∧
    ∀ ω > 0, ∀ x, ‖picard V ω n x‖ ≤ (cumV V x / ω) ^ n / n.factorial := by
  induction n with
  | zero => exact ⟨by simpa [picard] using continuousOn_const, fun ω _ x => by simp [picard]⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have key : ∀ ω : ℝ, 0 < ω → ∀ x y : ℝ, ‖(1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y * picard V ω n y‖
        ≤ (1 / ω) ^ (n + 1) / n.factorial * (V y * cumV V y ^ n) := by
      intro ω hω x y
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hV.nonneg y)]
      calc _ ≤ (1 / ω) * V y * ((cumV V y / ω) ^ n / n.factorial) := by
            have := hV.nonneg y
            gcongr
            · exact kernel_bound hω x y
            · exact ih2 ω hω y
        _ = _ := by rw [div_pow, div_pow, one_pow]; field_simp; ring
    constructor
    · show ContinuousOn (fun z : ℝ × ℝ => ∫ y in Iic z.2,
        (1 - cexp (-(2 * I * z.1 * (z.2 - y)))) / (2 * I * z.1) * V y * picard V z.1 n y) dom
      refine continuousOn_integral_Iic hV
        (F := fun z y => (1 - cexp (-(2 * I * z.1 * (z.2 - y)))) / (2 * I * z.1) * V y *
          picard V z.1 n y) ?_ ?_
      · refine (ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) ?_).mul ?_
        · rintro p ⟨hp, _⟩; exact two_I_ne hp.1
        · exact (continuous_ofReal.comp (hV.cont.comp continuous_snd)).continuousOn
        · exact ih1.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (by fun_prop)
            (fun p hp => ⟨hp.1.1, mem_univ _⟩)
      · intro ω₀ hω₀
        refine ⟨(1 / ω₀) ^ (n + 1) / n.factorial * (∫ y, V y) ^ n, ?_, ?_⟩
        · have := (cumV_nonneg hV 0).trans (cumV_le hV 0)
          positivity
        · intro z hz y _
          have hz0 : 0 < z.1 := hω₀.trans_le hz
          refine (key z.1 hz0 z.2 y).trans ?_
          have h1 := hV.nonneg y
          have h2 := cumV_nonneg hV y
          have h3 := cumV_le hV y
          calc _ ≤ (1 / ω₀) ^ (n + 1) / n.factorial * (V y * (∫ y, V y) ^ n) := by gcongr
            _ = _ := by ring
    · intro ω hω x
      show ‖∫ y in Iic x, (1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y *
        picard V ω n y‖ ≤ _
      refine (norm_integral_le_of_norm_le
        (((integrable_V_pow hV n).const_mul _).integrableOn (s := Iic x))
        (Eventually.of_forall fun y => key ω hω x y)).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_V_pow hV, Nat.factorial_succ, div_pow, div_pow]
      push_cast
      field_simp
      rw [one_pow, one_mul]

/-! ### The Jost function -/

private lemma qnn (hV : ShortRange V) : 0 ≤ ∫ y, V y := integral_nonneg hV.nonneg

private lemma picard_bound (hV : ShortRange V) {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : ω₀ ≤ ω) (n : ℕ)
    (x : ℝ) : ‖picard V ω n x‖ ≤ ((∫ y, V y) / ω₀) ^ n / n.factorial := by
  refine ((picard_main hV n).2 ω (hω₀.trans_le hω) x).trans ?_
  have h2 := cumV_nonneg hV x
  have h3 := cumV_le hV x
  have h4 := qnn hV
  have h5 : 0 < ω := hω₀.trans_le hω
  gcongr

private lemma hasSum_expR (t : ℝ) : HasSum (fun n : ℕ => t ^ n / n.factorial) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t

private lemma picard_summable (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    Summable (fun n => picard V ω n x) :=
  Summable.of_norm_bounded (hasSum_expR _).summable (fun n => picard_bound hV hω le_rfl n x)

/-- `m = e^{-iωx} jost`. -/
private def mfun (V : ℝ → ℝ) (ω x : ℝ) : ℂ := ∑' n, picard V ω n x

private lemma mfun_bound (hV : ShortRange V) {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : ω₀ ≤ ω) (x : ℝ) :
    ‖mfun V ω x‖ ≤ Real.exp ((∫ y, V y) / ω₀) :=
  tsum_of_norm_bounded (hasSum_expR _) (fun n => picard_bound hV hω₀ hω n x)

private lemma continuousOn_mfun (hV : ShortRange V) :
    ContinuousOn (fun z : ℝ × ℝ => mfun V z.1 z.2) dom := by
  intro z hz
  have h0 : 0 < z.1 := hz.1
  have h1 : ContinuousOn (fun z : ℝ × ℝ => mfun V z.1 z.2) (Ioi (z.1 / 2) ×ˢ univ) := by
    refine continuousOn_tsum (u := fun n : ℕ => ((∫ y, V y) / (z.1 / 2)) ^ n / n.factorial)
      (fun n => ((picard_main hV n).1).mono ?_) (hasSum_expR _).summable ?_
    · exact prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl
    · rintro n w ⟨hw, _⟩
      exact picard_bound hV (by linarith) (le_of_lt hw) n w.2
  exact (h1.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    ⟨by show z.1 / 2 < z.1; linarith, mem_univ _⟩)).continuousWithinAt

private lemma jost_eq_mfun (V : ℝ → ℝ) (ω x : ℝ) : jost V ω x = cexp (I * ω * x) * mfun V ω x := rfl

/-- The Volterra equation. -/
private lemma mfun_volterra (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    mfun V ω x = 1 + ∫ y in Iic x,
      (1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y * mfun V ω y := by
  have hq := qnn hV
  have hpt : ∀ (n : ℕ) (y : ℝ),
      ‖(1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y * picard V ω n y‖
        ≤ V y * (1 / ω * (((∫ y, V y) / ω) ^ n / n.factorial)) := by
    intro n y
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hV.nonneg y)]
    have := hV.nonneg y
    calc _ ≤ (1 / ω) * V y * (((∫ y, V y) / ω) ^ n / n.factorial) := by
            gcongr
            · exact kernel_bound hω x y
            · exact picard_bound hV hω le_rfl n y
      _ = _ := by ring
  have hint : ∀ n : ℕ, Integrable (fun y : ℝ =>
      (1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y * picard V ω n y)
      (volume.restrict (Iic x)) := by
    intro n
    refine ((hV.integrable.mul_const _).mono' (Continuous.aestronglyMeasurable ?_)
      (Eventually.of_forall (hpt n))).integrableOn
    refine Continuous.mul (Continuous.mul (by fun_prop) (continuous_ofReal.comp hV.cont)) ?_
    exact slice_cont (picard_main hV n).1 hω
  have hsum : Summable fun n : ℕ => ∫ y in Iic x,
      ‖(1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y * picard V ω n y‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun y => norm_nonneg _) (fun n => ?_)
      (((hasSum_expR ((∫ y, V y) / ω)).summable.mul_left (1 / ω)).mul_left (∫ y, V y))
    calc _ ≤ ∫ y in Iic x, V y * (1 / ω * (((∫ y, V y) / ω) ^ n / n.factorial)) :=
          integral_mono (hint n).norm (hV.integrable.mul_const _).integrableOn (hpt n)
      _ = (∫ y in Iic x, V y) * (1 / ω * (((∫ y, V y) / ω) ^ n / n.factorial)) :=
          integral_mul_const _ _
      _ ≤ _ := by
          have := cumV_le hV x
          unfold cumV at this
          gcongr
  have h1 := (hasSum_integral_of_summable_integral_norm hint hsum).tsum_eq
  have h2 : mfun V ω x = picard V ω 0 x + ∑' n, picard V ω (n + 1) x :=
    (picard_summable hV hω x).tsum_eq_zero_add
  rw [h2]
  congr 1
  refine Eq.trans h1 ?_
  congr 1
  funext y
  rw [tsum_mul_left]; rfl

private lemma jost_bound (hV : ShortRange V) {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : ω₀ ≤ ω) (x : ℝ) :
    ‖jost V ω x‖ ≤ Real.exp ((∫ y, V y) / ω₀) := by
  rw [jost_eq_mfun, norm_mul, norm_e1, one_mul]; exact mfun_bound hV hω₀ hω x

theorem continuousOn_jost (hV : ShortRange V) :
    ContinuousOn (fun z : ℝ × ℝ => jost V z.1 z.2) (Ioi 0 ×ˢ univ) := by
  have h : ContinuousOn (fun z : ℝ × ℝ => cexp (I * z.1 * z.2)) (Ioi 0 ×ˢ univ) := by fun_prop
  exact h.mul (continuousOn_mfun hV)

private lemma jost_cont (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) : Continuous (jost V ω) :=
  slice_cont (continuousOn_jost hV) hω

/-- The integrand of `coefA`. -/
private def intA (V : ℝ → ℝ) (ω y : ℝ) : ℂ := cexp (-(I * ω * y)) * V y * jost V ω y
/-- The integrand of `coefB`. -/
private def intB (V : ℝ → ℝ) (ω y : ℝ) : ℂ := cexp (I * ω * y) * V y * jost V ω y

private lemma intA_bound (hV : ShortRange V) {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : ω₀ ≤ ω) (y : ℝ) :
    ‖intA V ω y‖ ≤ Real.exp ((∫ y, V y) / ω₀) * V y := by
  rw [intA, norm_mul, norm_mul, norm_e2, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (hV.nonneg y), mul_comm]
  exact mul_le_mul_of_nonneg_right (jost_bound hV hω₀ hω y) (hV.nonneg y)

private lemma intB_bound (hV : ShortRange V) {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : ω₀ ≤ ω) (y : ℝ) :
    ‖intB V ω y‖ ≤ Real.exp ((∫ y, V y) / ω₀) * V y := by
  rw [intB, norm_mul, norm_mul, norm_e1, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (hV.nonneg y), mul_comm]
  exact mul_le_mul_of_nonneg_right (jost_bound hV hω₀ hω y) (hV.nonneg y)

private lemma continuousOn_intA (hV : ShortRange V) :
    ContinuousOn (fun z : ℝ × ℝ => intA V z.1 z.2) dom := by
  refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) (continuousOn_jost hV)
  exact (continuous_ofReal.comp (hV.cont.comp continuous_snd)).continuousOn

private lemma continuousOn_intB (hV : ShortRange V) :
    ContinuousOn (fun z : ℝ × ℝ => intB V z.1 z.2) dom := by
  refine ContinuousOn.mul (ContinuousOn.mul (by fun_prop) ?_) (continuousOn_jost hV)
  exact (continuous_ofReal.comp (hV.cont.comp continuous_snd)).continuousOn

private lemma intA_cont (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) : Continuous (intA V ω) :=
  slice_cont (continuousOn_intA hV) hω

private lemma intB_cont (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) : Continuous (intB V ω) :=
  slice_cont (continuousOn_intB hV) hω

private lemma intA_int (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) : Integrable (intA V ω) :=
  (hV.integrable.const_mul _).mono' (intA_cont hV hω).aestronglyMeasurable
    (Eventually.of_forall fun y => intA_bound hV hω le_rfl y)

private lemma intB_int (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) : Integrable (intB V ω) :=
  (hV.integrable.const_mul _).mono' (intB_cont hV hω).aestronglyMeasurable
    (Eventually.of_forall fun y => intB_bound hV hω le_rfl y)

private lemma coefA_def (V : ℝ → ℝ) (ω x : ℝ) :
    coefA V ω x = 1 + 1 / (2 * I * ω) * ∫ y in Iic x, intA V ω y := rfl
private lemma coefB_def (V : ℝ → ℝ) (ω x : ℝ) :
    coefB V ω x = -(1 / (2 * I * ω)) * ∫ y in Iic x, intB V ω y := rfl
private lemma alpha_def (V : ℝ → ℝ) (ω : ℝ) :
    alpha V ω = 1 + 1 / (2 * I * ω) * ∫ y, intA V ω y := rfl
private lemma beta_def (V : ℝ → ℝ) (ω : ℝ) :
    beta V ω = -(1 / (2 * I * ω)) * ∫ y, intB V ω y := rfl

/-- `jost` in terms of `A` and `B`. -/
theorem jost_eq (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    jost V ω x = cexp (I * ω * x) * coefA V ω x + cexp (-(I * ω * x)) * coefB V ω x := by
  have h0 := two_I_ne hω
  have hpt : ∀ y : ℝ, (1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y * mfun V ω y
      = 1 / (2 * I * ω) * intA V ω y
        - 1 / (2 * I * ω) * cexp (-(2 * I * ω * x)) * intB V ω y := by
    intro y
    have e1 : cexp (-(I * ω * y)) * cexp (I * ω * y) = 1 := by
      rw [← Complex.exp_add]; simp
    have e2 : cexp (-(2 * I * ω * (x - y)))
        = cexp (-(2 * I * ω * x)) * (cexp (I * ω * y) * cexp (I * ω * y)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
    rw [intA, intB, jost_eq_mfun, e2]
    linear_combination (-(1 / (2 * I * ω)) * V y * mfun V ω y) * e1
  have e3 : cexp (I * ω * x) * cexp (-(2 * I * ω * x)) = cexp (-(I * ω * x)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [jost_eq_mfun, mfun_volterra hV hω x, coefA_def, coefB_def]
  simp_rw [hpt]
  rw [integral_sub ((intA_int hV hω).const_mul _).integrableOn
    ((intB_int hV hω).const_mul _).integrableOn, integral_const_mul, integral_const_mul]
  linear_combination (-(1 / (2 * I * ω)) * ∫ y in Iic x, intB V ω y) * e3

private lemma continuousOn_c : ContinuousOn (fun ω : ℝ => 1 / (2 * I * ω : ℂ)) (Ioi 0) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => two_I_ne h

private lemma continuousOn_c' : ContinuousOn (fun z : ℝ × ℝ => 1 / (2 * I * z.1 : ℂ)) dom :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ h => two_I_ne h.1

theorem continuousOn_coefA (hV : ShortRange V) :
    ContinuousOn (fun z : ℝ × ℝ => coefA V z.1 z.2) (Ioi 0 ×ˢ univ) := by
  refine continuousOn_const.add (continuousOn_c'.mul ?_)
  refine continuousOn_integral_Iic hV (F := fun z y => intA V z.1 y) ?_ ?_
  · exact (continuousOn_intA hV).comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (by fun_prop)
      (fun p hp => ⟨hp.1.1, mem_univ _⟩)
  · exact fun ω₀ hω₀ => ⟨_, (Real.exp_pos _).le, fun z hz y _ => intA_bound hV hω₀ hz y⟩

theorem continuousOn_coefB (hV : ShortRange V) :
    ContinuousOn (fun z : ℝ × ℝ => coefB V z.1 z.2) (Ioi 0 ×ˢ univ) := by
  refine continuousOn_c'.neg.mul ?_
  refine continuousOn_integral_Iic hV (F := fun z y => intB V z.1 y) ?_ ?_
  · exact (continuousOn_intB hV).comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2)) (by fun_prop)
      (fun p hp => ⟨hp.1.1, mem_univ _⟩)
  · exact fun ω₀ hω₀ => ⟨_, (Real.exp_pos _).le, fun z hz y _ => intB_bound hV hω₀ hz y⟩

theorem continuousOn_alpha (hV : ShortRange V) : ContinuousOn (alpha V) (Ioi 0) :=
  continuousOn_const.add (continuousOn_c.mul
    (continuousOn_integral_univ hV (F := fun z => intA V z.1 z.2) (continuousOn_intA hV)
      fun _ hω₀ => ⟨_, fun _ hω y => intA_bound hV hω₀ hω y⟩))

theorem continuousOn_beta (hV : ShortRange V) : ContinuousOn (beta V) (Ioi 0) :=
  continuousOn_c.neg.mul
    (continuousOn_integral_univ hV (F := fun z => intB V z.1 z.2) (continuousOn_intB hV)
      fun _ hω₀ => ⟨_, fun _ hω y => intB_bound hV hω₀ hω y⟩)

theorem hasDerivAt_coefA (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (fun x => coefA V ω x)
      (1 / (2 * I * ω) * (cexp (-(I * ω * x)) * V x * jost V ω x)) x :=
  ((hasDerivAt_integral_Iic (intA_cont hV hω) (intA_int hV hω) x).const_mul _).const_add _

theorem hasDerivAt_coefB (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (fun x => coefB V ω x)
      (-(1 / (2 * I * ω)) * (cexp (I * ω * x) * V x * jost V ω x)) x :=
  (hasDerivAt_integral_Iic (intB_cont hV hω) (intB_int hV hω) x).const_mul _

private lemma deriv_e1 (ω x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (I * ω * x)) (I * ω * cexp (I * ω * x)) x := by
  have h : HasDerivAt (fun x : ℝ => (I * ω * x : ℂ)) (I * ω) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * ω : ℂ)
  simpa [mul_comm] using h.cexp

private lemma deriv_e2 (ω x : ℝ) :
    HasDerivAt (fun x : ℝ => cexp (-(I * ω * x))) (-(I * ω) * cexp (-(I * ω * x))) x := by
  have h : HasDerivAt (fun x : ℝ => (I * ω * x : ℂ)) (I * ω) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * ω : ℂ)
  refine h.neg.cexp.congr_deriv ?_
  simp only [Pi.neg_apply]; ring

private lemma e1_mul_e2 (ω x : ℝ) : cexp (I * ω * x) * cexp (-(I * ω * x)) = 1 := by
  rw [← Complex.exp_add]; simp

/-- The derivative of `jost`. -/
private def jostD (V : ℝ → ℝ) (ω x : ℝ) : ℂ :=
  I * ω * (cexp (I * ω * x) * coefA V ω x - cexp (-(I * ω * x)) * coefB V ω x)

private lemma jost_deriv (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (fun x => jost V ω x) (jostD V ω x) x := by
  have h := ((deriv_e1 ω x).mul (hasDerivAt_coefA hV hω x)).add
    ((deriv_e2 ω x).mul (hasDerivAt_coefB hV hω x))
  have h2 : (fun x => jost V ω x) = (fun x : ℝ => cexp (I * ω * x)) * (fun x => coefA V ω x)
      + (fun x : ℝ => cexp (-(I * ω * x))) * (fun x => coefB V ω x) := by
    funext y; exact jost_eq hV hω y
  rw [h2]
  convert h using 1
  rw [jostD]; ring

private lemma jostD_deriv (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    HasDerivAt (jostD V ω) ((V x - ω ^ 2 : ℝ) * jost V ω x) x := by
  have h := (((deriv_e1 ω x).mul (hasDerivAt_coefA hV hω x)).sub
    ((deriv_e2 ω x).mul (hasDerivAt_coefB hV hω x))).const_mul (I * ω : ℂ)
  refine h.congr_deriv ?_
  have h0 : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have e3 : (I * ω : ℂ) * (1 / (2 * I * ω)) = 1 / 2 := by field_simp
  push_cast
  linear_combination ((ω : ℂ) ^ 2) * jost_eq hV hω x
    + (ω : ℂ) ^ 2 * (cexp (I * ω * x) * coefA V ω x + cexp (-(I * ω * x)) * coefB V ω x) * I_sq
    + 2 * (V x : ℂ) * jost V ω x * cexp (I * ω * x) * cexp (-(I * ω * x)) * e3
    + (V x : ℂ) * jost V ω x * e1_mul_e2 ω x

/-- The Jost solution solves `ψ'' = (V - ω²) ψ`. -/
theorem jost_ode (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    ∃ ψ' : ℝ → ℂ, (∀ x, HasDerivAt (fun x => jost V ω x) (ψ' x) x) ∧
      ∀ x, HasDerivAt ψ' ((V x - ω ^ 2 : ℝ) * jost V ω x) x :=
  ⟨jostD V ω, jost_deriv hV hω, jostD_deriv hV hω⟩

private lemma norm_c_le {ω₀ ω : ℝ} (hω₀ : 0 < ω₀) (hω : ω₀ ≤ ω) :
    ‖(1 / (2 * I * ω) : ℂ)‖ ≤ 1 / (2 * ω₀) := by
  rw [norm_div, norm_two_I_mul (hω₀.trans_le hω), norm_one]
  gcongr

private lemma norm_setInt_le (hV : ShortRange V) {f : ℝ → ℂ} {C : ℝ}
    (hb : ∀ y, ‖f y‖ ≤ C * V y) (s : Set ℝ) : ‖∫ y in s, f y‖ ≤ C * ∫ y in s, V y := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hV.integrable.const_mul C).integrableOn
    (Eventually.of_forall hb)

/-- Uniform bounds for frequencies bounded below. -/
theorem exists_coef_bounds (hV : ShortRange V) {ω₀ : ℝ} (hω₀ : 0 < ω₀) :
    ∃ C, 0 ≤ C ∧ ∀ ω, ω₀ ≤ ω → ∀ x,
      ‖jost V ω x‖ ≤ C ∧
      ‖coefA V ω x - 1‖ ≤ C * ∫ y in Iic x, V y ∧
      ‖coefB V ω x‖ ≤ C * ∫ y in Iic x, V y ∧
      ‖coefA V ω x - alpha V ω‖ ≤ C * ∫ y in Ioi x, V y ∧
      ‖coefB V ω x - beta V ω‖ ≤ C * ∫ y in Ioi x, V y := by
  set K := Real.exp ((∫ y, V y) / ω₀) with hK
  have hK0 : 0 < K := Real.exp_pos _
  have hc : 0 < 1 / (2 * ω₀) := by positivity
  refine ⟨(1 + 1 / (2 * ω₀)) * K, by positivity, fun ω hω x => ?_⟩
  have hω' : 0 < ω := hω₀.trans_le hω
  have key : ∀ (a : ℂ) (f : ℝ → ℂ) (s : Set ℝ), ‖a‖ ≤ 1 / (2 * ω₀) → (∀ y, ‖f y‖ ≤ K * V y) →
      ‖a * ∫ y in s, f y‖ ≤ (1 + 1 / (2 * ω₀)) * K * ∫ y in s, V y := by
    intro a f s ha hf
    have h1 := norm_setInt_le hV hf s
    have h2 : 0 ≤ ∫ y in s, V y := integral_nonneg hV.nonneg
    rw [norm_mul]
    calc _ ≤ 1 / (2 * ω₀) * (K * ∫ y in s, V y) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK0.le h2]
  have hA := intA_bound hV hω₀ hω
  have hB := intB_bound hV hω₀ hω
  have hcω := norm_c_le hω₀ hω
  have hcω' : ‖-(1 / (2 * I * ω) : ℂ)‖ ≤ 1 / (2 * ω₀) := by rwa [norm_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (jost_bound hV hω₀ hω x).trans ?_
    nlinarith
  · rw [coefA_def, add_sub_cancel_left]; exact key _ _ _ hcω hA
  · rw [coefB_def]; exact key _ _ _ hcω' hB
  · rw [coefA_def, alpha_def, ← integral_Iic_add_Ioi (intA_int hV hω') x, ← norm_neg]
    convert key _ _ (Ioi x) hcω hA using 2; ring
  · rw [coefB_def, beta_def, ← integral_Iic_add_Ioi (intB_int hV hω') x, ← norm_neg]
    convert key _ _ (Ioi x) hcω' hB using 2; ring

private lemma tendsto_Ioi_atTop (hV : ShortRange V) :
    Tendsto (fun x => ∫ y in Ioi x, V y) atTop (𝓝 0) := by
  have h := (tendsto_integral_Iic_atTop hV.integrable).const_sub (∫ y, V y)
  rw [sub_self] at h
  refine h.congr fun x => ?_
  rw [← integral_Iic_add_Ioi hV.integrable x]; ring

private lemma coefA_atBot (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x => coefA V ω x) atBot (𝓝 1) := by
  obtain ⟨C, _, hC⟩ := exists_coef_bounds hV hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => (hC ω le_rfl x).2.1) ?_
  simpa using (tendsto_integral_Iic_atBot V).const_mul C

private lemma coefB_atBot (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x => coefB V ω x) atBot (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exists_coef_bounds hV hω
  refine squeeze_zero_norm (fun x => (hC ω le_rfl x).2.2.1) ?_
  simpa using (tendsto_integral_Iic_atBot V).const_mul C

private lemma coefA_atTop (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x => coefA V ω x) atTop (𝓝 (alpha V ω)) := by
  obtain ⟨C, _, hC⟩ := exists_coef_bounds hV hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => (hC ω le_rfl x).2.2.2.1) ?_
  simpa using (tendsto_Ioi_atTop hV).const_mul C

private lemma coefB_atTop (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x => coefB V ω x) atTop (𝓝 (beta V ω)) := by
  obtain ⟨C, _, hC⟩ := exists_coef_bounds hV hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => (hC ω le_rfl x).2.2.2.2) ?_
  simpa using (tendsto_Ioi_atTop hV).const_mul C

private lemma eq_of_deriv_zero {f : ℝ → ℂ} (hf : ∀ x, HasDerivAt f 0 x) {a : ℂ}
    (ha : Tendsto f atBot (𝓝 a)) (x : ℝ) : f x = a := by
  have h : ∀ y, f y = f x := fun y =>
    is_const_of_deriv_eq_zero (fun y => (hf y).differentiableAt) (fun y => (hf y).deriv) y x
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (h y).symm) ha

private lemma conj_e1 (ω x : ℝ) : star (cexp (I * ω * x)) = cexp (-(I * ω * x)) := by
  rw [← starRingEnd_apply, ← Complex.exp_conj]; simp

private lemma conj_e2 (ω x : ℝ) : star (cexp (-(I * ω * x))) = cexp (I * ω * x) := by
  rw [← starRingEnd_apply, ← Complex.exp_conj]; simp

/-- Conservation of the Wronskian. -/
theorem coef_wronskian (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    ‖coefA V ω x‖ ^ 2 - ‖coefB V ω x‖ ^ 2 = 1 := by
  have hd : ∀ x, HasDerivAt (fun x => coefA V ω x * star (coefA V ω x)
      - coefB V ω x * star (coefB V ω x)) 0 x := by
    intro x
    have hA := hasDerivAt_coefA hV hω x
    have hB := hasDerivAt_coefB hV hω x
    convert (hA.mul hA.star).sub (hB.mul hB.star) using 1
    have hc : star (1 / (2 * I * ω) : ℂ) = -(1 / (2 * I * ω)) := by
      rw [← starRingEnd_apply, map_div₀, map_mul, map_mul, map_one, conj_I, Complex.conj_ofReal,
        show (starRingEnd ℂ) 2 = 2 from Complex.conj_ofReal 2]
      ring
    have hVs : star (V x : ℂ) = V x := Complex.conj_ofReal _
    have hj := jost_eq hV hω x
    have hj' : star (jost V ω x) = cexp (-(I * ω * x)) * star (coefA V ω x)
        + cexp (I * ω * x) * star (coefB V ω x) := by
      rw [hj, star_add, star_mul', star_mul', conj_e1, conj_e2]
    simp only [star_mul', star_neg, hc, hVs, conj_e1, conj_e2]
    linear_combination (1 / (2 * I * ω) * V x * jost V ω x) * hj'
      - (1 / (2 * I * ω) * V x * star (jost V ω x)) * hj
  have hl : Tendsto (fun x => coefA V ω x * star (coefA V ω x)
      - coefB V ω x * star (coefB V ω x)) atBot (𝓝 1) := by
    have hA := coefA_atBot hV hω
    have hB := coefB_atBot hV hω
    simpa using (hA.mul hA.star).sub (hB.mul hB.star)
  have h := eq_of_deriv_zero hd hl x
  simp only [← starRingEnd_apply, Complex.mul_conj'] at h
  exact_mod_cast h

theorem alpha_beta_wronskian (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    ‖alpha V ω‖ ^ 2 - ‖beta V ω‖ ^ 2 = 1 := by
  refine tendsto_nhds_unique (((coefA_atTop hV hω).norm.pow 2).sub ((coefB_atTop hV hω).norm.pow 2))
    (tendsto_const_nhds.congr fun x => (coef_wronskian hV hω x).symm)

theorem alpha_ne_zero (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) : alpha V ω ≠ 0 := by
  intro h
  have := alpha_beta_wronskian hV hω
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg ‖beta V ω‖]

/-- **Unitarity**: transmission and reflection probabilities add up to one. -/
theorem greybody_add_reflection (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    greybody V ω + ‖reflR V ω‖ ^ 2 = 1 := by
  have h1 := alpha_beta_wronskian hV hω
  have h2 : ‖alpha V ω‖ ≠ 0 := norm_ne_zero_iff.mpr (alpha_ne_zero hV hω)
  rw [greybody, transT, reflR, norm_div, norm_div, norm_one]
  field_simp
  linarith

theorem greybody_mem (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    greybody V ω ∈ Ioc (0 : ℝ) 1 := by
  constructor
  · have h2 : 0 < ‖alpha V ω‖ := norm_pos_iff.mpr (alpha_ne_zero hV hω)
    rw [greybody, transT, norm_div, norm_one]; positivity
  · have := greybody_add_reflection hV hω
    nlinarith [sq_nonneg ‖reflR V ω‖]

private lemma tendsto_unit_mul {l : Filter ℝ} {e f : ℝ → ℂ} (he : ∀ x, ‖e x‖ = 1)
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x => e x * f x) l (𝓝 0) := by
  refine squeeze_zero_norm (a := fun x => ‖f x‖) (fun x => ?_) (by simpa using hf.norm)
  rw [norm_mul, he, one_mul]

private lemma jost_sub_atBot (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x : ℝ => jost V ω x - cexp (I * ω * x)) atBot (𝓝 0) := by
  have h1 := tendsto_unit_mul (norm_e1 ω) (by simpa using (coefA_atBot hV hω).sub_const 1)
  have h2 := tendsto_unit_mul (norm_e2 ω) (coefB_atBot hV hω)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun x => ?_
  rw [jost_eq hV hω x]; ring

private lemma jostD_sub_atBot (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x : ℝ => jostD V ω x - I * ω * cexp (I * ω * x)) atBot (𝓝 0) := by
  have h1 := tendsto_unit_mul (norm_e1 ω) (by simpa using (coefA_atBot hV hω).sub_const 1)
  have h2 := tendsto_unit_mul (norm_e2 ω) (coefB_atBot hV hω)
  have h3 := (h1.sub h2).const_mul (I * ω : ℂ)
  rw [sub_zero, mul_zero] at h3
  refine h3.congr fun x => ?_
  rw [jostD]; ring

private lemma jost_sub_atTop (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x : ℝ => jost V ω x
      - (alpha V ω * cexp (I * ω * x) + beta V ω * cexp (-(I * ω * x)))) atTop (𝓝 0) := by
  have h1 := tendsto_unit_mul (norm_e1 ω)
    (by simpa using (coefA_atTop hV hω).sub_const (alpha V ω))
  have h2 := tendsto_unit_mul (norm_e2 ω)
    (by simpa using (coefB_atTop hV hω).sub_const (beta V ω))
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun x => ?_
  rw [jost_eq hV hω x]; ring

/-- `transT V ω * jost V ω` is the scattering state: purely transmitted, `T e^{iωx}`, at the
horizon, and `e^{iωx} + R e^{-iωx}` at infinity. -/
theorem scattering_state (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun x : ℝ => transT V ω * jost V ω x - transT V ω * cexp (I * ω * x)) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ => transT V ω * jost V ω x
      - (cexp (I * ω * x) + reflR V ω * cexp (-(I * ω * x)))) atTop (𝓝 0) := by
  constructor
  · have h := (jost_sub_atBot hV hω).const_mul (transT V ω)
    rw [mul_zero] at h
    exact h.congr fun x => by ring
  · have h := (jost_sub_atTop hV hω).const_mul (transT V ω)
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    have h0 := alpha_ne_zero hV hω
    rw [transT, reflR]
    field_simp

/-- The Wronskian of a solution decaying at `-∞` with a bounded solution vanishes. -/
private lemma wronskian_zero {W : ℝ → ℂ} {f f' g g' : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (W x * f x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (hg' : ∀ x, HasDerivAt g' (W x * g x) x) (h0 : Tendsto f atBot (𝓝 0))
    (h0' : Tendsto f' atBot (𝓝 0)) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) (hb' : ∀ x, ‖g' x‖ ≤ C) (x : ℝ) :
    f x * g' x - f' x * g x = 0 := by
  have hd : ∀ x, HasDerivAt (fun x => f x * g' x - f' x * g x) 0 x := fun x => by
    refine (((hf x).mul (hg' x)).sub ((hf' x).mul (hg x))).congr_deriv ?_
    ring
  refine eq_of_deriv_zero hd ?_ x
  have aux : ∀ {a b : ℝ → ℂ}, Tendsto a atBot (𝓝 0) → (∀ x, ‖b x‖ ≤ C) →
      Tendsto (fun x => a x * b x) atBot (𝓝 0) := by
    intro a b ha hb
    refine squeeze_zero_norm (a := fun x => ‖a x‖ * C) (fun x => ?_)
      (by simpa using ha.norm.mul_const C)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
  simpa using (aux h0 hb').sub (aux h0' hb)

private lemma jost_wronskian (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    jost V ω x * star (jostD V ω x) - jostD V ω x * star (jost V ω x) = -(2 * I * ω) := by
  have h : coefA V ω x * star (coefA V ω x) - coefB V ω x * star (coefB V ω x) = 1 := by
    have := coef_wronskian hV hω x
    simp only [← starRingEnd_apply, Complex.mul_conj']
    exact_mod_cast this
  have hI : star (I : ℂ) = -I := Complex.conj_I
  have hw : star (ω : ℂ) = ω := Complex.conj_ofReal _
  rw [jostD, jost_eq hV hω x]
  simp only [star_mul', star_add, star_sub, hI, hw, conj_e1, conj_e2]
  linear_combination (-(2 * I * ω)) * h - (2 * I * ω) *
    (coefA V ω x * star (coefA V ω x) - coefB V ω x * star (coefB V ω x)) * e1_mul_e2 ω x

private lemma jostD_bdd (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) :
    ∃ C, ∀ x, ‖jost V ω x‖ ≤ C ∧ ‖jostD V ω x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_coef_bounds hV hω
  set q := ∫ y, V y
  have hq : 0 ≤ q := qnn hV
  refine ⟨C + ω * (1 + C * q + C * q), fun x => ⟨?_, ?_⟩⟩
  · refine (hC ω le_rfl x).1.trans ?_
    have : 0 ≤ ω * (1 + C * q + C * q) := by positivity
    linarith
  · have h1 : C * ∫ y in Iic x, V y ≤ C * q := mul_le_mul_of_nonneg_left (cumV_le hV x) hC0
    have h2 : ‖coefA V ω x‖ ≤ 1 + C * q := by
      have := norm_add_le (coefA V ω x - 1) 1
      rw [sub_add_cancel, norm_one] at this
      linarith [(hC ω le_rfl x).2.1]
    have h3 : ‖coefB V ω x‖ ≤ C * q := (hC ω le_rfl x).2.2.1.trans h1
    have h4 : ‖jostD V ω x‖ ≤ ω * (‖coefA V ω x‖ + ‖coefB V ω x‖) := by
      rw [jostD, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hω.le]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (le_of_eq ?_)) hω.le
      rw [norm_mul, norm_mul, norm_e1, norm_e2, one_mul, one_mul]
    have h5 : ω * (‖coefA V ω x‖ + ‖coefB V ω x‖) ≤ ω * (1 + C * q + C * q) :=
      mul_le_mul_of_nonneg_left (by linarith) hω.le
    linarith

/-- A solution purely `τ e^{iωx}` at the horizon is `τ * jost`. -/
private lemma eq_mul_jost (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) {ψ ψ' : ℝ → ℂ} {τ : ℂ}
    (h1 : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x, HasDerivAt ψ' ((V x - ω ^ 2 : ℝ) * ψ x) x)
    (hbot : Tendsto (fun x : ℝ => ψ x - τ * cexp (I * ω * x)) atBot (𝓝 0))
    (hbot' : Tendsto (fun x : ℝ => ψ' x - τ * (I * ω) * cexp (I * ω * x)) atBot (𝓝 0)) (x : ℝ) :
    ψ x = τ * jost V ω x := by
  have hf : ∀ x, HasDerivAt (fun x => ψ x - τ * jost V ω x) (ψ' x - τ * jostD V ω x) x :=
    fun x => (h1 x).sub ((jost_deriv hV hω x).const_mul τ)
  have hf' : ∀ x, HasDerivAt (fun x => ψ' x - τ * jostD V ω x)
      ((V x - ω ^ 2 : ℝ) * (ψ x - τ * jost V ω x)) x := fun x =>
    ((h2 x).sub ((jostD_deriv hV hω x).const_mul τ)).congr_deriv (by ring)
  have h0 : Tendsto (fun x => ψ x - τ * jost V ω x) atBot (𝓝 0) := by
    have := hbot.sub ((jost_sub_atBot hV hω).const_mul τ)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun x => by ring
  have h0' : Tendsto (fun x => ψ' x - τ * jostD V ω x) atBot (𝓝 0) := by
    have := hbot'.sub ((jostD_sub_atBot hV hω).const_mul τ)
    rw [mul_zero, sub_zero] at this
    exact this.congr fun x => by ring
  obtain ⟨C, hC⟩ := jostD_bdd hV hω
  have w1 := wronskian_zero hf hf' (jost_deriv hV hω) (jostD_deriv hV hω) h0 h0'
    (fun x => (hC x).1) (fun x => (hC x).2) x
  have hs' : ∀ x, HasDerivAt (fun x => star (jostD V ω x))
      ((V x - ω ^ 2 : ℝ) * star (jost V ω x)) x := fun x => by
    refine (jostD_deriv hV hω x).star.congr_deriv ?_
    rw [star_mul', show star ((V x - ω ^ 2 : ℝ) : ℂ) = ((V x - ω ^ 2 : ℝ) : ℂ) from
      Complex.conj_ofReal _]
  have w2 := wronskian_zero hf hf' (fun x => (jost_deriv hV hω x).star) hs' h0 h0'
    (fun x => by rw [norm_star]; exact (hC x).1) (fun x => by rw [norm_star]; exact (hC x).2) x
  have h3 : (ψ x - τ * jost V ω x) * -(2 * I * ω) = 0 := by
    rw [← jost_wronskian hV hω x]
    linear_combination jost V ω x * w2 - star (jost V ω x) * w1
  rcases mul_eq_zero.mp h3 with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (neg_eq_zero.mp h) (two_I_ne hω)

/-- If `P e^{iωx} + Q e^{-iωx} → 0` at `+∞` then `P = 0`. -/
private lemma coeff_zero_of_tendsto {ω : ℝ} (hω : 0 < ω) {P Q : ℂ}
    (h : Tendsto (fun x : ℝ => P * cexp (I * ω * x) + Q * cexp (-(I * ω * x))) atTop (𝓝 0)) :
    P = 0 := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have h2 := (h.comp (tendsto_atTop_add_const_right atTop (Real.pi / (2 * ω)) tendsto_id)).const_mul I
  have h3 := h.sub h2
  rw [mul_zero, sub_zero] at h3
  have h4 : Tendsto (fun _ : ℝ => ‖2 * P‖) atTop (𝓝 0) := by
    have h5 := h3.norm
    rw [norm_zero] at h5
    refine h5.congr fun x => ?_
    have e1 : cexp (I * ω * ((x + Real.pi / (2 * ω) : ℝ) : ℂ)) = cexp (I * ω * x) * I := by
      rw [show (I * ω * ((x + Real.pi / (2 * ω) : ℝ) : ℂ) : ℂ) = I * ω * x + Real.pi / 2 * I by
        push_cast; field_simp, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
    have e2 : cexp (-(I * ω * ((x + Real.pi / (2 * ω) : ℝ) : ℂ))) = cexp (-(I * ω * x)) * -I := by
      rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      congr 1; push_cast; field_simp; ring
    have e3 : P * cexp (I * ω * x) + Q * cexp (-(I * ω * x))
        - I * (P * cexp (I * ω * ((x + Real.pi / (2 * ω) : ℝ) : ℂ))
          + Q * cexp (-(I * ω * ((x + Real.pi / (2 * ω) : ℝ) : ℂ)))) = 2 * P * cexp (I * ω * x) := by
      rw [e1, e2]
      linear_combination (-P * cexp (I * ω * x) + Q * cexp (-(I * ω * x))) * I_sq
    show ‖P * cexp (I * ω * x) + Q * cexp (-(I * ω * x))
        - I * (P * cexp (I * ω * ((x + Real.pi / (2 * ω) : ℝ) : ℂ))
          + Q * cexp (-(I * ω * ((x + Real.pi / (2 * ω) : ℝ) : ℂ))))‖ = _
    rw [e3, norm_mul, norm_e1, mul_one]
  have h5 := tendsto_nhds_unique tendsto_const_nhds h4
  simpa using h5

/-- The greybody factor is intrinsic: any solution of the radial equation that is purely
`τ e^{iωx}` at the horizon and `e^{iωx} + ρ e^{-iωx}` at infinity has `|τ|² = greybody V ω`. -/
theorem greybody_unique (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (ψ ψ' : ℝ → ℂ) (τ ρ : ℂ)
    (h1 : ∀ x, HasDerivAt ψ (ψ' x) x)
    (h2 : ∀ x, HasDerivAt ψ' ((V x - ω ^ 2 : ℝ) * ψ x) x)
    (hbot : Tendsto (fun x : ℝ => ψ x - τ * cexp (I * ω * x)) atBot (𝓝 0))
    (hbot' : Tendsto (fun x : ℝ => ψ' x - τ * (I * ω) * cexp (I * ω * x)) atBot (𝓝 0))
    (htop : Tendsto (fun x : ℝ => ψ x - (cexp (I * ω * x) + ρ * cexp (-(I * ω * x)))) atTop (𝓝 0)) :
    ‖τ‖ ^ 2 = greybody V ω := by
  have hψ := eq_mul_jost hV hω h1 h2 hbot hbot'
  have h3 := htop.sub ((jost_sub_atTop hV hω).const_mul τ)
  rw [mul_zero, sub_zero] at h3
  have h4 : Tendsto (fun x : ℝ => (τ * alpha V ω - 1) * cexp (I * ω * x)
      + (τ * beta V ω - ρ) * cexp (-(I * ω * x))) atTop (𝓝 0) :=
    h3.congr fun x => by rw [hψ x]; ring
  have h5 : τ * alpha V ω = 1 := sub_eq_zero.mp (coeff_zero_of_tendsto hω h4)
  rw [greybody, transT, eq_div_of_mul_eq (alpha_ne_zero hV hω) h5]

end Hawking
