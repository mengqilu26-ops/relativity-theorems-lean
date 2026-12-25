import Hawking.PacketL2
import Hawking.WP

/-! # Splitting the late packet into a horizon part and a late incoming part -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

variable {V : ℝ → ℝ} {c : ℝ → ℂ}

/-- `C¹` cutoff, `0` for `u ≤ u₁` and `u ≥ 2u₀`, `1` for `u₁ + 1 ≤ u ≤ 2u₀ - 1`. -/
def cut (u₁ u₀ u : ℝ) : ℝ := Real.smoothTransition (u - u₁) * Real.smoothTransition (2 * u₀ - u)

theorem cut_contDiff (u₁ u₀ : ℝ) : ContDiff ℝ 1 (cut u₁ u₀) := by
  unfold cut
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem cut_mem (u₁ u₀ u : ℝ) : cut u₁ u₀ u ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem cut_eq_zero_left {u₁ u₀ u : ℝ} (h : u ≤ u₁) : cut u₁ u₀ u = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem cut_eq_zero_right {u₁ u₀ u : ℝ} (h : 2 * u₀ ≤ u) : cut u₁ u₀ u = 0 := by
  rw [cut, Real.smoothTransition.zero_of_nonpos (x := 2 * u₀ - u) (by linarith), mul_zero]

theorem cut_eq_one {u₁ u₀ u : ℝ} (h : u₁ + 1 ≤ u) (h' : u ≤ 2 * u₀ - 1) : cut u₁ u₀ u = 1 := by
  rw [cut, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := hd.continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

theorem cut_hasDerivAt (u₁ u₀ u : ℝ) : HasDerivAt (cut u₁ u₀)
    (deriv Real.smoothTransition (u - u₁) * Real.smoothTransition (2 * u₀ - u)
      - Real.smoothTransition (u - u₁) * deriv Real.smoothTransition (2 * u₀ - u)) u := by
  have hd : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
  have h1 := (hd (u - u₁)).comp u ((hasDerivAt_id u).sub_const u₁)
  have h2 := (hd (2 * u₀ - u)).comp u ((hasDerivAt_id u).const_sub (2 * u₀))
  refine (h1.mul h2).congr_deriv ?_
  simp only [Function.comp, id]; ring

theorem cut_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ u₁ u₀ u, |deriv (cut u₁ u₀) u| ≤ C := by
  obtain ⟨C, h0, hC⟩ := smoothTransition_deriv_bound
  refine ⟨C + C, by positivity, fun u₁ u₀ u => ?_⟩
  rw [(cut_hasDerivAt u₁ u₀ u).deriv]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)
  · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hC _)

/-- The cutoff is locally constant off `[u₁, u₁+1] ∪ [2u₀-1, 2u₀]`. -/
theorem cut_deriv_eq_zero {u₁ u₀ u : ℝ} (h : u₁ + 1 < u) (h' : u < 2 * u₀ - 1) :
    deriv (cut u₁ u₀) u = 0 := by
  have : cut u₁ u₀ =ᶠ[𝓝 u] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds h h'] with y hy
    exact cut_eq_one hy.1.le hy.2.le
  rw [this.deriv_eq, deriv_const]

theorem cut_deriv_eq_zero_left {u₁ u₀ u : ℝ} (h : u < u₁) : deriv (cut u₁ u₀) u = 0 := by
  have : cut u₁ u₀ =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with y hy
    exact cut_eq_zero_left (mem_Iio.1 hy).le
  rw [this.deriv_eq, deriv_const]

/-- The horizon part of the data of the late packet on `v = v₁`. -/
def horizonData (V : ℝ → ℝ) (c : ℝ → ℂ) (u₁ v₁ u₀ u : ℝ) : ℂ :=
  cut u₁ u₀ u * outPacket V c u₀ u v₁

theorem outPacket_hasDerivAt (hV : ShortRange V) (hc : IsPacket c) (u₀ u v : ℝ) :
    HasDerivAt (fun u => outPacket V c u₀ u v) (outPacketDu V c u₀ u v) u :=
  (isModeSolution_outPacket hV hc (v - 1) u₀).du u v (by linarith)

theorem outPacketDu_continuous (hV : ShortRange V) (hc : IsPacket c) (u₀ v : ℝ) :
    Continuous (fun u => outPacketDu V c u₀ u v) := by
  have h := (isModeSolution_outPacket hV hc (v - 1) u₀).contp
  exact h.comp_continuous (f := fun u : ℝ => (u, v)) (by fun_prop) fun u => by simp

theorem outPacket_continuous (hV : ShortRange V) (hc : IsPacket c) (u₀ v : ℝ) :
    Continuous (fun u => outPacket V c u₀ u v) :=
  continuous_iff_continuousAt.2 fun u => (outPacket_hasDerivAt hV hc u₀ u v).continuousAt

theorem horizonData_hasDerivAt (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ u₀ u : ℝ) :
    HasDerivAt (horizonData V c u₁ v₁ u₀)
      (((deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁
        + cut u₁ u₀ u * outPacketDu V c u₀ u v₁) u := by
  have h1 : HasDerivAt (fun u => ((cut u₁ u₀ u : ℝ) : ℂ)) ((deriv (cut u₁ u₀) u : ℝ) : ℂ) u :=
    ((cut_contDiff u₁ u₀).differentiable one_ne_zero u).hasDerivAt.ofReal_comp
  exact h1.mul (outPacket_hasDerivAt hV hc u₀ u v₁)

theorem horizonData_contDiff (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ u₀ : ℝ) :
    ContDiff ℝ 1 (horizonData V c u₁ v₁ u₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u => (horizonData_hasDerivAt hV hc u₁ v₁ u₀ u).differentiableAt, ?_⟩
  rw [show deriv (horizonData V c u₁ v₁ u₀) = _ from
    funext fun u => (horizonData_hasDerivAt hV hc u₁ v₁ u₀ u).deriv]
  have h1 := (cut_contDiff u₁ u₀).continuous_deriv le_rfl
  have h2 := (cut_contDiff u₁ u₀).continuous
  have h3 := outPacket_continuous hV hc u₀ v₁
  have h4 := outPacketDu_continuous hV hc u₀ v₁
  fun_prop

theorem horizonData_compact (u₁ v₁ u₀ : ℝ) :
    HasCompactSupport (horizonData V c u₁ v₁ u₀) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := u₁) (b := 2 * u₀)) fun u hu => ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  rcases hu with h | h
  · rw [horizonData, cut_eq_zero_left h.le]; simp
  · rw [horizonData, cut_eq_zero_right h.le]; simp

theorem horizonData_zero {u₁ v₁ u₀ u : ℝ} (h : u ≤ u₁) : horizonData V c u₁ v₁ u₀ u = 0 := by
  rw [horizonData, cut_eq_zero_left h]; simp

/-! ### Families of nonnegative functions with integral tending to zero -/

/-- `f u₀` is integrable with integral tending to `0` as `u₀ → ∞`. -/
def Small (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ u₀, Integrable (f u₀)) ∧ Tendsto (fun u₀ => ∫ u, f u₀ u) atTop (𝓝 0)

theorem Small.add {f g : ℝ → ℝ → ℝ} (hf : Small f) (hg : Small g) :
    Small (fun u₀ u => f u₀ u + g u₀ u) := by
  refine ⟨fun u₀ => (hf.1 u₀).add (hg.1 u₀), ?_⟩
  have := hf.2.add hg.2
  rw [add_zero] at this
  exact this.congr fun u₀ => (integral_add (hf.1 u₀) (hg.1 u₀)).symm

theorem Small.const_mul {f : ℝ → ℝ → ℝ} (hf : Small f) (a : ℝ) :
    Small (fun u₀ u => a * f u₀ u) := by
  refine ⟨fun u₀ => (hf.1 u₀).const_mul a, ?_⟩
  have := hf.2.const_mul a
  rw [mul_zero] at this
  exact this.congr fun u₀ => (integral_const_mul _ _).symm

theorem Small.of_le {f : ℝ → ℝ → ℝ} (hf : Small f) {g : ℝ → ℝ → ℂ}
    (hm : ∀ u₀, AEStronglyMeasurable (g u₀)) (hle : ∀ u₀ u, ‖g u₀ u‖ ^ 2 ≤ f u₀ u) :
    Small (fun u₀ u => ‖g u₀ u‖ ^ 2) := by
  have hi : ∀ u₀, Integrable (fun u => ‖g u₀ u‖ ^ 2) := fun u₀ =>
    (hf.1 u₀).mono' ((hm u₀).norm.pow 2) (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle u₀ u)
  exact ⟨hi, squeeze_zero (fun u₀ => integral_nonneg fun u => by positivity)
    (fun u₀ => integral_mono (hi u₀) (hf.1 u₀) (hle u₀)) hf.2⟩

theorem small_of_set {f : ℝ → ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h : (∀ u₀, IntegrableOn (f u₀) s) ∧ Tendsto (fun u₀ => ∫ u in s, f u₀ u) atTop (𝓝 0)) :
    Small (fun u₀ => s.indicator (f u₀)) :=
  ⟨fun u₀ => (h.1 u₀).integrable_indicator hs, by simpa only [integral_indicator hs] using h.2⟩

theorem small_translate {f : ℝ → ℝ} (hf : Integrable f) (s : ℝ → Set ℝ)
    (hs : ∀ u₀, MeasurableSet (s u₀)) (h : ∀ x, ∀ᶠ u₀ in atTop, x + u₀ ∉ s u₀) :
    Small (fun u₀ => (s u₀).indicator (fun u => f (u - u₀))) := by
  refine ⟨fun u₀ => (hf.comp_sub_right u₀).indicator (hs u₀), ?_⟩
  have e : ∀ u₀, (∫ u, (s u₀).indicator (fun u => f (u - u₀)) u)
      = ∫ x, ((fun x => x + u₀) ⁻¹' s u₀).indicator f x := by
    intro u₀
    rw [← integral_sub_right_eq_self (fun x => ((fun x => x + u₀) ⁻¹' s u₀).indicator f x) u₀]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ s u₀ <;> simp [indicator, hu]
  simp only [e]
  rw [← integral_zero ℝ ℝ]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖) ?_ ?_ hf.norm ?_
  · exact Eventually.of_forall fun u₀ =>
      (hf.indicator ((measurable_add_const u₀) (hs u₀))).aestronglyMeasurable
  · exact Eventually.of_forall fun u₀ => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [h x] with u₀ hu
    exact (indicator_of_notMem (s := (fun x => x + u₀) ⁻¹' s u₀) hu f).symm

theorem small_left {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    Small (fun u₀ => (Iic a).indicator (fun u => f (u - u₀))) :=
  small_translate hf _ (fun _ => measurableSet_Iic) fun x => by
    filter_upwards [eventually_gt_atTop (a - x)] with u₀ h
    simp only [mem_Iic, not_le]; linarith

theorem small_right {f : ℝ → ℝ} (hf : Integrable f) :
    Small (fun u₀ => (Ioi (2 * u₀ - 1)).indicator (fun u => f (u - u₀))) :=
  small_translate hf _ (fun _ => measurableSet_Ioi) fun x => by
    filter_upwards [eventually_gt_atTop (x + 1)] with u₀ h
    simp only [mem_Ioi, not_lt]; linarith

theorem wp_sq_integrable {b : ℝ → ℂ} (hb : Continuous b) (hb' : HasCompactSupport b) :
    Integrable (fun s => ‖wp b s‖ ^ 2) :=
  ((wp_plancherel (hb.integrable_of_hasCompactSupport hb')
    (hb.memLp_of_hasCompactSupport hb')).1).integrable_norm_pow two_ne_zero

theorem small_const {b : ℝ → ℂ} (v₁ u₁ : ℝ) :
    Small (fun u₀ => (Icc u₁ (u₁ + 1)).indicator (fun _ => ‖wp b (v₁ - u₀)‖ ^ 2)) := by
  refine small_of_set measurableSet_Icc ⟨fun u₀ => by simp, ?_⟩
  have h : Tendsto (fun u₀ : ℝ => wp b (v₁ - u₀)) atTop (𝓝 0) :=
    (wp_tendsto_atBot b).comp (tendsto_atBot_add_const_left _ v₁ tendsto_neg_atTop_atBot)
  have h2 := (h.norm.pow 2)
  simpa using h2

theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

section
variable (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ : ℝ)
include hV hc

theorem transmitted_cont : Continuous (fun ω : ℝ => -(I * ω) * (c ω * transT V ω)) := by
  have := (hc.mul_transT hV).cont
  fun_prop

theorem transmitted_compact : HasCompactSupport (fun ω : ℝ => -(I * ω) * (c ω * transT V ω)) :=
  HasCompactSupport.mul_left (hc.mul_transT hV).compact

theorem horizonData_small : Small (fun u₀ u => ‖horizonData V c u₁ v₁ u₀ u
      - wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) := by
  have hT := hc.mul_transT hV
  have hi := wp_sq_integrable hT.cont hT.compact
  have s1 := small_of_set measurableSet_Ici (outPacket_near_horizon hV hc v₁ u₁)
  have B := (s1.const_mul 2).add (((small_left hi (u₁ + 1)).add (small_right hi)).const_mul 2)
  refine B.of_le (fun u₀ => ?_) fun u₀ u => ?_
  · exact ((horizonData_contDiff hV hc u₁ v₁ u₀).continuous.sub
      ((continuous_wp (hT.cont.integrable_of_hasCompactSupport hT.compact)).comp
        (continuous_sub_right u₀))).aestronglyMeasurable
  · set P := wp (fun ω => c ω * transT V ω) (u - u₀) with hP
    set H := outPacket V c u₀ u v₁ with hH
    have n1 : 0 ≤ (Ici u₁).indicator (fun u => ‖outPacket V c u₀ u v₁
      - wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u := indicator_nonneg (fun _ _ => by positivity) _
    have n2 : 0 ≤ (Iic (u₁ + 1)).indicator (fun u => ‖wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    have n3 : 0 ≤ (Ioi (2 * u₀ - 1)).indicator (fun u => ‖wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    obtain ⟨c0, c1⟩ := cut_mem u₁ u₀ u
    have hbad : (1 - cut u₁ u₀ u) ^ 2 * ‖P‖ ^ 2 ≤
        (Iic (u₁ + 1)).indicator (fun u => ‖wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u
        + (Ioi (2 * u₀ - 1)).indicator (fun u => ‖wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u := by
      have hle : (1 - cut u₁ u₀ u) ^ 2 * ‖P‖ ^ 2 ≤ ‖P‖ ^ 2 :=
        mul_le_of_le_one_left (by positivity) (by nlinarith)
      by_cases h1 : u ≤ u₁ + 1
      · rw [indicator_of_mem (s := Iic (u₁ + 1)) h1]; linarith
      · by_cases h2 : 2 * u₀ - 1 < u
        · rw [indicator_of_mem (s := Ioi (2 * u₀ - 1)) h2]; linarith
        · rw [cut_eq_one (not_le.1 h1).le (not_lt.1 h2)]; simp; linarith
    by_cases hu : u₁ ≤ u
    · have e : horizonData V c u₁ v₁ u₀ u - P = (cut u₁ u₀ u : ℂ) * (H - P)
          + ((-(1 - cut u₁ u₀ u) : ℝ) : ℂ) * P := by
        rw [horizonData]; push_cast; ring
      rw [e]
      refine (norm_add_sq_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, norm_neg,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      have h3 : cut u₁ u₀ u ^ 2 * ‖H - P‖ ^ 2 ≤ (Ici u₁).indicator (fun u => ‖outPacket V c u₀ u v₁
          - wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u := by
        rw [indicator_of_mem (s := Ici u₁) hu]
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      linarith
    · have h0 := cut_eq_zero_left (u₀ := u₀) (not_le.1 hu).le
      rw [horizonData, h0]
      rw [h0] at hbad
      have : ‖((0 : ℝ) : ℂ) * outPacket V c u₀ u v₁ - P‖ ^ 2 = ‖P‖ ^ 2 := by simp
      rw [this]
      simp only [sub_zero, one_pow, one_mul] at hbad
      linarith [sq_nonneg ‖P‖]

end

/-- The horizon data converge in `H¹` to the transmitted packet. -/
theorem horizonData_tendsto (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ : ℝ) :
    Tendsto (fun u₀ => ∫ u, ‖horizonData V c u₁ v₁ u₀ u
      - wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) atTop (𝓝 0) :=
  (horizonData_small hV hc u₁ v₁).2

theorem bad_le (u₁ u₀ u : ℝ) {f : ℝ → ℝ} (hf : 0 ≤ f u) : (1 - cut u₁ u₀ u) ^ 2 * f u ≤
    (Iic (u₁ + 1)).indicator f u + (Ioi (2 * u₀ - 1)).indicator f u := by
  have n2 : 0 ≤ (Iic (u₁ + 1)).indicator f u := by
    by_cases h : u ∈ Iic (u₁ + 1) <;> simp [indicator, h, hf]
  have n3 : 0 ≤ (Ioi (2 * u₀ - 1)).indicator f u := by
    by_cases h : u ∈ Ioi (2 * u₀ - 1) <;> simp [indicator, h, hf]
  obtain ⟨c0, c1⟩ := cut_mem u₁ u₀ u
  have hle : (1 - cut u₁ u₀ u) ^ 2 * f u ≤ f u := mul_le_of_le_one_left hf (by nlinarith)
  by_cases h1 : u ≤ u₁ + 1
  · rw [indicator_of_mem (s := Iic (u₁ + 1)) h1]; linarith
  · by_cases h2 : 2 * u₀ - 1 < u
    · rw [indicator_of_mem (s := Ioi (2 * u₀ - 1)) h2]; linarith
    · rw [cut_eq_one (not_le.1 h1).le (not_lt.1 h2)]; simp only [sub_self]; nlinarith

theorem bad_deriv_le {C : ℝ} (hC : ∀ u₁ u₀ u, |deriv (cut u₁ u₀) u| ≤ C)
    (u₁ u₀ u : ℝ) {f : ℝ → ℝ} (hf : 0 ≤ f u) : (deriv (cut u₁ u₀) u) ^ 2 * f u ≤
    C ^ 2 * ((Icc u₁ (u₁ + 1)).indicator f u
      + (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator f) u) := by
  have n2 : 0 ≤ (Icc u₁ (u₁ + 1)).indicator f u := by
    by_cases h : u ∈ Icc u₁ (u₁ + 1) <;> simp [indicator, h, hf]
  have n3 : 0 ≤ (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator f) u := by
    by_cases h : u ∈ Ioi (2 * u₀ - 1) <;> by_cases h' : u ∈ Ici u₁ <;> simp [indicator, h, h', hf]
  have hle : (deriv (cut u₁ u₀) u) ^ 2 * f u ≤ C ^ 2 * f u := by
    refine mul_le_mul_of_nonneg_right ?_ hf
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _ _) 2
  have hR : 0 ≤ C ^ 2 * ((Icc u₁ (u₁ + 1)).indicator f u
      + (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator f) u) := by positivity
  by_cases h0 : u₁ ≤ u
  · by_cases h1 : u ≤ u₁ + 1
    · refine hle.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
      rw [indicator_of_mem (s := Icc u₁ (u₁ + 1)) ⟨h0, h1⟩]; linarith
    · by_cases h2 : 2 * u₀ - 1 < u
      · refine hle.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg C))
        rw [indicator_of_mem (s := Ici u₁) h0, indicator_of_mem (s := Ioi (2 * u₀ - 1)) h2] at *
        linarith
      · by_cases h3 : u < 2 * u₀ - 1
        · rw [cut_deriv_eq_zero (not_le.1 h1) h3]; simpa using hR
        · have h4 : u = 2 * u₀ - 1 := le_antisymm (not_lt.1 h2) (not_lt.1 h3)
          have h5 : deriv (cut u₁ u₀) u = 0 := by
            have hm : IsLocalMax (cut u₁ u₀) u := by
              refine Eventually.of_forall fun y => ?_
              rw [cut_eq_one (not_le.1 h1).le h4.le]; exact (cut_mem _ _ _).2
            exact hm.deriv_eq_zero
          rw [h5]; simpa using hR
  · rw [cut_deriv_eq_zero_left (not_le.1 h0)]; simpa using hR

section
variable (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ : ℝ)
include hV hc

/-- The packet itself is square integrable, uniformly small, on the transition regions. -/
theorem transition_small : Small (fun u₀ u =>
    (Icc u₁ (u₁ + 1)).indicator (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2) u
      + (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator
        (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2)) u) := by
  have hT := hc.mul_transT hV
  have hi := wp_sq_integrable hT.cont hT.compact
  have s1 := small_of_set measurableSet_Ici (outPacket_near_horizon hV hc v₁ u₁)
  have s2 := small_of_set measurableSet_Iic (outPacket_far hV hc v₁ (u₁ + 1))
  have B := ((s2.add (small_const (b := fun ω => c ω * reflR V ω) v₁ u₁)).const_mul 2).add
    ((s1.add (small_right hi)).const_mul 2)
  have hm : ∀ u₀, Measurable (fun u =>
      (Icc u₁ (u₁ + 1)).indicator (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2) u
      + (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator
        (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2)) u) := fun u₀ => by
    have h := ((outPacket_continuous hV hc u₀ v₁).norm.pow 2).measurable
    exact (h.indicator measurableSet_Icc).add
      ((h.indicator measurableSet_Ioi).indicator measurableSet_Ici)
  have h0 : ∀ u₀ u, 0 ≤ (Icc u₁ (u₁ + 1)).indicator (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2) u
      + (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator
        (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2)) u := fun u₀ u =>
    add_nonneg (indicator_nonneg (fun _ _ => by positivity) _)
      (indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => by positivity) _) _)
  have key := B.of_le (g := fun u₀ u => ((Real.sqrt
      ((Icc u₁ (u₁ + 1)).indicator (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2) u
      + (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator
        (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2)) u) : ℝ) : ℂ))
    (fun u₀ => (Complex.measurable_ofReal.comp (hm u₀).sqrt).aestronglyMeasurable) ?_
  · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h0 _ _)] using key
  intro u₀ u
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h0 _ _)]
  refine add_le_add ?_ ?_
  · by_cases h : u ∈ Icc u₁ (u₁ + 1)
    · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem (s := Iic (u₁ + 1)) h.2,
        mul_add]
      have := norm_add_sq_le (outPacket V c u₀ u v₁
        - wp (fun ω => c ω * reflR V ω) (v₁ - u₀)) (wp (fun ω => c ω * reflR V ω) (v₁ - u₀))
      rwa [sub_add_cancel] at this
    · rw [indicator_of_notMem h, indicator_of_notMem h]
      have : 0 ≤ (Iic (u₁ + 1)).indicator (fun u => ‖outPacket V c u₀ u v₁
        - wp (fun ω => c ω * reflR V ω) (v₁ - u₀)‖ ^ 2) u :=
        indicator_nonneg (fun _ _ => by positivity) _
      linarith
  · have n1 : 0 ≤ (Ici u₁).indicator (fun u => ‖outPacket V c u₀ u v₁
        - wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    have n2 : 0 ≤ (Ioi (2 * u₀ - 1)).indicator
        (fun u => ‖wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    by_cases h : u ∈ Ici u₁
    · by_cases h' : u ∈ Ioi (2 * u₀ - 1)
      · rw [indicator_of_mem h, indicator_of_mem h', indicator_of_mem h, indicator_of_mem h',
          mul_add]
        have := norm_add_sq_le (outPacket V c u₀ u v₁
          - wp (fun ω => c ω * transT V ω) (u - u₀)) (wp (fun ω => c ω * transT V ω) (u - u₀))
        rwa [sub_add_cancel] at this
      · rw [indicator_of_mem h, indicator_of_notMem h']; linarith
    · rw [indicator_of_notMem h]; linarith

theorem horizonData_deriv_small : Small (fun u₀ u => ‖deriv (horizonData V c u₁ v₁ u₀) u
      - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) := by
  have hTc := transmitted_cont hV hc
  have hTs := transmitted_compact hV hc
  have hi := wp_sq_integrable hTc hTs
  obtain ⟨C, hC0, hC⟩ := cut_deriv_bound
  have s1 := small_of_set measurableSet_Ici (outPacketDu_near_horizon hV hc v₁ u₁)
  have B := ((s1.const_mul 4).add
    (((small_left hi (u₁ + 1)).add (small_right hi)).const_mul 4)).add
      ((transition_small hV hc u₁ v₁).const_mul (2 * C ^ 2))
  refine B.of_le (fun u₀ => ?_) fun u₀ u => ?_
  · exact (((horizonData_contDiff hV hc u₁ v₁ u₀).continuous_deriv le_rfl).sub
      ((continuous_wp (hTc.integrable_of_hasCompactSupport hTs)).comp
        (continuous_sub_right u₀))).aestronglyMeasurable
  · rw [(horizonData_hasDerivAt hV hc u₁ v₁ u₀ u).deriv]
    have b1 := bad_le u₁ u₀ u
      (f := fun u => ‖wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) (by positivity)
    have b2 := bad_deriv_le hC u₁ u₀ u (f := fun u => ‖outPacket V c u₀ u v₁‖ ^ 2) (by positivity)
    set P := wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀) with hP
    have b3 : cut u₁ u₀ u ^ 2 * ‖outPacketDu V c u₀ u v₁ - P‖ ^ 2 ≤
        (Ici u₁).indicator (fun u => ‖outPacketDu V c u₀ u v₁
          - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) u := by
      by_cases hu : u ∈ Ici u₁
      · rw [indicator_of_mem hu]
        obtain ⟨c0, c1⟩ := cut_mem u₁ u₀ u
        exact mul_le_of_le_one_left (by positivity) (by nlinarith)
      · rw [indicator_of_notMem hu, cut_eq_zero_left (not_le.1 hu).le]; simp
    have e : ((deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁
        + cut u₁ u₀ u * outPacketDu V c u₀ u v₁ - P
        = ((cut u₁ u₀ u : ℂ) * (outPacketDu V c u₀ u v₁ - P)
          + ((-(1 - cut u₁ u₀ u) : ℝ) : ℂ) * P)
          + ((deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁ := by
      push_cast; ring
    rw [e]
    have t1 := norm_add_sq_le ((cut u₁ u₀ u : ℂ) * (outPacketDu V c u₀ u v₁ - P)
          + ((-(1 - cut u₁ u₀ u) : ℝ) : ℂ) * P)
          (((deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁)
    have t2 := norm_add_sq_le ((cut u₁ u₀ u : ℂ) * (outPacketDu V c u₀ u v₁ - P))
          (((-(1 - cut u₁ u₀ u) : ℝ) : ℂ) * P)
    simp only [norm_mul, Complex.norm_real, mul_pow, norm_neg, Real.norm_eq_abs, sq_abs]
      at t1 t2 b1 b2 b3 ⊢
    linarith

/-- What is left on `v = v₁`. -/
theorem farData_small : Small (fun u₀ u => ‖outPacket V c u₀ u v₁ - horizonData V c u₁ v₁ u₀ u
      - (Iic u₁).indicator (fun _ => wp (fun ω => c ω * reflR V ω) (v₁ - u₀)) u‖ ^ 2) := by
  have s2 := small_of_set measurableSet_Iic (outPacket_far hV hc v₁ (u₁ + 1))
  have B := s2.add (transition_small hV hc u₁ v₁)
  refine B.of_le (fun u₀ => ?_) fun u₀ u => ?_
  · exact (((outPacket_continuous hV hc u₀ v₁).sub
      (horizonData_contDiff hV hc u₁ v₁ u₀).continuous).measurable.sub
      (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable
  · have n1 : 0 ≤ (Iic (u₁ + 1)).indicator (fun u => ‖outPacket V c u₀ u v₁
        - wp (fun ω => c ω * reflR V ω) (v₁ - u₀)‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    have n2 : 0 ≤ (Icc u₁ (u₁ + 1)).indicator (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    have n3 : 0 ≤ (Ici u₁).indicator ((Ioi (2 * u₀ - 1)).indicator
        (fun u => ‖outPacket V c u₀ u v₁‖ ^ 2)) u :=
      indicator_nonneg (fun _ _ => indicator_nonneg (fun _ _ => by positivity) _) _
    by_cases hu : u ≤ u₁
    · rw [horizonData_zero hu, indicator_of_mem (s := Iic u₁) hu, sub_zero]
      rw [indicator_of_mem (s := Iic (u₁ + 1)) (by simp only [mem_Iic]; linarith)]
      linarith
    · have hu' := not_le.1 hu
      rw [indicator_of_notMem (s := Iic u₁) (by simpa using hu'), sub_zero, horizonData]
      have e : outPacket V c u₀ u v₁ - cut u₁ u₀ u * outPacket V c u₀ u v₁
          = ((1 - cut u₁ u₀ u : ℝ) : ℂ) * outPacket V c u₀ u v₁ := by push_cast; ring
      rw [e, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      obtain ⟨c0, c1⟩ := cut_mem u₁ u₀ u
      have hle : (1 - cut u₁ u₀ u) ^ 2 * ‖outPacket V c u₀ u v₁‖ ^ 2 ≤ ‖outPacket V c u₀ u v₁‖ ^ 2 :=
        mul_le_of_le_one_left (by positivity) (by nlinarith)
      by_cases h1 : u ≤ u₁ + 1
      · rw [indicator_of_mem (s := Icc u₁ (u₁ + 1)) ⟨hu'.le, h1⟩]; linarith
      · by_cases h2 : 2 * u₀ - 1 < u
        · rw [indicator_of_mem (s := Ici u₁) hu'.le,
            indicator_of_mem (s := Ioi (2 * u₀ - 1)) h2] at *
          linarith
        · rw [cut_eq_one (not_le.1 h1).le (not_lt.1 h2)]; simp only [sub_self]
          norm_num; linarith

theorem farData_deriv_small : Small (fun u₀ u =>
      ‖deriv (fun s => outPacket V c u₀ s v₁ - horizonData V c u₁ v₁ u₀ s) u‖ ^ 2) := by
  have hTc := transmitted_cont hV hc
  have hTs := transmitted_compact hV hc
  have hi := wp_sq_integrable hTc hTs
  obtain ⟨C, hC0, hC⟩ := cut_deriv_bound
  have s1 := small_of_set measurableSet_Ici (outPacketDu_near_horizon hV hc v₁ u₁)
  have s2 := small_of_set measurableSet_Iic (outPacketDu_far hV hc v₁ (u₁ + 1))
  have B := (s2.const_mul 2).add (((s1.add (small_right hi)).const_mul 4).add
      ((transition_small hV hc u₁ v₁).const_mul (2 * C ^ 2)))
  have hd : ∀ u₀ u, HasDerivAt (fun s => outPacket V c u₀ s v₁ - horizonData V c u₁ v₁ u₀ s)
      (outPacketDu V c u₀ u v₁ - (((deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁
        + cut u₁ u₀ u * outPacketDu V c u₀ u v₁)) u := fun u₀ u =>
    (outPacket_hasDerivAt hV hc u₀ u v₁).sub (horizonData_hasDerivAt hV hc u₁ v₁ u₀ u)
  refine B.of_le (fun u₀ => ?_) fun u₀ u => ?_
  · exact (measurable_deriv _).aestronglyMeasurable
  · rw [(hd u₀ u).deriv]
    have b2 := bad_deriv_le hC u₁ u₀ u (f := fun u => ‖outPacket V c u₀ u v₁‖ ^ 2) (by positivity)
    have b1 := bad_le u₁ u₀ u (f := fun u => ‖outPacketDu V c u₀ u v₁‖ ^ 2) (by positivity)
    have n1 : 0 ≤ (Ici u₁).indicator (fun u => ‖outPacketDu V c u₀ u v₁
        - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    have n2 : 0 ≤ (Ioi (2 * u₀ - 1)).indicator
        (fun u => ‖wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) u :=
      indicator_nonneg (fun _ _ => by positivity) _
    have b3 : (1 - cut u₁ u₀ u) ^ 2 * ‖outPacketDu V c u₀ u v₁‖ ^ 2 ≤
        (Iic (u₁ + 1)).indicator (fun u => ‖outPacketDu V c u₀ u v₁‖ ^ 2) u
        + 2 * ((Ici u₁).indicator (fun u => ‖outPacketDu V c u₀ u v₁
          - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) u
          + (Ioi (2 * u₀ - 1)).indicator
            (fun u => ‖wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) u) := by
      obtain ⟨c0, c1⟩ := cut_mem u₁ u₀ u
      have hle : (1 - cut u₁ u₀ u) ^ 2 * ‖outPacketDu V c u₀ u v₁‖ ^ 2
          ≤ ‖outPacketDu V c u₀ u v₁‖ ^ 2 :=
        mul_le_of_le_one_left (by positivity) (by nlinarith)
      by_cases h1 : u ≤ u₁ + 1
      · rw [indicator_of_mem (s := Iic (u₁ + 1)) h1]; linarith
      · have h1' := not_le.1 h1
        rw [indicator_of_notMem (s := Iic (u₁ + 1)) (by simpa using h1')]
        by_cases h2 : 2 * u₀ - 1 < u
        · rw [indicator_of_mem (s := Ici u₁) (show u₁ ≤ u by linarith),
            indicator_of_mem (s := Ioi (2 * u₀ - 1)) h2]
          have := norm_add_sq_le (outPacketDu V c u₀ u v₁
            - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀))
            (wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀))
          rw [sub_add_cancel] at this
          linarith
        · rw [cut_eq_one h1'.le (not_lt.1 h2)]; simp only [sub_self]
          have z : (0 : ℝ) ^ 2 * ‖outPacketDu V c u₀ u v₁‖ ^ 2 = 0 := by simp
          linarith
    have e : outPacketDu V c u₀ u v₁ - (((deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁
        + cut u₁ u₀ u * outPacketDu V c u₀ u v₁)
        = ((1 - cut u₁ u₀ u : ℝ) : ℂ) * outPacketDu V c u₀ u v₁
          + ((-deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁ := by push_cast; ring
    rw [e]
    have t1 := norm_add_sq_le (((1 - cut u₁ u₀ u : ℝ) : ℂ) * outPacketDu V c u₀ u v₁)
          (((-deriv (cut u₁ u₀) u : ℝ) : ℂ) * outPacket V c u₀ u v₁)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, norm_neg,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at t1
    linarith

end

theorem horizonData_deriv_tendsto (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ : ℝ) :
    Tendsto (fun u₀ => ∫ u, ‖deriv (horizonData V c u₁ v₁ u₀) u
      - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) atTop (𝓝 0) :=
  (horizonData_deriv_small hV hc u₁ v₁).2

/-- What is left of the data on `v = v₁` tends to zero in `H¹`, apart from the corner value. -/
theorem farData_tendsto (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ : ℝ) :
    (∀ u₀, Integrable (fun u => ‖outPacket V c u₀ u v₁ - horizonData V c u₁ v₁ u₀ u
      - (Iic u₁).indicator (fun _ => wp (fun ω => c ω * reflR V ω) (v₁ - u₀)) u‖ ^ 2)) ∧
    Tendsto (fun u₀ => ∫ u, ‖outPacket V c u₀ u v₁ - horizonData V c u₁ v₁ u₀ u
      - (Iic u₁).indicator (fun _ => wp (fun ω => c ω * reflR V ω) (v₁ - u₀)) u‖ ^ 2)
      atTop (𝓝 0) :=
  farData_small hV hc u₁ v₁

theorem farData_deriv_tendsto (hV : ShortRange V) (hc : IsPacket c) (u₁ v₁ : ℝ) :
    (∀ u₀, Integrable (fun u =>
      ‖deriv (fun s => outPacket V c u₀ s v₁ - horizonData V c u₁ v₁ u₀ s) u‖ ^ 2)) ∧
    Tendsto (fun u₀ => ∫ u,
      ‖deriv (fun s => outPacket V c u₀ s v₁ - horizonData V c u₁ v₁ u₀ s) u‖ ^ 2)
      atTop (𝓝 0) :=
  farData_deriv_small hV hc u₁ v₁

end Hawking
