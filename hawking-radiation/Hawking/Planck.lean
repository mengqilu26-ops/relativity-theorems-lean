import Hawking.WP

/-! # The Planck factor from the logarithmic short-distance singularity -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

/-- Mittag-Leffler expansion of `coth`, in the form needed here. -/
theorem planckWeight_series {κ ω : ℝ} (hκ : 0 < κ) (hω : ω ≠ 0) :
    HasSum (fun n : ℕ => ω ^ 2 / ((n + 1) ^ 2 * κ ^ 2 + ω ^ 2))
      (Real.pi / (2 * κ) * (2 * planckWeight κ ω + ω - κ / Real.pi)) := by
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set x : ℂ := I * (ω / κ : ℝ) with hx
  have hxim : x.im ≠ 0 := by
    simp only [hx, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    simpa using ⟨hω, hκ.ne'⟩
  have hx0 : x ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    apply hxim; rw [← hn]; simp
  have hs := (summable_cotTerm hx0).hasSum
  have hs2 : HasSum (fun n : ℕ => cotTerm x n) (Real.pi * cot (Real.pi * x) - 1 / x) := by
    rw [cot_series_rep' hx0]; exact hs
  have hs3 := hs2.mul_left (I * ω / (2 * κ))
  rw [← Complex.hasSum_ofReal]
  convert hs3 using 1
  · ext n
    rw [cotTerm_identity hx0]
    have h1 : ((n:ℂ) + 1) ^ 2 * κ ^ 2 + ω ^ 2 ≠ 0 := by
      have : (0:ℝ) < ((n:ℝ) + 1) ^ 2 * κ ^ 2 + ω ^ 2 := by positivity
      exact_mod_cast this.ne'
    have h2 : (x + (n + 1)) * (x - (n + 1)) = -(((n:ℂ) + 1) ^ 2 * κ ^ 2 + ω ^ 2) / κ ^ 2 := by
      rw [hx]; push_cast; field_simp; ring_nf; simp only [I_sq]; ring
    rw [h2, hx]; push_cast; field_simp
    ring_nf; simp only [I_sq]; ring
  · rw [Complex.cot_pi_eq_exp_ratio]
    have h3 : cexp (2 * Real.pi * I * x) = ((Real.exp (2 * Real.pi * ω / κ))⁻¹ : ℝ) := by
      rw [← Real.exp_neg, ofReal_exp, hx]; congr 1; push_cast; ring_nf; simp only [I_sq]; ring
    have h4 : Real.exp (2 * Real.pi * ω / κ) ≠ 1 := by
      rw [Ne, Real.exp_eq_one_iff]
      have := Real.pi_pos
      positivity
    rw [h3, planckWeight, hx]
    set E := Real.exp (2 * Real.pi * ω / κ) with hE
    have hE0 : (E:ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have h5 : (E:ℂ) - 1 ≠ 0 := by
      intro h; apply h4; exact_mod_cast sub_eq_zero.mp h
    have h6 : 1 - (E:ℂ)⁻¹ ≠ 0 := by
      intro h; apply h5; field_simp at h; simpa using h
    push_cast
    have h7 : (((E:ℂ)⁻¹ + 1) / (I * (1 - (E:ℂ)⁻¹))) = (1 + E) / (I * (E - 1)) := by
      field_simp
    rw [h7]
    field_simp
    ring_nf

theorem planckWeight_nonneg {κ : ℝ} (hκ : 0 < κ) (ω : ℝ) : 0 ≤ planckWeight κ ω := by
  unfold planckWeight
  have hp := Real.pi_pos
  rcases le_total 0 ω with h | h
  · apply div_nonneg h
    have : 0 ≤ 2 * Real.pi * ω / κ := by positivity
    linarith [Real.one_le_exp this]
  · apply div_nonneg_of_nonpos h
    have : 2 * Real.pi * ω / κ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hκ.le
      nlinarith
    linarith [Real.exp_le_one_iff.mpr this]

theorem planckWeight_le {κ : ℝ} (hκ : 0 < κ) (ω : ℝ) :
    planckWeight κ ω ≤ |ω| + κ / (2 * Real.pi) := by
  unfold planckWeight
  have hp := Real.pi_pos
  set y := 2 * Real.pi * ω / κ with hy
  have hω : ω = κ / (2 * Real.pi) * y := by rw [hy]; field_simp
  rcases lt_trichotomy ω 0 with h | h | h
  · have hy0 : y < 0 := by rw [hy]; apply div_neg_of_neg_of_pos _ hκ; nlinarith
    rw [abs_of_neg h]
    have h1 : Real.exp y < 1 := Real.exp_lt_one_iff.mpr hy0
    have h2 := Real.add_one_le_exp (-y)
    have h3 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
    have h4 := Real.exp_pos y
    rw [div_le_iff_of_neg (by linarith)]
    have h5 : (-ω + κ / (2 * Real.pi)) * (Real.exp y - 1) - ω =
      κ / (2 * Real.pi) * (Real.exp y * (1 - y) - 1) := by rw [hω]; ring
    have h6 : 0 < κ / (2 * Real.pi) := by positivity
    have h7 : Real.exp y * (1 - y) - 1 ≤ 0 := by nlinarith
    nlinarith
  · simp [h]; positivity
  · have hy0 : 0 < y := by positivity
    have h1 := Real.add_one_lt_exp hy0.ne'
    rw [div_le_iff₀ (by linarith), abs_of_pos h]
    have h6 : 0 < κ / (2 * Real.pi) := by positivity
    have h7 : κ / (2 * Real.pi) * y ≤ κ / (2 * Real.pi) * (Real.exp y - 1) := by
      apply mul_le_mul_of_nonneg_left _ h6.le; linarith
    have h8 : 0 ≤ ω * (Real.exp y - 1) := by apply mul_nonneg h.le; linarith
    linarith

theorem planck_expabs_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => Real.exp (-(a * |v|))) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  apply IntegrableOn.union
  · apply (integrableOn_exp_mul_Iic ha 0).congr_fun _ measurableSet_Iic
    intro v hv
    simp only [mem_Iic] at hv
    simp [abs_of_nonpos hv]
  · apply (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).congr_fun _ measurableSet_Ioi
    intro v hv
    simp only [mem_Ioi] at hv
    simp [abs_of_pos hv]

theorem planck_expabs_integral {a : ℝ} (ha : 0 < a) :
    ∫ v : ℝ, Real.exp (-(a * |v|)) = 2 / a := by
  rw [integral_comp_abs (f := fun v => Real.exp (-(a * v)))]
  have := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at this
  rw [this]; field_simp

/-- the Fourier transform of `e^{-a|v|}` -/
theorem planck_expabs_ft {a : ℝ} (ha : 0 < a) (ω : ℝ) :
    ∫ v : ℝ, cexp (-(I * ω * v)) * (Real.exp (-(a * |v|)) : ℂ) =
      ((2 * a / (a ^ 2 + ω ^ 2) : ℝ) : ℂ) := by
  have e1 : EqOn (fun v : ℝ => cexp (((a:ℂ) - I * ω) * v))
      (fun v : ℝ => cexp (-(I * ω * v)) * (Real.exp (-(a * |v|)) : ℂ)) (Iic 0) := by
    intro v hv
    simp only [mem_Iic] at hv
    simp only [abs_of_nonpos hv, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 : EqOn (fun v : ℝ => cexp ((-(a:ℂ) - I * ω) * v))
      (fun v : ℝ => cexp (-(I * ω * v)) * (Real.exp (-(a * |v|)) : ℂ)) (Ioi 0) := by
    intro v hv
    simp only [mem_Ioi] at hv
    simp only [abs_of_pos hv, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h1 : 0 < ((a:ℂ) - I * ω).re := by simpa using ha
  have h2 : (-(a:ℂ) - I * ω).re < 0 := by simpa using ha
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0)
    ((integrableOn_exp_mul_complex_Iic h1 0).congr_fun e1 measurableSet_Iic)
    ((integrableOn_exp_mul_complex_Ioi h2 0).congr_fun e2 measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e1, ← setIntegral_congr_fun measurableSet_Ioi e2,
    integral_exp_mul_complex_Iic h1, integral_exp_mul_complex_Ioi h2]
  have h3 : (a:ℂ) - I * ω ≠ 0 := by intro h; rw [h] at h1; simp at h1
  have h4 : -(a:ℂ) - I * ω ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have h5 : (a:ℂ) ^ 2 + ω ^ 2 ≠ 0 := by
    have : 0 < a ^ 2 + ω ^ 2 := by positivity
    exact_mod_cast this.ne'
  have h6 : (a:ℂ) ^ 2 + ω ^ 2 = -(((a:ℂ) - I * ω) * (-(a:ℂ) - I * ω)) := by
    ring_nf; simp only [I_sq]; ring
  push_cast
  rw [h6] at h5 ⊢
  simp only [mul_zero, Complex.exp_zero]
  field_simp
  ring

theorem planck_lorentz_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω : ℝ => a / Real.pi / (a ^ 2 + ω ^ 2)) := by
  have := (integrable_inv_one_add_mul_sq (b := a⁻¹) (by positivity)).const_mul (1 / (a * Real.pi))
  refine this.congr (Eventually.of_forall fun ω => ?_)
  have := Real.pi_pos
  simp only
  field_simp

/-- `e^{-a|y|}` as a superposition of plane waves -/
theorem planck_expabs_inversion {a : ℝ} (ha : 0 < a) (y : ℝ) :
    (Real.exp (-(a * |y|)) : ℂ) =
      ∫ ω : ℝ, ((a / Real.pi / (a ^ 2 + ω ^ 2) : ℝ) : ℂ) * cexp (I * ω * y) := by
  have hpi := Real.pi_pos
  set f : ℝ → ℂ := fun v => (Real.exp (-(a * |v|)) : ℂ) with hf
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hfi : Integrable f := (planck_expabs_integrable ha).ofReal
  have hF : FourierTransform.fourier f =
      fun w : ℝ => ((2 * Real.pi * (a / Real.pi / (a ^ 2 + (2 * Real.pi * w) ^ 2)) : ℝ) : ℂ) := by
    ext w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have := planck_expabs_ft ha (2 * Real.pi * w)
    rw [show 2 * Real.pi * (a / Real.pi / (a ^ 2 + (2 * Real.pi * w) ^ 2)) =
      2 * a / (a ^ 2 + (2 * Real.pi * w) ^ 2) by field_simp, ← this]
    apply integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [hf, smul_eq_mul]
    congr 2; push_cast; ring
  have hFi : Integrable (FourierTransform.fourier f) := by
    rw [hF]
    exact (((planck_lorentz_integrable ha).comp_mul_left' (R := 2 * Real.pi)
      (by positivity)).const_mul _).ofReal
  have key := congrFun (hfc.fourierInv_fourier_eq hfi hFi) y
  rw [Real.fourierInv_eq'] at key
  rw [show (Real.exp (-(a * |y|)) : ℂ) = f y from rfl, ← key, hF]
  have := Measure.integral_comp_mul_left
    (fun ω : ℝ => ((a / Real.pi / (a ^ 2 + ω ^ 2) : ℝ) : ℂ) * cexp (I * ω * y)) (2 * Real.pi)
  rw [abs_of_pos (by positivity), eq_comm, inv_smul_eq_iff₀ (by positivity)] at this
  rw [this, ← integral_smul]
  apply integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, real_smul]
  push_cast
  rw [show cexp (2 * Real.pi * (y * v) * I) = cexp (I * (2 * Real.pi * v) * y) by congr 1; ring]
  ring

/-- the kernel `g'(u) conj g'(u')` -/
def planckKer (g : ℝ → ℂ) (z : ℝ × ℝ) : ℂ := deriv g z.1 * starRingEnd ℂ (deriv g z.2)

theorem planckKer_continuous {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) : Continuous (planckKer g) := by
  have h : Continuous (deriv g) := h1.continuous_deriv le_rfl
  unfold planckKer
  exact (h.comp continuous_fst).mul (Complex.continuous_conj.comp (h.comp continuous_snd))

theorem planck_deriv_integrable {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) :
    Integrable (deriv g) :=
  (h1.continuous_deriv le_rfl).integrable_of_hasCompactSupport h2.deriv

theorem planck_conj_deriv_integrable {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) : Integrable (fun u => starRingEnd ℂ (deriv g u)) := by
  refine (planck_deriv_integrable h1 h2).norm.mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact (Complex.continuous_conj.comp (h1.continuous_deriv le_rfl)).aestronglyMeasurable
  · simp

theorem planckKer_integrable {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) :
    Integrable (planckKer g) :=
  (planck_deriv_integrable h1 h2).mul_prod (planck_conj_deriv_integrable h1 h2)

theorem planck_norm_ft_deriv {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g)
    (ω : ℝ) : ‖ft (deriv g) ω‖ ^ 2 = ω ^ 2 * ‖ft g ω‖ ^ 2 := by
  rw [ft_deriv h1 h2, norm_mul, mul_pow]; simp

theorem planckKer_plane {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) (ω : ℝ) :
    ∫ z : ℝ × ℝ, planckKer g z * cexp (I * ω * (z.1 - z.2 : ℝ)) =
      ((4 * Real.pi ^ 2 * (ω ^ 2 * ‖ft g ω‖ ^ 2) : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ z : ℝ × ℝ, planckKer g z * cexp (I * ω * (z.1 - z.2 : ℝ)) =
      (deriv g z.1 * cexp (I * ω * z.1)) *
        (starRingEnd ℂ (deriv g z.2 * cexp (I * ω * z.2))) := by
    intro z
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, conj_I, conj_ofReal, planckKer]
    rw [show I * (ω:ℂ) * (z.1 - z.2 : ℝ) = I * ω * z.1 + -I * ω * z.2 by push_cast; ring,
      Complex.exp_add]
    ring
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => deriv g u * cexp (I * ω * u))
    (fun u : ℝ => starRingEnd ℂ (deriv g u * cexp (I * ω * u))), integral_conj, mul_conj,
    ← planck_norm_ft_deriv h1 h2, normSq_eq_norm_sq]
  have : ∫ u : ℝ, deriv g u * cexp (I * ω * u) = 2 * Real.pi * ft (deriv g) ω := by
    unfold ft; field_simp
  have h3 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
  rw [this]
  congr 1
  rw [norm_mul, mul_pow, h3]
  ring

/-- the exponential kernel, as an integral over the plane -/
theorem planckKer_exp {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) :
    ∫ z : ℝ × ℝ, planckKer g z * (Real.exp (-(a * |z.1 - z.2|)) : ℂ) =
      ((4 * Real.pi * a * ∫ ω, ω ^ 2 / (a ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2 : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  simp_rw [planck_expabs_inversion ha, ← integral_const_mul]
  rw [integral_integral_swap]
  · have : ∀ ω : ℝ, ∫ z : ℝ × ℝ, planckKer g z * (((a / Real.pi / (a ^ 2 + ω ^ 2) : ℝ) : ℂ) *
        cexp (I * ω * (z.1 - z.2 : ℝ))) =
        ((4 * Real.pi * a * (ω ^ 2 / (a ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2) : ℝ) : ℂ) := by
      intro ω
      simp_rw [mul_left_comm (planckKer g _)]
      rw [integral_const_mul, planckKer_plane h1 h2, ← ofReal_mul]
      congr 1
      field_simp
    simp_rw [this]
    exact integral_ofReal
  · have hi := (planckKer_integrable h1 h2).mul_prod ((planck_lorentz_integrable ha).ofReal (𝕜 := ℂ))
    refine hi.norm.mono' ?_ (Eventually.of_forall fun z => ?_)
    · apply AEStronglyMeasurable.mul
      · exact ((planckKer_continuous h1).comp continuous_fst).aestronglyMeasurable
      · apply AEStronglyMeasurable.mul
        · apply Measurable.aestronglyMeasurable; fun_prop
        · apply Continuous.aestronglyMeasurable; fun_prop
    · simp only [Function.uncurry]
      rw [← mul_assoc, norm_mul]
      have : ‖cexp (I * z.2 * (z.1.1 - z.1.2 : ℝ))‖ = 1 := by
        rw [show I * (z.2:ℂ) * (z.1.1 - z.1.2 : ℝ) = ((z.2 * (z.1.1 - z.1.2) : ℝ) : ℂ) * I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [this, mul_one]
      rfl

theorem planckKer_mul_integrable {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    Integrable (fun z => planckKer g z * (φ z : ℂ)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (planckKer_continuous h1).mul (continuous_ofReal.comp hφ)
  · apply HasCompactSupport.mul_right
    have hc : IsCompact (tsupport (deriv g) ×ˢ tsupport (deriv g)) := h2.deriv.prod h2.deriv
    apply HasCompactSupport.intro hc
    intro z hz
    rw [mem_prod, not_and_or] at hz
    unfold planckKer
    rcases hz with hz | hz
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, map_zero, mul_zero]

theorem exp_kernel_form {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) :
    ∫ u, ∫ u', deriv g u * starRingEnd ℂ (deriv g u') * (Real.exp (-(a * |u - u'|)) : ℂ) =
      ((4 * Real.pi * a * ∫ ω, ω ^ 2 / (a ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [← planckKer_exp ha h1 h2, Measure.volume_eq_prod, integral_prod]
  · rfl
  · exact planckKer_mul_integrable h1 h2 (φ := fun z => Real.exp (-(a * |z.1 - z.2|)))
      (by fun_prop)

theorem planck_integral_deriv {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) :
    ∫ u, deriv g u = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable
    (fun u => ((h1.differentiable one_ne_zero) u).hasDerivAt)
    (planck_deriv_integrable h1 h2) (h1.continuous.integrable_of_hasCompactSupport h2)

theorem planckKer_left {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g)
    (φ : ℝ → ℝ) : ∫ z : ℝ × ℝ, planckKer g z * (φ z.1 : ℂ) = 0 := by
  have e : ∀ z : ℝ × ℝ, planckKer g z * (φ z.1 : ℂ) =
      (deriv g z.1 * φ z.1) * starRingEnd ℂ (deriv g z.2) := by
    intro z; unfold planckKer; ring
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => deriv g u * φ u)
    (fun u : ℝ => starRingEnd ℂ (deriv g u)), integral_conj, planck_integral_deriv h1 h2]
  simp

theorem planckKer_right {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g)
    (φ : ℝ → ℝ) : ∫ z : ℝ × ℝ, planckKer g z * (φ z.2 : ℂ) = 0 := by
  have e : ∀ z : ℝ × ℝ, planckKer g z * (φ z.2 : ℂ) =
      deriv g z.1 * (starRingEnd ℂ (deriv g z.2) * φ z.2) := by
    intro z; unfold planckKer; ring
  simp_rw [e]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun u : ℝ => deriv g u)
    (fun u : ℝ => starRingEnd ℂ (deriv g u) * φ u), planck_integral_deriv h1 h2]
  simp

theorem planck_ft_sq_integrable {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) :
    Integrable (fun ω => ‖ft g ω‖ ^ 2) := by
  have h := (ft_plancherel (h1.continuous.integrable_of_hasCompactSupport h2)
    (h1.continuous.memLp_of_hasCompactSupport h2)).1
  exact h.integrable_norm_pow (by norm_num)

theorem planck_lorentz_sq_integrable {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) (a : ℝ) :
    Integrable (fun ω => ω ^ 2 / (a ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2) := by
  refine (planck_ft_sq_integrable h1 h2).bdd_mul (c := 1) ?_ (Eventually.of_forall fun ω => ?_)
  · apply Measurable.aestronglyMeasurable; fun_prop
  · rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_one_of_le₀ _ (by positivity)
    nlinarith [sq_nonneg a]

theorem planck_quot_bounds {a y : ℝ} (ha : 0 < a) (hy : 0 ≤ y) :
    y / (1 + a * y) ≤ (1 - Real.exp (-(a * y))) / a ∧
      (1 - Real.exp (-(a * y))) / a ≤ y := by
  have h0 : 0 ≤ a * y := by positivity
  constructor
  · have h1 : Real.exp (-(a * y)) ≤ 1 / (1 + a * y) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      linarith [Real.add_one_le_exp (a * y)]
    rw [le_div_iff₀ ha]
    have h2 : y / (1 + a * y) * a = 1 - 1 / (1 + a * y) := by field_simp; ring
    linarith
  · rw [div_le_iff₀ ha]
    linarith [Real.add_one_le_exp (-(a * y))]

theorem planckKer_dist {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) :
    ∫ z : ℝ × ℝ, planckKer g z * ((|z.1 - z.2| : ℝ) : ℂ) =
      ((-(4 * Real.pi * ∫ ω, ‖ft g ω‖ ^ 2) : ℝ) : ℂ) := by
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ha
  have ha0 : ∀ n, 0 < a n := fun n => by rw [ha]; positivity
  have hal : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : ∀ n, ∫ z : ℝ × ℝ, planckKer g z *
      (((1 - Real.exp (-(a n * |z.1 - z.2|))) / a n : ℝ) : ℂ) =
      ((-(4 * Real.pi * ∫ ω, ω ^ 2 / (a n ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2) : ℝ) : ℂ) := by
    intro n
    have e : ∀ z : ℝ × ℝ, planckKer g z *
        (((1 - Real.exp (-(a n * |z.1 - z.2|))) / a n : ℝ) : ℂ) =
        ((a n)⁻¹ : ℂ) * (planckKer g z * ((1 : ℝ) : ℂ) -
          planckKer g z * (Real.exp (-(a n * |z.1 - z.2|)) : ℂ)) := by
      intro z; push_cast; ring
    simp_rw [e]
    rw [integral_const_mul, integral_sub, planckKer_left h1 h2 (fun _ => 1),
      planckKer_exp (ha0 n) h1 h2]
    · have : (a n : ℂ) ≠ 0 := by exact_mod_cast (ha0 n).ne'
      push_cast; field_simp; ring
    · exact planckKer_mul_integrable h1 h2 (φ := fun z => 1) (by fun_prop)
    · exact planckKer_mul_integrable h1 h2 (φ := fun z => Real.exp (-(a n * |z.1 - z.2|)))
        (by fun_prop)
  have L1 : Tendsto (fun n => ∫ z : ℝ × ℝ, planckKer g z *
      (((1 - Real.exp (-(a n * |z.1 - z.2|))) / a n : ℝ) : ℂ)) atTop
      (𝓝 (∫ z : ℝ × ℝ, planckKer g z * ((|z.1 - z.2| : ℝ) : ℂ))) := by
    apply tendsto_integral_of_dominated_convergence
      (fun z : ℝ × ℝ => ‖planckKer g z * ((|z.1 - z.2| : ℝ) : ℂ)‖)
    · intro n
      exact (planckKer_mul_integrable h1 h2
        (φ := fun z => (1 - Real.exp (-(a n * |z.1 - z.2|))) / a n) (by fun_prop)).1
    · exact (planckKer_mul_integrable h1 h2 (φ := fun z => |z.1 - z.2|) (by fun_prop)).norm
    · intro n
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      obtain ⟨b1, b2⟩ := planck_quot_bounds (ha0 n) (abs_nonneg (z.1 - z.2))
      have b0 : 0 ≤ |z.1 - z.2| / (1 + a n * |z.1 - z.2|) := by
        have := ha0 n; positivity
      rw [norm_real, norm_real, Real.norm_of_nonneg (b0.trans b1),
        Real.norm_of_nonneg (abs_nonneg _)]
      exact b2
    · refine Eventually.of_forall fun z => ?_
      apply Tendsto.const_mul
      apply (continuous_ofReal.tendsto _).comp
      have hl : Tendsto (fun n => |z.1 - z.2| / (1 + a n * |z.1 - z.2|)) atTop
          (𝓝 (|z.1 - z.2|)) := by
        have : Tendsto (fun n => |z.1 - z.2| / (1 + a n * |z.1 - z.2|)) atTop
          (𝓝 (|z.1 - z.2| / (1 + 0 * |z.1 - z.2|))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add (hal.mul_const _)) (by simp)
        simpa using this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun n => (planck_quot_bounds (ha0 n) (abs_nonneg _)).1)
        (fun n => (planck_quot_bounds (ha0 n) (abs_nonneg _)).2)
  have L2 : Tendsto (fun n => ∫ ω, ω ^ 2 / (a n ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2) atTop
      (𝓝 (∫ ω, ‖ft g ω‖ ^ 2)) := by
    apply tendsto_integral_of_dominated_convergence (fun ω => ‖ft g ω‖ ^ 2)
    · exact fun n => (planck_lorentz_sq_integrable h1 h2 (a n)).1
    · exact planck_ft_sq_integrable h1 h2
    · intro n
      refine Eventually.of_forall fun ω => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      apply mul_le_of_le_one_left (by positivity)
      apply div_le_one_of_le₀ _ (by positivity)
      nlinarith [sq_nonneg (a n)]
    · have : ∀ᵐ ω : ℝ, ω ≠ 0 := by simp [ae_iff]
      filter_upwards [this] with ω hω
      have : Tendsto (fun n => ω ^ 2 / (a n ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2) atTop
        (𝓝 (ω ^ 2 / (0 ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2)) :=
        (tendsto_const_nhds.div ((hal.pow 2).add_const _) (by positivity)).mul_const _
      convert this using 2
      field_simp
      simp
  refine tendsto_nhds_unique L1 ?_
  simp_rw [hval]
  exact (continuous_ofReal.tendsto _).comp ((L2.const_mul _).neg)

theorem planck_integrable_of_hasSum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℂ} {G : α → ℂ} (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ a, ‖F i a‖ ∂μ) (hG : AEStronglyMeasurable G μ)
    (h : ∀ᵐ a ∂μ, HasSum (fun i => F i a) (G a)) :
    Integrable G μ ∧ HasSum (fun i => ∫ a, F i a ∂μ) (∫ a, G a ∂μ) := by
  constructor
  · refine ⟨hG, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ a, ‖G a‖ₑ ∂μ ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [h] with a ha
          rw [← ha.tsum_eq]
          exact enorm_tsum_le_tsum_enorm
      _ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ := lintegral_tsum fun i => (hF i).1.enorm
      _ = ∑' i, ENNReal.ofReal (∫ a, ‖F i a‖ ∂μ) := by
          congr 1; ext i
          exact (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
      _ < ⊤ := hs.tsum_ofReal_lt_top
  · have h2 := hasSum_integral_of_summable_integral_norm hF hs
    rwa [integral_congr_ae (g := G) (h.mono fun a ha => ha.tsum_eq)] at h2

theorem planckKer_exp_norm {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) :
    ∃ C : ℝ, ∀ a : ℝ, 0 < a →
      ∫ z : ℝ × ℝ, ‖planckKer g z * (Real.exp (-(a * |z.1 - z.2|)) : ℂ)‖ ≤ C / a := by
  have hc := h1.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := h2.deriv.exists_bound_of_continuous hc
  have hi := (planck_deriv_integrable h1 h2).norm
  refine ⟨(∫ u, ‖deriv g u‖) * (M * 2), fun a ha => ?_⟩
  have hI := (planckKer_mul_integrable h1 h2 (φ := fun z => Real.exp (-(a * |z.1 - z.2|)))
      (by fun_prop)).norm
  rw [Measure.volume_eq_prod] at hI ⊢
  rw [integral_prod _ hI]
  have hb : ∀ u : ℝ, ∫ u' : ℝ, ‖planckKer g (u, u') * (Real.exp (-(a * |u - u'|)) : ℂ)‖ ≤
      ‖deriv g u‖ * (M * (2 / a)) := by
    intro u
    have e1 : ∫ u' : ℝ, ‖deriv g u‖ * (M * Real.exp (-(a * |u - u'|))) =
        ‖deriv g u‖ * (M * (2 / a)) := by
      rw [integral_const_mul, integral_const_mul,
        integral_sub_left_eq_self (fun v => Real.exp (-(a * |v|))) volume u,
        planck_expabs_integral ha]
    rw [← e1]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun u' => norm_nonneg _
    · exact ((((planck_expabs_integrable ha).comp_sub_left u)).const_mul _).const_mul _
    · refine Eventually.of_forall fun u' => ?_
      simp only [planckKer, norm_mul, RCLike.norm_conj, norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [mul_assoc]
      gcongr
      exact hM u'
  calc _ ≤ ∫ u, ‖deriv g u‖ * (M * (2 / a)) :=
        integral_mono hI.integral_prod_left (hi.mul_const _) hb
    _ = _ := by rw [integral_mul_const]; ring

theorem planck_log_identity_lt {κ : ℝ} (hκ : 0 < κ) {u u' : ℝ} (h : u < u') :
    HasSum (fun n : ℕ => Real.exp (-((n + 1) * κ * |u - u'|)) / (n + 1))
      (-Real.log |kruskalU κ u - kruskalU κ u'| - κ / 2 * u - κ / 2 * u' + κ / 2 * |u - u'|) := by
  have h0 : 0 < κ * |u - u'| := mul_pos hκ (abs_pos.mpr (sub_ne_zero.mpr h.ne))
  set q := Real.exp (-(κ * |u - u'|)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by rw [hq]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := q) (by rw [abs_of_pos hq0]; exact hq1)
  convert hs using 1
  · ext n
    rw [hq, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  · have e : |kruskalU κ u - kruskalU κ u'| = Real.exp (-(κ * u)) * (1 - q) := by
      unfold kruskalU
      have h3 : Real.exp (-(κ * u')) = Real.exp (-(κ * u)) * q := by
        rw [hq, ← Real.exp_add, abs_of_neg (by linarith)]; congr 1; ring
      rw [h3, show -Real.exp (-(κ * u)) - -(Real.exp (-(κ * u)) * q) =
        -(Real.exp (-(κ * u)) * (1 - q)) by ring, abs_neg, abs_of_pos]
      exact mul_pos (Real.exp_pos _) (by linarith)
    rw [e, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp,
      abs_of_neg (by linarith)]
    ring

theorem planck_log_identity {κ : ℝ} (hκ : 0 < κ) {u u' : ℝ} (h : u ≠ u') :
    HasSum (fun n : ℕ => Real.exp (-((n + 1) * κ * |u - u'|)) / (n + 1))
      (-Real.log |kruskalU κ u - kruskalU κ u'| - κ / 2 * u - κ / 2 * u' + κ / 2 * |u - u'|) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact planck_log_identity_lt hκ h
  · have := planck_log_identity_lt hκ h
    rw [abs_sub_comm u' u, abs_sub_comm (kruskalU κ u')] at this
    convert this using 1; ring

theorem planck_ae_ne : ∀ᵐ z : ℝ × ℝ, z.1 ≠ z.2 := by
  rw [ae_iff, Measure.volume_eq_prod, Measure.measure_prod_null]
  · refine Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {a : ℝ × ℝ | ¬a.1 ≠ a.2} = {x} := by
      ext y; simp [eq_comm]
    simp only [this]; simp
  · simp only [ne_eq, not_not]
    exact measurableSet_eq_fun measurable_fst measurable_snd

/-- The sum over the exponentials. -/
theorem planck_log_sum {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) :
    Integrable (fun z : ℝ × ℝ => planckKer g z *
      ((-Real.log |kruskalU κ z.1 - kruskalU κ z.2| - κ / 2 * z.1 - κ / 2 * z.2 +
        κ / 2 * |z.1 - z.2| : ℝ) : ℂ)) ∧
    HasSum (fun n : ℕ => ∫ z : ℝ × ℝ, planckKer g z *
        ((Real.exp (-((n + 1) * κ * |z.1 - z.2|)) / (n + 1) : ℝ) : ℂ))
      (∫ z : ℝ × ℝ, planckKer g z *
      ((-Real.log |kruskalU κ z.1 - kruskalU κ z.2| - κ / 2 * z.1 - κ / 2 * z.2 +
        κ / 2 * |z.1 - z.2| : ℝ) : ℂ)) := by
  apply planck_integrable_of_hasSum
  · intro n
    exact planckKer_mul_integrable h1 h2
      (φ := fun z => Real.exp (-((n + 1) * κ * |z.1 - z.2|)) / (n + 1)) (by fun_prop)
  · obtain ⟨C, hC⟩ := planckKer_exp_norm h1 h2
    have hsum : Summable (fun n : ℕ => C / κ * (1 / ((n : ℝ) + 1) ^ 2)) := by
      apply Summable.mul_left
      exact_mod_cast (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine hsum.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ∀ z : ℝ × ℝ, ‖planckKer g z *
        ((Real.exp (-((n + 1) * κ * |z.1 - z.2|)) / (n + 1) : ℝ) : ℂ)‖ =
        ‖planckKer g z * (Real.exp (-((n + 1) * κ * |z.1 - z.2|)) : ℂ)‖ * (1 / (n + 1)) := by
      intro z
      rw [norm_mul, norm_mul, norm_real, norm_real, norm_div, Real.norm_of_nonneg hn.le]
      ring
    simp_rw [e]
    rw [integral_mul_const]
    calc _ ≤ C / ((n + 1) * κ) * (1 / (n + 1)) := by
          gcongr
          exact hC _ (by positivity)
      _ = _ := by field_simp
  · apply AEStronglyMeasurable.mul (planckKer_continuous h1).aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    unfold kruskalU
    fun_prop
  · filter_upwards [planck_ae_ne] with z hz
    apply HasSum.mul_left
    exact Complex.hasSum_ofReal.mpr (planck_log_identity hκ hz)

/-- The double integral of the logarithmic kernel converges absolutely. -/
theorem integrable_log_kernel {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) :
    Integrable (fun z : ℝ × ℝ => deriv g z.1 * starRingEnd ℂ (deriv g z.2) *
      (Real.log |kruskalU κ z.1 - kruskalU κ z.2| : ℂ)) := by
  have h3 := planckKer_mul_integrable h1 h2
    (φ := fun z => - (κ / 2 * z.1) - κ / 2 * z.2 + κ / 2 * |z.1 - z.2|) (by fun_prop)
  refine (h3.sub (planck_log_sum hκ h1 h2).1).congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, planckKer]
  push_cast
  ring

theorem planckWeight_measurable (κ : ℝ) : Measurable (planckWeight κ) := by
  unfold planckWeight; fun_prop

theorem planck_weight_ft_integrable {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) : Integrable (fun ω => planckWeight κ ω * ‖ft g ω‖ ^ 2) := by
  have hi := planck_ft_sq_integrable h1 h2
  have h3 := (kgNull_eq h1 h2).1.norm.add (hi.const_mul (κ / (2 * Real.pi)))
  refine h3.mono' ?_ (Eventually.of_forall fun ω => ?_)
  · exact (planckWeight_measurable κ).aestronglyMeasurable.mul hi.1
  · rw [Real.norm_of_nonneg (mul_nonneg (planckWeight_nonneg hκ ω) (by positivity))]
    simp only [Pi.add_apply]
    rw [norm_mul, Real.norm_eq_abs ω, Real.norm_of_nonneg (sq_nonneg ‖ft g ω‖), ← add_mul]
    exact mul_le_mul_of_nonneg_right (planckWeight_le hκ ω) (by positivity)

/-- the sum over the exponentials in frequency space -/
theorem planck_freq_sum {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) :
    ∫ z : ℝ × ℝ, planckKer g z *
      ((-Real.log |kruskalU κ z.1 - kruskalU κ z.2| - κ / 2 * z.1 - κ / 2 * z.2 +
        κ / 2 * |z.1 - z.2| : ℝ) : ℂ) =
      ((2 * Real.pi ^ 2 * (2 * (∫ ω, planckWeight κ ω * ‖ft g ω‖ ^ 2) +
        (∫ ω, ω * ‖ft g ω‖ ^ 2) - κ / Real.pi * ∫ ω, ‖ft g ω‖ ^ 2) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hs := (planck_log_sum hκ h1 h2).2
  set f : ℕ → ℝ → ℝ := fun n ω => ω ^ 2 / ((((n : ℝ) + 1) * κ) ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2
    with hf
  have hterm : ∀ n : ℕ, ∫ z : ℝ × ℝ, planckKer g z *
        ((Real.exp (-((n + 1) * κ * |z.1 - z.2|)) / (n + 1) : ℝ) : ℂ) =
        ((4 * Real.pi * κ * ∫ ω, f n ω : ℝ) : ℂ) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : ∀ z : ℝ × ℝ, planckKer g z *
        ((Real.exp (-((n + 1) * κ * |z.1 - z.2|)) / (n + 1) : ℝ) : ℂ) =
        (planckKer g z * (Real.exp (-((n + 1) * κ * |z.1 - z.2|)) : ℂ)) *
          ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      intro z; push_cast; ring
    simp_rw [e]
    rw [integral_mul_const, planckKer_exp (by positivity) h1 h2, ← ofReal_mul]
    have hfe : ∫ ω, ω ^ 2 / ((((n : ℝ) + 1) * κ) ^ 2 + ω ^ 2) * ‖ft g ω‖ ^ 2 = ∫ ω, f n ω := rfl
    rw [hfe]
    congr 1
    field_simp
  simp_rw [hterm] at hs
  have hfi : ∀ n, Integrable (f n) := fun n => planck_lorentz_sq_integrable h1 h2 _
  have hf0 : ∀ n ω, 0 ≤ f n ω := fun n ω => by simp only [hf]; positivity
  have hsum : Summable (fun n => ∫ ω, f n ω) := by
    have h3 : Summable (fun n => 4 * Real.pi * κ * ∫ ω, f n ω) :=
      Complex.summable_ofReal.mp hs.summable
    exact (summable_mul_left_iff (by positivity)).mp h3
  have hs2 := hasSum_integral_of_summable_integral_norm hfi (by
    refine hsum.congr fun n => ?_
    apply integral_congr_ae (Eventually.of_forall fun ω => ?_)
    exact (Real.norm_of_nonneg (hf0 n ω)).symm)
  have hpt : ∀ᵐ ω : ℝ, ∑' n, f n ω = Real.pi / (2 * κ) *
      (2 * (planckWeight κ ω * ‖ft g ω‖ ^ 2) + ω * ‖ft g ω‖ ^ 2 -
        κ / Real.pi * ‖ft g ω‖ ^ 2) := by
    have : ∀ᵐ ω : ℝ, ω ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with ω hω
    have h4 := (planckWeight_series hκ hω).mul_right (‖ft g ω‖ ^ 2)
    have h5 : HasSum (fun n => f n ω) (Real.pi / (2 * κ) * (2 * planckWeight κ ω + ω -
        κ / Real.pi) * ‖ft g ω‖ ^ 2) := by
      convert h4 using 2 with n
      simp only [hf, mul_pow]
    rw [h5.tsum_eq]; ring
  have i1 := planck_weight_ft_integrable hκ h1 h2
  have i2 := (kgNull_eq h1 h2).1
  have i3 := planck_ft_sq_integrable h1 h2
  have i12 : Integrable (fun ω => 2 * (planckWeight κ ω * ‖ft g ω‖ ^ 2) + ω * ‖ft g ω‖ ^ 2) :=
    (i1.const_mul 2).add i2
  rw [integral_congr_ae hpt, integral_const_mul, integral_sub i12
    (i3.const_mul _), integral_add (i1.const_mul 2) i2, integral_const_mul,
    integral_const_mul] at hs2
  have hs3 := Complex.hasSum_ofReal.mpr (hs2.mul_left (4 * Real.pi * κ))
  rw [hs.unique hs3]
  congr 1
  field_simp
  ring

/-- **The thermal identity.**  The universal logarithmic two-point function in the regular
coordinate `U = -e^{-κu}`, minus the commutator, is the Planck distribution in the frequency
conjugate to `u`. -/
theorem planck_identity {κ : ℝ} (hκ : 0 < κ) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) :
    Integrable (fun ω => planckWeight κ ω * ‖ft g ω‖ ^ 2) ∧
    (∫ u, ∫ u', deriv g u * starRingEnd ℂ (deriv g u') *
        ((-(2 / Real.pi) * Real.log |kruskalU κ u - kruskalU κ u'| : ℝ) : ℂ)) - kgNull g g =
      ((2 * (4 * Real.pi * ∫ ω, planckWeight κ ω * ‖ft g ω‖ ^ 2) : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  refine ⟨planck_weight_ft_integrable hκ h1 h2, ?_⟩
  have hL := integrable_log_kernel hκ h1 h2
  have e1 : ∀ u u' : ℝ, deriv g u * starRingEnd ℂ (deriv g u') *
        ((-(2 / Real.pi) * Real.log |kruskalU κ u - kruskalU κ u'| : ℝ) : ℂ) =
      ((-(2 / Real.pi) : ℝ) : ℂ) * (deriv g u * starRingEnd ℂ (deriv g u') *
        (Real.log |kruskalU κ u - kruskalU κ u'| : ℂ)) := by
    intro u u'; push_cast; ring
  simp_rw [e1, integral_const_mul]
  rw [integral_integral (f := fun u u' => deriv g u * starRingEnd ℂ (deriv g u') *
    (Real.log |kruskalU κ u - kruskalU κ u'| : ℂ)) hL, ← Measure.volume_eq_prod]
  have e2 : ∀ z : ℝ × ℝ, deriv g z.1 * starRingEnd ℂ (deriv g z.2) *
      (Real.log |kruskalU κ z.1 - kruskalU κ z.2| : ℂ) =
      ((planckKer g z * ((- (κ / 2 * z.1) : ℝ) : ℂ) + planckKer g z * ((- (κ / 2 * z.2) : ℝ) : ℂ))
       + ((κ / 2 : ℝ) : ℂ) * (planckKer g z * ((|z.1 - z.2| : ℝ) : ℂ))) -
      planckKer g z *
      ((-Real.log |kruskalU κ z.1 - kruskalU κ z.2| - κ / 2 * z.1 - κ / 2 * z.2 +
        κ / 2 * |z.1 - z.2| : ℝ) : ℂ) := by
    intro z; unfold planckKer; push_cast; ring
  simp_rw [e2]
  have j1 := planckKer_mul_integrable h1 h2 (φ := fun z => -(κ / 2 * z.1)) (by fun_prop)
  have j2 := planckKer_mul_integrable h1 h2 (φ := fun z => -(κ / 2 * z.2)) (by fun_prop)
  have j3 := (planckKer_mul_integrable h1 h2 (φ := fun z => |z.1 - z.2|) (by fun_prop)).const_mul
    ((κ / 2 : ℝ) : ℂ)
  have j12 : Integrable (fun z : ℝ × ℝ => planckKer g z * ((- (κ / 2 * z.1) : ℝ) : ℂ) +
      planckKer g z * ((- (κ / 2 * z.2) : ℝ) : ℂ)) := j1.add j2
  have j123 : Integrable (fun z : ℝ × ℝ => (planckKer g z * ((- (κ / 2 * z.1) : ℝ) : ℂ) +
      planckKer g z * ((- (κ / 2 * z.2) : ℝ) : ℂ))
       + ((κ / 2 : ℝ) : ℂ) * (planckKer g z * ((|z.1 - z.2| : ℝ) : ℂ))) := j12.add j3
  rw [integral_sub j123 (planck_log_sum hκ h1 h2).1,
    integral_add j12 j3, integral_add j1 j2,
    planckKer_left h1 h2 (fun u => -(κ / 2 * u)), planckKer_right h1 h2 (fun u => -(κ / 2 * u)),
    integral_const_mul, planckKer_dist h1 h2, planck_freq_sum hκ h1 h2, (kgNull_eq h1 h2).2,
    zero_add, zero_add, ← ofReal_mul, ← ofReal_sub, ← ofReal_mul, ← ofReal_sub]
  congr 1
  field_simp
  ring

theorem planck_ft_shift (g : ℝ → ℂ) (u₀ ω : ℝ) :
    ‖ft (fun s => g (s + u₀)) ω‖ = ‖ft g ω‖ := by
  have h : ft g ω = cexp ((ω * u₀ : ℝ) * I) * ft (fun s => g (s + u₀)) ω := by
    unfold ft
    rw [← integral_add_right_eq_self (fun u : ℝ => g u * cexp (I * ω * u)) u₀, mul_left_comm]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only
    rw [show I * (ω : ℂ) * ((s + u₀ : ℝ) : ℂ) = ((ω * u₀ : ℝ) : ℂ) * I + I * ω * s by
      push_cast; ring, Complex.exp_add]
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem planckWeight_le' {κ : ℝ} (hκ : 0 < κ) (ω : ℝ) :
    planckWeight κ ω ≤ (1 + κ / (2 * Real.pi)) * (1 + ω ^ 2) := by
  have hpi := Real.pi_pos
  have h := planckWeight_le hκ ω
  have h1 : |ω| ≤ 1 + ω ^ 2 := by
    rw [← sq_abs]; nlinarith [sq_nonneg (|ω| - 1), abs_nonneg ω]
  have h2 : 0 < κ / (2 * Real.pi) := by positivity
  nlinarith [mul_nonneg h2.le (sq_nonneg ω)]

theorem planck_sq_diff (x c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    |‖x‖ ^ 2 - ‖c‖ ^ 2| ≤ (1 + 1 / δ) * ‖x - c‖ ^ 2 + δ * ‖c‖ ^ 2 := by
  set r := ‖x - c‖ with hr
  have h1 : |‖x‖ - ‖c‖| ≤ r := abs_norm_sub_norm_le x c
  have hr0 : 0 ≤ r := norm_nonneg _
  have hc0 := norm_nonneg c
  have hx0 := norm_nonneg x
  have h2 : ‖x‖ ≤ ‖c‖ + r := by linarith [(abs_le.mp h1).2]
  have e : |‖x‖ ^ 2 - ‖c‖ ^ 2| = |‖x‖ - ‖c‖| * (‖x‖ + ‖c‖) := by
    rw [← abs_of_nonneg (add_nonneg hx0 hc0), ← abs_mul]; congr 1; ring
  have h3 : |‖x‖ ^ 2 - ‖c‖ ^ 2| ≤ r * (2 * ‖c‖ + r) := by
    rw [e]; apply mul_le_mul h1 (by linarith) (by positivity) hr0
  have h4 : 2 * r * ‖c‖ ≤ 1 / δ * r ^ 2 + δ * ‖c‖ ^ 2 := by
    have : 1 / δ * r ^ 2 + δ * ‖c‖ ^ 2 - 2 * r * ‖c‖ = 1 / δ * (r - δ * ‖c‖) ^ 2 := by
      field_simp; ring
    have h5 : 0 ≤ 1 / δ * (r - δ * ‖c‖) ^ 2 := by positivity
    linarith
  nlinarith

/-- the thermal form is locally Lipschitz -/
theorem planck_thermal_bound {κ : ℝ} (hκ : 0 < κ) {c : ℝ → ℂ} (hc : Continuous c)
    (hc' : HasCompactSupport c) {G : ℝ → ℂ} (h1 : ContDiff ℝ 1 G) (h2 : HasCompactSupport G)
    {δ : ℝ} (hδ : 0 < δ) :
    |(∫ ω, planckWeight κ ω * ‖ft G ω‖ ^ 2) - ∫ ω, planckWeight κ ω * ‖c ω‖ ^ 2| ≤
      (1 + 1 / δ) * ((1 + κ / (2 * Real.pi)) * ((∫ ω, ‖ft G ω - c ω‖ ^ 2) +
        ∫ ω, ω ^ 2 * ‖ft G ω - c ω‖ ^ 2)) + δ * ∫ ω, planckWeight κ ω * ‖c ω‖ ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨⟨i1, -⟩, ⟨i2, -⟩⟩ := plancherel_sub h1 h2 hc hc'
  have i12 : Integrable (fun ω => ‖ft G ω - c ω‖ ^ 2 + ω ^ 2 * ‖ft G ω - c ω‖ ^ 2) := i1.add i2
  have i3 := planck_weight_ft_integrable hκ h1 h2
  have i4 : Integrable (fun ω => planckWeight κ ω * ‖c ω‖ ^ 2) := by
    have : Integrable (fun ω => (1 + κ / (2 * Real.pi)) * (1 + ω ^ 2) * ‖c ω‖ ^ 2) := by
      apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
      apply HasCompactSupport.mul_left
      exact hc'.norm.comp_left (g := fun x => x ^ 2) (by simp)
    refine this.mono' ?_ (Eventually.of_forall fun ω => ?_)
    · exact (planckWeight_measurable κ).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun ω => ‖c ω‖ ^ 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (planckWeight_nonneg hκ ω) (by positivity))]
      exact mul_le_mul_of_nonneg_right (planckWeight_le' hκ ω) (by positivity)
  rw [← integral_sub i3 i4, ← integral_add i1 i2, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((i12.const_mul _).const_mul _) (i4.const_mul _)]
  refine (abs_integral_le_integral_abs).trans ?_
  apply integral_mono (i3.sub i4).abs (((i12.const_mul _).const_mul _).add (i4.const_mul _))
  intro ω
  simp only [Pi.add_apply, Pi.sub_apply]
  have hp := planckWeight_nonneg hκ ω
  rw [← mul_sub, abs_mul, abs_of_nonneg hp]
  calc _ ≤ planckWeight κ ω * ((1 + 1 / δ) * ‖ft G ω - c ω‖ ^ 2 + δ * ‖c ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (planck_sq_diff _ _ hδ) hp
    _ = (1 + 1 / δ) * (planckWeight κ ω * ‖ft G ω - c ω‖ ^ 2) +
        δ * (planckWeight κ ω * ‖c ω‖ ^ 2) := by ring
    _ ≤ (1 + 1 / δ) * ((1 + κ / (2 * Real.pi)) * (1 + ω ^ 2) * ‖ft G ω - c ω‖ ^ 2) +
        δ * (planckWeight κ ω * ‖c ω‖ ^ 2) := by
          gcongr
          exact planckWeight_le' hκ ω
    _ = _ := by ring

/-- Continuity of the thermal form in `H¹`, along translated families. -/
theorem thermal_tendsto {κ : ℝ} (hκ : 0 < κ) {c : ℝ → ℂ} (hc : Continuous c)
    (hc' : HasCompactSupport c) {g : ℝ → ℝ → ℂ} (h1 : ∀ u₀, ContDiff ℝ 1 (g u₀))
    (h2 : ∀ u₀, HasCompactSupport (g u₀))
    (h3 : Tendsto (fun u₀ => ∫ u, ‖g u₀ u - wp c (u - u₀)‖ ^ 2) atTop (𝓝 0))
    (h4 : Tendsto (fun u₀ => ∫ u, ‖deriv (g u₀) u - wp (fun ω => -(I * ω) * c ω) (u - u₀)‖ ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun u₀ => ∫ ω, planckWeight κ ω * ‖ft (g u₀) ω‖ ^ 2) atTop
      (𝓝 (∫ ω, planckWeight κ ω * ‖c ω‖ ^ 2)) := by
  have hpi := Real.pi_pos
  set G : ℝ → ℝ → ℂ := fun u₀ s => g u₀ (s + u₀) with hG
  have g1 : ∀ u₀, ContDiff ℝ 1 (G u₀) := fun u₀ =>
    (h1 u₀).comp (contDiff_id.add contDiff_const)
  have g2 : ∀ u₀, HasCompactSupport (G u₀) := fun u₀ =>
    (h2 u₀).comp_homeomorph (Homeomorph.addRight u₀)
  have e0 : ∀ u₀, ∫ ω, planckWeight κ ω * ‖ft (g u₀) ω‖ ^ 2 =
      ∫ ω, planckWeight κ ω * ‖ft (G u₀) ω‖ ^ 2 := by
    intro u₀; simp_rw [hG, planck_ft_shift]
  have e1 : ∀ u₀, ∫ ω, ‖ft (G u₀) ω - c ω‖ ^ 2 =
      1 / (2 * Real.pi) * ∫ u, ‖g u₀ u - wp c (u - u₀)‖ ^ 2 := by
    intro u₀
    rw [(plancherel_sub (g1 u₀) (g2 u₀) hc hc').1.2,
      ← integral_add_right_eq_self (fun u => ‖g u₀ u - wp c (u - u₀)‖ ^ 2) u₀]
    simp [hG]
  have e2 : ∀ u₀, ∫ ω, ω ^ 2 * ‖ft (G u₀) ω - c ω‖ ^ 2 =
      1 / (2 * Real.pi) * ∫ u, ‖deriv (g u₀) u - wp (fun ω => -(I * ω) * c ω) (u - u₀)‖ ^ 2 := by
    intro u₀
    rw [(plancherel_sub (g1 u₀) (g2 u₀) hc hc').2.2,
      ← integral_add_right_eq_self
        (fun u => ‖deriv (g u₀) u - wp (fun ω => -(I * ω) * c ω) (u - u₀)‖ ^ 2) u₀]
    simp only [hG, deriv_comp_add_const, add_sub_cancel_right]
  simp_rw [e0]
  set N := ∫ ω, planckWeight κ ω * ‖c ω‖ ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun ω =>
    mul_nonneg (planckWeight_nonneg hκ ω) (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (2 * (N + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδN : δ * N < ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlim : Tendsto (fun u₀ => (1 + 1 / δ) * ((1 + κ / (2 * Real.pi)) *
      ((∫ ω, ‖ft (G u₀) ω - c ω‖ ^ 2) + ∫ ω, ω ^ 2 * ‖ft (G u₀) ω - c ω‖ ^ 2)) + δ * N) atTop
      (𝓝 (δ * N)) := by
    simp_rw [e1, e2]
    have := ((((h3.const_mul (1 / (2 * Real.pi))).add (h4.const_mul (1 / (2 * Real.pi)))).const_mul
      (1 + κ / (2 * Real.pi))).const_mul (1 + 1 / δ)).add_const (δ * N)
    simpa using this
  filter_upwards [hlim.eventually (gt_mem_nhds (show δ * N < ε by linarith))] with u₀ hu
  rw [Real.dist_eq]
  exact (planck_thermal_bound hκ hc hc' (g1 u₀) (g2 u₀) hδ0).trans_lt hu

end Hawking
