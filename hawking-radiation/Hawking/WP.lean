import Hawking.Defs

/-! # Fourier facts for wave packets -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

open scoped FourierTransform

private theorem wp_eq_fourier (c : ℝ → ℂ) (s : ℝ) : wp c s = 𝓕 c (s / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, wp]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

private theorem wp_eq_comp (c : ℝ → ℂ) : wp c = fun s => 𝓕 c (s / (2 * Real.pi)) :=
  funext (wp_eq_fourier c)

private theorem fourier_tendsto (c : ℝ → ℂ) : Tendsto (𝓕 c) (atBot ⊔ atTop) (𝓝 0) := by
  rw [← cocompact_eq_atBot_atTop]
  exact Real.zero_at_infty_fourier c

/-- Riemann–Lebesgue. -/
theorem wp_tendsto_atTop (c : ℝ → ℂ) : Tendsto (wp c) atTop (𝓝 0) := by
  rw [wp_eq_comp]
  exact ((fourier_tendsto c).mono_left le_sup_right).comp
    (tendsto_id.atTop_div_const Real.two_pi_pos)

theorem wp_tendsto_atBot (c : ℝ → ℂ) : Tendsto (wp c) atBot (𝓝 0) := by
  rw [wp_eq_comp]
  exact ((fourier_tendsto c).mono_left le_sup_left).comp
    (tendsto_id.atBot_div_const Real.two_pi_pos)

private theorem continuous_fourier' {c : ℝ → ℂ} (hc : Integrable c) : Continuous (𝓕 c) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hc

theorem continuous_wp {c : ℝ → ℂ} (hc : Integrable c) : Continuous (wp c) := by
  rw [wp_eq_comp]
  exact (continuous_fourier' hc).comp (by fun_prop)

/-- The `L²` Fourier transform agrees with the integral on `L¹ ∩ L²`. -/
private theorem fourier_toLp_ae {c : ℝ → ℂ} (h1 : Integrable c) (h2 : MemLp c 2) :
    ((𝓕 (h2.toLp c) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 c := by
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (continuous_fourier' h1).locallyIntegrable ?_
  intro φ hφ hφc
  have hs : HasCompactSupport (fun x => (φ x : ℂ)) := hφc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => (φ x : ℂ)) := ofRealCLM.contDiff.comp hφ
  set ψ := hs.toSchwartzMap hd with hψ
  have hψφ : ∀ x, ψ x = (φ x : ℂ) := fun x => rfl
  have key := congrArg (fun T => T ψ) (Lp.fourier_toTemperedDistribution_eq (h2.toLp c))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at key
  have e1 : ∫ x, φ x • ((𝓕 (h2.toLp c) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x
      = ∫ x, ψ x • ((𝓕 (h2.toLp c) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x := by
    simp [hψφ]
  have e2 : ∫ x, (𝓕 ψ) x • (h2.toLp c : ℝ → ℂ) x = ∫ x, (𝓕 (ψ : ℝ → ℂ)) x • c x := by
    refine integral_congr_ae ?_
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  have e3 : ∫ x, (𝓕 (ψ : ℝ → ℂ)) x • c x = ∫ x, ψ x • 𝓕 c x := by
    have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (L := innerₗ ℝ) (f := ψ) (g := c)
      Real.continuous_fourierChar (by exact continuous_inner) ψ.integrable h1
    have hf : (innerₗ ℝ).flip = innerₗ ℝ := by
      ext; simp
    rw [hf] at this
    exact this
  rw [e1, ← key, e2, e3]
  simp [hψφ]

private theorem fourier_plancherel {c : ℝ → ℂ} (h1 : Integrable c) (h2 : MemLp c 2) :
    MemLp (𝓕 c) 2 ∧ ∫ s, ‖𝓕 c s‖ ^ 2 = ∫ ω, ‖c ω‖ ^ 2 := by
  have hae := fourier_toLp_ae h1 h2
  have hL : ∀ f : Lp ℂ 2 (volume : Measure ℝ), ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    intro f
    have := L2.inner_def (𝕜 := ℂ) f f
    rw [inner_self_eq_norm_sq_to_K] at this
    simp only [inner_self_eq_norm_sq_to_K] at this
    have h := congrArg Complex.re this
    exact_mod_cast h
  refine ⟨(memLp_congr_ae hae).1 (Lp.memLp _), ?_⟩
  have e := Lp.norm_fourier_eq (h2.toLp c)
  have e' := congrArg (· ^ 2) e
  simp only [hL] at e'
  rw [integral_congr_ae (g := fun x => ‖𝓕 c x‖ ^ 2)
    (hae.mono fun x hx => by simp only [hx])] at e'
  rw [e']
  exact integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])

/-- Plancherel for `L¹ ∩ L²`. -/
theorem wp_plancherel {c : ℝ → ℂ} (h1 : Integrable c) (h2 : MemLp c 2) :
    MemLp (wp c) 2 ∧ ∫ s, ‖wp c s‖ ^ 2 = 2 * Real.pi * ∫ ω, ‖c ω‖ ^ 2 := by
  obtain ⟨h3, h4⟩ := fourier_plancherel h1 h2
  have hp := Real.two_pi_pos
  constructor
  · rw [memLp_two_iff_integrable_sq_norm (continuous_wp h1).aestronglyMeasurable]
    rw [memLp_two_iff_integrable_sq_norm (continuous_fourier' h1).aestronglyMeasurable] at h3
    simp only [wp_eq_fourier]
    exact h3.comp_div hp.ne'
  · simp only [wp_eq_fourier]
    rw [Measure.integral_comp_div (fun s => ‖𝓕 c s‖ ^ 2), h4, abs_of_pos hp, smul_eq_mul]


/-! ### Inverse transform -/

private theorem ft_eq_wp (g : ℝ → ℂ) (ω : ℝ) :
    ft g ω = 1 / (2 * Real.pi) * wp g (-ω) := by
  rw [ft, wp]
  congr 1
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only
  congr 2
  push_cast; ring

private theorem conj_ft_eq_wp (g : ℝ → ℂ) (ω : ℝ) :
    starRingEnd ℂ (ft g ω) = 1 / (2 * Real.pi) * wp (fun u => starRingEnd ℂ (g u)) ω := by
  rw [ft, wp, map_mul, ← integral_conj]
  congr 1
  · simp [map_ofNat]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [map_mul, ← exp_conj, conj_I, conj_ofReal]
  congr 2
  ring

theorem ft_plancherel {g : ℝ → ℂ} (h1 : Integrable g) (h2 : MemLp g 2) :
    MemLp (ft g) 2 ∧ ∫ ω, ‖ft g ω‖ ^ 2 = 1 / (2 * Real.pi) * ∫ u, ‖g u‖ ^ 2 := by
  obtain ⟨h3, h4⟩ := wp_plancherel h1 h2
  have hp := Real.two_pi_pos
  have e : ft g = fun ω => (1 / (2 * Real.pi) : ℂ) * wp g (-ω) := funext (ft_eq_wp g)
  constructor
  · rw [e]
    exact (h3.comp_measurePreserving (Measure.measurePreserving_neg volume)).const_mul _
  · have hn : ∀ ω, ‖ft g ω‖ ^ 2 = (1 / (2 * Real.pi)) ^ 2 * ‖wp g (-ω)‖ ^ 2 := by
      intro ω
      rw [ft_eq_wp, norm_mul, mul_pow]
      congr 2
      simp [abs_of_pos Real.pi_pos]
    simp only [hn]
    rw [integral_const_mul, integral_neg_eq_self (fun ω => ‖wp g ω‖ ^ 2), h4]
    field_simp

theorem ft_deriv {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) (ω : ℝ) :
    ft (deriv g) ω = -(I * ω) * ft g ω := by
  have hc := h1.continuous
  have hd : Continuous (deriv g) := h1.continuous_deriv le_rfl
  have hv : ∀ x : ℝ, HasDerivAt (fun u : ℝ => cexp (I * ω * u)) (cexp (I * ω * x) * (I * ω)) x := by
    intro x
    have h : HasDerivAt (fun u : ℝ => I * ω * (u : ℂ)) (I * ω) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * ω)
    exact h.cexp
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g)
    (v := fun u : ℝ => cexp (I * ω * u)) (u' := deriv g)
    (v' := fun x : ℝ => cexp (I * ω * x) * (I * ω))
    (fun x _ => (h1.differentiable one_ne_zero x).hasDerivAt) (fun x _ => hv x)
    ((hc.mul (by fun_prop)).integrable_of_hasCompactSupport h2.mul_right)
    ((hd.mul (by fun_prop)).integrable_of_hasCompactSupport h2.deriv.mul_right)
    ((hc.mul (by fun_prop)).integrable_of_hasCompactSupport h2.mul_right)
  rw [ft, ft]
  have e : ∫ x : ℝ, g x * (cexp (I * ω * x) * (I * ω)) = (∫ x : ℝ, g x * cexp (I * ω * x)) * (I * ω) := by
    rw [← integral_mul_const]
    simp only [mul_assoc]
  rw [e] at key
  rw [← neg_eq_iff_eq_neg.2 key]
  ring

/-! ### Plancherel for differences -/

/-- `∫ f wp d = ∫ wp f d` -/
private theorem wp_flip {f d : ℝ → ℂ} (hf : Integrable f) (hd : Integrable d) :
    ∫ s, f s * wp d s = ∫ ω, wp f ω * d ω := by
  have hi : Integrable (Function.uncurry fun s ω : ℝ => f s * d ω * cexp (-(I * ω * s)))
      (volume.prod volume) := by
    have h := hf.mul_prod hd
    refine h.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall ?_)
    rintro ⟨s, ω⟩
    simp [norm_exp]
  calc ∫ s, f s * wp d s = ∫ s, ∫ ω : ℝ, f s * d ω * cexp (-(I * ω * s)) := by
        simp only [wp, ← integral_const_mul, mul_assoc]
    _ = ∫ ω : ℝ, ∫ s, f s * d ω * cexp (-(I * ω * s)) := integral_integral_swap hi
    _ = _ := by
        refine integral_congr_ae (.of_forall fun ω => ?_)
        simp only [wp, ← integral_mul_const]
        refine integral_congr_ae (.of_forall fun s => ?_)
        simp only
        rw [show I * (ω : ℂ) * s = I * s * ω by ring]
        ring

private theorem norm_sub_sq_c (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (starRingEnd ℂ a * b).re := by
  have := norm_sub_sq (𝕜 := ℂ) a b
  rw [this, RCLike.inner_apply]
  simp only [RCLike.re_eq_complex_re]
  rw [mul_comm b]
  ring

private theorem integral_norm_sub_sq {a b : ℝ → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable (fun x => ‖a x - b x‖ ^ 2) ∧ Integrable (fun x => starRingEnd ℂ (a x) * b x) ∧
    ∫ x, ‖a x - b x‖ ^ 2 =
      (∫ x, ‖a x‖ ^ 2) + (∫ x, ‖b x‖ ^ 2) - 2 * (∫ x, starRingEnd ℂ (a x) * b x).re := by
  have hc : Integrable (fun x => starRingEnd ℂ (a x) * b x) := by
    have := ha.star.integrable_mul hb
    exact this
  have i1 : Integrable (fun x => ‖a x‖ ^ 2) := ha.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun x => ‖b x‖ ^ 2) := hb.integrable_norm_pow (by norm_num)
  refine ⟨(ha.sub hb).integrable_norm_pow (by norm_num), hc, ?_⟩
  simp only [norm_sub_sq_c]
  have i3 : Integrable (fun x => 2 * (starRingEnd ℂ (a x) * b x).re) := hc.re.const_mul 2
  have i4 : ∫ x, (starRingEnd ℂ (a x) * b x).re = (∫ x, starRingEnd ℂ (a x) * b x).re :=
    integral_re hc
  have i5 : Integrable (fun x => ‖a x‖ ^ 2 + ‖b x‖ ^ 2) := i1.add i2
  rw [integral_sub i5 i3, integral_add i1 i2, integral_const_mul, i4]

/-- Plancherel for `ft G - d`. -/
private theorem plancherel_diff {G d : ℝ → ℂ} (h1 : Integrable G) (h2 : MemLp G 2)
    (h3 : Integrable d) (h4 : MemLp d 2) :
    Integrable (fun ω => ‖ft G ω - d ω‖ ^ 2) ∧
      ∫ ω, ‖ft G ω - d ω‖ ^ 2 = 1 / (2 * Real.pi) * ∫ s, ‖G s - wp d s‖ ^ 2 := by
  obtain ⟨g1, g2⟩ := ft_plancherel h1 h2
  obtain ⟨d1, d2⟩ := wp_plancherel h3 h4
  obtain ⟨i1, -, e1⟩ := integral_norm_sub_sq g1 h4
  obtain ⟨-, -, e2⟩ := integral_norm_sub_sq h2 d1
  refine ⟨i1, ?_⟩
  have hx : ∫ ω, starRingEnd ℂ (ft G ω) * d ω =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ s, starRingEnd ℂ (G s) * wp d s := by
    have hG : Integrable (fun u => starRingEnd ℂ (G u)) :=
      conjCLE.toContinuousLinearMap.integrable_comp h1
    rw [wp_flip hG h3, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [conj_ft_eq_wp]
    push_cast; ring
  rw [e1, e2, g2, d2, hx, re_ofReal_mul]
  have := Real.pi_pos
  field_simp

/-- For `g` in `C¹_c` and `c` in `C_c`, the `H¹` distance of `g` to `wp c` is the weighted `L²`
distance of `ft g` to `c`. -/
theorem plancherel_sub {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g)
    {c : ℝ → ℂ} (h3 : Continuous c) (h4 : HasCompactSupport c) :
    (Integrable (fun ω => ‖ft g ω - c ω‖ ^ 2) ∧
      ∫ ω, ‖ft g ω - c ω‖ ^ 2 = 1 / (2 * Real.pi) * ∫ s, ‖g s - wp c s‖ ^ 2) ∧
    (Integrable (fun ω => ω ^ 2 * ‖ft g ω - c ω‖ ^ 2) ∧
      ∫ ω, ω ^ 2 * ‖ft g ω - c ω‖ ^ 2 =
        1 / (2 * Real.pi) * ∫ s, ‖deriv g s - wp (fun ω => -(I * ω) * c ω) s‖ ^ 2) := by
  have hc := h1.continuous
  have hd : Continuous (deriv g) := h1.continuous_deriv le_rfl
  have hc' : Continuous (fun ω : ℝ => -(I * ω) * c ω) := by fun_prop
  have hs' : HasCompactSupport (fun ω : ℝ => -(I * ω) * c ω) := h4.mul_left
  refine ⟨plancherel_diff (hc.integrable_of_hasCompactSupport h2)
    (hc.memLp_of_hasCompactSupport h2) (h3.integrable_of_hasCompactSupport h4)
    (h3.memLp_of_hasCompactSupport h4), ?_⟩
  have key := plancherel_diff (hd.integrable_of_hasCompactSupport h2.deriv)
    (hd.memLp_of_hasCompactSupport h2.deriv) (hc'.integrable_of_hasCompactSupport hs')
    (hc'.memLp_of_hasCompactSupport hs')
  have e : ∀ ω : ℝ, ‖ft (deriv g) ω - -(I * ω) * c ω‖ ^ 2 = ω ^ 2 * ‖ft g ω - c ω‖ ^ 2 := by
    intro ω
    rw [ft_deriv h1 h2, ← mul_sub, norm_mul, mul_pow]
    simp
  simpa only [e] using key

/-! ### The Klein–Gordon norm -/

/-- The Klein–Gordon norm in frequency space. -/
theorem kgNull_eq {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) :
    Integrable (fun ω => ω * ‖ft g ω‖ ^ 2) ∧
    kgNull g g = ((4 * Real.pi * ∫ ω, ω * ‖ft g ω‖ ^ 2 : ℝ) : ℂ) := by
  have hc := h1.continuous
  have hd : Continuous (deriv g) := h1.continuous_deriv le_rfl
  have g1 := hc.integrable_of_hasCompactSupport h2 (μ := volume)
  have g2 : MemLp g 2 := hc.memLp_of_hasCompactSupport h2
  have d1 := hd.integrable_of_hasCompactSupport h2.deriv (μ := volume)
  have d2 : MemLp (deriv g) 2 := hd.memLp_of_hasCompactSupport h2.deriv
  obtain ⟨m1, e1⟩ := ft_plancherel g1 g2
  obtain ⟨m2, e2⟩ := ft_plancherel d1 d2
  -- polarisation with `I g`
  have k1 : Integrable (fun u => I * g u) := g1.const_mul I
  have k2 : MemLp (fun u => I * g u) 2 := g2.const_mul I
  have f1 : ∀ ω, ft (fun u => I * g u) ω = I * ft g ω := by
    intro ω
    simp only [ft, mul_assoc, integral_const_mul]
    ring
  have f2 : ∀ ω, ft (fun u => deriv g u - I * g u) ω = ft (deriv g) ω - I * ft g ω := by
    intro ω
    rw [← f1]
    simp only [ft, sub_mul]
    rw [integral_sub, mul_sub]
    · refine d1.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall ?_)
      intro u; simp [norm_exp]
    · refine k1.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall ?_)
      intro u; simp [norm_exp]
  obtain ⟨-, e3⟩ := ft_plancherel (g := fun u => deriv g u - I * g u) (d1.sub k1) (d2.sub k2)
  simp only [f2] at e3
  obtain ⟨-, c1, p1⟩ := integral_norm_sub_sq d2 k2
  obtain ⟨-, c2, p2⟩ := integral_norm_sub_sq m2 (m1.const_mul I)
  have q : ∀ ω : ℝ, starRingEnd ℂ (ft (deriv g) ω) * (I * ft g ω) =
      ((-(ω * ‖ft g ω‖ ^ 2) : ℝ) : ℂ) := by
    intro ω
    rw [ft_deriv h1 h2]
    simp only [map_mul, map_neg, conj_I, conj_ofReal]
    have := conj_mul' (ft g ω)
    push_cast
    rw [← this]
    linear_combination (ω * (starRingEnd ℂ (ft g ω)) * ft g ω) * I_sq
  simp only [q] at c2 p2
  have hint : Integrable (fun ω => ω * ‖ft g ω‖ ^ 2) := by
    have := c2.re.neg
    refine this.congr (.of_forall fun ω => ?_)
    simp only [Pi.neg_apply, RCLike.re_eq_complex_re, ofReal_re, neg_neg]
  refine ⟨hint, ?_⟩
  have c3 : Integrable (fun u => starRingEnd ℂ (deriv g u) * g u) :=
    (integral_norm_sub_sq d2 g2).2.1
  set J := ∫ u, starRingEnd ℂ (deriv g u) * g u with hJ
  have j1 : ∫ u, starRingEnd ℂ (deriv g u) * (I * g u) = I * J := by
    rw [hJ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only; ring
  have j2 : ∫ u, starRingEnd ℂ (g u) * deriv g u = starRingEnd ℂ J := by
    rw [hJ, ← integral_conj]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [map_mul, conj_conj]; ring
  have c4 : Integrable (fun u => starRingEnd ℂ (g u) * deriv g u) :=
    (integral_norm_sub_sq g2 d2).2.1
  have n1 : ∀ z : ℂ, ‖I * z‖ ^ 2 = ‖z‖ ^ 2 := by intro z; simp
  rw [show ∫ x : ℝ, ((-(x * ‖ft g x‖ ^ 2) : ℝ) : ℂ) = ((-∫ x, x * ‖ft g x‖ ^ 2 : ℝ) : ℂ) by
    rw [← integral_neg]; exact integral_ofReal, ofReal_re] at p2
  rw [j1] at p1
  simp only [n1] at p1 p2
  rw [p1, p2, e1, e2, I_mul_re] at e3
  have hJi : J.im = 2 * Real.pi * ∫ ω, ω * ‖ft g ω‖ ^ 2 := by
    have := Real.pi_pos
    field_simp at e3
    linarith
  have hk : kgNull g g = I * (starRingEnd ℂ J - J) := by
    rw [kgNull, integral_sub c4 c3, j2]
  rw [hk, ← neg_sub, sub_conj, show 4 * Real.pi * ∫ ω, ω * ‖ft g ω‖ ^ 2 = 2 * J.im by
    rw [hJi]; ring]
  push_cast
  linear_combination (-2 * (J.im : ℂ)) * I_sq

end Hawking
