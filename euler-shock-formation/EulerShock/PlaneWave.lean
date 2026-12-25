import EulerShock.Conservation

/-! # Plane simple waves -/

open MeasureTheory Set

namespace RelEuler

/-- Rapidity of the fluid in a right-moving simple wave adjacent to the constant state `nb`. -/
noncomputable def rapidity (eos : EOS) (nb n : ℝ) : ℝ := ∫ m in nb..n, eos.cs m / m

/-- The outgoing characteristic speed `(v + c_s)/(1 + v c_s)` in such a wave. -/
noncomputable def charSpeed (eos : EOS) (nb n : ℝ) : ℝ :=
  (Real.tanh (rapidity eos nb n) + eos.cs n) / (1 + Real.tanh (rapidity eos nb n) * eos.cs n)

theorem planeWave_contDiffOn_cs (eos : EOS) : ContDiffOn ℝ 1 eos.cs (Ioi 0) :=
  eos.contDiffOn_cs2.sqrt (fun _ hx => (eos.cs2_pos hx).ne')

theorem planeWave_hasDerivAt_cs (eos : EOS) {n : ℝ} (hn : 0 < n) :
    HasDerivAt eos.cs (deriv eos.cs n) n :=
  (((planeWave_contDiffOn_cs eos).differentiableOn (by norm_num)).differentiableAt
    (Ioi_mem_nhds hn)).hasDerivAt

theorem planeWave_contDiffOn_integrand (eos : EOS) :
    ContDiffOn ℝ 1 (fun m => eos.cs m / m) (Ioi 0) :=
  (planeWave_contDiffOn_cs eos).div contDiffOn_id (fun _ hx => ne_of_gt hx)

theorem planeWave_hasDerivAt_rapidity (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    HasDerivAt (rapidity eos nb) (eos.cs n / n) n := by
  have hc := (planeWave_contDiffOn_integrand eos).continuousOn
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    apply hc.mono
    intro x hx
    exact lt_of_lt_of_le (lt_min hnb hn) hx.1
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioi n hn
  · exact hc.continuousAt (Ioi_mem_nhds hn)

theorem planeWave_contDiffOn_rapidity (eos : EOS) {nb : ℝ} (hnb : 0 < nb) :
    ContDiffOn ℝ 1 (rapidity eos nb) (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (planeWave_hasDerivAt_rapidity eos hnb hx).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact ((planeWave_contDiffOn_integrand eos).of_le (by norm_num)).congr
    (fun x hx => (planeWave_hasDerivAt_rapidity eos hnb hx).deriv)

theorem planeWave_denom_pos (eos : EOS) (nb : ℝ) {n : ℝ} (hn : 0 < n) :
    0 < 1 + Real.tanh (rapidity eos nb n) * eos.cs n := by
  have h1 := Real.neg_one_lt_tanh (rapidity eos nb n)
  have h3 := eos.cs_pos hn
  have h4 := eos.cs_lt_one hn
  nlinarith

theorem planeWave_abs_lt_one (eos : EOS) (nb : ℝ) {n : ℝ} (hn : 0 < n) :
    |charSpeed eos nb n| < 1 := by
  have h1 := Real.neg_one_lt_tanh (rapidity eos nb n)
  have h2 := Real.tanh_lt_one (rapidity eos nb n)
  have h3 := eos.cs_pos hn
  have h4 := eos.cs_lt_one hn
  have h5 := planeWave_denom_pos eos nb hn
  unfold charSpeed
  rw [abs_lt, lt_div_iff₀ h5, div_lt_iff₀ h5]
  constructor <;> nlinarith

theorem planeWave_hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [e]
  refine HasDerivAt.congr_deriv h ?_
  simp only []
  field_simp

theorem planeWave_hasDerivAt_charSpeed (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    HasDerivAt (charSpeed eos nb)
      ((1 - Real.tanh (rapidity eos nb n) ^ 2) /
        (1 + Real.tanh (rapidity eos nb n) * eos.cs n) ^ 2 *
        (deriv eos.cs n + (1 - eos.cs n ^ 2) * eos.cs n / n)) n := by
  have hd := planeWave_denom_pos eos nb hn
  have hv := (planeWave_hasDerivAt_tanh (rapidity eos nb n)).comp n
    (planeWave_hasDerivAt_rapidity eos hnb hn)
  have hc := planeWave_hasDerivAt_cs eos hn
  have h := (hv.add hc).div ((hv.mul hc).const_add 1) hd.ne'
  refine HasDerivAt.congr_deriv h ?_
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  field_simp
  ring

theorem planeWave_hasDerivAt_acousticalH (eos : EOS) {n : ℝ} (hn : 0 < n) :
    HasDerivAt eos.acousticalH
      (-(2 * eos.cs n / eos.h n ^ 2) *
        (deriv eos.cs n + (1 - eos.cs n ^ 2) * eos.cs n / n)) n := by
  have hh := eos.h_pos hn
  have hc := planeWave_hasDerivAt_cs eos hn
  have h := ((hc.pow 2).const_sub 1).div ((eos.hasDerivAt_h hn).pow 2) (pow_pos hh 2).ne'
  have h' : HasDerivAt eos.acousticalH _ n := h.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hn] with m hm
    simp [EOS.acousticalH, eos.cs_sq hm])
  refine HasDerivAt.congr_deriv h' ?_
  have e : deriv eos.h n = eos.cs n ^ 2 * eos.h n / n := by
    rw [eos.cs_sq hn]; unfold EOS.cs2; field_simp
  simp only [e]
  field_simp
  simp
  ring

theorem charSpeed_abs_lt_one (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    |charSpeed eos nb n| < 1 := by
  have _ := hnb
  exact planeWave_abs_lt_one eos nb hn

/-- `dλ/dn` in terms of Christodoulou's function `H`; it vanishes exactly when `dH/dn` does. -/
theorem deriv_charSpeed_ne_zero_iff (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    deriv (charSpeed eos nb) n ≠ 0 ↔ deriv eos.acousticalH n ≠ 0 := by
  rw [(planeWave_hasDerivAt_charSpeed eos hnb hn).deriv,
    (planeWave_hasDerivAt_acousticalH eos hn).deriv]
  have h1 := Real.neg_one_lt_tanh (rapidity eos nb n)
  have h2 := Real.tanh_lt_one (rapidity eos nb n)
  have h3 : 0 < 1 - Real.tanh (rapidity eos nb n) ^ 2 := by nlinarith
  have h4 := div_pos h3 (pow_pos (planeWave_denom_pos eos nb hn) 2)
  have h5 : -(2 * eos.cs n / eos.h n ^ 2) ≠ 0 :=
    neg_ne_zero.2 (div_pos (mul_pos two_pos (eos.cs_pos hn)) (pow_pos (eos.h_pos hn) 2)).ne'
  rw [mul_ne_zero_iff, mul_ne_zero_iff]
  exact ⟨fun h => ⟨h5, h.2⟩, fun h => ⟨h4.ne', h.2⟩⟩

theorem contDiffOn_charSpeed (eos : EOS) {nb : ℝ} (hnb : 0 < nb) :
    ContDiffOn ℝ 1 (charSpeed eos nb) (Ioi 0) := by
  have ht : ContDiff ℝ 1 Real.tanh := by
    have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')
  have hv := ht.comp_contDiffOn (planeWave_contDiffOn_rapidity eos hnb)
  have hc := planeWave_contDiffOn_cs eos
  exact (hv.add hc).div (contDiffOn_const.add (hv.mul hc))
    (fun x hx => (planeWave_denom_pos eos nb hx).ne')

/-! ### The label function of the characteristics -/

section Label

variable {L : ℝ → ℝ} {Ts : ℝ}

theorem planeWave_mu_pos {d : ℝ} (hμ : 0 ≤ 1 + Ts * d) {t : ℝ}
    (ht : t ∈ Ico 0 Ts) : 0 < 1 + t * d := by
  rcases le_or_gt 0 d with h | h
  · have := mul_nonneg ht.1 h
    linarith
  · have := mul_lt_mul_of_neg_right ht.2 h
    linarith

theorem planeWave_hasDerivAt_X (hL : ContDiff ℝ 1 L) (t ξ : ℝ) :
    HasDerivAt (fun ξ => ξ + t * L ξ) (1 + t * deriv L ξ) ξ :=
  (hasDerivAt_id ξ).add (((hL.differentiable (by norm_num)) ξ).hasDerivAt.const_mul t)

theorem planeWave_strictMono (hL : ContDiff ℝ 1 L)
    (hμ : ∀ ξ, 0 ≤ 1 + Ts * deriv L ξ) {t : ℝ} (ht : t ∈ Ico 0 Ts) :
    StrictMono (fun ξ => ξ + t * L ξ) := by
  apply strictMono_of_deriv_pos
  intro ξ
  rw [(planeWave_hasDerivAt_X hL t ξ).deriv]
  exact planeWave_mu_pos (hμ ξ) ht

theorem planeWave_surjective (hL : ContDiff ℝ 1 L) (hL1 : ∀ ξ, |L ξ| < 1) (t : ℝ) :
    Function.Surjective (fun ξ => ξ + t * L ξ) := by
  have hb : ∀ ξ, |t * L ξ| ≤ |t| := fun ξ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (hL1 ξ).le
  apply Continuous.surjective
  · exact continuous_id.add (continuous_const.mul hL.continuous)
  · exact Filter.tendsto_atTop_mono (fun ξ => by have := (abs_le.1 (hb ξ)).1; rw [id]; linarith)
      (Filter.tendsto_atTop_add_const_right _ (-|t|) Filter.tendsto_id)
  · exact Filter.tendsto_atBot_mono (fun ξ => by have := (abs_le.1 (hb ξ)).2; rw [id]; linarith)
      (Filter.tendsto_atBot_add_const_right _ (|t|) Filter.tendsto_id)

/-- The label function. -/
theorem planeWave_exists_label (hL : ContDiff ℝ 1 L) (hL1 : ∀ ξ, |L ξ| < 1)
    (hμ : ∀ ξ, 0 ≤ 1 + Ts * deriv L ξ) :
    ∃ W : ℝ × ℝ → ℝ, ∀ t ∈ Ico 0 Ts, ∀ y ξ, W (t, y) = ξ ↔ y = ξ + t * L ξ := by
  choose W hW using fun p : ℝ × ℝ => planeWave_surjective hL hL1 p.1 p.2
  refine ⟨W, fun t ht y ξ => ?_⟩
  have h := hW (t, y)
  simp only at h
  constructor
  · rintro rfl; exact h.symm
  · intro h'
    exact (planeWave_strictMono hL hμ ht).injective (h.trans h')

/-- The shear equivalence `(s, η) ↦ (s, a s + b η)`. -/
noncomputable def planeWaveShear (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ))
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(a / b)) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / b) • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (fun p => by ext <;> simp; field_simp; ring)
    (fun p => by ext <;> simp; field_simp; ring)

theorem planeWave_contDiffOn_label (hL : ContDiff ℝ 1 L)
    (hμ : ∀ ξ, 0 ≤ 1 + Ts * deriv L ξ) {W : ℝ × ℝ → ℝ}
    (hW : ∀ t ∈ Ico 0 Ts, ∀ y ξ, W (t, y) = ξ ↔ y = ξ + t * L ξ) :
    ContDiffOn ℝ 1 W (Ico 0 Ts ×ˢ univ) := by
  rintro ⟨t₀, y₀⟩ ⟨ht₀, -⟩
  simp only at ht₀
  set ξ₀ := W (t₀, y₀) with hξ₀
  have hy₀ : y₀ = ξ₀ + t₀ * L ξ₀ := (hW t₀ ht₀ y₀ ξ₀).1 rfl
  have hb := planeWave_mu_pos (hμ ξ₀) ht₀
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + p.1 * L p.2)
  have hF : ContDiffAt ℝ 1 F (t₀, ξ₀) := by
    apply ContDiff.contDiffAt
    exact contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul (hL.comp contDiff_snd)))
  have hF' : HasFDerivAt F (planeWaveShear (L ξ₀) _ hb.ne' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t₀, ξ₀) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t₀, ξ₀) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t₀, ξ₀) :=
      hasFDerivAt_snd
    have h3 : HasFDerivAt (fun p : ℝ × ℝ => L p.2) (deriv L ξ₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (t₀, ξ₀) :=
      HasDerivAt.comp_hasFDerivAt (t₀, ξ₀)
        ((hL.differentiable (by norm_num)) ξ₀).hasDerivAt h2
    refine (h1.prodMk (h2.add (h1.mul h3))).congr_fderiv ?_
    ext <;> simp [planeWaveShear]
  have hFξ : F (t₀, ξ₀) = (t₀, y₀) := by simp only [F, ← hy₀]
  let G := hF.localInverse hF' (by norm_num)
  have hG : ContDiffAt ℝ 1 G (t₀, y₀) := by
    have := hF.to_localInverse hF' (by norm_num)
    rwa [hFξ] at this
  have hGe : ∀ᶠ p in nhds (t₀, y₀), F (G p) = p := by
    have := (hF.hasStrictFDerivAt' hF' (by norm_num)).eventually_right_inverse
    rwa [hFξ] at this
  have hWG : ∀ᶠ p in nhdsWithin (t₀, y₀) (Ico 0 Ts ×ˢ univ), W p = (G p).2 := by
    filter_upwards [nhdsWithin_le_nhds hGe, self_mem_nhdsWithin] with p hp hps
    obtain ⟨t, y⟩ := p
    have h1 : (G (t, y)).1 = t := congrArg Prod.fst hp
    have h2 : (G (t, y)).2 + (G (t, y)).1 * L (G (t, y)).2 = y := congrArg Prod.snd hp
    rw [h1] at h2
    exact (hW t hps.1 y _).2 h2.symm
  exact (hG.snd.contDiffWithinAt).congr_of_eventuallyEq hWG
    (hWG.self_of_nhdsWithin ⟨ht₀, mem_univ _⟩)

theorem planeWave_hasFDerivAt_label (hL : ContDiff ℝ 1 L)
    (hμ : ∀ ξ, 0 ≤ 1 + Ts * deriv L ξ) {W : ℝ × ℝ → ℝ}
    (hW : ∀ t ∈ Ico 0 Ts, ∀ y ξ, W (t, y) = ξ ↔ y = ξ + t * L ξ) {t : ℝ} (ht : t ∈ Ioo 0 Ts)
    (y : ℝ) :
    HasFDerivAt W ((-L (W (t, y)) * (1 / (1 + t * deriv L (W (t, y))))) •
        ContinuousLinearMap.fst ℝ ℝ ℝ
      + (1 / (1 + t * deriv L (W (t, y)))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, y) := by
  have hs : Ico 0 Ts ×ˢ univ ∈ nhds ((t, y) : ℝ × ℝ) :=
    prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hd : DifferentiableAt ℝ W (t, y) :=
    ((planeWave_contDiffOn_label hL hμ hW).differentiableOn (by norm_num)).differentiableAt hs
  have hb := planeWave_mu_pos (hμ (W (t, y))) (Ioo_subset_Ico_self ht)
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, y) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, y) :=
    hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => L (W p)) (deriv L (W (t, y)) • fderiv ℝ W (t, y))
      (t, y) :=
    HasDerivAt.comp_hasFDerivAt (t, y)
      ((hL.differentiable (by norm_num)) (W (t, y))).hasDerivAt hd.hasFDerivAt
  have h4 := hd.hasFDerivAt.add (h1.mul h3)
  have h5 := h4.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [hs] with p hp
    exact ((hW p.1 hp.1 p.2 _).1 rfl).symm))
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext
  · have := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (1, 0)) h5
    simp at this ⊢
    field_simp
    linarith
  · have := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (0, 1)) h5
    simp at this ⊢
    field_simp
    linarith

end Label

/-! ### The components of the current and of the stress tensor in a simple wave -/

theorem planeWave_lorentz (θ : ℝ) :
    lorentz (EuclideanSpace.single (0 : Fin 3) (Real.sinh θ)) = Real.cosh θ := by
  unfold lorentz
  rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, ← Real.cosh_sq',
    Real.sqrt_sq (Real.cosh_pos θ).le]

theorem planeWave_fourVel (θ : ℝ) :
    fourVel (EuclideanSpace.single (0 : Fin 3) (Real.sinh θ)) = ![Real.cosh θ, Real.sinh θ, 0, 0] := by
  unfold fourVel
  rw [planeWave_lorentz]
  ext μ
  fin_cases μ <;> simp [Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

/-- `d(n u⁰)` and `d(n u¹)` along the wave curve. -/
theorem planeWave_current_deriv (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    ∃ d : ℝ, HasDerivAt (fun m => m * Real.cosh (rapidity eos nb m)) d n ∧
      HasDerivAt (fun m => m * Real.sinh (rapidity eos nb m)) (charSpeed eos nb n * d) n := by
  have hr := planeWave_hasDerivAt_rapidity eos hnb hn
  have hd := planeWave_denom_pos eos nb hn
  have hc := Real.cosh_pos (rapidity eos nb n)
  refine ⟨_, (hasDerivAt_id n).mul hr.cosh, ?_⟩
  refine ((hasDerivAt_id n).mul hr.sinh).congr_deriv ?_
  unfold charSpeed
  rw [Real.tanh_eq_sinh_div_cosh] at hd ⊢
  have hd' : 0 < Real.cosh (rapidity eos nb n) + Real.sinh (rapidity eos nb n) * eos.cs n := by
    have := mul_pos hc hd
    field_simp at this
    linarith
  simp only [id]
  field_simp

/-- `dT⁰⁰`, `dT⁰¹` and `dT¹¹` along the wave curve. -/
theorem planeWave_stress_deriv (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    ∃ d : ℝ, HasDerivAt (fun m => m * eos.h m * Real.cosh (rapidity eos nb m) ^ 2 - eos.p m) d n ∧
      HasDerivAt (fun m => m * eos.h m * Real.cosh (rapidity eos nb m) *
        Real.sinh (rapidity eos nb m)) (charSpeed eos nb n * d) n ∧
      HasDerivAt (fun m => m * eos.h m * Real.sinh (rapidity eos nb m) ^ 2 + eos.p m)
        (charSpeed eos nb n * (charSpeed eos nb n * d)) n := by
  have hr := planeWave_hasDerivAt_rapidity eos hnb hn
  have hd := planeWave_denom_pos eos nb hn
  have hc := Real.cosh_pos (rapidity eos nb n)
  have hh := eos.h_pos hn
  have hq := Real.cosh_sq' (rapidity eos nb n)
  have hnh := (hasDerivAt_id n).mul (eos.hasDerivAt_h hn)
  have hp := eos.hasDerivAt_p hn
  have e : n * deriv eos.h n = eos.cs n ^ 2 * eos.h n := by
    rw [eos.cs_sq hn]; unfold EOS.cs2; field_simp
  have hl : charSpeed eos nb n * (Real.cosh (rapidity eos nb n)
      + Real.sinh (rapidity eos nb n) * eos.cs n) = Real.sinh (rapidity eos nb n)
      + Real.cosh (rapidity eos nb n) * eos.cs n := by
    unfold charSpeed
    rw [Real.tanh_eq_sinh_div_cosh] at hd ⊢
    have hd' : 0 < Real.cosh (rapidity eos nb n) + Real.sinh (rapidity eos nb n) * eos.cs n := by
      have := mul_pos hc hd
      field_simp at this
      linarith
    field_simp
  have hx : eos.cs n / n * n = eos.cs n := by field_simp
  have h0 := (hnh.mul (hr.cosh.pow 2)).sub hp
  have h1 := (hnh.mul hr.cosh).mul hr.sinh
  have h2 := (hnh.mul (hr.sinh.pow 2)).add hp
  simp only [Pi.mul_apply, Pi.pow_apply, id] at h0 h1 h2
  generalize charSpeed eos nb n = l at *
  generalize Real.cosh (rapidity eos nb n) = C at *
  generalize Real.sinh (rapidity eos nb n) = S at *
  generalize eos.cs n = c at *
  generalize deriv eos.h n = h' at *
  generalize eos.h n = H at *
  have k0 : l * (H * (C + S * c) ^ 2) = H * (C + S * c) * (S + C * c) := by rw [← hl]; ring
  have k1 : l * (H * (C + S * c) * (S + C * c)) = H * (S + C * c) ^ 2 := by rw [← hl]; ring
  refine ⟨H * (C + S * c) ^ 2, h0.congr_deriv ?_, h1.congr_deriv ?_, h2.congr_deriv ?_⟩
  · simp
    linear_combination (C ^ 2 - 1) * e + 2 * H * C * S * hx + c ^ 2 * H * hq
  · rw [k0]
    simp
    linear_combination C * S * e + H * (S ^ 2 + C ^ 2) * hx
  · rw [k0, k1]
    simp
    linear_combination (S ^ 2 + 1) * e + 2 * H * S * C * hx - c ^ 2 * H * hq

theorem planeWave_stress (eos : EOS) (m θ : ℝ) (μ ν : Fin 4) :
    stress eos m (EuclideanSpace.single (0 : Fin 3) (Real.sinh θ)) μ ν =
      !![m * eos.h m * Real.cosh θ ^ 2 - eos.p m, m * eos.h m * Real.cosh θ * Real.sinh θ, 0, 0;
        m * eos.h m * Real.cosh θ * Real.sinh θ, m * eos.h m * Real.sinh θ ^ 2 + eos.p m, 0, 0;
        0, 0, eos.p m, 0; 0, 0, 0, eos.p m] μ ν := by
  have hT : eos.rho m + eos.p m = m * eos.h m := by unfold EOS.p; ring
  unfold stress
  rw [planeWave_fourVel, hT]
  fin_cases μ <;> fin_cases ν <;> simp [mink] <;> ring

theorem planeWave_pd_comp {f : ℝ → ℝ} {d : ℝ} {w : ℝ × E3 → ℝ} {z : ℝ × E3}
    (hw : DifferentiableAt ℝ w z) (hf : HasDerivAt f d (w z)) (μ : Fin 4) :
    pd μ (fun z => f (w z)) z = d * pd μ w z := by
  unfold pd
  have h : fderiv ℝ (fun z => f (w z)) z = _ := (hf.comp_hasFDerivAt z hw.hasFDerivAt).fderiv
  rw [h]
  simp

theorem planeWave_div_zero {f : Fin 4 → ℝ → ℝ} {d : Fin 4 → ℝ} {w : ℝ × E3 → ℝ} {z : ℝ × E3}
    {l : ℝ} (hw : DifferentiableAt ℝ w z) (hf : ∀ μ, HasDerivAt (f μ) (d μ) (w z))
    (hd : d 1 = l * d 0) (h0 : pd 0 w z = -l * pd 1 w z) (h2 : pd 2 w z = 0) (h3 : pd 3 w z = 0) :
    ∑ μ : Fin 4, pd μ (fun z => f μ (w z)) z = 0 := by
  simp only [planeWave_pd_comp hw (hf _), Fin.sum_univ_four, h2, h3, h0, hd]
  ring

/-- **Plane simple waves.**  For an arbitrary positive `C¹` density profile `N`, as long as the
inverse density `1 + t Λ'(ξ)` of the characteristics `x₁ = ξ + t Λ(ξ)`, `Λ = charSpeed ∘ N`,
is positive, there is a `C¹` solution of the three-dimensional equations carried by them.  Here
`w (t,x) = ξ` labels the characteristic through `(t,x)`. -/
theorem simple_wave (eos : EOS) {nb : ℝ} (hnb : 0 < nb) {N : ℝ → ℝ} (hN : ContDiff ℝ 1 N)
    (hNpos : ∀ ξ, 0 < N ξ) {Ts : ℝ} (hTs : 0 < Ts)
    (hμ : ∀ ξ, 0 ≤ 1 + Ts * deriv (fun ξ => charSpeed eos nb (N ξ)) ξ) :
    ∃ (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) (w : ℝ × E3 → ℝ),
      IsC1Solution eos Ts n U ∧ ContDiffOn ℝ 1 w (slab Ts) ∧
      (∀ z, n z = N (w z) ∧
        U z = EuclideanSpace.single 0 (Real.sinh (rapidity eos nb (N (w z))))) ∧
      (∀ t ∈ Ico 0 Ts, ∀ (x : E3) (ξ : ℝ),
        w (t, x) = ξ ↔ x 0 = ξ + t * charSpeed eos nb (N ξ)) ∧
      (∀ t ∈ Ioo 0 Ts, ∀ x : E3,
        pd 1 w (t, x) = 1 / (1 + t * deriv (fun ξ => charSpeed eos nb (N ξ)) (w (t, x))) ∧
        pd 0 w (t, x) = -charSpeed eos nb (N (w (t, x))) * pd 1 w (t, x) ∧
        pd 2 w (t, x) = 0 ∧ pd 3 w (t, x) = 0) := by
  have _ := hTs
  have hL : ContDiff ℝ 1 (fun ξ => charSpeed eos nb (N ξ)) :=
    (contDiffOn_charSpeed eos hnb).comp_contDiff hN hNpos
  obtain ⟨W, hW⟩ := planeWave_exists_label hL
    (fun ξ => charSpeed_abs_lt_one eos hnb (hNpos ξ)) hμ
  have hWc := planeWave_contDiffOn_label hL hμ hW
  let P : ℝ × E3 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ E3).prod
    ((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ E3))
  have hP : ∀ z, P z = (z.1, z.2 0) := fun z => rfl
  let w : ℝ × E3 → ℝ := fun z => W (P z)
  have hwc : ContDiffOn ℝ 1 w (slab Ts) :=
    hWc.comp P.contDiff.contDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hwd : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 Ts → DifferentiableAt ℝ w z := fun z hz =>
    (hwc.differentiableOn (by norm_num)).differentiableAt
      (prod_mem_nhds (Ico_mem_nhds hz.1 hz.2) Filter.univ_mem)
  have hpd : ∀ t ∈ Ioo 0 Ts, ∀ x : E3,
        pd 1 w (t, x) = 1 / (1 + t * deriv (fun ξ => charSpeed eos nb (N ξ)) (w (t, x))) ∧
        pd 0 w (t, x) = -charSpeed eos nb (N (w (t, x))) * pd 1 w (t, x) ∧
        pd 2 w (t, x) = 0 ∧ pd 3 w (t, x) = 0 := by
    intro t ht x
    have h := (planeWave_hasFDerivAt_label hL hμ hW ht (x 0)).comp (t, x) P.hasFDerivAt
    have h' : fderiv ℝ w (t, x) = _ := h.fderiv
    have e : W (t, x 0) = w (t, x) := rfl
    rw [e] at h'
    simp only [pd, h']
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [P, e4, Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]
  have hθ : ContDiffOn ℝ 1 (fun z => rapidity eos nb (N (w z))) (slab Ts) :=
    (planeWave_contDiffOn_rapidity eos hnb).comp (hN.comp_contDiffOn hwc) (fun z _ => hNpos _)
  refine ⟨fun z => N (w z), fun z => EuclideanSpace.single 0
    (Real.sinh (rapidity eos nb (N (w z)))), w, ⟨fun z _ => hNpos _, hN.comp_contDiffOn hwc,
      ?_, ?_, ?_⟩, hwc, fun z => ⟨rfl, rfl⟩, fun t ht x ξ => hW t ht (x 0) ξ, hpd⟩
  · have e : (fun z => (EuclideanSpace.single 0 (Real.sinh (rapidity eos nb (N (w z)))) : E3))
        = fun z => Real.sinh (rapidity eos nb (N (w z))) • (EuclideanSpace.single 0 1 : E3) := by
      funext z
      ext i
      simp
    rw [e]
    exact (Real.contDiff_sinh.comp_contDiffOn hθ).smul contDiffOn_const
  · rintro ⟨t, x⟩ hz ν
    obtain ⟨-, h0, h2, h3⟩ := hpd t hz x
    have hNd := ((hN.differentiable (by norm_num)) (w (t, x))).hasDerivAt
    obtain ⟨d, k0, k1, k2⟩ := planeWave_stress_deriv eos hnb (hNpos (w (t, x)))
    have k0' := k0.comp (w (t, x)) hNd
    have k1' := k1.comp (w (t, x)) hNd
    have k2' := k2.comp (w (t, x)) hNd
    have kp := (eos.hasDerivAt_p (hNpos (w (t, x)))).comp (w (t, x)) hNd
    have kz : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (w (t, x)) := hasDerivAt_const _ _
    fin_cases ν
    · refine planeWave_div_zero (f := fun μ ξ => stress eos (N ξ) (EuclideanSpace.single 0
        (Real.sinh (rapidity eos nb (N ξ)))) μ 0)
        (d := ![d * deriv N (w (t, x)), charSpeed eos nb (N (w (t, x))) * d * deriv N (w (t, x)), 0, 0]) (hwd _ hz) ?_ ?_ h0 h2 h3
      · intro μ
        simp only [planeWave_stress]
        fin_cases μ
        · exact k0'
        · exact k1'
        · exact kz
        · exact kz
      · simp [mul_assoc]
    · refine planeWave_div_zero (f := fun μ ξ => stress eos (N ξ) (EuclideanSpace.single 0
        (Real.sinh (rapidity eos nb (N ξ)))) μ 1)
        (d := ![charSpeed eos nb (N (w (t, x))) * d * deriv N (w (t, x)),
        charSpeed eos nb (N (w (t, x))) * (charSpeed eos nb (N (w (t, x))) * d) * deriv N (w (t, x)), 0, 0]) (hwd _ hz) ?_ ?_ h0 h2 h3
      · intro μ
        simp only [planeWave_stress]
        fin_cases μ
        · exact k1'
        · exact k2'
        · exact kz
        · exact kz
      · simp [mul_assoc]
    · refine planeWave_div_zero (f := fun μ ξ => stress eos (N ξ) (EuclideanSpace.single 0
        (Real.sinh (rapidity eos nb (N ξ)))) μ 2)
        (d := ![0, 0, N (w (t, x)) * deriv eos.h (N (w (t, x))) * deriv N (w (t, x)), 0]) (hwd _ hz) ?_ ?_ h0 h2 h3
      · intro μ
        simp only [planeWave_stress]
        fin_cases μ
        · exact kz
        · exact kz
        · exact kp
        · exact kz
      · simp
    · refine planeWave_div_zero (f := fun μ ξ => stress eos (N ξ) (EuclideanSpace.single 0
        (Real.sinh (rapidity eos nb (N ξ)))) μ 3)
        (d := ![0, 0, 0, N (w (t, x)) * deriv eos.h (N (w (t, x))) * deriv N (w (t, x))]) (hwd _ hz) ?_ ?_ h0 h2 h3
      · intro μ
        simp only [planeWave_stress]
        fin_cases μ
        · exact kz
        · exact kz
        · exact kz
        · exact kp
      · simp
  · rintro ⟨t, x⟩ hz
    obtain ⟨-, h0, h2, h3⟩ := hpd t hz x
    have hNd := ((hN.differentiable (by norm_num)) (w (t, x))).hasDerivAt
    obtain ⟨d, k0, k1⟩ := planeWave_current_deriv eos hnb (hNpos (w (t, x)))
    have k0' := k0.comp (w (t, x)) hNd
    have k1' := k1.comp (w (t, x)) hNd
    refine planeWave_div_zero (f := fun μ ξ => current (N ξ) (EuclideanSpace.single 0
      (Real.sinh (rapidity eos nb (N ξ)))) μ) (d := ![d * deriv N (w (t, x)), charSpeed eos nb (N (w (t, x))) * d * deriv N (w (t, x)), 0, 0]) (hwd _ hz) ?_ ?_ h0 h2 h3
    · intro μ
      simp only [current, planeWave_fourVel]
      fin_cases μ
      · exact k0'
      · exact k1'
      · simpa using hasDerivAt_const _ _
      · simpa using hasDerivAt_const _ _
    · simp [mul_assoc]

end RelEuler
