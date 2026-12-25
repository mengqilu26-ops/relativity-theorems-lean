import Hawking.WP

/-! # Ray tracing through the collapsing star, the in-vacuum, and the packet normalisation -/

open MeasureTheory Filter Topology Complex Set Asymptotics

noncomputable section

namespace Hawking

private theorem collapse_taylor_two {P : ℝ → ℝ} (hP : ContDiffAt ℝ 2 P 0) :
    (fun x => P x - P 0 - deriv P 0 * x) =O[𝓝 0] fun x => x ^ 2 := by
  have hd : DifferentiableAt ℝ (deriv P) 0 := by
    have h : ContDiffAt ℝ 1 (fun x => fderiv ℝ P x 1) 0 :=
      (hP.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    simp only [fderiv_apply_one_eq_deriv] at h
    exact h.differentiableAt one_ne_zero
  have hO := hd.hasDerivAt.isBigO_sub
  obtain ⟨C, hC⟩ := hO.bound
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℝ), DifferentiableAt ℝ P x := by
    filter_upwards [hP.eventually (by simp)] with x hx
    exact hx.differentiableAt two_ne_zero
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hC.and hdiff)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
  have hx' : |x| < ε := by simpa using hx
  have key := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => P y - deriv P 0 * y) (f' := fun y => deriv P y - deriv P 0) (C := C * |x|)
    (fun y hy => ?_) (fun y hy => ?_) left_mem_uIcc right_mem_uIcc
  · have e : P x - P 0 - deriv P 0 * x = P x - deriv P 0 * x - (P 0 - deriv P 0 * 0) := by ring
    rw [e]
    refine key.trans (le_of_eq ?_)
    simp only [sub_zero, Real.norm_eq_abs, abs_pow]
    ring
  · have hy1 : |y| ≤ |x| := by simpa using abs_sub_left_of_mem_uIcc hy
    have := (hb (y := y) (by simpa using hy1.trans_lt hx')).2
    have h2 := this.hasDerivAt.fun_sub ((hasDerivAt_id' y).const_mul (deriv P 0))
    rw [mul_one] at h2
    exact h2.hasDerivWithinAt
  · have hy1 : |y| ≤ |x| := by simpa using abs_sub_left_of_mem_uIcc hy
    have h1 := (hb (y := y) (by simpa using hy1.trans_lt hx')).1
    have hC0 : 0 ≤ C := by
      by_contra hneg
      have h2 := (norm_nonneg _).trans ((hb (y := ε / 2) (by
        simp [abs_of_pos hε, hε])).1)
      simp only [sub_zero, Real.norm_eq_abs] at h2
      have : 0 < |ε / 2| := abs_pos.2 (by positivity)
      nlinarith
    refine h1.trans ?_
    simp only [sub_zero, Real.norm_eq_abs]
    gcongr

/-- **Exponential ray tracing.**  Let `v = P(U)` be the advanced time at past null infinity of the
ray that leaves the star at retarded Kruskal time `U`; `P` is smooth across the horizon `U = 0`.
In terms of the retarded time `u`, `P 0 - v = P'(0) e^{-κu} + O(e^{-2κu})`. -/
theorem ray_tracing {P : ℝ → ℝ} (hP : ContDiffAt ℝ 2 P 0) {κ : ℝ} (hκ : 0 < κ) :
    (fun u => P 0 - P (kruskalU κ u) - deriv P 0 * Real.exp (-(κ * u)))
      =O[atTop] fun u => Real.exp (-(2 * κ * u)) := by
  have hU : Tendsto (kruskalU κ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -(κ * u)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ)
    have h2 := (Real.tendsto_exp_atBot.comp h1).neg
    rw [neg_zero] at h2
    exact h2
  have h := ((collapse_taylor_two hP).comp_tendsto hU).neg_left
  refine (h.congr_left fun u => ?_).congr_right fun u => ?_
  · simp only [Function.comp, kruskalU]; ring
  · simp only [Function.comp, kruskalU]
    rw [neg_sq, ← Real.exp_nat_mul]
    congr 1; push_cast; ring

/-- The difference quotient of `P`, written as an average of `g = P'` over the segment. -/
private def segAvg (g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := ∫ s in (0 : ℝ)..1, g (z.2 + s * (z.1 - z.2))

open scoped Convolution in
private theorem segAvg_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (segAvg g) := by
  -- a smooth cutoff equal to one on `[-1, 0]`
  let χ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  let G : ℝ × ℝ → ℝ → ℝ := fun z y => χ y * g (z.2 + (-y) * (z.1 - z.2))
  let f : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator 1
  have hf : LocallyIntegrable f volume := by
    refine Integrable.locallyIntegrable ?_
    refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
    exact integrableOn_const (C := (1 : ℝ)) (by simp)
  have hG : ContDiffOn ℝ ((2 : ℕ∞) : WithTop ℕ∞) (Function.uncurry G) (univ ×ˢ univ) := by
    refine ContDiff.contDiffOn ?_
    have h1 : ContDiff ℝ 2 fun q : (ℝ × ℝ) × ℝ => χ q.2 := χ.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ 2 fun q : (ℝ × ℝ) × ℝ => q.1.2 + (-q.2) * (q.1.1 - q.1.2) := by fun_prop
    exact h1.mul (hg.comp h2)
  have key := contDiffOn_convolution_right_with_param (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (f := f) (g := G) (s := univ) isOpen_univ
    (isCompact_closedBall (0 : ℝ) 3) (fun p x _ hx => ?_) hf hG
  · rw [univ_prod_univ, contDiffOn_univ] at key
    have h0 : ContDiff ℝ 2 fun z : ℝ × ℝ => (z, (0 : ℝ)) := by fun_prop
    have h1 := key.comp h0
    convert h1 using 1
    funext z
    simp only [Function.comp, convolution, ContinuousLinearMap.lsmul_apply, segAvg]
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioc (0 : ℝ) 1
    · have : χ (-s) = 1 := χ.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_neg, Real.norm_eq_abs, χ]
        rw [abs_of_pos hs.1]; linarith [hs.2])
      simp [f, G, hs, this]
    · simp [f, hs]
  · have : χ x = 0 := χ.zero_of_le_dist (by
      simp only [Metric.mem_closedBall, not_le] at hx
      exact hx.le)
    simp [G, this]

private theorem segAvg_mul {P : ℝ → ℝ} (hP : ContDiff ℝ 1 P) (U U' : ℝ) :
    segAvg (deriv P) (U, U') * (U - U') = P U - P U' := by
  have hd : Continuous (deriv P) := hP.continuous_deriv le_rfl
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => P (U' + s * (U - U'))) (f' := fun s => deriv P (U' + s * (U - U')) * (U - U'))
    (a := 0) (b := 1) (fun s _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
  · rw [intervalIntegral.integral_mul_const] at h
    simpa [segAvg] using h
  · have h1 : HasDerivAt (fun s : ℝ => U' + s * (U - U')) (U - U') s := by
      simpa using ((hasDerivAt_id' s).mul_const (U - U')).const_add U'
    exact ((hP.differentiable one_ne_zero _).hasDerivAt).comp s h1

private theorem segAvg_pos {g : ℝ → ℝ} (hg : Continuous g) {U₁ : ℝ}
    (hpos : ∀ U ∈ Icc U₁ 0, 0 < g U) {z : ℝ × ℝ} (h1 : z.1 ∈ Icc U₁ 0) (h2 : z.2 ∈ Icc U₁ 0) :
    0 < segAvg g z := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s hs => hpos _ ?_) one_pos
  have := (convex_Icc U₁ 0).add_smul_sub_mem h2 h1 ⟨hs.1.le, hs.2.le⟩
  simpa using this

/-- **The in-vacuum is Hadamard at the horizon.**  The two-point function `-(1/4π) log|v - v'|` of
the vacuum at past null infinity, carried through the star by the ray-tracing map `v = P(U)`, is
`-(1/4π) log|U - U'|` plus a `C²` function, whatever the details of the collapse (that is, of
`P`). -/
theorem in_vacuum_hadamard {P : ℝ → ℝ} (hP : ContDiff ℝ 3 P) {U₁ : ℝ} (hU₁ : U₁ ≤ 0)
    (hP' : ∀ U ∈ Icc U₁ 0, 0 < deriv P U) :
    ∃ w : ℝ → ℝ → ℂ,
      (∃ O : Set (ℝ × ℝ), IsOpen O ∧ Icc U₁ 0 ×ˢ Icc U₁ 0 ⊆ O ∧
        ContDiffOn ℝ 2 (Function.uncurry w) O) ∧
      ∀ U ∈ Icc U₁ 0, ∀ U' ∈ Icc U₁ 0, U ≠ U' →
        ((-(1 / (4 * Real.pi)) * Real.log |P U - P U'| : ℝ) : ℂ)
          = ((-(1 / (4 * Real.pi)) * Real.log |U - U'| : ℝ) : ℂ) + w U U' := by
  have _ := hU₁
  have hd : ContDiff ℝ 2 (deriv P) := by
    have h : ContDiff ℝ (2 + 1) P := by convert hP using 1; norm_num
    exact (contDiff_succ_iff_deriv.1 h).2.2
  have hQ := segAvg_contDiff hd
  refine ⟨fun U U' => ((-(1 / (4 * Real.pi)) * Real.log (segAvg (deriv P) (U, U')) : ℝ) : ℂ),
    ⟨{z | 0 < segAvg (deriv P) z}, isOpen_lt continuous_const hQ.continuous,
      fun z hz => segAvg_pos hd.continuous hP' hz.1 hz.2, ?_⟩, fun U hU U' hU' hne => ?_⟩
  · refine ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul ?_)
    exact hQ.contDiffOn.log fun z hz => ne_of_gt hz
  · have hp := segAvg_pos hd.continuous hP' (z := (U, U')) hU hU'
    rw [← segAvg_mul (hP.of_le (by norm_num)) U U', abs_mul, abs_of_pos hp,
      Real.log_mul hp.ne' (abs_ne_zero.2 (sub_ne_zero.2 hne))]
    push_cast
    ring

private theorem collapse_hasDerivAt_wp {c : ℝ → ℂ} (h1 : Continuous c) (h2 : HasCompactSupport c)
    (s : ℝ) : HasDerivAt (wp c) (wp (fun ω => -(I * ω) * c ω) s) s := by
  have hc' : Continuous (fun ω : ℝ => -(I * ω) * c ω) := by fun_prop
  have hs' : HasCompactSupport (fun ω : ℝ => -(I * ω) * c ω) := h2.mul_left
  have hn : ∀ ω x : ℝ, ‖cexp (-(I * ω * x))‖ = 1 := by
    intro ω x; simp [norm_exp]
  have hF : ∀ ω x : ℝ, HasDerivAt (fun x : ℝ => c ω * cexp (-(I * ω * x)))
      (-(I * ω) * c ω * cexp (-(I * ω * x))) x := by
    intro ω x
    have h : HasDerivAt (fun x : ℝ => -(I * ω * (x : ℂ))) (-(I * ω)) x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I * ω)).fun_neg
    convert h.cexp.const_mul (c ω) using 1
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := univ) (x₀ := s)
    (𝕜 := ℝ) (F := fun (x : ℝ) (ω : ℝ) => c ω * cexp (-(I * ω * x)))
    (F' := fun (x : ℝ) (ω : ℝ) => -(I * ω) * c ω * cexp (-(I * ω * x)))
    (bound := fun ω => ‖-(I * ω) * c ω‖) univ_mem
    (.of_forall fun x => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) h2.mul_right)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun ω x _ => by rw [norm_mul, hn, mul_one])
    (hc'.integrable_of_hasCompactSupport hs').norm
    (.of_forall fun ω x _ => hF ω x)
  exact key.2

private theorem collapse_norm_sub_sq_c (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (starRingEnd ℂ a * b).re := by
  have := norm_sub_sq (𝕜 := ℂ) a b
  rw [this, RCLike.inner_apply]
  simp only [RCLike.re_eq_complex_re]
  rw [mul_comm b]
  ring

private theorem collapse_integral_norm_sub_sq {a b : ℝ → ℂ} (ha : MemLp a 2) (hb : MemLp b 2) :
    Integrable (fun x => starRingEnd ℂ (a x) * b x) ∧
    ∫ x, ‖a x - b x‖ ^ 2 =
      (∫ x, ‖a x‖ ^ 2) + (∫ x, ‖b x‖ ^ 2) - 2 * (∫ x, starRingEnd ℂ (a x) * b x).re := by
  have hc : Integrable (fun x => starRingEnd ℂ (a x) * b x) := by
    have := ha.star.integrable_mul hb
    exact this
  have i1 : Integrable (fun x => ‖a x‖ ^ 2) := ha.integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun x => ‖b x‖ ^ 2) := hb.integrable_norm_pow (by norm_num)
  refine ⟨hc, ?_⟩
  simp only [collapse_norm_sub_sq_c]
  have i3 : Integrable (fun x => 2 * (starRingEnd ℂ (a x) * b x).re) := hc.re.const_mul 2
  have i4 : ∫ x, (starRingEnd ℂ (a x) * b x).re = (∫ x, starRingEnd ℂ (a x) * b x).re :=
    integral_re hc
  have i5 : Integrable (fun x => ‖a x‖ ^ 2 + ‖b x‖ ^ 2) := i1.add i2
  rw [integral_sub i5 i3, integral_add i1 i2, integral_const_mul, i4]

/-- Polarised Plancherel identity for `wp`, real part. -/
private theorem collapse_wp_polar {a b : ℝ → ℂ} (ha : Continuous a) (ha' : HasCompactSupport a)
    (hb : Continuous b) (hb' : HasCompactSupport b) :
    (∫ s, starRingEnd ℂ (wp a s) * wp b s).re
      = 2 * Real.pi * (∫ ω, starRingEnd ℂ (a ω) * b ω).re := by
  have a1 := ha.integrable_of_hasCompactSupport ha' (μ := volume)
  have b1 := hb.integrable_of_hasCompactSupport hb' (μ := volume)
  have a2 : MemLp a 2 := ha.memLp_of_hasCompactSupport ha'
  have b2 : MemLp b 2 := hb.memLp_of_hasCompactSupport hb'
  obtain ⟨m1, e1⟩ := wp_plancherel a1 a2
  obtain ⟨m2, e2⟩ := wp_plancherel b1 b2
  obtain ⟨-, e3⟩ := wp_plancherel (c := fun ω => a ω - b ω) (a1.sub b1) (a2.sub b2)
  have f : ∀ s, wp (fun ω => a ω - b ω) s = wp a s - wp b s := by
    intro s
    simp only [wp, sub_mul]
    rw [integral_sub]
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) ha'.mul_right
    · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hb'.mul_right
  simp only [f] at e3
  rw [(collapse_integral_norm_sub_sq m1 m2).2, (collapse_integral_norm_sub_sq a2 b2).2,
    e1, e2] at e3
  linarith

/-- The Klein–Gordon norm at future null infinity of the packet with profile `c` is
`4π ∫ ω |c(ω)|² dω`, so the normalisation used in the theorem is `(h, h) = 1`. -/
theorem packet_norm {c : ℝ → ℂ} (hc : IsPacket c) :
    kgNull (wp c) (wp c) = ((4 * Real.pi * ∫ ω, ω * ‖c ω‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := hc.cont
  have h2 := hc.compact
  have hc' : Continuous (fun ω : ℝ => -(I * ω) * c ω) := by fun_prop
  have hs' : HasCompactSupport (fun ω : ℝ => -(I * ω) * c ω) := h2.mul_left
  have hD : deriv (wp c) = wp (fun ω => -(I * ω) * c ω) :=
    funext fun s => (collapse_hasDerivAt_wp h1 h2 s).deriv
  have m1 := (wp_plancherel (h1.integrable_of_hasCompactSupport h2)
    (h1.memLp_of_hasCompactSupport h2)).1
  have m2 := (wp_plancherel (hc'.integrable_of_hasCompactSupport hs')
    (hc'.memLp_of_hasCompactSupport hs')).1
  have c3 := (collapse_integral_norm_sub_sq m2 m1).1
  have c4 := (collapse_integral_norm_sub_sq m1 m2).1
  set J := ∫ s, starRingEnd ℂ (wp (fun ω => -(I * ω) * c ω) s) * wp c s with hJ
  have j2 : ∫ s, starRingEnd ℂ (wp c s) * wp (fun ω => -(I * ω) * c ω) s = starRingEnd ℂ J := by
    rw [hJ, ← integral_conj]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [map_mul, conj_conj]; ring
  have key := collapse_wp_polar hc' hs' (b := fun ω => I * c ω) (by fun_prop) h2.mul_left
  have e1 : ∀ s, wp (fun ω => I * c ω) s = I * wp c s := by
    intro s
    simp only [wp, mul_assoc, integral_const_mul]
  have e2 : ∫ s, starRingEnd ℂ (wp (fun ω => -(I * ω) * c ω) s) * wp (fun ω => I * c ω) s
      = I * J := by
    rw [hJ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [e1]; ring
  have e3 : ∫ ω : ℝ, starRingEnd ℂ (-(I * ω) * c ω) * (I * c ω)
      = ((-∫ ω, ω * ‖c ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_neg]
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [map_mul, map_neg, conj_I, conj_ofReal]
    have := conj_mul' (c ω)
    simp only [RCLike.ofReal_alg, real_smul, mul_one]
    push_cast
    rw [← this]
    linear_combination (ω * (starRingEnd ℂ (c ω)) * c ω) * I_sq
  rw [e2, e3, ofReal_re, I_mul_re] at key
  have hk : kgNull (wp c) (wp c) = I * (starRingEnd ℂ J - J) := by
    rw [kgNull, hD, integral_sub c4 c3, j2]
  rw [hk, ← neg_sub, sub_conj, show 4 * Real.pi * ∫ ω, ω * ‖c ω‖ ^ 2 = 2 * J.im by
    linarith]
  push_cast
  linear_combination (-2 * (J.im : ℂ)) * I_sq

end Hawking
