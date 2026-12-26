import KerrModeStability.RealFreqEnergy
import KerrModeStability.Main

/-!
# Mode stability for real frequencies, `s = 0` (Shlapentokh-Rothman 2015)

A real-frequency mode is `IsModeSolution M a 0 ω m ψ` (see `Defs.lean`) with `Im ω = 0`, `ω ≠ 0`:
the radial function solves the radial equation on `r > r₊`, `e^{i k r_*} R` is smooth up to
`r = r₊`, and `r e^{-iωr_*} R` converges as `r → ∞`.  For `s = 0` and real `ω ≠ 0` plain
convergence is the right outgoing condition: it says nothing about derivatives (they are derived in
`RealFreqAsymp.lean`), and it excludes the incoming wave `e^{-iωr_*}/r`
(`incoming_wave_not_outgoing`), which for `Im ω > 0` it would exclude by growth instead.

`real_mode_stability`: for `|a| < M` there is no nontrivial such mode, for every real `ω ≠ 0`,
superradiant frequencies and `ω = mΩ_H` included.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

/-! ### The boundary conditions at real frequencies -/

/-- A nonconstant pure phase has no limit. -/
lemma rf_no_limit {l L : Filter ℝ} [L.NeBot] {rs : ℝ → ℝ} {β : ℝ} (hβ : β ≠ 0)
    (hL : ∀ t : ℝ, Tendsto (fun x => x + t) L L) (hrs : L ≤ map rs l) (c : ℂ) :
    ¬ Tendsto (fun r => Complex.exp (Complex.I * β * (rs r : ℂ))) l (𝓝 c) := by
  intro h
  have h1 : Tendsto (fun x : ℝ => Complex.exp (Complex.I * β * (x : ℂ))) L (𝓝 c) :=
    by
    refine Tendsto.mono_left ?_ hrs
    rw [tendsto_map'_iff]
    exact h
  have h2 := h1.comp (hL (Real.pi / β))
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  have h3 : Tendsto (fun x : ℝ => -Complex.exp (Complex.I * β * (x : ℂ))) L (𝓝 c) := by
    refine h2.congr fun x => ?_
    simp only [Function.comp]
    rw [show Complex.I * β * ((x + Real.pi / β : ℝ) : ℂ) =
      Complex.I * β * (x : ℂ) + Real.pi * Complex.I by push_cast; field_simp, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have h4 : c = -c := tendsto_nhds_unique h3 h1.neg
  have h5 : c = 0 := self_eq_neg.1 h4
  have h6 := h1.norm
  rw [h5, norm_zero] at h6
  have h7 : Tendsto (fun x : ℝ => ‖Complex.exp (Complex.I * β * (x : ℂ))‖) L (𝓝 1) := by
    refine tendsto_const_nhds.congr fun x => ?_
    rw [Complex.norm_exp]; simp
  exact zero_ne_one (tendsto_nhds_unique h6 h7)

lemma rf_rs_continuousOn {M a : ℝ} {rs : ℝ → ℝ} (hrs : IsTortoise M a rs) :
    ContinuousOn rs (Ioi (rPlus M a)) := fun r hr => (hrs r hr).continuousAt.continuousWithinAt

lemma rf_rs_atTop {M a : ℝ} (ha : |a| < M) {rs : ℝ → ℝ} (hrs : IsTortoise M a rs) :
    (atTop : Filter ℝ) ≤ map rs atTop := by
  intro S hS
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 (mem_map.1 hS)
  set N' := max N (rPlus M a + 1) with hN'
  have h1 : rPlus M a < N' := by have := le_max_right N (rPlus M a + 1); linarith
  have hlim : Tendsto rs atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (rs N' - N') tendsto_id)
    filter_upwards [eventually_ge_atTop N'] with r hr
    have := radial_rs_sub_id_mono ha hrs (mem_Ioi.2 h1) (mem_Ioi.2 (h1.trans_le hr)) hr
    simp only [id] at this ⊢; linarith
  refine mem_atTop_sets.2 ⟨rs N', fun x hx => ?_⟩
  obtain ⟨r1, hr1, hr1'⟩ := ((eventually_ge_atTop N').and
    (hlim.eventually (eventually_ge_atTop x))).exists
  obtain ⟨r, hr, hrx⟩ := intermediate_value_Icc hr1
    ((rf_rs_continuousOn hrs).mono fun y hy => h1.trans_le hy.1) ⟨hx, hr1'⟩
  rw [← hrx]
  exact hN r ((le_max_left _ _).trans hr.1)

lemma rf_rs_atBot {M a : ℝ} (ha : |a| < M) {rs : ℝ → ℝ} (hrs : IsTortoise M a rs) :
    (atBot : Filter ℝ) ≤ map rs (𝓝[>] (rPlus M a)) := by
  obtain ⟨hM, h2, h3, h4, h5, h6⟩ := radial_geom ha
  set rp := rPlus M a with hrp
  set rm := rMinus M a with hrm
  have hrp0 : 0 < rp := by linarith
  set c := rp ^ 2 / (1 + (rp - rm)) with hc
  have hc0 : 0 < c := by have : 0 < rp - rm := by linarith
                         positivity
  have hmono : MonotoneOn (fun r => rs r - c * Real.log (r - rp)) (Ioc rp (rp + 1)) := by
    have hd : ∀ r, rp < r → HasDerivAt (fun r => rs r - c * Real.log (r - rp))
        ((r ^ 2 + a ^ 2) / Delta M a r - c * (1 / (r - rp))) r := fun r hr =>
      (hrs r hr).sub ((((hasDerivAt_id r).sub_const rp).log (sub_pos.2 hr).ne').const_mul c)
    refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
      (fun r hr => (hd r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => (hd r (interior_subset hr).1).differentiableAt.differentiableWithinAt) ?_
    intro r hr
    obtain ⟨hr1, hr2⟩ := interior_subset hr
    rw [(hd r hr1).deriv, sub_nonneg, radial_Delta_eq ha, ← hrp, ← hrm, hc]
    have q1 : 0 < r - rp := by linarith
    have q2 : 0 < r - rm := by linarith
    have q3 : 0 < rp - rm := by linarith
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have w1 : rp ^ 2 ≤ r ^ 2 + a ^ 2 := by nlinarith [sq_nonneg a]
    have w2 : (r - rp) * (r - rm) ≤ (1 + (rp - rm)) * (r - rp) := by nlinarith
    exact mul_le_mul w1 w2 (by positivity) (by positivity)
  have hlim : Tendsto rs (𝓝[>] rp) atBot := by
    have hlog : Tendsto (fun r => Real.log (r - rp)) (𝓝[>] rp) atBot := by
      refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Continuous fun r : ℝ => r - rp := by fun_prop
        simpa using (this.tendsto rp).mono_left (nhdsWithin_le_nhds (s := Ioi rp))
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.2 (mem_Ioi.1 hr)
    refine tendsto_atBot_mono' _ ?_
      (tendsto_atBot_add_const_right _ (rs (rp + 1)) (hlog.const_mul_atBot hc0))
    filter_upwards [Ioc_mem_nhdsGT (lt_add_one rp)] with r hr
    have := hmono hr (right_mem_Ioc.2 (lt_add_one rp)) hr.2
    simp only [add_sub_cancel_left, Real.log_one, mul_zero, sub_zero] at this
    linarith
  intro S hS
  obtain ⟨u, hu, huS⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (mem_map.1 hS)
  have hu : rp < u := hu
  refine mem_atBot_sets.2 ⟨rs u, fun x hx => ?_⟩
  obtain ⟨r1, hr1, hr1'⟩ := ((show ∀ᶠ r in 𝓝[>] rp, r ∈ Ioc rp u from Ioc_mem_nhdsGT hu).and
    (hlim.eventually (eventually_le_atBot x))).exists
  obtain ⟨r, hr, hrx⟩ := intermediate_value_Icc hr1.2
    ((rf_rs_continuousOn hrs).mono fun y hy => hr1.1.trans_le hy.1) ⟨hr1', hx⟩
  rw [← hrx]
  exact huS ⟨hr1.1.trans_le hr.1, hr.2⟩

/-- The outgoing wave `e^{iωr_*}/r` satisfies the outgoing condition. -/
theorem outgoing_wave_outgoing (ω : ℂ) (rs : ℝ → ℝ) :
    OutgoingAtInfinity 0 ω rs (fun r => Complex.exp (Complex.I * ω * (rs r : ℂ)) / r) := by
  refine ⟨1, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [Complex.exp_neg]
  have := Complex.exp_ne_zero (Complex.I * ω * (rs r : ℂ))
  norm_num
  field_simp

/-- At real `ω ≠ 0` the incoming wave `e^{-iωr_*}/r` violates the outgoing condition. -/
theorem incoming_wave_not_outgoing {M a : ℝ} (ha : |a| < M) {rs : ℝ → ℝ}
    (hrs : IsTortoise M a rs) {w : ℝ} (hw : w ≠ 0) :
    ¬ OutgoingAtInfinity 0 (w : ℂ) rs
      (fun r => Complex.exp (-(Complex.I * w * (rs r : ℂ))) / r) := by
  rintro ⟨c, hc⟩
  refine rf_no_limit (β := -(2 * w)) (neg_ne_zero.2 (mul_ne_zero two_ne_zero hw))
    (fun t => tendsto_atTop_add_const_right _ t tendsto_id) (rf_rs_atTop ha hrs) c (hc.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e : Complex.exp (Complex.I * ((-(2 * w) : ℝ) : ℂ) * (rs r : ℂ)) =
      Complex.exp (-(Complex.I * w * (rs r : ℂ))) * Complex.exp (-(Complex.I * w * (rs r : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]
  norm_num
  field_simp

/-- The ingoing wave `e^{-ikr_*}` satisfies the horizon condition. -/
theorem ingoing_wave_ingoing (M a : ℝ) (ω : ℂ) (m : ℤ) (rs : ℝ → ℝ) :
    IngoingAtHorizon M a 0 ω m rs
      (fun r => Complex.exp (-(Complex.I * kH M a ω m * (rs r : ℂ)))) := by
  refine ⟨fun _ => 1, contDiffOn_const, fun r _ => ?_⟩
  rw [zpow_zero, one_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- At real `ω ≠ mΩ_H` the wave `e^{ikr_*}` coming out of the horizon violates the horizon
condition. -/
theorem outgoing_wave_not_ingoing {M a : ℝ} (ha : |a| < M) {rs : ℝ → ℝ}
    (hrs : IsTortoise M a rs) {w : ℝ} {m : ℤ} (hk : w - m * OmegaH M a ≠ 0) :
    ¬ IngoingAtHorizon M a 0 (w : ℂ) m rs
      (fun r => Complex.exp (Complex.I * kH M a w m * (rs r : ℂ))) := by
  rintro ⟨g, hg, h⟩
  have hc : Tendsto g (𝓝[>] (rPlus M a)) (𝓝 (g (rPlus M a))) :=
    (hg.continuousOn _ self_mem_Ici).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  refine rf_no_limit (β := 2 * (w - m * OmegaH M a)) (mul_ne_zero two_ne_zero hk)
    (fun t => tendsto_atBot_add_const_right _ t tendsto_id) (rf_rs_atBot ha hrs) _ (hc.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [← h r hr, zpow_zero, one_mul, ← Complex.exp_add]
  congr 1
  unfold kH
  push_cast
  ring

/-! ### Reduction of the radial problem -/

/-- `Φ - ω r_*` converges at infinity. -/
lemma rf_phase_tendsto {M a : ℝ} (ha : |a| < M) (ω : ℂ) (m : ℤ) {rs : ℝ → ℝ}
    (hrs : IsTortoise M a rs) :
    ∃ θ : ℂ, Tendsto (fun r => radialPhi M a ω m rs r - ω * (rs r : ℂ)) atTop (𝓝 θ) := by
  obtain ⟨hM, h2, h3, h4, h5, h6⟩ := radial_geom ha
  set r0 := 2 * rPlus M a with hr0
  have hr0p : 0 < r0 := by linarith
  have hder : ∀ r ∈ Ioi r0, HasDerivAt (fun r => radialPhi M a ω m rs r - ω * (rs r : ℂ))
      (-(a * m : ℂ) / ((Delta M a r : ℝ) : ℂ)) r := by
    intro r hr
    have hr' : rPlus M a < r := by have : r0 < r := hr; linarith
    have hD : ((Delta M a r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (radial_Delta_pos ha hr').ne'
    refine ((radial_hasDerivAt_phi ha ω m hrs hr').sub
      ((hrs r hr').ofReal_comp.const_mul ω)).congr_deriv ?_
    unfold Kr
    push_cast
    field_simp
    ring
  refine ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hder ?_⟩
  refine rf_integrable (C := 4 * ‖(a * m : ℂ)‖) hr0p ?_ ?_
  · intro r hr
    have hr' : rPlus M a < r := by have : r0 < r := hr; linarith
    have hD : ((Delta M a r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (radial_Delta_pos ha hr').ne'
    exact (continuousAt_const.div (radial_hasDerivAt_Delta M a r).continuousAt
      hD).continuousWithinAt
  · intro r hr
    have hr' : rPlus M a < r := by linarith
    have hpos := radial_Delta_pos ha hr'
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_le_div_iff₀ hpos (by nlinarith)]
    have : r ^ 2 ≤ 4 * Delta M a r := by
      rw [radial_Delta_eq ha]
      have q1 : r / 2 ≤ r - rPlus M a := by linarith
      have q2 : r / 2 ≤ r - rMinus M a := by linarith
      nlinarith [mul_le_mul q1 q2 (by linarith) (by linarith)]
    nlinarith [norm_nonneg (a * m : ℂ)]

/-- Version of `exists_sol_of_radialMode'` for `s = 0` and real `ω`, keeping the information on the
weight and the outgoing condition. -/
theorem exists_sol_of_radialMode_real {M a : ℝ} (ha : |a| < M) {m : ℤ} {w : ℝ} {lam : ℂ}
    {R : ℝ → ℂ} (hR : IsRadialMode M a 0 w m lam R) :
    ∃ (F : ℕ → ℝ → ℂ) (v : ℝ → ℂ) (c : ℂ),
      IsSol (rPlus M a - rMinus M a) (rMinus M a) w
        (2 * (M : ℂ) * (rMinus M a : ℂ) * w - (a : ℂ) * (m : ℂ)) lam 0 F ∧
      IsWeight (rPlus M a - rMinus M a) (rMinus M a) w
        (2 * (M : ℂ) * (rMinus M a : ℂ) * w - (a : ℂ) * (m : ℂ)) v ∧
      (∀ z, rPlus M a - rMinus M a < z → ‖v z‖ = 1) ∧
      Tendsto (fun z : ℝ => (z : ℂ) * (v z * F 0 z)) atTop (𝓝 c) ∧
      ∀ r, rPlus M a < r → F 0 (r - rMinus M a) = 0 → R r = 0 := by
  obtain ⟨rs, hrs, ⟨g, hg, hgR⟩, hout⟩ := hR.boundary
  obtain ⟨hM, h2, h3, h4, h5, h6⟩ := radial_geom ha
  set rp := rPlus M a with hrp
  set rm := rMinus M a with hrm
  set Φ := radialPhi M a w m rs with hΦdef
  let f : ℝ → ℂ := fun r => g r * Complex.exp (Complex.I * (radialChi M a m r : ℂ))
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ici rp) := by
    refine hg.mul (ContDiffOn.cexp (contDiffOn_const.mul ?_))
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (radial_contDiffOn_chi ha m)
  have hfR : ∀ r, rp < r → f r = Complex.exp (Complex.I * Φ r) * R r := by
    intro r hr
    have e : Complex.exp (Complex.I * Φ r) = Complex.exp (Complex.I * kH M a w m * (rs r : ℂ)) *
        Complex.exp (Complex.I * (radialChi M a m r : ℂ)) := by
      rw [← Complex.exp_add, hΦdef, radialPhi]; congr 1; ring
    simp only [f]
    rw [← hgR r hr, e, zpow_zero]; ring
  have hRf : ∀ r, rp < r → R r = Complex.exp (-Complex.I * Φ r) * f r := by
    intro r hr
    rw [hfR r hr, neg_mul, Complex.exp_neg]
    have h1 := Complex.exp_ne_zero (Complex.I * Φ r)
    field_simp
  let f' : ℝ → ℂ := fun z => f (z + rm)
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' (Ici (rp - rm)) := by
    refine hf.comp (contDiffOn_id.add contDiffOn_const) fun z hz => ?_
    simp only [mem_Ici] at hz ⊢; linarith
  obtain ⟨hcont, hder⟩ := radial_iter hf'
  have hder0 : ∀ n, ∀ r, rp < r →
      HasDerivAt (fun x => iteratedDerivWithin n f' (Ici (rp - rm)) (x - rm))
        (iteratedDerivWithin (n + 1) f' (Ici (rp - rm)) (r - rm)) r := fun n r hr =>
    (hder n (r - rm) (by linarith)).comp_sub_const r rm
  have hzero : ∀ x, iteratedDerivWithin 0 f' (Ici (rp - rm)) (x - rm) = f x := fun x => by
    simp [f']
  have hw := radial_isWeight ha (m := m) (ω := (w : ℂ)) (by simp) hrs
  obtain ⟨θ, hθ⟩ := rf_phase_tendsto ha (w : ℂ) m hrs
  obtain ⟨c, hc⟩ := hout
  refine ⟨fun n => iteratedDerivWithin n f' (Ici (rp - rm)),
    fun z => Complex.exp (-(2 * Complex.I) * Φ (z + rm)), 1 * Complex.exp (-Complex.I * θ) * c,
    ⟨hcont, hder, ?_⟩, hw, ?_, ?_, ?_⟩
  · intro z hz
    have hr : rp < z + rm := by linarith
    have hd0 : ∀ r, rp < r → HasDerivAt f
        (iteratedDerivWithin 1 f' (Ici (rp - rm)) (r - rm)) r := fun r hr =>
      (hder0 0 r hr).congr_of_eventuallyEq (Eventually.of_forall fun x => (hzero x).symm)
    have h := radial_transformed_ode ha hR.ode (fun r hr => radial_hasDerivAt_phi ha w m hrs hr)
      (fun r hr => by rw [hRf r hr]; simp [hΦdef]) hd0 hr (hder0 1 (z + rm) hr)
    rw [radial_Kr_eq ha, radial_Delta_shift ha] at h
    have h0 : f (z + rm) = iteratedDerivWithin 0 f' (Ici (rp - rm)) z := by simp [f']
    rw [h0, add_sub_cancel_right] at h
    have h5' : (rPlus M a : ℂ) + rMinus M a = 2 * M := by exact_mod_cast h5
    unfold Pz Qz
    push_cast at h ⊢
    linear_combination h - iteratedDerivWithin 1 f' (Ici (rp - rm)) z * h5'
  · intro z _
    rw [hΦdef, radial_norm_weight]
    simp
  · have hshift : Tendsto (fun z : ℝ => z + rm) atTop atTop :=
      tendsto_atTop_add_const_right _ rm tendsto_id
    have t1 : Tendsto (fun r : ℝ => ((r - rm : ℝ) : ℂ) / r) atTop (𝓝 1) := by
      have : Tendsto (fun r : ℝ => 1 - rm * r⁻¹) atTop (𝓝 (1 - rm * 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul _)
      have h' := (Complex.continuous_ofReal.tendsto _).comp this
      simp only [mul_zero, sub_zero, Complex.ofReal_one] at h'
      refine h'.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with r hr
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [Function.comp]
      push_cast
      field_simp
    have t2 : Tendsto (fun r => Complex.exp (-Complex.I * (Φ r - w * (rs r : ℂ)))) atTop
        (𝓝 (Complex.exp (-Complex.I * θ))) :=
      (Complex.continuous_exp.tendsto _).comp (hθ.const_mul _)
    refine (((t1.mul t2).mul hc).comp hshift).congr' ?_
    filter_upwards [eventually_gt_atTop (rp - rm), eventually_gt_atTop 0] with z hz hz0
    have hr : rp < z + rm := by linarith
    have hr0 : ((z + rm : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 0 < z + rm by linarith).ne'
    have e0 : iteratedDerivWithin 0 f' (Ici (rp - rm)) z = f (z + rm) := by simp [f']
    simp only [Function.comp]
    rw [e0, hfR _ hr]
    have e1 : Complex.exp (-(2 * Complex.I) * Φ (z + rm)) * Complex.exp (Complex.I * Φ (z + rm)) =
        Complex.exp (-Complex.I * (Φ (z + rm) - w * (rs (z + rm) : ℂ))) *
          Complex.exp (-(Complex.I * w * (rs (z + rm) : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have e2 : ((z + rm : ℝ) : ℂ) ^ (1 + 2 * (0 : ℤ)) = ((z + rm : ℝ) : ℂ) := by simp
    rw [e2, ← mul_assoc (Complex.exp (-(2 * Complex.I) * Φ (z + rm))), e1, add_sub_cancel_right]
    field_simp
  · intro r hr h
    simp only [hzero] at h
    rw [hRf r hr, h, mul_zero]

/-! ### The separation constant is real -/

/-- At real `ω ≠ 0` the separation constant of a nontrivial spheroidal harmonic is real. -/
theorem angular_real {a w : ℝ} {s m : ℤ} {lam : ℂ} {S : ℝ → ℂ} (hw : w ≠ 0)
    (hS : IsSpheroidalHarmonic a s w m lam S) (hne : ∃ θ ∈ Ioo 0 Real.pi, S θ ≠ 0) :
    lam.im = 0 := by
  obtain ⟨T, hT, hE⟩ := angular_smooth_ext hS
  have hode := angular_ode_congr hS.ode hE
  obtain ⟨θ₀, hθ₀, hS₀⟩ := hne
  rw [hE hθ₀] at hS₀
  by_contra hlam
  set q := w * lam.im with hq
  have hq0 : q ≠ 0 := mul_ne_zero hw hlam
  set J : ℝ → ℝ := fun x : ℝ => q * ((starRingEnd ℂ) (w : ℂ) *
        ((Real.sin x : ℂ) * deriv T x * (starRingEnd ℂ) (T x))).im with hJ
  have hD : ∀ θ ∈ Ioo 0 Real.pi,
      HasDerivAt J (-(q ^ 2 * (Real.sin θ * Complex.normSq (T θ)))) θ := by
    intro θ hθ
    refine ((angular_flux_deriv hT hode hθ).const_mul q).congr_deriv ?_
    have : ((starRingEnd ℂ) (w : ℂ) * (lam + s)).im = q := by simp [hq]
    rw [this]
    simp only [Complex.ofReal_im]
    ring
  have hnn : ∀ θ ∈ Ioo 0 Real.pi, 0 ≤ q ^ 2 * (Real.sin θ * Complex.normSq (T θ)) := fun θ hθ =>
    mul_nonneg (sq_nonneg _)
      (mul_nonneg (Real.sin_pos_of_mem_Ioo hθ).le (Complex.normSq_nonneg _))
  have hcont : Continuous J := by
    have c1 : Continuous (deriv T) := hT.continuous_deriv (by norm_num)
    have c2 : Continuous T := hT.continuous
    exact continuous_const.mul (Complex.continuous_im.comp (continuous_const.mul
      (((Complex.continuous_ofReal.comp Real.continuous_sin).mul c1).mul
        (Complex.continuous_conj.comp c2))))
  have hanti : AntitoneOn J (Icc 0 Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
    · rw [interior_Icc]
      exact fun θ hθ => (hD θ hθ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro θ hθ
      rw [(hD θ hθ).deriv]
      linarith [hnn θ hθ]
  have hJ0 : J 0 = 0 := by simp [hJ]
  have hJπ : J Real.pi = 0 := by simp [hJ]
  have hzero : ∀ θ ∈ Ioo 0 Real.pi, J θ = 0 := by
    intro θ hθ
    have h1 := hanti (left_mem_Icc.2 Real.pi_pos.le) (Ioo_subset_Icc_self hθ) hθ.1.le
    have h2 := hanti (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 Real.pi_pos.le) hθ.2.le
    rw [hJ0] at h1
    rw [hJπ] at h2
    exact le_antisymm h1 h2
  have hd0 : HasDerivAt J 0 θ₀ := by
    refine (hasDerivAt_const θ₀ (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hθ₀] with x hx using hzero x hx
  have h1 := (hD θ₀ hθ₀).unique hd0
  have h2 : 0 < q ^ 2 * (Real.sin θ₀ * Complex.normSq (T θ₀)) :=
    mul_pos (by positivity) (mul_pos (Real.sin_pos_of_mem_Ioo hθ₀) (Complex.normSq_pos.2 hS₀))
  linarith

/-! ### Main theorems -/

/-- Radial form: for real `ω ≠ 0` and real `λ` the radial equation (`s = 0`) has no nontrivial
solution that is ingoing at the horizon and outgoing at infinity. -/
theorem real_radialMode_eq_zero {M a : ℝ} (ha : |a| < M) {m : ℤ} {w l : ℝ} (hw : w ≠ 0)
    {R : ℝ → ℂ} (hR : IsRadialMode M a 0 w m l R) : ∀ r, rPlus M a < r → R r = 0 := by
  obtain ⟨-, -, h3, h4, -, -⟩ := radial_geom ha
  obtain ⟨F, v, c, hF, hv, hv1, hT, hback⟩ := exists_sol_of_radialMode_real ha hR
  have hκ : 2 * (M : ℂ) * (rMinus M a : ℂ) * w - (a : ℂ) * (m : ℂ) =
      ((2 * M * rMinus M a * w - a * m : ℝ) : ℂ) := by push_cast; ring
  rw [hκ] at hF hv
  intro r hr
  exact hback r hr (rf_sol_eq_zero (sub_pos.2 h3) h4 hw hF hv hv1 hT _ (by linarith))

/-- **Mode stability at real frequencies, `s = 0`** (Shlapentokh-Rothman 2015): for `|a| < M` and
real `ω ≠ 0` every mode solution of the scalar wave equation vanishes on the exterior. -/
theorem real_mode_stability {M a : ℝ} (ha : |a| < M) {m : ℤ} {ω : ℂ} (hω : ω.im = 0) (h0 : ω ≠ 0)
    {ψ : ℝ → ℝ → ℝ → ℝ → ℂ} (hψ : IsModeSolution M a 0 ω m ψ) :
    ∀ t r θ φ : ℝ, rPlus M a < r → θ ∈ Ioo 0 Real.pi → ψ t r θ φ = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w : ℝ, ω = w := ⟨ω.re, Complex.ext rfl (by simp [hω])⟩
  have hw : w ≠ 0 := by exact_mod_cast h0
  obtain ⟨lam, S, R, hS, hR, hform⟩ := hψ
  intro t r θ φ hr hθ
  rw [hform t r θ φ hr hθ]
  by_cases h : S θ = 0
  · simp [h]
  · obtain ⟨l, rfl⟩ : ∃ l : ℝ, lam = l :=
      ⟨lam.re, Complex.ext rfl (by simp [angular_real hw hS ⟨θ, hθ, h⟩])⟩
    simp [real_radialMode_eq_zero ha hw hR r hr]

/-- For `s = 0` and `|a| < M` there is no nontrivial mode solution with `Im ω ≥ 0`, `ω ≠ 0`. -/
theorem scalar_mode_stability {M a : ℝ} (ha : |a| < M) :
    ¬ ∃ (m : ℤ) (ω : ℂ) (ψ : ℝ → ℝ → ℝ → ℝ → ℂ), 0 ≤ ω.im ∧ ω ≠ 0 ∧ IsModeSolution M a 0 ω m ψ ∧
      ∃ t r θ φ : ℝ, rPlus M a < r ∧ θ ∈ Ioo 0 Real.pi ∧ ψ t r θ φ ≠ 0 := by
  rintro ⟨m, ω, ψ, hω, h0, hψ, t, r, θ, φ, hr, hθ, hne⟩
  rcases hω.eq_or_lt with h | h
  · exact hne (real_mode_stability ha h.symm h0 hψ t r θ φ hr hθ)
  · exact hne (mode_stability ha 0 h hψ t r θ φ hr hθ)

end KerrModeStability
