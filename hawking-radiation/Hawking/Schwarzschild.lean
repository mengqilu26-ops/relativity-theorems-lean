import Hawking.Defs

/-! # The Schwarzschild exterior: tortoise coordinate, barrier, Kruskal coordinate -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

theorem surfaceGravity_eq {M : ℝ} (hM : 0 < M) : surfaceGravity M = 1 / (4 * M) := by
  have h : HasDerivAt (lapse M) (0 - (0 * (2 * M) - 2 * M * 1) / (2 * M) ^ 2) (2 * M) :=
    (hasDerivAt_const _ (1 : ℝ)).sub
      ((hasDerivAt_const _ (2 * M)).div (hasDerivAt_id _) (by simpa using hM.ne'))
  rw [surfaceGravity, h.deriv]
  field_simp
  ring

private theorem lapse_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) : 0 < lapse M r := by
  have hr0 : 0 < r := by linarith
  rw [lapse, sub_pos, div_lt_one hr0]
  exact hr

private theorem tortoise_arg_pos {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    0 < r / (2 * M) - 1 := by
  rw [sub_pos, one_lt_div (by positivity)]
  exact hr

private theorem hasDerivAt_tortoise {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    HasDerivAt (tortoise M) (lapse M r)⁻¹ r := by
  have hr0 : 0 < r := by linarith
  have ha := tortoise_arg_pos hM hr
  have h : HasDerivAt (tortoise M) (1 + 2 * M * (1 / (2 * M) / (r / (2 * M) - 1))) r :=
    (hasDerivAt_id r).add
      (((((hasDerivAt_id r).div_const (2 * M)).sub_const 1).log ha.ne').const_mul (2 * M))
  convert h using 1
  have h2 : r - 2 * M ≠ 0 := by linarith
  have h3 : r / (2 * M) - 1 = (r - 2 * M) / (2 * M) := by field_simp
  have h4 : lapse M r = (r - 2 * M) / r := by rw [lapse]; field_simp
  rw [h3, h4]
  field_simp
  ring

private theorem strictMonoOn_tortoise {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (tortoise M) (Ioi (2 * M)) := by
  intro a ha b hb hab
  have h1 : a / (2 * M) - 1 < b / (2 * M) - 1 := by gcongr
  have h2 := Real.log_lt_log (tortoise_arg_pos hM ha) h1
  unfold tortoise
  gcongr

private theorem tortoise_special {M : ℝ} (hM : 0 < M) (K : ℝ) :
    tortoise M (2 * M * (1 + Real.exp K)) = 2 * M * (1 + Real.exp K + K) := by
  have : 2 * M * (1 + Real.exp K) / (2 * M) - 1 = Real.exp K := by field_simp; ring
  rw [tortoise, this, Real.log_exp]
  ring

private theorem surjOn_tortoise {M : ℝ} (hM : 0 < M) (x : ℝ) :
    ∃ r ∈ Ioi (2 * M), tortoise M r = x := by
  set K := |x| / (2 * M) + 2 with hK
  have hKM : 2 * M * K = |x| + 4 * M := by rw [hK]; field_simp; ring
  have hK0 : 0 ≤ K := by positivity
  have hlt : ∀ L : ℝ, 2 * M < 2 * M * (1 + Real.exp L) := fun L => by
    have := mul_pos hM (Real.exp_pos L)
    linarith
  have hab : 2 * M * (1 + Real.exp (-K)) ≤ 2 * M * (1 + Real.exp K) := by
    have : Real.exp (-K) ≤ Real.exp K := Real.exp_le_exp.2 (by linarith)
    gcongr
  have hc : ContinuousOn (tortoise M) (Icc (2 * M * (1 + Real.exp (-K))) (2 * M * (1 + Real.exp K))) :=
    fun r hr => (hasDerivAt_tortoise hM ((hlt _).trans_le hr.1)).continuousAt.continuousWithinAt
  have hx : x ∈ Icc (tortoise M (2 * M * (1 + Real.exp (-K))))
      (tortoise M (2 * M * (1 + Real.exp K))) := by
    rw [tortoise_special hM, tortoise_special hM]
    have h1 : Real.exp (-K) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 := Real.exp_pos K
    have h3 := mul_le_mul_of_nonneg_left h1 hM.le
    have h4 := mul_pos hM h2
    have h5 := neg_abs_le x
    have h6 := le_abs_self x
    constructor <;> nlinarith
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc hab hc hx
  exact ⟨r, (hlt _).trans_le hr.1, h⟩

/-- `radius M` inverts the tortoise coordinate. -/
theorem radius_spec {M : ℝ} (hM : 0 < M) (x : ℝ) :
    2 * M < radius M x ∧ tortoise M (radius M x) = x :=
  ⟨Function.invFunOn_mem (surjOn_tortoise hM x), Function.invFunOn_eq (surjOn_tortoise hM x)⟩

theorem radius_tortoise {M r : ℝ} (hM : 0 < M) (hr : 2 * M < r) :
    radius M (tortoise M r) = r :=
  (strictMonoOn_tortoise hM).injOn (radius_spec hM _).1 hr (radius_spec hM _).2

private theorem strictMono_radius {M : ℝ} (hM : 0 < M) : StrictMono (radius M) := by
  intro x y hxy
  by_contra h
  have := (strictMonoOn_tortoise hM).monotoneOn (radius_spec hM y).1 (radius_spec hM x).1
    (not_lt.1 h)
  rw [(radius_spec hM y).2, (radius_spec hM x).2] at this
  linarith

private theorem continuous_radius {M : ℝ} (hM : 0 < M) : Continuous (radius M) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine continuousAt_of_monotoneOn_of_image_mem_nhds
    ((strictMono_radius hM).monotone.monotoneOn univ) univ_mem ?_
  refine mem_of_superset (Ioi_mem_nhds (radius_spec hM x).1) fun r hr => ?_
  exact ⟨tortoise M r, mem_univ _, radius_tortoise hM hr⟩

theorem hasDerivAt_radius {M : ℝ} (hM : 0 < M) (x : ℝ) :
    HasDerivAt (radius M) (lapse M (radius M x)) x := by
  have h := HasDerivAt.of_local_left_inverse (continuous_radius hM).continuousAt
    (hasDerivAt_tortoise hM (radius_spec hM x).1)
    (inv_ne_zero (lapse_pos hM (radius_spec hM x).1).ne')
    (Eventually.of_forall fun y => (radius_spec hM y).2)
  rwa [inv_inv] at h

private theorem exp_radius {M : ℝ} (hM : 0 < M) (x : ℝ) :
    Real.exp (x / (2 * M)) =
      Real.exp (radius M x / (2 * M)) * (radius M x / (2 * M) - 1) := by
  obtain ⟨h1, h2⟩ := radius_spec hM x
  have ha := tortoise_arg_pos hM h1
  have h3 : x / (2 * M) = radius M x / (2 * M) + Real.log (radius M x / (2 * M) - 1) := by
    nth_rewrite 1 [← h2]
    rw [tortoise]
    field_simp
  rw [h3, Real.exp_add, Real.exp_log ha]

/-- **Kruskal coordinates.**  With `U = -e^{-κu}`, `W = e^{κv}`, `κ` the surface gravity, the
`(t,r)` part of the metric is `-f du dv = -(2M/r) e^{-r/2M} κ⁻² dU dW`, whose coefficient is smooth
and nonzero at the horizon `r = 2M`.  This is the identity behind it. -/
theorem kruskal_metric {M : ℝ} (hM : 0 < M) (u v : ℝ) :
    lapse M (radius M ((v - u) / 2)) =
      (2 * M / radius M ((v - u) / 2)) * Real.exp (-(radius M ((v - u) / 2)) / (2 * M))
        * (surfaceGravity M)⁻¹ ^ 2
        * deriv (kruskalU (surfaceGravity M)) u
        * deriv (fun v => Real.exp (surfaceGravity M * v)) v := by
  set κ := surfaceGravity M with hκ
  have hκ' : κ = 1 / (4 * M) := surfaceGravity_eq hM
  have hκ0 : κ ≠ 0 := by rw [hκ']; positivity
  have d1 : HasDerivAt (kruskalU κ) (-(Real.exp (-(κ * u)) * (-(κ * 1)))) u :=
    (((hasDerivAt_id u).const_mul κ).neg.exp).neg
  have d2 : HasDerivAt (fun v => Real.exp (κ * v)) (Real.exp (κ * v) * (κ * 1)) v :=
    ((hasDerivAt_id v).const_mul κ).exp
  rw [d1.deriv, d2.deriv]
  have hE := exp_radius hM ((v - u) / 2)
  have hE2 : Real.exp (-(κ * u)) * Real.exp (κ * v) = Real.exp ((v - u) / 2 / (2 * M)) := by
    rw [← Real.exp_add, hκ']; congr 1; field_simp; ring
  have hr := (radius_spec hM ((v - u) / 2)).1
  set r := radius M ((v - u) / 2)
  have hr0 : 0 < r := by linarith
  have hE3 : Real.exp (-r / (2 * M)) * Real.exp (r / (2 * M)) = 1 := by
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  calc lapse M r = 2 * M / r * 1 * (r / (2 * M) - 1) := by rw [lapse]; field_simp
    _ = 2 * M / r * Real.exp (-r / (2 * M)) * (Real.exp (r / (2 * M)) * (r / (2 * M) - 1)) := by
      rw [← hE3]; ring
    _ = 2 * M / r * Real.exp (-r / (2 * M)) * (Real.exp (-(κ * u)) * Real.exp (κ * v)) := by
      rw [hE2, hE]
    _ = _ := by field_simp

/-- The antiderivative `ℓ(ℓ+1)/r + M/r²` of `-V` as a function of `x`. -/
private def tailR (M : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (l * (l + 1) : ℝ) / radius M x + M / radius M x ^ 2

private theorem hasDerivAt_tailR {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    HasDerivAt (tailR M l) (-potential M l x) x := by
  have hr : 0 < radius M x := by linarith [(radius_spec hM x).1]
  have hd := hasDerivAt_radius hM x
  have h := ((hasDerivAt_const x (l * (l + 1) : ℝ)).fun_div hd hr.ne').fun_add
    ((hasDerivAt_const x M).fun_div (hd.fun_pow 2) (by positivity))
  refine HasDerivAt.congr_deriv (f := tailR M l) h ?_
  rw [potential, barrier]
  simp only [lapse]
  field_simp
  ring

private theorem radius_le {M : ℝ} (hM : 0 < M) (x : ℝ) : x / 2 + 2 * M ≤ radius M x := by
  obtain ⟨h1, h2⟩ := radius_spec hM x
  have ha := tortoise_arg_pos hM h1
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha) (by positivity : 0 ≤ 2 * M)
  have h4 : 2 * M * (radius M x / (2 * M) - 1 - 1) = radius M x - 4 * M := by field_simp; ring
  rw [tortoise] at h2
  linarith

private theorem radius_sub_le {M : ℝ} (hM : 0 < M) (x : ℝ) :
    radius M x / (2 * M) - 1 ≤ Real.exp (x / (2 * M)) := by
  rw [exp_radius hM x]
  have h1 := (radius_spec hM x).1
  have hr : 0 < radius M x := by linarith
  exact le_mul_of_one_le_left (tortoise_arg_pos hM h1).le (Real.one_le_exp (by positivity))

private theorem tendsto_radius_atTop {M : ℝ} (hM : 0 < M) : Tendsto (radius M) atTop atTop :=
  tendsto_atTop_mono (radius_le hM)
    (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const (by norm_num)))

private theorem tailR_nonneg {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) : 0 ≤ tailR M l x := by
  have hr : 0 < radius M x := by linarith [(radius_spec hM x).1]
  unfold tailR
  positivity

private theorem tailR_le {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    tailR M l x ≤ (l * (l + 1) + 1 : ℝ) / radius M x := by
  have h1 := (radius_spec hM x).1
  have hr : 0 < radius M x := by linarith
  have : M / radius M x ^ 2 ≤ 1 / radius M x := by
    rw [div_le_div_iff₀ (by positivity) hr]
    nlinarith
  rw [tailR, add_div]
  gcongr

private theorem tendsto_tailR_atTop {M : ℝ} (hM : 0 < M) (l : ℕ) :
    Tendsto (tailR M l) atTop (𝓝 0) :=
  squeeze_zero (tailR_nonneg hM l) (tailR_le hM l) ((tendsto_radius_atTop hM).const_div_atTop _)

/-- The left tail. -/
private def tailL (M : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  (l * (l + 1) : ℝ) / (2 * M) + M / (2 * M) ^ 2 - tailR M l x

private theorem hasDerivAt_tailL {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    HasDerivAt (tailL M l) (potential M l x) x := by
  exact ((hasDerivAt_tailR hM l x).const_sub
    ((l * (l + 1) : ℝ) / (2 * M) + M / (2 * M) ^ 2)).congr_deriv (neg_neg _)

private theorem tailL_nonneg {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) : 0 ≤ tailL M l x := by
  have h1 := (radius_spec hM x).1
  rw [tailL, tailR, sub_nonneg]
  gcongr

private theorem tailL_le {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    tailL M l x ≤ (l * (l + 1) + 1 : ℝ) / (2 * M) * Real.exp (x / (2 * M)) := by
  have h1 := (radius_spec hM x).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (radius_sub_le hM x) (by positivity))
  rw [tailL, tailR]
  set r := radius M x
  have hr : 0 < r := by linarith
  have e1 : (l * (l + 1) : ℝ) / (2 * M) - (l * (l + 1) : ℝ) / r
      ≤ (l * (l + 1) : ℝ) / (2 * M) * (r / (2 * M) - 1) := by
    have : (l * (l + 1) : ℝ) / (2 * M) - (l * (l + 1) : ℝ) / r
      = (l * (l + 1) : ℝ) / r * (r / (2 * M) - 1) := by field_simp
    rw [this]
    have := tortoise_arg_pos hM h1
    gcongr
  have e2 : M / (2 * M) ^ 2 - M / r ^ 2 ≤ 1 / (2 * M) * (r / (2 * M) - 1) := by
    have : 1 / (2 * M) * (r / (2 * M) - 1) - (M / (2 * M) ^ 2 - M / r ^ 2)
      = (r - 2 * M) ^ 2 * (r + M) / (4 * M ^ 2 * r ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (r - 2 * M) ^ 2 * (r + M) / (4 * M ^ 2 * r ^ 2) := by positivity
    linarith
  have : (l * (l + 1) + 1 : ℝ) / (2 * M) * (r / (2 * M) - 1) =
    (l * (l + 1) : ℝ) / (2 * M) * (r / (2 * M) - 1) + 1 / (2 * M) * (r / (2 * M) - 1) := by ring
  linarith

private theorem tendsto_tailL_atBot {M : ℝ} (hM : 0 < M) (l : ℕ) :
    Tendsto (tailL M l) atBot (𝓝 0) := by
  refine squeeze_zero (tailL_nonneg hM l) (tailL_le hM l) ?_
  rw [← mul_zero ((l * (l + 1) + 1 : ℝ) / (2 * M))]
  exact (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (by positivity))).const_mul _

private theorem potential_nonneg {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) : 0 ≤ potential M l x := by
  have h1 := (radius_spec hM x).1
  have hr : 0 < radius M x := by linarith
  have := lapse_pos hM h1
  rw [lapse] at this
  rw [potential, barrier]
  positivity

private theorem continuous_potential {M : ℝ} (hM : 0 < M) (l : ℕ) :
    Continuous (potential M l) := by
  have hr : ∀ x, radius M x ≠ 0 := fun x => by linarith [(radius_spec hM x).1]
  have hc := continuous_radius hM
  unfold potential barrier
  fun_prop (disch := simp [hr])

private theorem potential_le {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    potential M l x ≤ (l * (l + 1) : ℝ) / (2 * M) ^ 2 + 2 * M / (2 * M) ^ 3 := by
  have h1 := (radius_spec hM x).1
  have hr : 0 < radius M x := by linarith
  have h2 : 1 - 2 * M / radius M x ≤ 1 := by
    have : 0 ≤ 2 * M / radius M x := by positivity
    linarith
  rw [potential, barrier]
  refine (mul_le_of_le_one_left (by positivity) h2).trans ?_
  gcongr

private theorem integrableOn_potential_Ioi {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    IntegrableOn (potential M l) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg' (l := (l * (l + 1) : ℝ) / (2 * M) + M / (2 * M) ^ 2 - 0)
    (fun y _ => hasDerivAt_tailL hM l y) (fun y _ => potential_nonneg hM l y)
    ((tendsto_tailR_atTop hM l).const_sub _)

private theorem integrableOn_potential_Iic {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    IntegrableOn (potential M l) (Iic x) := by
  have hc := continuous_potential hM l
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (tailL M l x) x
    (fun y => (hc.intervalIntegrable y x).1) tendsto_id
    (Eventually.of_forall fun y => ?_)
  simp_rw [Real.norm_of_nonneg (potential_nonneg hM l _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_tailL hM l y)
    (hc.intervalIntegrable _ _)]
  linarith [tailL_nonneg hM l y]

private theorem integral_potential_Ioi {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    ∫ y in Ioi x, potential M l y = tailR M l x := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hasDerivAt_tailL hM l y)
    (integrableOn_potential_Ioi hM l x) ((tendsto_tailR_atTop hM l).const_sub _), tailL]
  ring

private theorem integral_potential_Iic {M : ℝ} (hM : 0 < M) (l : ℕ) (x : ℝ) :
    ∫ y in Iic x, potential M l y = tailL M l x := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => hasDerivAt_tailL hM l y)
    (integrableOn_potential_Iic hM l x) (tendsto_tailL_atBot hM l), sub_zero]

private theorem continuous_tailR {M : ℝ} (hM : 0 < M) (l : ℕ) : Continuous (tailR M l) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tailR hM l x).continuousAt

private theorem continuous_tailL {M : ℝ} (hM : 0 < M) (l : ℕ) : Continuous (tailL M l) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tailL hM l x).continuousAt

private theorem integrableOn_tailL_sq {M : ℝ} (hM : 0 < M) (l : ℕ) :
    IntegrableOn (fun x => tailL M l x ^ 2) (Iic 0) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Iic (a := 1 / M) (by positivity) 0).const_mul
    (((l * (l + 1) + 1 : ℝ) / (2 * M)) ^ 2)) ((continuous_tailL hM l).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (tailL_nonneg hM l x) (tailL_le hM l x) 2).trans_eq ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  field_simp

private theorem integrableOn_tailR_sq {M : ℝ} (hM : 0 < M) (l : ℕ) :
    IntegrableOn (fun x => tailR M l x ^ 2) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h0 : ∀ x : ℝ, 0 ≤ x → 0 < x / 2 + 2 * M := fun x hx => by positivity
  have hI : IntegrableOn (fun x : ℝ => (1 / 2) / (x / 2 + 2 * M) ^ 2) (Ioi 0) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun x => -(x / 2 + 2 * M)⁻¹) (l := -0)
      (fun x hx => ?_) (fun x hx => by positivity) ?_
    · have := ((((hasDerivAt_id x).div_const 2).add_const (2 * M)).inv (h0 x hx).ne').neg
      refine this.congr_deriv ?_
      simp only [id]
      ring
    · exact (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
        (tendsto_id.atTop_div_const (by norm_num)))).neg
  refine Integrable.mono' (hI.const_mul (2 * (l * (l + 1) + 1 : ℝ) ^ 2))
    ((continuous_tailR hM l).pow 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
  have hx' := h0 x (le_of_lt hx)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : tailR M l x ≤ (l * (l + 1) + 1 : ℝ) / (x / 2 + 2 * M) :=
    (tailR_le hM l x).trans (by have := radius_le hM x; gcongr)
  refine (pow_le_pow_left₀ (tailR_nonneg hM l x) h2 2).trans_eq ?_
  rw [div_pow]
  ring

/-- The Schwarzschild barrier satisfies everything the scattering theory needs. -/
theorem shortRange_potential {M : ℝ} (hM : 0 < M) (l : ℕ) : ShortRange (potential M l) where
  cont := continuous_potential hM l
  nonneg := potential_nonneg hM l
  bdd := ⟨_, potential_le hM l⟩
  integrable := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (integrableOn_potential_Iic hM l 0).union (integrableOn_potential_Ioi hM l 0)
  left_tail := by
    simp_rw [integral_potential_Iic hM l]
    exact integrableOn_tailL_sq hM l
  right_tail := by
    simp_rw [integral_potential_Ioi hM l]
    exact integrableOn_tailR_sq hM l

/-- **Separation of variables.**  For `Φ = r⁻¹ h(t, r_*(r)) Y` with `Δ_{S²} Y = -ℓ(ℓ+1) Y`,
the Schwarzschild wave operator
`□Φ = -f⁻¹ ∂_t²Φ + r⁻² ∂_r (r² f ∂_r Φ) + r⁻² Δ_{S²} Φ` equals
`-(f r)⁻¹ (∂_t² h - ∂_x² h + V_ℓ h) Y`.  Here `hxx`, `htt` are the second derivatives of `h`. -/
theorem wave_operator_separation {M : ℝ} (hM : 0 < M) (l : ℕ) (h hx hxx htt : ℝ → ℝ → ℂ) (t : ℝ)
    (h1 : ∀ x, HasDerivAt (fun x => h t x) (hx t x) x)
    (h2 : ∀ x, HasDerivAt (fun x => hx t x) (hxx t x) x)
    (h3 : ∀ x, iteratedDeriv 2 (fun t => h t x) t = htt t x)
    (h4 : ∀ x, ContDiff ℝ 2 (fun t => h t x)) {r : ℝ} (hr : 2 * M < r) :
    -((lapse M r)⁻¹ : ℂ) * iteratedDeriv 2 (fun t => h t (tortoise M r) / r) t
      + ((r ^ 2)⁻¹ : ℂ) * deriv (fun r : ℝ => (r ^ 2 * lapse M r : ℂ)
          * deriv (fun r : ℝ => h t (tortoise M r) / r) r) r
      - (l * (l + 1) / r ^ 2 : ℂ) * (h t (tortoise M r) / r)
    = -((lapse M r * r : ℂ)⁻¹) * (htt t (tortoise M r) - hxx t (tortoise M r)
        + potential M l (tortoise M r) * h t (tortoise M r)) := by
  have hr0 : 0 < r := by linarith
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hl := lapse_pos hM hr
  have hlC : (lapse M r : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hid : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := fun s =>
    (hasDerivAt_id s).ofReal_comp
  -- the inner derivative
  have inner : ∀ s : ℝ, 2 * M < s → deriv (fun r : ℝ => h t (tortoise M r) / r) s =
      (hx t (tortoise M s) * (lapse M s : ℂ)⁻¹ * s - h t (tortoise M s)) / (s : ℂ) ^ 2 := by
    intro s hs
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : s ≠ 0)
    have d1 : HasDerivAt (fun r : ℝ => h t (tortoise M r)) _ s :=
      (h1 (tortoise M s)).scomp s (hasDerivAt_tortoise hM hs)
    rw [(d1.fun_div (hid s) hsC).deriv]
    simp only [Complex.real_smul]
    push_cast
    ring
  have outer : (fun r : ℝ => (r ^ 2 * lapse M r : ℂ)
      * deriv (fun r : ℝ => h t (tortoise M r) / r) r) =ᶠ[𝓝 r]
      fun s : ℝ => hx t (tortoise M s) * s - (1 - 2 * M / s : ℂ) * h t (tortoise M s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith [mem_Ioi.1 hs] : s ≠ 0)
    have hlC : (lapse M s : ℂ) ≠ 0 := by exact_mod_cast (lapse_pos hM hs).ne'
    have hle : (1 - 2 * M / s : ℂ) = lapse M s := by rw [lapse]; push_cast; ring
    rw [inner s hs, hle]
    field_simp
  have d1 : HasDerivAt (fun r : ℝ => h t (tortoise M r)) _ r :=
    (h1 (tortoise M r)).scomp r (hasDerivAt_tortoise hM hr)
  have d2 : HasDerivAt (fun r : ℝ => hx t (tortoise M r)) _ r :=
    (h2 (tortoise M r)).scomp r (hasDerivAt_tortoise hM hr)
  have d3 : HasDerivAt (fun s : ℝ => (1 - 2 * M / s : ℂ)) _ r :=
    (hasDerivAt_const r (1 : ℂ)).fun_sub ((hasDerivAt_const r (2 * M : ℂ)).fun_div (hid r) hrC)
  have hle : (lapse M r : ℂ) = 1 - 2 * M / r := by rw [lapse]; push_cast; ring
  rw [outer.deriv_eq, ((d2.fun_mul (hid r)).fun_sub (d3.fun_mul d1)).deriv, iteratedDeriv_div_const, h3,
    potential, radius_tortoise hM hr, barrier]
  simp only [Complex.real_smul]
  have hlap : (1 - 2 * M / r : ℝ) = lapse M r := rfl
  rw [hlap, ← hle]
  push_cast
  field_simp
  ring

end Hawking
