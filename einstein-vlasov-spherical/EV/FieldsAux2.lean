/- Auxiliary lemmas for EV.Fields: `mm` and `DD` of a slice. -/
import EV.FieldsAux1

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Fld

variable {F R P : ℝ} {g : E3 → E3 → ℝ}

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem norm_smul_e0 (r : ℝ) : ‖r • e0‖ = |r| := by rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]

theorem norm_smul_e0' {r : ℝ} (hr : 0 ≤ r) : ‖r • e0‖ = r := by rw [norm_smul_e0, abs_of_nonneg hr]

theorem rho_congr (h : Slice F R P g) {x y : E3} (hxy : ‖x‖ = ‖y‖) : rho g x = rho g y := by
  rw [radial_eq (rho g) h.rho_symm x, radial_eq (rho g) h.rho_symm y, hxy]
theorem prs_congr (h : Slice F R P g) {x y : E3} (hxy : ‖x‖ = ‖y‖) : prs g x = prs g y := by
  rw [radial_eq (prs g) h.prs_symm x, radial_eq (prs g) h.prs_symm y, hxy]
theorem mm_congr (h : Slice F R P g) {x y : E3} (hxy : ‖x‖ = ‖y‖) : mm g x = mm g y := by
  rw [radial_eq (mm g) h.mm_symm x, radial_eq (mm g) h.mm_symm y, hxy]
theorem DD_congr (h : Slice F R P g) {x y : E3} (hxy : ‖x‖ = ‖y‖) : DD g x = DD g y := by
  rw [DD, DD, mm_congr h hxy, hxy]

theorem slice_mono (h : Slice F R P g) {R' : ℝ} (hR : R ≤ R') : Slice F R' P g :=
  ⟨h.cont, h.nonneg, h.le_F, h.symm, fun x v hx => ⟨(h.supp x v hx).1.trans hR, (h.supp x v hx).2⟩⟩

theorem exists_rho_bound (h : Slice F R P g) : ∃ Θ, 0 ≤ Θ ∧ ∀ x, rho g x ≤ Θ := by
  obtain ⟨C, -, hC⟩ := exists_rho_le P
  exact ⟨C * F, (h.rho_nonneg 0).trans (hC F R g h 0), hC F R g h⟩

theorem cont_int (h : Slice F R P g) (x : E3) : Continuous fun s : ℝ => s ^ 2 * rho g (s • x) := by
  have := h.rho_cont
  fun_prop

theorem mm_nonneg (h : Slice F R P g) (x : E3) : 0 ≤ mm g x := by
  unfold mm
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one
    (fun s _ => mul_nonneg (sq_nonneg _) (h.rho_nonneg _)))

theorem mm_le_aux (h : Slice F R P g) (Θ : ℝ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) {c : ℝ}
    (hc : c ∈ Icc (0:ℝ) 1) (hs : ∀ s, c < s → rho g (s • x) = 0) :
    mm g x ≤ 4 * π / 3 * Θ * c ^ 3 := by
  have hi := fun a b => (cont_int h x).intervalIntegrable (μ := volume) a b
  have h1 : ∫ s in (0:ℝ)..1, s ^ 2 * rho g (s • x) = ∫ s in (0:ℝ)..c, s ^ 2 * rho g (s • x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c 1)]
    rw [intervalIntegral.integral_zero_ae (a := c), add_zero]
    refine Eventually.of_forall fun s hs' => ?_
    rw [uIoc_of_le hc.2] at hs'
    rw [hs s hs'.1, mul_zero]
  have h2 : ∫ s in (0:ℝ)..c, s ^ 2 * rho g (s • x) ≤ ∫ s in (0:ℝ)..c, s ^ 2 * Θ := by
    refine intervalIntegral.integral_mono_on hc.1 (hi 0 c)
      ((by fun_prop : Continuous fun s : ℝ => s ^ 2 * Θ).intervalIntegrable _ _) fun s _ => ?_
    exact mul_le_mul_of_nonneg_left (hΘ _) (sq_nonneg _)
  have h3 : ∫ s in (0:ℝ)..c, s ^ 2 * Θ = Θ * c ^ 3 / 3 := by
    rw [intervalIntegral.integral_mul_const, integral_pow]; ring
  unfold mm
  rw [h1]
  calc 4 * π * ∫ s in (0:ℝ)..c, s ^ 2 * rho g (s • x) ≤ 4 * π * (Θ * c ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
    _ = _ := by ring

theorem pow_aux {r R : ℝ} (hR : 0 ≤ R) (hr : R ≤ r) (hr0 : 0 < r) {k : ℕ} (hk : k ≤ 3) :
    r ^ k * (R / r) ^ 3 ≤ R ^ k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  have h1 : R / r ≤ 1 := (div_le_one hr0).2 hr
  have h0 : 0 ≤ R / r := by positivity
  calc r ^ k * (R / r) ^ 3 = (r * (R / r)) ^ k * (R / r) ^ m := by rw [hm, pow_add, mul_pow]; ring
    _ = R ^ k * (R / r) ^ m := by rw [mul_div_cancel₀ _ hr0.ne']
    _ ≤ R ^ k * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) (by positivity)
    _ = R ^ k := mul_one _

theorem mm_le_crude (h : Slice F R P g) (Θ : ℝ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) :
    mm g x ≤ 4 * π / 3 * Θ := by
  have h2 : ∫ s in (0:ℝ)..1, s ^ 2 * rho g (s • x) ≤ ∫ s in (0:ℝ)..1, s ^ 2 * Θ := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((cont_int h x).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ => s ^ 2 * Θ).intervalIntegrable _ _) fun s _ => ?_
    exact mul_le_mul_of_nonneg_left (hΘ _) (sq_nonneg _)
  have h3 : ∫ s in (0:ℝ)..1, s ^ 2 * Θ = Θ / 3 := by
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring
  unfold mm
  calc 4 * π * ∫ s in (0:ℝ)..1, s ^ 2 * rho g (s • x) ≤ 4 * π * (Θ / 3) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (by positivity)
    _ = _ := by ring

theorem mm_le (h : Slice F R P g) (hR : 0 ≤ R) (Θ : ℝ) (hΘ : ∀ x, rho g x ≤ Θ) (k : ℕ)
    (hk : k ≤ 3) (x : E3) : ‖x‖ ^ k * mm g x ≤ 4 * π / 3 * Θ * R ^ k := by
  have hΘ0 : 0 ≤ Θ := (h.rho_nonneg 0).trans (hΘ 0)
  have hc : 0 ≤ 4 * π / 3 * Θ := by positivity
  have crude : ‖x‖ ≤ R → ‖x‖ ^ k * mm g x ≤ 4 * π / 3 * Θ * R ^ k := fun hx => by
    rw [mul_comm]
    exact mul_le_mul (mm_le_crude h Θ hΘ x) (pow_le_pow_left₀ (norm_nonneg _) hx k)
      (by positivity) hc
  rcases le_total ‖x‖ R with hx | hx
  · exact crude hx
  · rcases (norm_nonneg x).eq_or_lt with h0 | h0
    · exact crude (h0 ▸ hR)
    · have h1 := mm_le_aux h Θ hΘ x (c := R / ‖x‖) ⟨by positivity, (div_le_one h0).2 hx⟩ (fun s hs => by
        apply h.rho_supp
        rw [norm_smul, Real.norm_eq_abs]
        rw [div_lt_iff₀ h0] at hs
        exact hs.trans_le (mul_le_mul_of_nonneg_right (le_abs_self _) h0.le))
      calc ‖x‖ ^ k * mm g x ≤ ‖x‖ ^ k * (4 * π / 3 * Θ * (R / ‖x‖) ^ 3) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * π / 3 * Θ * (‖x‖ ^ k * (R / ‖x‖) ^ 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_aux hR hx h0 hk) hc

theorem mm_eq (r : ℝ) :
    r ^ 3 * mm g (r • e0) = 4 * π * ∫ s in (0:ℝ)..r, s ^ 2 * rho g (s • e0) := by
  have h1 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun s : ℝ => s ^ 2 * rho g (s • e0)) r
  rw [zero_mul, one_mul] at h1
  rw [← h1, mm, smul_eq_mul]
  have : ∀ s : ℝ, (s * r) ^ 2 * rho g ((s * r) • e0) = r ^ 2 * (s ^ 2 * rho g (s • r • e0)) := fun s => by
    rw [smul_smul]; ring
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem massIn_eq (h : Slice F R P g) (r : ℝ) (hr : 0 < r) :
    massIn g r = r ^ 3 * mm g (r • e0) := by
  rw [mm_eq, massIn, ← integral_indicator measurableSet_ball]
  set f : ℝ → ℝ := (Iio r).indicator (fun s => rho g (s • e0)) with hf
  have h1 : (Metric.ball (0:E3) r).indicator (rho g) = fun x => f ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ < r
    · rw [indicator_of_mem (by simpa using hx), hf, indicator_of_mem (by exact hx)]
      exact rho_congr h (by rw [norm_smul_e0' (norm_nonneg _)])
    · rw [indicator_of_notMem (by simpa using hx), hf, indicator_of_notMem (by exact hx)]
  have h2 : ∫ y in Ioi (0:ℝ), y ^ (Module.finrank ℝ E3 - 1) • f y
      = ∫ s in (0:ℝ)..r, s ^ 2 * rho g (s • e0) := by
    have h3 : (fun y : ℝ => y ^ (Module.finrank ℝ E3 - 1) • f y)
        = (Iio r).indicator (fun s => s ^ 2 * rho g (s • e0)) := by
      funext y
      by_cases hy : y ∈ Iio r <;> simp [hf, hy]
    rw [h3, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, intervalIntegral.integral_of_le hr.le,
      integral_Ioc_eq_integral_Ioo]
  rw [h1, integral_fun_norm_addHaar volume f, h2]
  have h4 : (volume : Measure E3).real (Metric.ball 0 1) = π * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ π * 4 / 3)]
  rw [h4]
  simp only [finrank_euclideanSpace, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem hasFDerivAt_mm (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3) :
    HasFDerivAt (mm g) ((4 * π) • ∫ s in (0:ℝ)..1, (s ^ 3) • fderiv ℝ (rho g) (s • x)) x := by
  have hr := h.rho_c1 hc
  have hr' : Continuous (fderiv ℝ (rho g)) := hr.continuous_fderiv one_ne_zero
  have hrc := h.rho_cont
  refine HasFDerivAt.const_mul (fld_hasFDerivAt_iint (O := univ)
    (G := fun p : E3 × ℝ => p.2 ^ 2 * rho g (p.2 • p.1))
    (G' := fun p : E3 × ℝ => p.2 ^ 3 • fderiv ℝ (rho g) (p.2 • p.1)) isOpen_univ ?_ ?_ ?_
    (fun _ _ => mem_univ _)) _
  · exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.continuousOn (by fun_prop)
  · rintro ⟨q, s⟩ -
    have h1 : HasFDerivAt (rho g) (fderiv ℝ (rho g) (s • q)) (s • q) :=
      (hr.differentiable one_ne_zero _).hasFDerivAt
    have h2 := (h1.comp q ((hasFDerivAt_id q).const_smul s)).const_mul (s ^ 2)
    refine h2.congr_fderiv ?_
    ext y
    simp
    ring

theorem mm_cont (h : Slice F R P g) : Continuous (mm g) := by
  have := h.rho_cont
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x (s:ℝ) => s ^ 2 * rho g (s • x)) ?_ 0 1)
  show Continuous fun p : E3 × ℝ => p.2 ^ 2 * rho g (p.2 • p.1)
  fun_prop

theorem mm_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) : ContDiff ℝ 1 (mm g) := by
  have hr := h.rho_c1 hc
  rw [contDiff_iff_contDiffAt]
  intro x
  refine contDiffAt_const.mul (fld_contDiffAt_iint (O := univ)
    (G := fun p : E3 × ℝ => p.2 ^ 2 * rho g (p.2 • p.1)) isOpen_univ ?_ (fun _ _ => mem_univ _))
  exact ContDiff.contDiffOn (by fun_prop)

theorem fderiv_mm (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x y : E3) :
    fderiv ℝ (mm g) x y = 4 * π * ∫ s in (0:ℝ)..1, s ^ 3 * fderiv ℝ (rho g) (s • x) y := by
  have hr' : Continuous (fderiv ℝ (rho g)) := (h.rho_c1 hc).continuous_fderiv one_ne_zero
  rw [(hasFDerivAt_mm h hc x).fderiv]
  change (4 * π) * ((∫ s in (0:ℝ)..1, (s ^ 3) • fderiv ℝ (rho g) (s • x)) y) = _
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem hasFDerivAt_norm' {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 h0)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  refine h1.congr_fderiv ?_
  ext y
  simp
  field_simp

theorem hasFDerivAt_mm_radial (h : Slice F R P g) (x : E3) (hx : x ≠ 0) :
    HasFDerivAt (mm g) (((4 * π * rho g x - 3 * mm g x) / ‖x‖ ^ 2) • innerSL ℝ x) x := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hc : Continuous fun s : ℝ => s ^ 2 * rho g (s • e0) := cont_int h e0
  have h1 : HasDerivAt (fun r : ℝ => (r ^ 3)⁻¹ * (4 * π * ∫ s in (0:ℝ)..r, s ^ 2 * rho g (s • e0)))
      ((4 * π * rho g x - 3 * mm g x) / ‖x‖) ‖x‖ := by
    have h2 := (((hasDerivAt_pow 3 ‖x‖).inv (pow_ne_zero 3 h0.ne')).mul
      ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 ‖x‖)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_mul (4 * π)))
    refine h2.congr_deriv ?_
    rw [← mm_eq, ← rho_congr h (x := x) (y := ‖x‖ • e0) (by rw [norm_smul_e0' h0.le]),
      ← mm_congr h (x := x) (y := ‖x‖ • e0) (by rw [norm_smul_e0' h0.le])]
    simp
    field_simp
    ring
  have h3 := h1.comp_hasFDerivAt x (hasFDerivAt_norm' hx)
  have h4 : mm g =ᶠ[𝓝 x] (fun r : ℝ => (r ^ 3)⁻¹ * (4 * π * ∫ s in (0:ℝ)..r, s ^ 2 * rho g (s • e0)))
      ∘ fun y => ‖y‖ := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    have hy : 0 < ‖y‖ := norm_pos_iff.2 hy
    simp only [Function.comp]
    rw [← mm_eq, ← mm_congr h (x := y) (y := ‖y‖ • e0) (by rw [norm_smul_e0' hy.le])]
    field_simp
  refine (h3.congr_of_eventuallyEq h4).congr_fderiv ?_
  rw [smul_smul]
  congr 1
  field_simp

theorem fderiv_mm_radial (h : Slice F R P g) (x y : E3) (hx : x ≠ 0) :
    fderiv ℝ (mm g) x y = (4 * π * rho g x - 3 * mm g x) * ⟪x, y⟫ / ‖x‖ ^ 2 := by
  rw [(hasFDerivAt_mm_radial h x hx).fderiv]
  simp
  ring

theorem hasFDerivAt_DD (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3) :
    HasFDerivAt (DD g) ((2 * mm g x - 8 * π * rho g x) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (mm g) (fderiv ℝ (mm g) x) x :=
    ((mm_c1 h hc).differentiable one_ne_zero x).hasFDerivAt
  have h2 := ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul 2).mul h1).const_sub 1)
  refine h2.congr_fderiv ?_
  ext y
  by_cases hx : x = 0
  · subst hx; simp
  · have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have := fderiv_mm_radial h x y hx
    simp [this]
    field_simp
    ring

theorem DD_le_one (h : Slice F R P g) (x : E3) : DD g x ≤ 1 := by
  have := mm_nonneg h x
  unfold DD
  have : 0 ≤ 2 * ‖x‖ ^ 2 * mm g x := by positivity
  linarith

theorem DD_cont (h : Slice F R P g) : Continuous (DD g) := by
  have := mm_cont h
  unfold DD
  fun_prop

theorem DD_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) : ContDiff ℝ 1 (DD g) := by
  have := mm_c1 h hc
  exact contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℝ)).mul this)

theorem exists_le_DD (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) : ∃ δ > 0, ∀ x, δ ≤ DD g x := by
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_rho_bound h
  have h' := slice_mono h (le_max_left R 0)
  set C := 4 * π / 3 * Θ * (max R 0) ^ 3 with hC
  have hC0 : 0 ≤ C := by have := le_max_right R 0; positivity
  obtain ⟨x0, -, hx0⟩ := (isCompact_closedBall (0:E3) (4 * C + 1)).exists_isMinOn
    ⟨0, by simp; positivity⟩ (DD_cont h).continuousOn
  refine ⟨min (DD g x0) (1 / 2), lt_min (hD x0) (by norm_num), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 4 * C + 1
  · exact (min_le_left _ _).trans (hx0 (by simpa using hx))
  · push Not at hx
    have h3 := mm_le h' (le_max_right R 0) Θ hΘ 3 le_rfl x
    have hx1 : 0 < ‖x‖ := by linarith
    have h4 : ‖x‖ ^ 2 * mm g x ≤ 1 / 4 := by
      have : ‖x‖ * (‖x‖ ^ 2 * mm g x) ≤ ‖x‖ * (1 / 4) := by
        calc ‖x‖ * (‖x‖ ^ 2 * mm g x) = ‖x‖ ^ 3 * mm g x := by ring
          _ ≤ C := h3
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_left this hx1
    refine (min_le_right _ _).trans ?_
    unfold DD
    linarith

end Fld
end EV
