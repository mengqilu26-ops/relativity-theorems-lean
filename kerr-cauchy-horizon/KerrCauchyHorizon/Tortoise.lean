import KerrCauchyHorizon.Radius

/-! # The tortoise coordinate -/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

/-! ## Auxiliary facts about the horizon radii -/

private theorem tort_ne {M a r : ℝ} (haM : |a| < M) (h : Delta M a r ≠ 0) :
    r - rPlus M a ≠ 0 ∧ r - rMinus M a ≠ 0 := by
  rw [Delta_eq haM] at h
  exact mul_ne_zero_iff.1 h

private theorem tort_M_pos {M a : ℝ} (haM : |a| < M) : 0 < M := (abs_nonneg a).trans_lt haM

private theorem tort_gap_pos {M a : ℝ} (haM : |a| < M) : 0 < rPlus M a - rMinus M a :=
  sub_pos.2 (rMinus_lt_rPlus haM)

/-! ## Derivatives -/

theorem hasDerivAt_timeShift {M a r : ℝ} (haM : |a| < M) (h : Delta M a r ≠ 0) :
    HasDerivAt (timeShift M a) (2 * M * r / Delta M a r) r := by
  obtain ⟨h1, h2⟩ := tort_ne haM h
  have hd := (tort_gap_pos haM).ne'
  have e1 := ((hasDerivAt_id r).sub_const (rPlus M a)).log h1
  have e2 := ((hasDerivAt_id r).sub_const (rMinus M a)).log h2
  have e := ((e1.const_mul (rPlus M a)).sub (e2.const_mul (rMinus M a))).const_mul
    (2 * M / (rPlus M a - rMinus M a))
  refine e.congr_deriv ?_
  rw [Delta_eq haM]
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_angleShift {M a r : ℝ} (haM : |a| < M) (h : Delta M a r ≠ 0) :
    HasDerivAt (angleShift M a) (a / Delta M a r) r := by
  obtain ⟨h1, h2⟩ := tort_ne haM h
  have hd := (tort_gap_pos haM).ne'
  have e1 := ((hasDerivAt_id r).sub_const (rPlus M a)).log h1
  have e2 := ((hasDerivAt_id r).sub_const (rMinus M a)).log h2
  have e := (e1.sub e2).const_mul (a / (rPlus M a - rMinus M a))
  refine e.congr_deriv ?_
  rw [Delta_eq haM]
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_tortoise {M a r : ℝ} (haM : |a| < M) (h : Delta M a r ≠ 0) :
    HasDerivAt (tortoise M a) ((r ^ 2 + a ^ 2) / Delta M a r) r := by
  refine ((hasDerivAt_id r).add (hasDerivAt_timeShift haM h)).congr_deriv ?_
  rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
  unfold Delta
  ring

theorem continuousOn_tortoise {M a : ℝ} (haM : |a| < M) :
    ContinuousOn (tortoise M a) (Ioo (rMinus M a) (rPlus M a)) := fun _ hr ↦
  (hasDerivAt_tortoise haM (Delta_neg haM hr).ne).continuousAt.continuousWithinAt

theorem strictAntiOn_tortoise {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    StrictAntiOn (tortoise M a) (Ioo (rMinus M a) (rPlus M a)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) (continuousOn_tortoise haM) fun r hr ↦ ?_
  rw [interior_Ioo] at hr
  have hD := Delta_neg haM hr
  rw [(hasDerivAt_tortoise haM hD.ne).deriv]
  have : 0 < a ^ 2 := by have := abs_pos.1 ha; positivity
  exact div_neg_of_pos_of_neg (by positivity) hD

/-! ## Limits at the horizons -/

private theorem tort_log_right (c : ℝ) :
    Tendsto (fun r ↦ Real.log (r - c)) (𝓝[≠] c) atBot := by
  refine Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun r : ℝ ↦ r - c) (𝓝 c) (𝓝 (c - c)) :=
      (continuous_id.sub continuous_const).tendsto c
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact sub_ne_zero.2 hr

theorem tendsto_tortoise_rMinus {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    Tendsto (tortoise M a) (𝓝[>] (rMinus M a)) atTop := by
  have hd := tort_gap_pos haM
  have hM := tort_M_pos haM
  have hm := rMinus_pos ha haM
  have hc : -(2 * M / (rPlus M a - rMinus M a) * rMinus M a) < 0 := by
    rw [neg_lt_zero]; positivity
  have h1 := ((tort_log_right (rMinus M a)).mono_left
    (nhdsWithin_mono _ fun r (hr : rMinus M a < r) ↦ hr.ne')).const_mul_atBot_of_neg hc
  have hne : rMinus M a - rPlus M a ≠ 0 := by linarith [hd] |> fun h : _ < (0:ℝ) ↦ h.ne
  have h2 : ContinuousAt (fun r ↦ r + 2 * M / (rPlus M a - rMinus M a) *
      (rPlus M a * Real.log (r - rPlus M a))) (rMinus M a) :=
    continuousAt_id.add (continuousAt_const.mul (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).log hne)))
  refine ((h2.tendsto.mono_left nhdsWithin_le_nhds).add_atTop h1).congr fun r ↦ ?_
  unfold tortoise timeShift
  ring

theorem tendsto_tortoise_rPlus {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    Tendsto (tortoise M a) (𝓝[<] (rPlus M a)) atBot := by
  have hd := tort_gap_pos haM
  have hM := tort_M_pos haM
  have hp : 0 < rPlus M a := (rMinus_pos ha haM).trans (rMinus_lt_rPlus haM)
  have hc : 0 < 2 * M / (rPlus M a - rMinus M a) * rPlus M a := by positivity
  have h1 := ((tort_log_right (rPlus M a)).mono_left
    (nhdsWithin_mono _ fun r (hr : r < rPlus M a) ↦ hr.ne)).const_mul_atBot hc
  have h2 : ContinuousAt (fun r ↦ r - 2 * M / (rPlus M a - rMinus M a) *
      (rMinus M a * Real.log (r - rMinus M a))) (rPlus M a) :=
    continuousAt_id.sub (continuousAt_const.mul (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).log hd.ne')))
  refine ((h2.tendsto.mono_left nhdsWithin_le_nhds).add_atBot h1).congr fun r ↦ ?_
  unfold tortoise timeShift
  ring

/-! ## The inverse function -/

theorem surjOn_two_mul_tortoise {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    SurjOn (fun r ↦ 2 * tortoise M a r) (Ioo (rMinus M a) (rPlus M a)) univ := by
  have hlt := rMinus_lt_rPlus haM
  refine ContinuousOn.surjOn_of_tendsto' (nonempty_Ioo.2 hlt)
    (continuousOn_const.mul (continuousOn_tortoise haM)) ?_ ?_
  · exact ((tendsto_tortoise_rMinus ha haM).const_mul_atTop two_pos).comp
      (tendsto_comp_coe_Ioo_atBot hlt |>.2 tendsto_id)
  · exact ((tendsto_tortoise_rPlus ha haM).const_mul_atBot two_pos).comp
      (tendsto_comp_coe_Ioo_atTop hlt |>.2 tendsto_id)

theorem radiusOf_mem {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) (s : ℝ) :
    radiusOf M a s ∈ Ioo (rMinus M a) (rPlus M a) :=
  Function.invFunOn_mem (surjOn_two_mul_tortoise ha haM (mem_univ s))

theorem tortoise_radiusOf {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) (s : ℝ) :
    2 * tortoise M a (radiusOf M a s) = s :=
  Function.invFunOn_eq (f := fun r ↦ 2 * tortoise M a r)
    (surjOn_two_mul_tortoise ha haM (mem_univ s))

theorem radiusOf_tortoise {M a r : ℝ} (ha : 0 < |a|) (haM : |a| < M)
    (hr : r ∈ Ioo (rMinus M a) (rPlus M a)) : radiusOf M a (2 * tortoise M a r) = r :=
  (strictAntiOn_tortoise ha haM).injOn (radiusOf_mem ha haM _) hr
    (mul_left_cancel₀ two_ne_zero (tortoise_radiusOf ha haM _))

/-- `radiusOf` compared with a radius in the interior. -/
theorem lt_radiusOf_iff {M a c s : ℝ} (ha : 0 < |a|) (haM : |a| < M)
    (hc : c ∈ Ioo (rMinus M a) (rPlus M a)) : c < radiusOf M a s ↔ s < 2 * tortoise M a c := by
  rw [← (strictAntiOn_tortoise ha haM).lt_iff_gt (radiusOf_mem ha haM s) hc]
  have h := tortoise_radiusOf ha haM s
  constructor <;> intro _ <;> linarith

theorem radiusOf_lt_iff {M a c s : ℝ} (ha : 0 < |a|) (haM : |a| < M)
    (hc : c ∈ Ioo (rMinus M a) (rPlus M a)) : radiusOf M a s < c ↔ 2 * tortoise M a c < s := by
  rw [← (strictAntiOn_tortoise ha haM).lt_iff_gt hc (radiusOf_mem ha haM s)]
  have h := tortoise_radiusOf ha haM s
  constructor <;> intro _ <;> linarith

theorem strictAnti_radiusOf {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    StrictAnti (radiusOf M a) := fun s t hst ↦ by
  rwa [radiusOf_lt_iff ha haM (radiusOf_mem ha haM s), tortoise_radiusOf ha haM]

theorem continuous_radiusOf {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    Continuous (radiusOf M a) := by
  refine continuous_iff_continuousAt.2 fun s ↦ tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · rcases le_or_gt c (rMinus M a) with h | h
    · exact Eventually.of_forall fun t ↦ h.trans_lt (radiusOf_mem ha haM t).1
    · have hc' : c ∈ Ioo (rMinus M a) (rPlus M a) := ⟨h, hc.trans (radiusOf_mem ha haM s).2⟩
      filter_upwards [Iio_mem_nhds ((lt_radiusOf_iff ha haM hc').1 hc)] with t ht
      exact (lt_radiusOf_iff ha haM hc').2 ht
  · rcases le_or_gt (rPlus M a) c with h | h
    · exact Eventually.of_forall fun t ↦ (radiusOf_mem ha haM t).2.trans_le h
    · have hc' : c ∈ Ioo (rMinus M a) (rPlus M a) := ⟨(radiusOf_mem ha haM s).1.trans hc, h⟩
      filter_upwards [Ioi_mem_nhds ((radiusOf_lt_iff ha haM hc').1 hc)] with t ht
      exact (radiusOf_lt_iff ha haM hc').2 ht

theorem tendsto_radiusOf_atTop {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    Tendsto (radiusOf M a) atTop (𝓝[>] (rMinus M a)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩, ?_⟩
  · exact Eventually.of_forall fun t ↦ hc.trans (radiusOf_mem ha haM t).1
  · rcases le_or_gt (rPlus M a) c with h | h
    · exact Eventually.of_forall fun t ↦ (radiusOf_mem ha haM t).2.trans_le h
    · filter_upwards [eventually_gt_atTop (2 * tortoise M a c)] with t ht
      exact (radiusOf_lt_iff ha haM ⟨hc, h⟩).2 ht
  · exact Eventually.of_forall fun t ↦ (radiusOf_mem ha haM t).1

theorem hasDerivAt_radiusOf {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) (s : ℝ) :
    HasDerivAt (radiusOf M a)
      (Delta M a (radiusOf M a s) / (2 * (radiusOf M a s ^ 2 + a ^ 2))) s := by
  have hD := Delta_neg haM (radiusOf_mem ha haM s)
  have ha2 : 0 < a ^ 2 := by have := abs_pos.1 ha; positivity
  have hq : 0 < radiusOf M a s ^ 2 + a ^ 2 := by positivity
  have h := HasDerivAt.of_local_left_inverse (continuous_radiusOf ha haM).continuousAt
    ((hasDerivAt_tortoise haM hD.ne).const_mul 2)
    (mul_ne_zero two_ne_zero (div_ne_zero hq.ne' hD.ne))
    (Eventually.of_forall fun t ↦ tortoise_radiusOf ha haM t)
  refine h.congr_deriv ?_
  have := hD.ne
  field_simp

end KerrCH
