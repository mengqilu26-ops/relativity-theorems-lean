import TrappedSurfaceFormation.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef

/-!
# One-dimensional focusing estimates and linear algebra of `2 × 2` Gram matrices
-/

open Set Filter Topology MeasureTheory
open scoped Matrix

noncomputable section

namespace ShortPulse

/-- The squared norm of the shear is nonnegative. -/
theorem gShearSq_nonneg {G K : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) (hK : K.IsSymm) :
    0 ≤ gShearSq G K := by
  have ha : 0 < G 0 0 := hG.diag_pos
  have hc : 0 < G 1 1 := hG.diag_pos
  have hdet : 0 < G.det := hG.det_pos
  have hGs : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply 0 1
  have hKs : K 1 0 = K 0 1 := hK.apply 0 1
  have hD : 0 < G 0 0 * G 1 1 - G 0 1 ^ 2 := by
    have h := hdet
    rw [Matrix.det_fin_two, hGs] at h
    nlinarith [h]
  -- the numerator of the squared norm, and its representation as a sum of squares
  set a := G 0 0
  set b := G 0 1
  set c := G 1 1
  set p := K 0 0
  set q := K 0 1
  set s := K 1 1
  have hE : 0 ≤ (c * p - a * s) ^ 2 / 2 + 2 * (c * q - b * s) * (a * q - b * p) := by
    have hac : 0 < 2 * (a * c) := by positivity
    have key : 2 * (a * c) *
        ((c * p - a * s) ^ 2 / 2 + 2 * (c * q - b * s) * (a * q - b * p)) =
        (2 * (a * c) * q - b * (c * p + a * s)) ^ 2 +
          (a * c - b ^ 2) * (c * p - a * s) ^ 2 := by ring
    refine nonneg_of_mul_nonneg_right ?_ hac
    rw [key]
    positivity
  have hval : gShearSq G K = (G.det⁻¹) ^ 2 *
      ((c * p - a * s) ^ 2 / 2 + 2 * (c * q - b * s) * (a * q - b * p)) := by
    simp only [gShearSq, gTr, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv',
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hGs, hKs]
    ring
  rw [hval]
  positivity

/-- Focusing: an upper bound for the expansion at the end of the pulse. -/
theorem expansion_upper_bound {δ k : ℝ} (hδ : 0 ≤ δ) {x κ s : ℝ → ℝ}
    (hx : ∀ v ∈ Icc 0 δ, HasDerivAt x (κ v * x v - x v ^ 2 / 2 - s v) v)
    (hκ : ∀ v ∈ Icc 0 δ, |κ v| ≤ k) (hs : ContinuousOn s (Icc 0 δ)) :
    x δ ≤ x 0 + k ^ 2 / 2 * δ - ∫ v in (0 : ℝ)..δ, s v := by
  have hsi : IntervalIntegrable s volume 0 δ := hs.intervalIntegrable_of_Icc hδ
  have hcont : ContinuousOn x (Icc 0 δ) := fun v hv ↦ (hx v hv).continuousAt.continuousWithinAt
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hδ hcont
    (fun v hv ↦ (hx v (Ioo_subset_Icc_self hv)).hasDerivWithinAt)
    (φ := fun v ↦ k ^ 2 / 2 - s v)
    (continuousOn_const.sub hs).integrableOn_Icc
    (fun v hv ↦ by
      have h1 : κ v ^ 2 ≤ k ^ 2 := sq_le_sq' (abs_le.mp (hκ v (Ioo_subset_Icc_self hv))).1
        (abs_le.mp (hκ v (Ioo_subset_Icc_self hv))).2
      nlinarith [sq_nonneg (x v - κ v)])
  rw [intervalIntegral.integral_sub intervalIntegrable_const hsi,
    intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul] at h
  linarith

/-- No focusing: the expansion stays positive while the accumulated shear is small. -/
theorem expansion_pos {δ r M : ℝ} (hδ : 0 ≤ δ) (hr : 0 < r) {x s : ℝ → ℝ}
    (hx : ∀ v ∈ Icc 0 δ, HasDerivAt x (-x v ^ 2 / 2 - s v) v)
    (hs : ContinuousOn s (Icc 0 δ)) (hs0 : ∀ v ∈ Icc 0 δ, 0 ≤ s v)
    (hx0 : x 0 = 2 / r) (hM : ∫ v in (0 : ℝ)..δ, s v ≤ M) (hsmall : (1 + δ / r) * M < 2 / r) :
    ∀ v ∈ Icc 0 δ, 0 < x v := by
  have hxc : ContinuousOn x (Icc 0 δ) := fun v hv ↦ (hx v hv).continuousAt.continuousWithinAt
  -- the integrating factor `φ = exp (∫ x / 2)` and `y = φ' = x φ / 2`
  set I : ℝ → ℝ := fun v ↦ ∫ t in (0 : ℝ)..v, x t / 2 with hI
  set φ : ℝ → ℝ := fun v ↦ Real.exp (I v) with hφ
  set y : ℝ → ℝ := fun v ↦ x v * φ v / 2 with hy
  have hφpos : ∀ v, 0 < φ v := fun v ↦ Real.exp_pos _
  have hφ0 : φ 0 = 1 := by simp [hφ, hI]
  have hy0 : y 0 = 1 / r := by simp only [hy, hφ0, hx0]; ring
  have hx2 : ContinuousOn (fun t ↦ x t / 2) (Icc 0 δ) := hxc.div_const 2
  have hIc : ContinuousOn I (Icc 0 δ) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun t ↦ x t / 2) (a := 0) (b := δ) (by rw [uIcc_of_le hδ]; exact hx2.integrableOn_Icc)
    rwa [uIcc_of_le hδ] at this
  have hφc : ContinuousOn φ (Icc 0 δ) := Real.continuous_exp.comp_continuousOn hIc
  have hyc : ContinuousOn y (Icc 0 δ) := (hxc.mul hφc).div_const 2
  have hφd : ∀ v ∈ Ioo 0 δ, HasDerivAt φ (y v) v := by
    intro v hv
    have hId : HasDerivAt I (x v / 2) v := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hx2.mono (Icc_subset_Icc_right hv.2.le)).intervalIntegrable_of_Icc hv.1.le
      · exact (hx2.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv
      · exact hx2.continuousAt (Icc_mem_nhds hv.1 hv.2)
    refine hId.exp.congr_deriv ?_
    simp only [hy, hφ]; ring
  have hyd : ∀ v ∈ Ioo 0 δ, HasDerivAt y (-(s v * φ v / 2)) v := by
    intro v hv
    refine (((hx v (Ioo_subset_Icc_self hv)).mul (hφd v hv)).div_const 2).congr_deriv ?_
    simp only [hy]; ring
  intro v hv
  have hsub : Icc 0 v ⊆ Icc 0 δ := Icc_subset_Icc_right hv.2
  have hsub' : Ioo 0 v ⊆ Ioo 0 δ := Ioo_subset_Ioo_right hv.2
  -- `φ'` is antitone, so `φ' ≤ 1 / r`
  have hy_le : ∀ w ∈ Icc 0 δ, y w ≤ 1 / r := by
    intro w hw
    have hanti : AntitoneOn y (Icc 0 δ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) hyc ?_ ?_
      · rw [interior_Icc]
        exact fun t ht ↦ (hyd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hyd t ht).deriv]
        have := mul_nonneg (hs0 t (Ioo_subset_Icc_self ht)) (hφpos t).le
        linarith
    rw [← hy0]
    exact hanti (left_mem_Icc.mpr hδ) hw hw.1
  -- hence `φ ≤ 1 + δ / r`
  have hφ_le : ∀ w ∈ Icc 0 δ, φ w ≤ 1 + δ / r := by
    intro w hw
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hw.1
      (hφc.mono (Icc_subset_Icc_right hw.2))
      (fun t ht ↦ (hφd t (Ioo_subset_Ioo_right hw.2 ht)).hasDerivWithinAt)
      (φ := fun _ ↦ 1 / r) continuousOn_const.integrableOn_Icc
      (fun t ht ↦ hy_le t (Ioo_subset_Icc_self (Ioo_subset_Ioo_right hw.2 ht)))
    rw [intervalIntegral.integral_const, hφ0, sub_zero, smul_eq_mul, mul_one_div] at h
    have : w / r ≤ δ / r := by gcongr; exact hw.2
    linarith
  -- the accumulated shear on `[0, v]` is at most `M`
  have hsv : ∫ t in (0 : ℝ)..v, s t ≤ M := by
    refine le_trans ?_ hM
    refine intervalIntegral.integral_mono_interval le_rfl hv.1 hv.2 ?_
      (hs.intervalIntegrable_of_Icc hδ)
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦ ?_)
    exact hs0 t (Ioc_subset_Icc_self ht)
  -- lower bound for `y = φ'`
  have hlow := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hv.1 (hyc.mono hsub)
    (fun t ht ↦ (hyd t (hsub' ht)).hasDerivWithinAt)
    (φ := fun t ↦ -((1 + δ / r) / 2) * s t)
    (continuousOn_const.mul (hs.mono hsub)).integrableOn_Icc
    (fun t ht ↦ by
      have ht' : t ∈ Icc 0 δ := hsub (Ioo_subset_Icc_self ht)
      have := mul_le_mul_of_nonneg_left (hφ_le t ht') (hs0 t ht')
      linarith)
  rw [intervalIntegral.integral_const_mul, hy0] at hlow
  have hc : 0 ≤ (1 + δ / r) / 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsv hc
  have h2 : 2 / r = 2 * (1 / r) := by ring
  have hypos : 0 < y v := by linarith
  have h3 : 0 < x v * φ v := by simp only [hy] at hypos; linarith
  exact pos_of_mul_pos_left h3 (hφpos v).le

/-- Transport of the shear to the sphere of radius `r₀ - a`: if `|∂_u e - 2/(r₀-u) e| ≤ ε` then
`(r₀ - a)² e(a) ≥ r₀² e(0) - a r₀² ε`. -/
theorem shear_lower_bound {r₀ a ε : ℝ} (ha : 0 ≤ a) (har : a < r₀) {e e' : ℝ → ℝ}
    (he : ∀ u ∈ Icc 0 a, HasDerivAt e (e' u) u)
    (hε : ∀ u ∈ Icc 0 a, |e' u - 2 / (r₀ - u) * e u| ≤ ε) :
    r₀ ^ 2 * e 0 - a * r₀ ^ 2 * ε ≤ (r₀ - a) ^ 2 * e a := by
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hε 0 (left_mem_Icc.mpr ha))
  -- `u ↦ (r₀ - u)² e(u) + r₀² ε u` is monotone
  have hd : ∀ u ∈ Icc 0 a, HasDerivAt (fun u ↦ (r₀ - u) ^ 2 * e u + r₀ ^ 2 * ε * u)
      ((r₀ - u) ^ 2 * (e' u - 2 / (r₀ - u) * e u) + r₀ ^ 2 * ε) u := by
    intro u hu
    have hne : r₀ - u ≠ 0 := by linarith [hu.2]
    have h1 : HasDerivAt (fun u ↦ (r₀ - u) ^ 2) (-(2 * (r₀ - u))) u := by
      refine (((hasDerivAt_id u).const_sub r₀).pow 2).congr_deriv ?_
      simp
    refine ((h1.mul (he u hu)).add ((hasDerivAt_id u).const_mul (r₀ ^ 2 * ε))).congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (fun u ↦ (r₀ - u) ^ 2 * e u + r₀ ^ 2 * ε * u) (Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a)
      (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : u ∈ Icc 0 a := interior_subset hu
      rw [(hd u hu').deriv]
      have h1 : -ε ≤ e' u - 2 / (r₀ - u) * e u := (abs_le.mp (hε u hu')).1
      have h2 : (r₀ - u) ^ 2 ≤ r₀ ^ 2 := by
        have := hu'.1
        have := hu'.2
        gcongr <;> linarith
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (r₀ - u))
      have h4 := mul_le_mul_of_nonneg_right h2 hε0
      linarith
  have h := hmono (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha) ha
  simp only [sub_zero, mul_zero, add_zero] at h
  linarith

end ShortPulse
