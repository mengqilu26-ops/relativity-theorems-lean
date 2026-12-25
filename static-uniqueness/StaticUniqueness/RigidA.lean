import StaticUniqueness.Conformal

/-! Auxiliary calculus in `ℝ³` for `Rigid.lean`. -/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem rigid_pd_of_hasFDerivAt {f : E3 → ℝ} {f' : E3 →L[ℝ] ℝ} {x : E3} (h : HasFDerivAt f f' x)
    (i : Fin 3) : pd univ i f x = f' (bv i) := by
  unfold pd
  rw [fderivWithin_univ, h.fderiv]

theorem rigid_pd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g)
    (i : Fin 3) : pd univ i f x = pd univ i g x := by
  unfold pd
  rw [fderivWithin_univ, fderivWithin_univ, h.fderiv_eq]

theorem rigid_hasFDerivAt_norm {x x₀ : E3} (h : x ≠ x₀) :
    HasFDerivAt (fun y : E3 => ‖y - x₀‖) (‖x - x₀‖⁻¹ • innerSL ℝ (x - x₀)) x := by
  have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr h
  have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hne
  have h1 : HasFDerivAt (fun y : E3 => ‖y - x₀‖ ^ 2) (2 • innerSL ℝ (x - x₀)) x := by
    have := ((hasFDerivAt_id x).sub_const x₀).norm_sq
    refine this.congr_fderiv ?_
    ext v; simp
  have h2 := h1.sqrt (by positivity)
  have h3 : (fun y : E3 => √(‖y - x₀‖ ^ 2)) = fun y : E3 => ‖y - x₀‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg _)
  rw [h3] at h2
  refine h2.congr_fderiv ?_
  ext v
  simp only [Real.sqrt_sq (norm_nonneg _), smul_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp

theorem rigid_hasFDerivAt_div_norm {x x₀ : E3} (h : x ≠ x₀) (a : ℝ) :
    HasFDerivAt (fun y : E3 => a / ‖y - x₀‖) ((-a / ‖x - x₀‖ ^ 3) • innerSL ℝ (x - x₀)) x := by
  have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have h1 := ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (rigid_hasFDerivAt_norm h)).const_mul a
  have h2 : (fun y : E3 => a * ((fun t : ℝ => t⁻¹) ∘ fun y : E3 => ‖y - x₀‖) y)
      = fun y : E3 => a / ‖y - x₀‖ := by
    funext y; simp [div_eq_mul_inv]
  rw [h2] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul]
  field_simp

theorem rigid_pd_div_norm {x x₀ : E3} (h : x ≠ x₀) (a : ℝ) (i : Fin 3) :
    pd univ i (fun y : E3 => a / ‖y - x₀‖) x = -a / ‖x - x₀‖ ^ 3 * (x - x₀) i := by
  rw [rigid_pd_of_hasFDerivAt (rigid_hasFDerivAt_div_norm h a) i]
  simp [bv, EuclideanSpace.inner_single_right]

theorem rigid_sum_sq (x : E3) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp

theorem rigid_gradsq_div_norm {x x₀ : E3} (h : x ≠ x₀) (a : ℝ) :
    ∑ k, pd univ k (fun y : E3 => a / ‖y - x₀‖) x ^ 2 = a ^ 2 / ‖x - x₀‖ ^ 4 := by
  have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  simp only [rigid_pd_div_norm h, mul_pow]
  rw [← Finset.mul_sum, rigid_sum_sq]
  field_simp

/-- `|∇V|²` for the metric `u⁴ δ`. -/
theorem rigid_gradSq_conf (c : ℝ) (f : E3 → ℝ) (x : E3) (G : MetricField)
    (hG : G x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    gradSq univ G f x = c⁻¹ * ∑ k, pd univ k f x ^ 2 := by
  have hinv : (G x)⁻¹ = c⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hG]
    by_cases hc : c = 0
    · subst hc; simp
    · refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, one_mul]
  unfold gradSq
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj
    simp [Matrix.one_apply_ne hj.symm]
  · simp

theorem rigid_pd_moebius {w : E3 → ℝ} {x : E3} (hw : DifferentiableAt ℝ w x) (h : 1 + w x ≠ 0)
    (i : Fin 3) :
    pd univ i (fun y => (1 - w y) / (1 + w y)) x = -2 / (1 + w x) ^ 2 * pd univ i w x := by
  have h1 := hw.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => (1 - t) / (1 + t)) (-2 / (1 + w x) ^ 2) (w x) := by
    have h3 : HasDerivAt (fun t : ℝ => 1 - t) (-1) (w x) := (hasDerivAt_id' (w x)).const_sub 1
    have h4 : HasDerivAt (fun t : ℝ => 1 + t) 1 (w x) := (hasDerivAt_id' (w x)).const_add 1
    refine (h3.fun_div h4 h).congr_deriv ?_
    ring
  have h2 : HasFDerivAt (fun y => (1 - w y) / (1 + w y))
      ((-2 / (1 + w x) ^ 2) • fderiv ℝ w x) x := hd.comp_hasFDerivAt x h1
  rw [rigid_pd_of_hasFDerivAt h1 i, rigid_pd_of_hasFDerivAt h2 i]
  rfl

/-- The Israel-type quantity `|∇V|²/(1-V²)⁴` for the Schwarzschild metric. -/
theorem rigid_Q_flat {G : MetricField} {f : E3 → ℝ} {x x₀ : E3} {a : ℝ} (ha : 0 < a) (hx : x ≠ x₀)
    (hG : G x = (1 + a / ‖x - x₀‖) ^ 4 • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hf : f =ᶠ[𝓝 x] fun y => (1 - a / ‖y - x₀‖) / (1 + a / ‖y - x₀‖)) :
    gradSq univ G f x / (1 - f x ^ 2) ^ 4 = 1 / (64 * a ^ 2) := by
  have hpos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [rigid_gradSq_conf _ f x G hG]
  have hd := (rigid_hasFDerivAt_div_norm hx a).differentiableAt
  have hne : 1 + a / ‖x - x₀‖ ≠ 0 := by positivity
  have h1 : ∀ k, pd univ k f x
      = -2 / (1 + a / ‖x - x₀‖) ^ 2 * pd univ k (fun y : E3 => a / ‖y - x₀‖) x := fun k => by
    rw [rigid_pd_congr hf k]
    exact rigid_pd_moebius (w := fun y : E3 => a / ‖y - x₀‖) hd hne k
  simp only [h1, mul_pow]
  rw [← Finset.mul_sum, rigid_gradsq_div_norm hx, hf.eq_of_nhds]
  set r := ‖x - x₀‖
  have h2 : 1 - ((1 - a / r) / (1 + a / r)) ^ 2 = 4 * (a / r) / (1 + a / r) ^ 2 := by
    field_simp; ring
  rw [h2]
  field_simp
  norm_num

end StaticUniqueness
