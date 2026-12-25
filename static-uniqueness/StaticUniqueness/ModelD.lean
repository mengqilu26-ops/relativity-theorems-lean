import StaticUniqueness.Conformal
import StaticUniqueness.FlatBasic

/-!
# The Schwarzschild metric in isotropic coordinates solves the static vacuum equations

The first part (conformally flat static metrics) is shared with `FlatEndgame.lean`.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-! ### Conformally flat static metrics -/

theorem model_flat_smoothMetricAt (x : E3) : SmoothMetricAt (fun _ => 1) x where
  smooth := fun _ _ => contDiffAt_const
  posDef := Eventually.of_forall fun _ => Matrix.PosDef.one

theorem model_flat_hessian (f : E3 → ℝ) (i j : Fin 3) (x : E3) :
    hessian univ (fun _ => 1) f i j x = pd univ i (pd univ j f) x := by
  simp [hessian, christoffel_flat]

theorem model_flat_laplacian (f : E3 → ℝ) (x : E3) :
    laplacian univ (fun _ => 1) f x = ∑ i, pd univ i (pd univ i f) x := by
  simp [laplacian, model_flat_hessian, Matrix.one_apply]

theorem model_flat_gradSq (f : E3 → ℝ) (x : E3) :
    gradSq univ (fun _ => 1) f x = ∑ i, pd univ i f x ^ 2 := by
  simp [gradSq, Matrix.one_apply, sq]

theorem model_flat_confM_inv {u : E3 → ℝ} {x : E3} (hu : u x ≠ 0) (i j : Fin 3) :
    (confM u (fun _ => 1) x)⁻¹ i j = if i = j then (u x ^ 4)⁻¹ else 0 := by
  have h : (confM u (fun _ => 1) x)⁻¹ = (u x ^ 4)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [confM, smul_smul, pow_ne_zero 4 hu]
  rw [h]
  simp [Matrix.one_apply]

theorem model_flat_confM_christoffel {u : E3 → ℝ} {x : E3} (hu : DifferentiableAt ℝ u x)
    (hu0 : u x ≠ 0) (k i j : Fin 3) :
    christoffel univ (confM u (fun _ => 1)) k i j x
      = 2 / u x * ((if k = i then pd univ j u x else 0) + (if k = j then pd univ i u x else 0)
        - (if i = j then pd univ k u x else 0)) := by
  rw [christoffel_conformal (G := fun _ => 1) uniqueDiffWithinAt_univ (fun i j => differentiableWithinAt_const _)
    (by simp) hu.differentiableWithinAt hu0, christoffel_flat]
  simp [Matrix.one_apply]

section Static

variable {w : E3 → ℝ} {x : E3}

theorem model_flat_hasDerivAt_V {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (1 - t) / (1 + t)) (-2 / (1 + t) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have h3 : 1 + t ≠ 0 := by positivity
  convert h1.div h2 h3 using 1
  ring

theorem model_flat_hasDerivAt_V' {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -2 / (1 + t) ^ 2) (4 / (1 + t) ^ 3) t := by
  have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have h3 : 1 + t ≠ 0 := by positivity
  convert (hasDerivAt_const t (-2 : ℝ)).div (h2.pow 2) (pow_ne_zero 2 h3) using 1
  simp
  field_simp
  ring

theorem model_flat_pd_V (hw : DifferentiableAt ℝ w x) (h0 : 0 < w x) (j : Fin 3) :
    pd univ j (fun y => (1 - w y) / (1 + w y)) x = -2 / (1 + w x) ^ 2 * pd univ j w x :=
  flat_pd_comp hw (model_flat_hasDerivAt_V h0) j

theorem model_flat_pd_pd_V (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (i j : Fin 3) :
    pd univ i (pd univ j (fun y => (1 - w y) / (1 + w y))) x
      = 4 / (1 + w x) ^ 3 * pd univ i w x * pd univ j w x
        + -2 / (1 + w x) ^ 2 * pd univ i (pd univ j w) x := by
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  have h : pd univ j (fun y => (1 - w y) / (1 + w y))
      =ᶠ[𝓝 x] fun y => -2 / (1 + w y) ^ 2 * pd univ j w y := by
    have h1 : ∀ᶠ y in 𝓝 x, 0 < w y := hw.continuousAt.eventually (lt_mem_nhds h0)
    have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 w y := (hw.of_le (by simp)).eventually (by simp)
    filter_upwards [h1, h2] with y hy1 hy2
    exact model_flat_pd_V (hy2.differentiableAt (by simp)) hy1 j
  have hc := model_flat_hasDerivAt_V' h0
  rw [flat_pd_congr h i, flat_pd_mul (f := fun y => -2 / (1 + w y) ^ 2)
    (hc.comp_hasFDerivAt x hwd.hasFDerivAt).differentiableAt
    ((flat_pd_smooth hw j).differentiableAt (by simp)), flat_pd_comp hwd hc]

theorem model_flat_pd_one_add (hw : DifferentiableAt ℝ w x) (j : Fin 3) :
    pd univ j (fun y => 1 + w y) x = pd univ j w x := by
  rw [flat_pd_hasFDerivAt (hw.hasFDerivAt.const_add 1) j, flat_pd_eq]

theorem model_flat_pd_pd_one_add (hw : ContDiffAt ℝ ∞ w x) (i j : Fin 3) :
    pd univ i (pd univ j (fun y => 1 + w y)) x = pd univ i (pd univ j w) x := by
  apply flat_pd_congr
  have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 w y := (hw.of_le (by simp)).eventually (by simp)
  filter_upwards [h2] with y hy2
  exact model_flat_pd_one_add (hy2.differentiableAt (by simp)) j

theorem model_flat_alg_hess (U : ℝ) (hU : U ≠ 0) (p : Fin 3 → ℝ) (Q : ℝ) (i j : Fin 3) :
    (4 / U ^ 3 * p i * p j + -2 / U ^ 2 * Q)
      - ∑ k, (2 / U * ((if k = i then p j else 0) + (if k = j then p i else 0)
        - (if i = j then p k else 0))) * (-2 / U ^ 2 * p k)
      = (-2 * U * Q + 12 * (p i * p j) - 4 * (if i = j then ∑ k, p k ^ 2 else 0)) / U ^ 3 := by
  have e : ∑ k, (2 / U * ((if k = i then p j else 0) + (if k = j then p i else 0)
        - (if i = j then p k else 0))) * (-2 / U ^ 2 * p k)
      = -4 / U ^ 3 * (2 * (p i * p j) - (if i = j then ∑ k, p k ^ 2 else 0)) := by
    have e1 : ∀ k, (2 / U * ((if k = i then p j else 0) + (if k = j then p i else 0)
        - (if i = j then p k else 0))) * (-2 / U ^ 2 * p k)
        = -4 / U ^ 3 * (((if k = i then p j * p k else 0) + (if k = j then p i * p k else 0))
          - (if i = j then p k ^ 2 else 0)) := by
      intro k
      split_ifs <;> field_simp <;> ring
    rw [Finset.sum_congr rfl fun k _ => e1 k, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    congr 1
    split_ifs with h
    · simp [h]; ring
    · simp; ring
  rw [e]
  field_simp
  ring

/-- The covariant Hessian of `(1-w)/(1+w)` for the metric `(1+w)⁴ δ`. -/
theorem model_flat_hessian_V (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (i j : Fin 3) :
    hessian univ (confM (fun y => 1 + w y) (fun _ => 1)) (fun y => (1 - w y) / (1 + w y)) i j x
      = (-2 * (1 + w x) * pd univ i (pd univ j w) x + 12 * (pd univ i w x * pd univ j w x)
          - 4 * (if i = j then ∑ k, pd univ k w x ^ 2 else 0)) / (1 + w x) ^ 3 := by
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  have hU : 1 + w x ≠ 0 := by positivity
  rw [← model_flat_alg_hess (1 + w x) hU (fun k => pd univ k w x)]
  unfold hessian
  rw [model_flat_pd_pd_V hw h0]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [model_flat_confM_christoffel (u := fun y => 1 + w y) (hwd.const_add 1) hU, model_flat_pd_V hwd h0]
  simp only [model_flat_pd_one_add hwd]

theorem model_flat_ricci (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (i j : Fin 3) :
    ricci univ (confM (fun y => 1 + w y) (fun _ => 1)) i j x
      = - 2 / (1 + w x) * pd univ i (pd univ j w) x
        + 6 / (1 + w x) ^ 2 * (pd univ i w x * pd univ j w x)
        - (2 / (1 + w x) ^ 2 * ∑ k, pd univ k w x ^ 2
          + 2 / (1 + w x) * ∑ k, pd univ k (pd univ k w) x) * (if i = j then 1 else 0) := by
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  have hU : 0 < 1 + w x := by positivity
  rw [ricci_conformal (u := fun y => 1 + w y) (model_flat_smoothMetricAt x) (contDiffAt_const.add hw) hU,
    ricci_flat, model_flat_hessian, model_flat_laplacian, model_flat_gradSq]
  simp only [model_flat_pd_one_add hwd, model_flat_pd_pd_one_add hw, Matrix.one_apply]
  ring

theorem model_lap_zero (h0 : 0 < w x)
    (hpde : ∀ i j, w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0)) :
    ∑ k, pd univ k (pd univ k w) x = 0 := by
  apply mul_left_cancel₀ h0.ne'
  have h00 := hpde 0 0
  have h11 := hpde 1 1
  have h22 := hpde 2 2
  simp only [Fin.sum_univ_three, ite_true] at h00 h11 h22 ⊢
  linear_combination h00 + h11 + h22

theorem model_harmonic_V (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x)
    (hpde : ∀ i j, w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0)) :
    laplacian univ (confM (fun y => 1 + w y) (fun _ => 1))
      (fun y => (1 - w y) / (1 + w y)) x = 0 := by
  have hU : 0 < 1 + w x := by positivity
  have hlap := model_lap_zero h0 hpde
  unfold laplacian
  simp only [model_flat_confM_inv (u := fun y => 1 + w y) (x := x) hU.ne',
    model_flat_hessian_V hw h0, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fin.sum_univ_three] at hlap ⊢
  rw [Fin.sum_univ_three]
  have hU' := hU.ne'
  field_simp
  linear_combination (-2 - 2 * w x) * hlap

theorem model_static_V (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (h1 : w x < 1)
    (hpde : ∀ i j, w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0))
    (i j : Fin 3) :
    ricci univ (confM (fun y => 1 + w y) (fun _ => 1)) i j x
      = ((1 - w x) / (1 + w x))⁻¹ * hessian univ (confM (fun y => 1 + w y) (fun _ => 1))
        (fun y => (1 - w y) / (1 + w y)) i j x := by
  have hU : 0 < 1 + w x := by positivity
  have hV : 0 < 1 - w x := by linarith
  have hlap := model_lap_zero h0 hpde
  rw [model_flat_ricci hw h0, model_flat_hessian_V hw h0, hlap]
  have h := hpde i j
  generalize pd univ i (pd univ j w) x = Q at h ⊢
  generalize pd univ i w x * pd univ j w x = P at h ⊢
  generalize ∑ k, pd univ k w x ^ 2 = S at h ⊢
  generalize w x = W at *
  have hU' := hU.ne'
  have hV' := hV.ne'
  split_ifs at h ⊢
  · field_simp
    linear_combination (2 + 2 * W) * h
  · field_simp
    linear_combination (2 + 2 * W) * h

end Static

end StaticUniqueness
