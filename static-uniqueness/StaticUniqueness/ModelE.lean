import StaticUniqueness.ModelD
import StaticUniqueness.DecayCalc
import StaticUniqueness.ChartsAux2
import StaticUniqueness.Covariance

/-!
# The static vacuum equations for the Schwarzschild metric in arbitrary coordinates
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-! ### The function `a/|x|` -/

theorem model_w_contDiffAt (a : ℝ) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E3 => a / ‖y‖) x :=
  contDiffAt_const.div (contDiffAt_norm ℝ hx) (norm_ne_zero_iff.2 hx)

theorem model_w_eq (a : ℝ) : (fun y : E3 => a / ‖y‖) = fun y => a * ‖y‖ ^ (-1 : ℤ) := by
  funext y
  rw [zpow_neg_one, div_eq_mul_inv]

theorem model_pd_const_mul (a : ℝ) {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : pd univ i (fun y => a * f y) x = a * pd univ i f x := by
  rw [decay_pd_mul (differentiableAt_const a) hf, decay_pd_const]
  ring

theorem model_pd_w (a : ℝ) {x : E3} (hx : x ≠ 0) (i : Fin 3) :
    pd univ i (fun y : E3 => a / ‖y‖) x = -a * (‖x‖ ^ (-3 : ℤ) * x i) := by
  have hx' := norm_ne_zero_iff.2 hx
  rw [model_w_eq, model_pd_const_mul a (decay_differentiableAt (decay_contDiffAt_zpow hx' _)),
    decay_pd_zpow hx']
  push_cast
  norm_num

theorem model_zpow (r : ℝ) (n : ℕ) : r ^ (-(n : ℤ)) = (r ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

theorem model_inner (v w : E3) : inner ℝ v w = ∑ k, v k * w k := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

theorem model_pd_pd_w (a : ℝ) {x : E3} (hx : x ≠ 0) (i j : Fin 3) :
    pd univ i (pd univ j (fun y : E3 => a / ‖y‖)) x
      = -a * (-3 * ‖x‖ ^ (-5 : ℤ) * x i * x j + ‖x‖ ^ (-3 : ℤ) * (if j = i then 1 else 0)) := by
  have hx' := norm_ne_zero_iff.2 hx
  have h1 : pd univ j (fun y : E3 => a / ‖y‖)
      =ᶠ[𝓝 x] fun y => -a * (‖y‖ ^ (-3 : ℤ) * y j) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using model_pd_w a hy j
  have h2 := decay_differentiableAt (decay_contDiffAt_zpow hx' (-3))
  rw [decay_pd_congr h1, model_pd_const_mul (f := fun y : E3 => ‖y‖ ^ (-3 : ℤ) * y j) (-a)
    (h2.mul (flat_diff_coord j x)),
    decay_pd_mul h2 (flat_diff_coord j x), decay_pd_zpow hx', decay_pd_coord]
  push_cast
  norm_num

theorem model_w_pde (a : ℝ) {x : E3} (hx : x ≠ 0) (i j : Fin 3) :
    a / ‖x‖ * pd univ i (pd univ j (fun y : E3 => a / ‖y‖)) x
      = 3 * (pd univ i (fun y : E3 => a / ‖y‖) x * pd univ j (fun y : E3 => a / ‖y‖) x)
        - (if i = j then ∑ k, pd univ k (fun y : E3 => a / ‖y‖) x ^ 2 else 0) := by
  have hx' := norm_ne_zero_iff.2 hx
  have z3 : ‖x‖ ^ (-3 : ℤ) = (‖x‖ ^ 3)⁻¹ := model_zpow _ 3
  have z4 : ‖x‖ ^ (-4 : ℤ) = (‖x‖ ^ 4)⁻¹ := model_zpow _ 4
  have z5 : ‖x‖ ^ (-5 : ℤ) = (‖x‖ ^ 5)⁻¹ := model_zpow _ 5
  have hS : ∑ k, pd univ k (fun y : E3 => a / ‖y‖) x ^ 2 = a ^ 2 * ‖x‖ ^ (-4 : ℤ) := by
    simp only [model_pd_w a hx]
    have h : ‖x‖ ^ 2 = ∑ k, x k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have e : ∀ k, (-a * (‖x‖ ^ (-3 : ℤ) * x k)) ^ 2 = a ^ 2 * (‖x‖ ^ (-3 : ℤ)) ^ 2 * x k ^ 2 :=
      fun k => by ring
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, ← h,
      z3, z4]
    field_simp
  rw [hS, model_pd_pd_w a hx, model_pd_w a hx, model_pd_w a hx, z3, z4, z5]
  simp only [eq_comm (a := j)]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

/-- the Schwarzschild metric in isotropic coordinates -/
def modelG (a : ℝ) : MetricField := confM (fun y => 1 + a / ‖y‖) (fun _ => 1)

/-- the Schwarzschild lapse in isotropic coordinates -/
def modelF (a : ℝ) (y : E3) : ℝ := (1 - a / ‖y‖) / (1 + a / ‖y‖)

theorem modelF_contDiffAt {a : ℝ} (ha : 0 < a) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (modelF a) x := by
  have h : 0 < a / ‖x‖ := div_pos ha (norm_pos_iff.2 hx)
  exact (contDiffAt_const.sub (model_w_contDiffAt a hx)).div
    (contDiffAt_const.add (model_w_contDiffAt a hx)) (by positivity)

theorem modelG_smoothMetricAt {a : ℝ} (ha : 0 < a) {x : E3} (hx : x ≠ 0) :
    SmoothMetricAt (modelG a) x := by
  have h : 0 < a / ‖x‖ := div_pos ha (norm_pos_iff.2 hx)
  exact smoothMetricAt_conformal (model_flat_smoothMetricAt x)
    (contDiffAt_const.add (model_w_contDiffAt a hx)) (by positivity)

theorem modelG_harmonic {a : ℝ} (ha : 0 < a) {x : E3} (hx : x ≠ 0) :
    laplacian univ (modelG a) (modelF a) x = 0 :=
  model_harmonic_V (model_w_contDiffAt a hx) (div_pos ha (norm_pos_iff.2 hx)) (model_w_pde a hx)

theorem modelG_static {a : ℝ} (ha : 0 < a) {x : E3} (hx : a < ‖x‖) (i j : Fin 3) :
    ricci univ (modelG a) i j x = (modelF a x)⁻¹ * hessian univ (modelG a) (modelF a) i j x := by
  have hx' : 0 < ‖x‖ := ha.trans hx
  have h0 : x ≠ 0 := norm_pos_iff.1 hx'
  exact model_static_V (model_w_contDiffAt a h0) (div_pos ha hx') ((div_lt_one hx').2 hx)
    (model_w_pde a h0) i j

/-! ### Arbitrary coordinates -/

section Coord

set_option linter.unusedSectionVars false

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem model_pd_comp {τ : E3 → E3} {y : E3} (hτ : DifferentiableAt ℝ τ y) (i b : Fin 3) :
    pd univ i (fun z => τ z b) y = (fderiv ℝ τ y (bv i)) b := by
  have h : HasFDerivAt (fun z => τ z b)
      ((EuclideanSpace.proj b : E3 →L[ℝ] ℝ).comp (fderiv ℝ τ y)) y :=
    (EuclideanSpace.proj b : E3 →L[ℝ] ℝ).hasFDerivAt.comp y hτ.hasFDerivAt
  rw [decay_pd_eq h]
  rfl

variable {Φ : M → E3} (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
  {c : OpenPartialHomeomorph M E3} (hc : IsCoord c) {y : E3} (hy : y ∈ c.target)

include hΦ hc hy

theorem model_tau_contDiffAt : ContDiffAt ℝ ∞ (Φ ∘ c.symm) y :=
  ((hΦ (c.symm y)).comp y
    (hc.smooth_symm.contMDiffAt (c.open_target.mem_nhds hy))).contDiffAt

theorem model_tau_fderiv (v : E3) : fderiv ℝ (Φ ∘ c.symm) y v
    = mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ (c.symm y)
      (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) c.symm univ y v) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡∂ 3) c.symm y :=
    (hc.smooth_symm.contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp y ((hΦ (c.symm y)).mdifferentiableAt (by simp)) h1
  rw [mfderiv_eq_fderiv] at h2
  rw [mfderivWithin_univ]
  exact DFunLike.congr_fun h2 v

theorem model_tau_injective
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p)) :
    Function.Injective (fderiv ℝ (Φ ∘ c.symm) y) := by
  intro v w hvw
  rw [model_tau_fderiv hΦ hc hy, model_tau_fderiv hΦ hc hy] at hvw
  exact Function.LeftInverse.injective (charts_mfderiv_apply_symm hc hy) (hinj _ hvw)

theorem model_metricIn_eq {γ : Metric M} {u : E3 → ℝ}
    (hγ : ∀ (p : M) (v w : TangentSpace (𝓡∂ 3) p), γ.inner p v w = u (Φ p) ^ 4 *
      inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3)) :
    metricIn γ c y = changeCoord (Φ ∘ c.symm) (confM u (fun _ => 1)) y := by
  have hτ := (model_tau_contDiffAt hΦ hc hy).differentiableAt (by simp)
  ext i j
  show γ.inner (c.symm y) (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) c.symm univ y (bv i))
      (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) c.symm univ y (bv j)) = _
  rw [hγ, ← model_tau_fderiv hΦ hc hy, ← model_tau_fderiv hΦ hc hy]
  simp only [changeCoord, Matrix.of_apply, model_pd_comp hτ, confM, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  refine (congrArg _ (model_inner _ _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  show u (Φ (c.symm y)) ^ 4 * _ = _ * u (Φ (c.symm y)) ^ 4
  ring

/-- the static vacuum equations in an arbitrary coordinate system -/
theorem model_coord_equations {γ : Metric M} {a : ℝ} (ha : 0 < a)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p))
    (hγ : ∀ (p : M) (v w : TangentSpace (𝓡∂ 3) p), γ.inner p v w = (1 + a / ‖Φ p‖) ^ 4 *
      inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3))
    (hp : a < ‖Φ (c.symm y)‖) :
    laplacian univ (metricIn γ c) ((fun p => modelF a (Φ p)) ∘ c.symm) y = 0 ∧
    ∀ i j, ricci univ (metricIn γ c) i j y = (modelF a (Φ (c.symm y)))⁻¹ *
      hessian univ (metricIn γ c) ((fun p => modelF a (Φ p)) ∘ c.symm) i j y := by
  have h1 : metricIn γ c =ᶠ[𝓝 y] changeCoord (Φ ∘ c.symm) (modelG a) := by
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact model_metricIn_eq (u := fun x => 1 + a / ‖x‖) hΦ hc hz hγ
  have h2 : (fun p => modelF a (Φ p)) ∘ c.symm = modelF a ∘ (Φ ∘ c.symm) := rfl
  have h0 : (Φ ∘ c.symm) y ≠ 0 := norm_pos_iff.1 (ha.trans hp)
  have hτ := model_tau_contDiffAt hΦ hc hy
  have hτ' := model_tau_injective hΦ hc hy hinj
  have hG := modelG_smoothMetricAt ha h0
  have hF := modelF_contDiffAt ha h0
  refine ⟨?_, fun i j => ?_⟩
  · rw [laplacian_congr h1 (EventuallyEq.of_eq h2), laplacian_changeCoord hG hτ hτ' hF]
    exact modelG_harmonic ha h0
  · rw [ricci_congr h1, hessian_congr h1 (EventuallyEq.of_eq h2), ricci_changeCoord hG hτ hτ',
      hessian_changeCoord hG hτ hτ' hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [modelG_static (x := (Φ ∘ c.symm) y) ha hp]
    show _ = (modelF a ((Φ ∘ c.symm) y))⁻¹ * _
    ring

end Coord

end StaticUniqueness
