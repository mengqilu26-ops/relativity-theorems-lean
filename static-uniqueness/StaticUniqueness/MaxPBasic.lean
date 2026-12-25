import StaticUniqueness.Conformal

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem maxp_pd_eq (i : Fin 3) (f : E3 → ℝ) (x : E3) :
    pd univ i f x = fderiv ℝ f x (bv i) := by
  simp [pd, fderivWithin_univ]

theorem maxp_pd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f x = pd univ i g x := by
  rw [maxp_pd_eq, maxp_pd_eq, h.fderiv_eq]

theorem maxp_pd_lin {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (c d : ℝ) (i : Fin 3) :
    pd univ i (fun y => c * f y + d * g y) x = c * pd univ i f x + d * pd univ i g x := by
  have h := ((hf.hasFDerivAt.const_mul c).add (hg.hasFDerivAt.const_mul d)).fderiv
  rw [maxp_pd_eq, maxp_pd_eq, maxp_pd_eq]
  have h' : fderiv ℝ (fun y => c * f y + d * g y) x = c • fderiv ℝ f x + d • fderiv ℝ g x := h
  rw [h']
  simp

theorem maxp_pd_diff {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    DifferentiableAt ℝ (pd univ i f) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by norm_num)
  have h3 : pd univ i f = fun y => fderiv ℝ f y (bv i) := funext (maxp_pd_eq i f)
  rw [h3]
  exact h2.clm_apply (differentiableAt_const _)

theorem maxp_pd2_eq {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    pd univ i (pd univ j f) x = fderiv ℝ (fderiv ℝ f) x (bv i) (bv j) := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt (by norm_num)
  have h3 : pd univ j f = fun y => fderiv ℝ f y (bv j) := funext (maxp_pd_eq j f)
  rw [h3, maxp_pd_eq, fderiv_clm_apply h2 (differentiableAt_const _)]
  simp

theorem maxp_pd2_lin {f g : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (c d : ℝ) (i j : Fin 3) :
    pd univ i (pd univ j (fun y => c * f y + d * g y)) x
      = c * pd univ i (pd univ j f) x + d * pd univ i (pd univ j g) x := by
  have hf' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hg' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have h : pd univ j (fun y => c * f y + d * g y)
      =ᶠ[𝓝 x] fun y => c * pd univ j f y + d * pd univ j g y := by
    filter_upwards [hf', hg'] with y h1 h2 using maxp_pd_lin h1 h2 c d j
  rw [maxp_pd_congr h, maxp_pd_lin (maxp_pd_diff hf j) (maxp_pd_diff hg j)]

/-- A linear second order operator with coefficients frozen at a point. -/
def maxpL (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (u : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, a i j * pd univ i (pd univ j u) x + ∑ k, b k * pd univ k u x

theorem maxp_L_lin {f g : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (c d : ℝ) :
    maxpL a b (fun y => c * f y + d * g y) x = c * maxpL a b f x + d * maxpL a b g x := by
  unfold maxpL
  simp only [maxp_pd2_lin hf hg, maxp_pd_lin (hf.differentiableAt (by norm_num))
    (hg.differentiableAt (by norm_num)), Fin.sum_univ_three]
  ring

theorem maxp_laplacian_eq (G : MetricField) (f : E3 → ℝ) (x : E3) :
    laplacian univ G f x = maxpL (G x)⁻¹
      (fun k => -∑ i, ∑ j, (G x)⁻¹ i j * christoffel univ G k i j x) f x := by
  unfold laplacian maxpL hessian
  simp only [Fin.sum_univ_three]
  ring

/-- One-variable second derivative test. -/
theorem maxp_second {f : E3 → ℝ} {p : E3} (hf : ContDiffAt ℝ 2 f p) (hm : IsLocalMax f p)
    (v : E3) : fderiv ℝ (fderiv ℝ f) p v v ≤ 0 := by
  by_contra hcon
  push Not at hcon
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) p := h1.differentiableAt (by norm_num)
  let ℓ : ℝ → E3 := fun t => p + t • v
  have hℓ : ∀ t, HasDerivAt ℓ v t := fun t => by
    have h := ((hasDerivAt_id t).smul_const v).const_add p
    rw [one_smul] at h
    exact h
  have hℓ0 : ℓ 0 = p := by simp [ℓ]
  have hℓc : Tendsto ℓ (𝓝 0) (𝓝 p) := by
    have := (hℓ 0).continuousAt.tendsto
    rwa [hℓ0] at this
  have hfd : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (f ∘ ℓ) (fderiv ℝ f (ℓ t) v) t := by
    filter_upwards [hℓc.eventually hfd] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hℓ t)
  have hd1' : deriv (f ∘ ℓ) =ᶠ[𝓝 0] fun t => fderiv ℝ f (ℓ t) v :=
    hd1.mono fun t ht => ht.deriv
  have hd2 : HasDerivAt (fun t => fderiv ℝ f (ℓ t) v) (fderiv ℝ (fderiv ℝ f) p v v) 0 := by
    have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (ℓ 0) := by
      rw [hℓ0]; exact h2.hasFDerivAt
    have h4 := h3.comp_hasDerivAt (0 : ℝ) (hℓ 0)
    have h5 := h4.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using h5
  have hd2' : deriv (deriv (f ∘ ℓ)) 0 = fderiv ℝ (fderiv ℝ f) p v v := by
    rw [hd1'.deriv_eq, hd2.deriv]
  have hmax : IsLocalMax (f ∘ ℓ) 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), f (ℓ t) ≤ f p := hℓc.eventually hm
    filter_upwards [this] with t ht
    simpa [hℓ0] using ht
  have hmin : IsLocalMin (f ∘ ℓ) 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hd2']; exact hcon) hmax.deriv_eq_zero
      (hd1.self_of_nhds).continuousAt
  have hconst : (f ∘ ℓ) =ᶠ[𝓝 0] fun _ => (f ∘ ℓ) 0 := by
    filter_upwards [hmax, hmin] with t h1 h2 using le_antisymm h1 h2
  have hz : deriv (f ∘ ℓ) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hconst.deriv] with t ht
    rw [ht]; simp
  have : deriv (deriv (f ∘ ℓ)) 0 = 0 := by rw [hz.deriv_eq]; simp
  rw [hd2'] at this
  linarith

theorem maxp_sum_repr (v : Fin 3 → ℝ) : (WithLp.toLp 2 v : E3) = ∑ i, v i • bv i := by
  ext j
  fin_cases j <;> simp [Fin.sum_univ_three]

/-- Trace of the product of a positive definite matrix with a negative semidefinite form. -/
theorem maxp_trace {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : a.PosDef)
    (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hB : ∀ v, B v v ≤ 0) :
    ∑ i, ∑ j, a i j * B (bv i) (bv j) ≤ 0 := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp ha.posSemidef
  have hij : ∀ i j, a i j = ∑ k, v k i * v k j := fun i j => by
    rw [hv, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [Matrix.vecMulVec_apply]
  have key : ∑ i, ∑ j, a i j * B (bv i) (bv j)
      = ∑ k, B (WithLp.toLp 2 (v k)) (WithLp.toLp 2 (v k)) := by
    simp only [hij, Fin.sum_univ_three, Finset.sum_mul]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [maxp_sum_repr, Fin.sum_univ_three, map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact Finset.sum_nonpos fun k _ => hB _

/-- The basic maximum principle at an interior maximum. -/
theorem maxp_basic {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : a.PosDef) (b : Fin 3 → ℝ)
    {f : E3 → ℝ} {p : E3} (hf : ContDiffAt ℝ 2 f p) (hm : IsLocalMax f p) :
    maxpL a b f p ≤ 0 := by
  have h0 : ∀ k, pd univ k f p = 0 := fun k => by
    rw [maxp_pd_eq, hm.fderiv_eq_zero]; simp
  unfold maxpL
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, maxp_pd2_eq hf]
  exact maxp_trace ha _ (maxp_second hf hm)

/-! ### Radial functions -/

theorem maxp_radial_pd {φ : ℝ → ℝ} {φ' : ℝ} {y x : E3} (h : HasDerivAt φ φ' (‖x - y‖ ^ 2))
    (j : Fin 3) :
    pd univ j (fun z => φ (‖z - y‖ ^ 2)) x = 2 * (x j - y j) * φ' := by
  have h1 : HasFDerivAt (fun z : E3 => ‖z - y‖ ^ 2) (2 • (innerSL ℝ (x - y))) x := by
    have h2 := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt
    have h3 : HasFDerivAt (fun z : E3 => z - y) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).sub_const y
    have h4 := h2.comp x h3
    rw [ContinuousLinearMap.comp_id] at h4
    exact h4
  have h4 : HasFDerivAt (fun z => φ (‖z - y‖ ^ 2)) (φ' • (2 • (innerSL ℝ (x - y)))) x :=
    h.comp_hasFDerivAt x h1
  rw [maxp_pd_eq, h4.fderiv]
  simp [EuclideanSpace.inner_single_right]
  ring

theorem maxp_radial_pd2 {φ φ' : ℝ → ℝ} {φ'' : ℝ} {y x : E3}
    (h : ∀ᶠ z in 𝓝 x, HasDerivAt φ (φ' (‖z - y‖ ^ 2)) (‖z - y‖ ^ 2))
    (h' : HasDerivAt φ' φ'' (‖x - y‖ ^ 2)) (i j : Fin 3) :
    pd univ i (pd univ j (fun z => φ (‖z - y‖ ^ 2))) x
      = 4 * ((x i - y i) * (x j - y j)) * φ''
        + 2 * (if i = j then 1 else 0) * φ' (‖x - y‖ ^ 2) := by
  have e : pd univ j (fun z => φ (‖z - y‖ ^ 2))
      =ᶠ[𝓝 x] fun z => 2 * (z j - y j) * φ' (‖z - y‖ ^ 2) := by
    filter_upwards [h] with z hz using maxp_radial_pd hz j
  have h1 : HasFDerivAt (fun z : E3 => ‖z - y‖ ^ 2) (2 • (innerSL ℝ (x - y))) x := by
    have h2 := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt
    have h3 : HasFDerivAt (fun z : E3 => z - y) (ContinuousLinearMap.id ℝ E3) x :=
      (hasFDerivAt_id x).sub_const y
    have h4 := h2.comp x h3
    rw [ContinuousLinearMap.comp_id] at h4
    exact h4
  have h4 : HasFDerivAt (fun z => φ' (‖z - y‖ ^ 2)) (φ'' • (2 • (innerSL ℝ (x - y)))) x :=
    h'.comp_hasFDerivAt x h1
  have h5 : HasFDerivAt (fun z : E3 => 2 * (z j - y j))
      ((2 : ℝ) • (EuclideanSpace.proj j : E3 →L[ℝ] ℝ)) x :=
    (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (y j)).const_mul 2
  have h6 : fderiv ℝ (fun z => 2 * (z j - y j) * φ' (‖z - y‖ ^ 2)) x = _ := (h5.mul h4).fderiv
  rw [maxp_pd_congr e, maxp_pd_eq, h6]
  by_cases hij : i = j
  · subst hij
    simp [EuclideanSpace.inner_single_right]
    ring
  · have hji : ¬ j = i := fun h => hij h.symm
    simp [EuclideanSpace.inner_single_right, hij, hji]
    ring

end StaticUniqueness
