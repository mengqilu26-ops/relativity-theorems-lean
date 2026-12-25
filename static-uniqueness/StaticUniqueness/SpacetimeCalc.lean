import StaticUniqueness.Conformal

/-!
# Auxiliary calculus and linear algebra for `Spacetime.lean`
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-! ### Calculus with `pd` -/

theorem spacetime_pd_univ (i : Fin 3) (f : E3 → ℝ) (x : E3) :
    pd univ i f x = fderiv ℝ f x (bv i) := by
  simp [pd, fderivWithin_univ]

theorem spacetime_pd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f x = pd univ i g x := by
  rw [spacetime_pd_univ, spacetime_pd_univ, h.fderiv_eq]

theorem spacetime_pd_congr_ev {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f =ᶠ[𝓝 x] pd univ i g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using spacetime_pd_congr hy i

theorem spacetime_pd_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y + g y) x = pd univ i f x + pd univ i g x := by
  simp only [spacetime_pd_univ]
  rw [fderiv_fun_add hf hg]; rfl

theorem spacetime_pd_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y - g y) x = pd univ i f x - pd univ i g x := by
  simp only [spacetime_pd_univ]
  rw [fderiv_fun_sub hf hg]; rfl

theorem spacetime_pd_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y * g y) x = pd univ i f x * g x + f x * pd univ i g x := by
  simp only [spacetime_pd_univ]
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]; ring

theorem spacetime_pd_const_mul {f : E3 → ℝ} {x : E3} (c : ℝ) (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : pd univ i (fun y => c * f y) x = c * pd univ i f x := by
  simp only [spacetime_pd_univ]
  rw [fderiv_const_mul hf]; rfl

theorem spacetime_pd_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {x : E3}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin 3) :
    pd univ i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd univ i (f k) x := by
  simp only [spacetime_pd_univ]
  rw [fderiv_fun_sum hf]
  simp

theorem spacetime_pd_inv {g : E3 → ℝ} {x : E3} (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0)
    (i : Fin 3) : pd univ i (fun y => (g y)⁻¹) x = - (pd univ i g x / g x ^ 2) := by
  simp only [spacetime_pd_univ]
  have := ((hasDerivAt_inv h0).comp_hasFDerivAt x hg.hasFDerivAt).fderiv
  rw [show (fun y => (g y)⁻¹) = (fun y => y⁻¹) ∘ g from rfl, this]
  simp [smul_eq_mul]
  ring

theorem spacetime_contDiffAt_pd {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (pd univ i f) x := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have : pd univ i f = fun y => fderiv ℝ f y (bv i) := by
    funext y; exact spacetime_pd_univ i f y
  rw [this]
  exact h.clm_apply contDiffAt_const

theorem spacetime_pd_comm {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    pd univ i (pd univ j f) x = pd univ j (pd univ i f) x := by
  have hs : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : Fin 3, pd univ a (pd univ b f) x = fderiv ℝ (fderiv ℝ f) x (bv a) (bv b) := by
    intro a b
    have : pd univ b f = fun y => fderiv ℝ f y (bv b) := by
      funext y; exact spacetime_pd_univ b f y
    rw [spacetime_pd_univ, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

/-! ### Smoothness of the inverse matrix -/

theorem spacetime_contDiffAt_det {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) : ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp only [Matrix.det_fin_three]
  have := h
  fun_prop (disch := assumption)

theorem spacetime_contDiffAt_inv {G : MetricField} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x) (h0 : (G x).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => (G y)⁻¹ i j) x := by
  have hd := spacetime_contDiffAt_det h
  have ha : ContDiffAt ℝ ∞ (fun y => (G y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    refine spacetime_contDiffAt_det fun a b => ?_
    by_cases hab : a = j
    · subst hab; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hab]; exact h a b
  have : (fun y => (G y)⁻¹ i j) = fun y => ((G y).det)⁻¹ * (G y).adjugate i j := by
    funext y; simp [Matrix.inv_def]
  rw [this]
  exact (hd.inv h0).mul ha

theorem spacetime_contDiffAt_christoffel {G : MetricField} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x) (h0 : (G x).det ≠ 0) (k i j : Fin 3) :
    ContDiffAt ℝ ∞ (christoffel univ G k i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  refine (spacetime_contDiffAt_inv h h0 k l).mul ?_
  exact ((spacetime_contDiffAt_pd (h l j) i).add (spacetime_contDiffAt_pd (h l i) j)).sub
    (spacetime_contDiffAt_pd (h i j) l)

/-! ### Pointwise linear algebra -/

theorem spacetime_inv_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (k j : Fin 3) :
    ∑ l, A⁻¹ k l * A l j = if k = j then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul A h) k) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

theorem spacetime_mul_inv {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (k j : Fin 3) :
    ∑ l, A k l * A⁻¹ l j = if k = j then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv A h) k) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- `Σ_m A_im (Σ_l A⁻¹_ml v_l) = v_i`. -/
theorem spacetime_lower_raise {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (v : Fin 3 → ℝ)
    (i : Fin 3) : ∑ m, A i m * ∑ l, A⁻¹ m l * v l = v i := by
  have := congrFun (Matrix.mulVec_mulVec v A A⁻¹) i
  rw [Matrix.mul_nonsing_inv A h, Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

theorem spacetime_raise_lower {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (v : Fin 3 → ℝ)
    (i : Fin 3) : ∑ m, A⁻¹ i m * ∑ l, A m l * v l = v i := by
  have := congrFun (Matrix.mulVec_mulVec v A⁻¹ A) i
  rw [Matrix.nonsing_inv_mul A h, Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

theorem spacetime_inv_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, A i j = A j i) (i j : Fin 3) :
    A⁻¹ i j = A⁻¹ j i := by
  have hT : Aᵀ = A := by ext a b; exact h b a
  have : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hT]
  exact congrFun (congrFun this j) i

/-- Trace of `∂F` where `F = G⁻¹ f`. -/
theorem spacetime_alg_div (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : IsUnit A.det) (hg : ∀ i j, A i j = A j i)
    (f F : Fin 3 → ℝ) (df dF : Fin 3 → Fin 3 → ℝ) (dg : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hf : ∀ i, f i = ∑ k, A i k * F k)
    (hdg : ∀ k i j, dg k i j = ∑ l, (Γ l k i * A l j + Γ l k j * A i l))
    (hdF : ∀ k i, df k i = ∑ m, (dg k i m * F m + A i m * dF k m)) :
    ∑ k, dF k k = ∑ k, ∑ i, A⁻¹ k i * (df k i - ∑ l, Γ l k i * f l)
      - ∑ k, ∑ l, Γ k k l * F l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ i, df k i - ∑ l, Γ l k i * f l
      = ∑ m, A i m * (∑ n, Γ m k n * F n + dF k m) := by
    intro i
    rw [hdF, sub_eq_iff_eq_add]
    simp only [hf, hdg, hg _ 0, hg 2 1, Fin.sum_univ_three]
    ring
  simp only [h1]
  rw [spacetime_raise_lower hA (fun m => ∑ n, Γ m k n * F n + dF k m) k]
  ring

/-! ### Metric compatibility -/

theorem spacetime_christoffel_lower {s : Set E3} {G : MetricField} {x : E3}
    (hdet : IsUnit (G x).det) (hs : ∀ i j, G x i j = G x j i) (k i j : Fin 3) :
    ∑ l, christoffel s G l k i x * G x l j = (1 / 2) *
      (pd s k (fun y => G y j i) x + pd s i (fun y => G y j k) x - pd s j (fun y => G y k i) x) := by
  have := spacetime_lower_raise hdet (fun l => (1 / 2) *
      (pd s k (fun y => G y l i) x + pd s i (fun y => G y l k) x - pd s l (fun y => G y k i) x)) j
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [christoffel, hs j m, mul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem spacetime_metric_compat {s : Set E3} {G : MetricField} {x : E3}
    (hdet : IsUnit (G x).det) (hs : ∀ i j, G x i j = G x j i)
    (hs' : ∀ k i j, pd s k (fun y => G y i j) x = pd s k (fun y => G y j i) x) (k i j : Fin 3) :
    pd s k (fun y => G y i j) x
      = ∑ l, (christoffel s G l k i x * G x l j + christoffel s G l k j x * G x i l) := by
  rw [Finset.sum_add_distrib, spacetime_christoffel_lower hdet hs]
  have : ∑ l, christoffel s G l k j x * G x i l = ∑ l, christoffel s G l k j x * G x l i :=
    Finset.sum_congr rfl fun l _ => by rw [hs]
  rw [this, spacetime_christoffel_lower hdet hs, hs' k j i, hs' i j k, hs' j i k]
  ring

/-- `F^k = G^{kl} ∂_l V`. -/
def spacetime_F (G : MetricField) (V : E3 → ℝ) (k : Fin 3) (y : E3) : ℝ :=
  ∑ l, (G y)⁻¹ k l * pd univ l V y

theorem spacetime_posDef_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.PosDef) (i j : Fin 3) :
    A i j = A j i := by
  have := congrFun (congrFun h.isHermitian i) j
  simpa [Matrix.conjTranspose_apply] using this.symm

theorem spacetime_det_ne {G : MetricField} {x : E3} (hG : SmoothMetricAt G x) : (G x).det ≠ 0 :=
  hG.posDef.self_of_nhds.det_pos.ne'

theorem spacetime_contDiffAt_F {G : MetricField} {V : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hV : ContDiffAt ℝ ∞ V x) (k : Fin 3) : ContDiffAt ℝ ∞ (spacetime_F G V k) x := by
  unfold spacetime_F
  exact ContDiffAt.sum fun l _ =>
    (spacetime_contDiffAt_inv hG.smooth (spacetime_det_ne hG) k l).mul (spacetime_contDiffAt_pd hV l)

/-- `∂_k ∂_i V = ∂_k (G_{im} F^m)`. -/
theorem spacetime_pd_pd_eq {G : MetricField} {V : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hV : ContDiffAt ℝ ∞ V x) (k i : Fin 3) :
    pd univ k (pd univ i V) x = ∑ m, (pd univ k (fun y => G y i m) x * spacetime_F G V m x
      + G x i m * pd univ k (spacetime_F G V m) x) := by
  have hev : pd univ i V =ᶠ[𝓝 x] fun y => ∑ m, G y i m * spacetime_F G V m y := by
    filter_upwards [hG.posDef] with y hy
    exact (spacetime_lower_raise hy.det_pos.ne'.isUnit (fun l => pd univ l V y) i).symm
  have hd1 : ∀ m, DifferentiableAt ℝ (fun y => G y i m) x := fun m =>
    (hG.smooth i m).differentiableAt (by simp)
  have hd2 : ∀ m, DifferentiableAt ℝ (spacetime_F G V m) x := fun m =>
    (spacetime_contDiffAt_F hG hV m).differentiableAt (by simp)
  rw [spacetime_pd_congr hev, spacetime_pd_sum _ (fun m _ => (hd1 m).fun_mul (hd2 m))]
  exact Finset.sum_congr rfl fun m _ => spacetime_pd_mul (hd1 m) (hd2 m) k

/-- `Δ V = ∂_k F^k + Γ^k_{kl} F^l` for `F = grad V`. -/
theorem spacetime_div {G : MetricField} {V : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hV : ContDiffAt ℝ ∞ V x) :
    ∑ k, pd univ k (spacetime_F G V k) x
        + ∑ k, ∑ l, christoffel univ G k k l x * spacetime_F G V l x
      = laplacian univ G V x := by
  have hP := hG.posDef.self_of_nhds
  have hs : ∀ i j, G x i j = G x j i := spacetime_posDef_symm hP
  have hs' : ∀ k i j, pd univ k (fun y => G y i j) x = pd univ k (fun y => G y j i) x := by
    intro k i j
    refine spacetime_pd_congr ?_ k
    filter_upwards [hG.posDef] with y hy using spacetime_posDef_symm hy i j
  have hdet : IsUnit (G x).det := (spacetime_det_ne hG).isUnit
  have h := spacetime_alg_div (fun k i j => christoffel univ G k i j x) (G x) hdet hs
    (fun i => pd univ i V x) (fun k => spacetime_F G V k x) (fun k i => pd univ k (pd univ i V) x)
    (fun k m => pd univ k (spacetime_F G V m) x) (fun k i j => pd univ k (fun y => G y i j) x)
    (fun i => (spacetime_lower_raise hdet (fun l => pd univ l V x) i).symm)
    (fun k i j => spacetime_metric_compat hdet hs hs' k i j)
    (fun k i => spacetime_pd_pd_eq hG hV k i)
  rw [h, sub_add_cancel]
  rfl

end StaticUniqueness
