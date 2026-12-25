import StaticUniqueness.Defs

/-!
# Conformal change of the Christoffel symbols, Ricci tensor and scalar curvature in coordinates
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- The metric field `G` is smooth at `x`, and symmetric positive definite near `x`. -/
structure SmoothMetricAt (G : MetricField) (x : E3) : Prop where
  smooth : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x
  posDef : ∀ᶠ y in 𝓝 x, (G y).PosDef

/-- The conformal metric `u⁴ G`. -/
def confM (u : E3 → ℝ) (G : MetricField) : MetricField := fun x => (u x) ^ 4 • G x

/-- `|∇f|²_G = Gⁱʲ ∂ᵢf ∂ⱼf`. -/
def gradSq (s : Set E3) (G : MetricField) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, (G x)⁻¹ i j * pd s i f x * pd s j f x

/-! ### Calculus with `pd` -/

theorem conformal_pd_univ (i : Fin 3) (f : E3 → ℝ) (x : E3) :
    pd univ i f x = fderiv ℝ f x (bv i) := by
  simp [pd, fderivWithin_univ]

theorem conformal_pd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f x = pd univ i g x := by
  rw [conformal_pd_univ, conformal_pd_univ, h.fderiv_eq]

theorem conformal_pd_congr_ev {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f =ᶠ[𝓝 x] pd univ i g := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using conformal_pd_congr hy i

theorem conformal_pd_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y + g y) x = pd univ i f x + pd univ i g x := by
  simp only [conformal_pd_univ]
  rw [fderiv_fun_add hf hg]; rfl

theorem conformal_pd_sub {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y - g y) x = pd univ i f x - pd univ i g x := by
  simp only [conformal_pd_univ]
  rw [fderiv_fun_sub hf hg]; rfl

theorem conformal_pd_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y * g y) x = pd univ i f x * g x + f x * pd univ i g x := by
  simp only [conformal_pd_univ]
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]; ring

theorem conformal_pd_const_mul {f : E3 → ℝ} {x : E3} (c : ℝ) (hf : DifferentiableAt ℝ f x)
    (i : Fin 3) : pd univ i (fun y => c * f y) x = c * pd univ i f x := by
  simp only [conformal_pd_univ]
  rw [fderiv_const_mul hf]; rfl

theorem conformal_pd_sum {ι : Type*} (s : Finset ι) {f : ι → E3 → ℝ} {x : E3}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin 3) :
    pd univ i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, pd univ i (f k) x := by
  simp only [conformal_pd_univ]
  rw [fderiv_fun_sum hf]
  simp

theorem conformal_pd_inv {g : E3 → ℝ} {x : E3} (hg : DifferentiableAt ℝ g x) (h0 : g x ≠ 0)
    (i : Fin 3) : pd univ i (fun y => (g y)⁻¹) x = - (pd univ i g x / g x ^ 2) := by
  simp only [conformal_pd_univ]
  have := ((hasDerivAt_inv h0).comp_hasFDerivAt x hg.hasFDerivAt).fderiv
  rw [show (fun y => (g y)⁻¹) = (fun y => y⁻¹) ∘ g from rfl, this]
  simp [smul_eq_mul]
  ring

theorem conformal_contDiffAt_pd {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (pd univ i f) x := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have : pd univ i f = fun y => fderiv ℝ f y (bv i) := by
    funext y; exact conformal_pd_univ i f y
  rw [this]
  exact h.clm_apply contDiffAt_const

theorem conformal_pd_comm {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 3) :
    pd univ i (pd univ j f) x = pd univ j (pd univ i f) x := by
  have hs : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ a b : Fin 3, pd univ a (pd univ b f) x = fderiv ℝ (fderiv ℝ f) x (bv a) (bv b) := by
    intro a b
    have : pd univ b f = fun y => fderiv ℝ f y (bv b) := by
      funext y; exact conformal_pd_univ b f y
    rw [conformal_pd_univ, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

/-! ### Smoothness of the inverse matrix -/

theorem conformal_contDiffAt_det {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) : ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp only [Matrix.det_fin_three]
  have := h
  fun_prop (disch := assumption)

theorem conformal_contDiffAt_inv {G : MetricField} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x) (h0 : (G x).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => (G y)⁻¹ i j) x := by
  have hd := conformal_contDiffAt_det h
  have ha : ContDiffAt ℝ ∞ (fun y => (G y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    refine conformal_contDiffAt_det fun a b => ?_
    by_cases hab : a = j
    · subst hab; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hab]; exact h a b
  have : (fun y => (G y)⁻¹ i j) = fun y => ((G y).det)⁻¹ * (G y).adjugate i j := by
    funext y; simp [Matrix.inv_def]
  rw [this]
  exact (hd.inv h0).mul ha

theorem conformal_contDiffAt_christoffel {G : MetricField} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x) (h0 : (G x).det ≠ 0) (k i j : Fin 3) :
    ContDiffAt ℝ ∞ (christoffel univ G k i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  refine (conformal_contDiffAt_inv h h0 k l).mul ?_
  exact ((conformal_contDiffAt_pd (h l j) i).add (conformal_contDiffAt_pd (h l i) j)).sub
    (conformal_contDiffAt_pd (h i j) l)

/-! ### Pointwise linear algebra -/

theorem conformal_inv_mul {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (k j : Fin 3) :
    ∑ l, A⁻¹ k l * A l j = if k = j then 1 else 0 := by
  have := congrFun (congrFun (Matrix.nonsing_inv_mul A h) k) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

theorem conformal_mul_inv {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (k j : Fin 3) :
    ∑ l, A k l * A⁻¹ l j = if k = j then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv A h) k) j
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- `Σ_m A_im (Σ_l A⁻¹_ml v_l) = v_i`. -/
theorem conformal_lower_raise {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (v : Fin 3 → ℝ)
    (i : Fin 3) : ∑ m, A i m * ∑ l, A⁻¹ m l * v l = v i := by
  have := congrFun (Matrix.mulVec_mulVec v A A⁻¹) i
  rw [Matrix.mul_nonsing_inv A h, Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

theorem conformal_raise_lower {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsUnit A.det) (v : Fin 3 → ℝ)
    (i : Fin 3) : ∑ m, A⁻¹ i m * ∑ l, A m l * v l = v i := by
  have := congrFun (Matrix.mulVec_mulVec v A⁻¹ A) i
  rw [Matrix.nonsing_inv_mul A h, Matrix.one_mulVec] at this
  simpa [Matrix.mulVec, dotProduct] using this

theorem conformal_inv_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (h : ∀ i j, A i j = A j i) (i j : Fin 3) :
    A⁻¹ i j = A⁻¹ j i := by
  have hT : Aᵀ = A := by ext a b; exact h b a
  have : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hT]
  exact congrFun (congrFun this j) i

/-- Trace of `∂F` where `F = G⁻¹ f`. -/
theorem conformal_alg_div (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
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
  rw [conformal_raise_lower hA (fun m => ∑ n, Γ m k n * F n + dF k m) k]
  ring

/-! ### Metric compatibility -/

theorem conformal_christoffel_lower {s : Set E3} {G : MetricField} {x : E3}
    (hdet : IsUnit (G x).det) (hs : ∀ i j, G x i j = G x j i) (k i j : Fin 3) :
    ∑ l, christoffel s G l k i x * G x l j = (1 / 2) *
      (pd s k (fun y => G y j i) x + pd s i (fun y => G y j k) x - pd s j (fun y => G y k i) x) := by
  have := conformal_lower_raise hdet (fun l => (1 / 2) *
      (pd s k (fun y => G y l i) x + pd s i (fun y => G y l k) x - pd s l (fun y => G y k i) x)) j
  rw [← this]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [christoffel, hs j m, mul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem conformal_metric_compat {s : Set E3} {G : MetricField} {x : E3}
    (hdet : IsUnit (G x).det) (hs : ∀ i j, G x i j = G x j i)
    (hs' : ∀ k i j, pd s k (fun y => G y i j) x = pd s k (fun y => G y j i) x) (k i j : Fin 3) :
    pd s k (fun y => G y i j) x
      = ∑ l, (christoffel s G l k i x * G x l j + christoffel s G l k j x * G x i l) := by
  rw [Finset.sum_add_distrib, conformal_christoffel_lower hdet hs]
  have : ∑ l, christoffel s G l k j x * G x i l = ∑ l, christoffel s G l k j x * G x l i :=
    Finset.sum_congr rfl fun l _ => by rw [hs]
  rw [this, conformal_christoffel_lower hdet hs, hs' k j i, hs' i j k, hs' j i k]
  ring

theorem conformal_christoffel_symm {s : Set E3} {G : MetricField} {x : E3}
    (hs' : ∀ k i j, pd s k (fun y => G y i j) x = pd s k (fun y => G y j i) x) (k i j : Fin 3) :
    christoffel s G k i j x = christoffel s G k j i x := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hs' l i j]; ring

/-- Algebraic core -/
theorem conformal_alg_quad (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (g : Fin 3 → Fin 3 → ℝ)
    (f F : Fin 3 → ℝ) (C : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hg : ∀ i j, g i j = g j i) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hf : ∀ i, f i = ∑ k, g i k * F k)
    (hC : ∀ k i j, C k i j = (if k = i then f j else 0) + (if k = j then f i else 0) - g i j * F k)
    (i j : Fin 3) :
    ∑ k, ∑ l, ((Γ k k l + C k k l) * (Γ l i j + C l i j)
        - (Γ k j l + C k j l) * (Γ l i k + C l i k))
      = ∑ k, ∑ l, (Γ k k l * Γ l i j - Γ k j l * Γ l i k)
        + ∑ k, Γ k i j * f k + f i * f j - (∑ k, f k * F k) * g i j
        - g i j * ∑ k, ∑ l, Γ k k l * F l
        + ∑ k, (∑ l, (Γ l k i * g l j + Γ l k j * g i l)) * F k := by
  have g10 := hg 1 0
  have g20 := hg 2 0
  have g21 := hg 2 1
  have h10 := fun k => hΓ k 1 0
  have h20 := fun k => hΓ k 2 0
  have h21 := fun k => hΓ k 2 1
  have hC' : C = fun k i j => (if k = i then f j else 0) + (if k = j then f i else 0) - g i j * F k := by
    funext k i j; exact hC k i j
  have hf' : f = fun i => ∑ k, g i k * F k := by funext i; exact hf i
  subst hC'
  subst hf'
  clear hC hf hg hΓ
  fin_cases i <;> fin_cases j <;>
  · simp [Fin.sum_univ_three, g10, g20, g21, h10, h20, h21]
    ring

/-! ### Christoffel symbols of a conformal metric -/

theorem conformal_inv_confM {G : MetricField} {u : E3 → ℝ} {x : E3} (hdet : IsUnit (G x).det)
    (hu0 : u x ≠ 0) (k l : Fin 3) : (confM u G x)⁻¹ k l = (u x ^ 4)⁻¹ * (G x)⁻¹ k l := by
  have h4 : u x ^ 4 ≠ 0 := pow_ne_zero _ hu0
  have : (confM u G x)⁻¹ = (u x ^ 4)⁻¹ • (G x)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    simp only [confM, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.nonsing_inv_mul _ hdet]
    rw [mul_inv_cancel₀ h4, one_smul]
  rw [this]; rfl

theorem conformal_pd_confM {s : Set E3} {G : MetricField} {u : E3 → ℝ} {x : E3}
    (hs : UniqueDiffWithinAt ℝ s x) (hG : ∀ i j, DifferentiableWithinAt ℝ (fun y => G y i j) s x)
    (hu : DifferentiableWithinAt ℝ u s x) (k i j : Fin 3) :
    pd s k (fun y => confM u G y i j) x
      = u x ^ 4 * pd s k (fun y => G y i j) x + 4 * u x ^ 3 * pd s k u x * G x i j := by
  have h := ((hu.hasFDerivWithinAt.pow 4).mul (hG i j).hasFDerivWithinAt).fderivWithin hs
  have e : (fun y => confM u G y i j) = (fun y => u y ^ 4) * fun y => G y i j := by
    funext y; simp [confM]
  unfold pd
  rw [e, h]
  simp [smul_eq_mul]
  ring

theorem conformal_alg_christoffel {w : ℝ} (hw : w ≠ 0) (gi : Fin 3 → ℝ) (g : Fin 3 → Fin 3 → ℝ)
    (a b c v : Fin 3 → ℝ) (i j : Fin 3) (di dj : ℝ) (hi : ∑ l, gi l * g l j = dj)
    (hj : ∑ l, gi l * g l i = di) :
    1 / 2 * ∑ l, (w ^ 4)⁻¹ * gi l * (w ^ 4 * a l + 4 * w ^ 3 * v i * g l j
      + (w ^ 4 * b l + 4 * w ^ 3 * v j * g l i) - (w ^ 4 * c l + 4 * w ^ 3 * v l * g i j))
    = 1 / 2 * ∑ l, gi l * (a l + b l - c l)
      + 2 / w * (di * v j + dj * v i - g i j * ∑ l, gi l * v l) := by
  subst hi hj
  simp only [Fin.sum_univ_three]
  field_simp
  ring

theorem christoffel_conformal {s : Set E3} {G : MetricField} {u : E3 → ℝ} {x : E3}
    (hs : UniqueDiffWithinAt ℝ s x) (hG : ∀ i j, DifferentiableWithinAt ℝ (fun y => G y i j) s x)
    (hdet : IsUnit (G x).det) (hu : DifferentiableWithinAt ℝ u s x) (hu0 : u x ≠ 0)
    (k i j : Fin 3) :
    christoffel s (confM u G) k i j x = christoffel s G k i j x
      + 2 / u x * ((if k = i then pd s j u x else 0) + (if k = j then pd s i u x else 0)
        - G x i j * ∑ l, (G x)⁻¹ k l * pd s l u x) := by
  unfold christoffel
  simp only [conformal_pd_confM hs hG hu, conformal_inv_confM hdet hu0]
  rw [conformal_alg_christoffel hu0 (fun l => (G x)⁻¹ k l) (G x) _ _ _
    (fun l => pd s l u x) i j _ _
    (conformal_inv_mul hdet k j) (conformal_inv_mul hdet k i)]
  simp only [ite_mul, one_mul, zero_mul]

/-! ### Ricci tensor of a conformal metric -/

theorem SmoothMetricAt.contDiffAt_inv {G : MetricField} {x : E3} (h : SmoothMetricAt G x)
    (i j : Fin 3) : ContDiffAt ℝ ∞ (fun y => (G y)⁻¹ i j) x :=
  conformal_contDiffAt_inv h.smooth h.posDef.self_of_nhds.det_pos.ne' i j

theorem SmoothMetricAt.contDiffAt_christoffel {G : MetricField} {x : E3} (h : SmoothMetricAt G x)
    (k i j : Fin 3) : ContDiffAt ℝ ∞ (christoffel univ G k i j) x :=
  conformal_contDiffAt_christoffel h.smooth h.posDef.self_of_nhds.det_pos.ne' k i j

theorem conformal_posDef_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.PosDef) (i j : Fin 3) :
    A i j = A j i := by
  have := congrFun (congrFun h.isHermitian i) j
  simpa [Matrix.conjTranspose_apply] using this.symm

/-- `f_i = ∂_i (2 log u)`. -/
def conformal_f (u : E3 → ℝ) (i : Fin 3) (y : E3) : ℝ := 2 * pd univ i u y * (u y)⁻¹

/-- `F^k = G^{kl} f_l`. -/
def conformal_F (G : MetricField) (u : E3 → ℝ) (k : Fin 3) (y : E3) : ℝ :=
  ∑ l, (G y)⁻¹ k l * conformal_f u l y

theorem conformal_f_eq {G : MetricField} {u : E3 → ℝ} {y : E3} (hdet : IsUnit (G y).det)
    (i : Fin 3) : ∑ k, G y i k * conformal_F G u k y = conformal_f u i y :=
  conformal_lower_raise hdet (fun l => conformal_f u l y) i

theorem conformal_christoffel_ev {G : MetricField} {u : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) :
    ∀ᶠ y in 𝓝 x, IsUnit (G y).det ∧ ∀ k i j, christoffel univ (confM u G) k i j y
      = christoffel univ G k i j y + ((if k = i then conformal_f u j y else 0)
        + (if k = j then conformal_f u i y else 0) - G y i j * conformal_F G u k y) := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun y => G y i j) y := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    have : ContDiffAt ℝ 1 (fun y => G y i j) x := (hG.smooth i j).of_le (by simp)
    filter_upwards [this.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y := by
    have : ContDiffAt ℝ 1 u x := hu.of_le (by simp)
    filter_upwards [this.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have h3 : ∀ᶠ y in 𝓝 x, 0 < u y := hu.continuousAt.eventually (lt_mem_nhds hu0)
  filter_upwards [h1, h2, h3, hG.posDef] with y hy1 hy2 hy3 hy4
  have hdet : IsUnit (G y).det := hy4.det_pos.ne'.isUnit
  refine ⟨hdet, fun k i j => ?_⟩
  rw [christoffel_conformal uniqueDiffWithinAt_univ (fun i j => (hy1 i j).differentiableWithinAt)
    hdet hy2.differentiableWithinAt hy3.ne' k i j]
  congr 1
  have : conformal_F G u k y = 2 * (u y)⁻¹ * ∑ l, (G y)⁻¹ k l * pd univ l u y := by
    unfold conformal_F conformal_f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [this]
  unfold conformal_f
  split_ifs <;> ring

theorem conformal_contDiffAt_f {u : E3 → ℝ} {x : E3} (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x)
    (i : Fin 3) : ContDiffAt ℝ ∞ (conformal_f u i) x :=
  (contDiffAt_const.mul (conformal_contDiffAt_pd hu i)).mul (hu.inv hu0.ne')

theorem conformal_contDiffAt_F {G : MetricField} {u : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) (k : Fin 3) :
    ContDiffAt ℝ ∞ (conformal_F G u k) x := by
  unfold conformal_F
  exact ContDiffAt.sum fun l _ => (hG.contDiffAt_inv k l).mul (conformal_contDiffAt_f hu hu0 l)

theorem conformal_pd_f {u : E3 → ℝ} {x : E3} (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x)
    (k i : Fin 3) : pd univ k (conformal_f u i) x
      = 2 / u x * pd univ k (pd univ i u) x - 2 / u x ^ 2 * (pd univ k u x * pd univ i u x) := by
  have h1 : DifferentiableAt ℝ (pd univ i u) x := (conformal_contDiffAt_pd hu i).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ u x := hu.differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fun y => (u y)⁻¹) x := h2.inv hu0.ne'
  unfold conformal_f
  rw [conformal_pd_mul (h1.const_mul 2) h3, conformal_pd_const_mul 2 h1, conformal_pd_inv h2 hu0.ne']
  have := hu0.ne'
  field_simp
  ring

/-- `∂_k f_i = ∂_k (G_{im} F^m)`. -/
theorem conformal_pd_f_eq {G : MetricField} {u : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) (k i : Fin 3) :
    pd univ k (conformal_f u i) x = ∑ m, (pd univ k (fun y => G y i m) x * conformal_F G u m x
      + G x i m * pd univ k (conformal_F G u m) x) := by
  have hev : conformal_f u i =ᶠ[𝓝 x] fun y => ∑ m, G y i m * conformal_F G u m y := by
    filter_upwards [hG.posDef] with y hy using (conformal_f_eq hy.det_pos.ne'.isUnit i).symm
  have hd1 : ∀ m, DifferentiableAt ℝ (fun y => G y i m) x := fun m =>
    (hG.smooth i m).differentiableAt (by simp)
  have hd2 : ∀ m, DifferentiableAt ℝ (conformal_F G u m) x := fun m =>
    (conformal_contDiffAt_F hG hu hu0 m).differentiableAt (by simp)
  rw [conformal_pd_congr hev, conformal_pd_sum _ (fun m _ => (hd1 m).fun_mul (hd2 m))]
  exact Finset.sum_congr rfl fun m _ => conformal_pd_mul (hd1 m) (hd2 m) k

theorem conformal_pd_christoffel {G : MetricField} {u : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) (m k i j : Fin 3) :
    pd univ m (christoffel univ (confM u G) k i j) x = pd univ m (christoffel univ G k i j) x
      + ((if k = i then pd univ m (conformal_f u j) x else 0)
        + (if k = j then pd univ m (conformal_f u i) x else 0)
        - (pd univ m (fun y => G y i j) x * conformal_F G u k x
          + G x i j * pd univ m (conformal_F G u k) x)) := by
  have hev : christoffel univ (confM u G) k i j =ᶠ[𝓝 x] fun y =>
      christoffel univ G k i j y + ((if k = i then conformal_f u j y else 0)
        + (if k = j then conformal_f u i y else 0) - G y i j * conformal_F G u k y) := by
    filter_upwards [conformal_christoffel_ev hG hu hu0] with y hy using hy.2 k i j
  have hf : ∀ i, DifferentiableAt ℝ (conformal_f u i) x := fun i =>
    (conformal_contDiffAt_f hu hu0 i).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ (conformal_F G u k) x :=
    (conformal_contDiffAt_F hG hu hu0 k).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ (fun y => G y i j) x := (hG.smooth i j).differentiableAt (by simp)
  have hΓ : DifferentiableAt ℝ (christoffel univ G k i j) x :=
    (hG.contDiffAt_christoffel k i j).differentiableAt (by simp)
  have hite : ∀ (p : Prop) [Decidable p] (l : Fin 3),
      DifferentiableAt ℝ (fun y => if p then conformal_f u l y else 0) x ∧
      pd univ m (fun y => if p then conformal_f u l y else 0) x
        = if p then pd univ m (conformal_f u l) x else 0 := by
    intro p _ l
    by_cases hp : p
    · simp only [hp, ite_true]; exact ⟨hf l, trivial⟩
    · simp only [hp, ite_false]; exact ⟨differentiableAt_const _, by simp [conformal_pd_univ]⟩
  rw [conformal_pd_congr hev,
    conformal_pd_add hΓ (((hite (k = i) j).1.fun_add (hite (k = j) i).1).fun_sub (hg.fun_mul hF)),
    conformal_pd_sub ((hite (k = i) j).1.fun_add (hite (k = j) i).1) (hg.fun_mul hF),
    conformal_pd_add (hite (k = i) j).1 (hite (k = j) i).1, conformal_pd_mul hg hF,
    (hite (k = i) j).2, (hite (k = j) i).2]

theorem conformal_pd_christoffel_trace {G : MetricField} {u : E3 → ℝ} {x : E3}
    (hG : SmoothMetricAt G x) (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) (i j : Fin 3) :
    ∑ k, pd univ j (christoffel univ (confM u G) k i k) x
      = ∑ k, pd univ j (christoffel univ G k i k) x + 3 * pd univ j (conformal_f u i) x := by
  have h := conformal_pd_f_eq hG hu hu0 j i
  simp only [conformal_pd_christoffel hG hu hu0]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← h, Finset.sum_add_distrib]
  simp

/-- Ricci tensor of the conformal metric in terms of `f = d(2 log u)`. -/
theorem conformal_ricci_f {G : MetricField} {u : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) (i j : Fin 3) :
    ricci univ (confM u G) i j x = ricci univ G i j x
      - (pd univ i (conformal_f u j) x - ∑ k, christoffel univ G k i j x * conformal_f u k x)
      + conformal_f u i x * conformal_f u j x
      - (∑ k, conformal_f u k x * conformal_F G u k x
        + ∑ k, ∑ l, (G x)⁻¹ k l * (pd univ k (conformal_f u l) x
          - ∑ m, christoffel univ G m k l x * conformal_f u m x)) * G x i j := by
  obtain ⟨hdet, hΓ'⟩ := (conformal_christoffel_ev hG hu hu0).self_of_nhds
  have hsymm : ∀ i j, G x i j = G x j i := conformal_posDef_symm hG.posDef.self_of_nhds
  have hsymm' : ∀ k i j, pd univ k (fun y => G y i j) x = pd univ k (fun y => G y j i) x := by
    intro k i j
    refine conformal_pd_congr ?_ k
    filter_upwards [hG.posDef] with y hy using conformal_posDef_symm hy i j
  have hcompat := conformal_metric_compat hdet hsymm hsymm'
  have hf : ∀ i, conformal_f u i x = ∑ k, G x i k * conformal_F G u k x := fun i =>
    (conformal_f_eq hdet i).symm
  have hquad := conformal_alg_quad (fun k i j => christoffel univ G k i j x) (G x)
    (fun i => conformal_f u i x) (fun k => conformal_F G u k x) _ hsymm
    (conformal_christoffel_symm hsymm') hf (fun _ _ _ => rfl) i j
  have hdiv := conformal_alg_div (fun k i j => christoffel univ G k i j x) (G x) hdet hsymm
    (fun i => conformal_f u i x) (fun k => conformal_F G u k x)
    (fun k i => pd univ k (conformal_f u i) x) (fun k m => pd univ k (conformal_F G u m) x)
    (fun k i j => pd univ k (fun y => G y i j) x) hf hcompat (conformal_pd_f_eq hG hu hu0)
  have hdsymm : pd univ i (conformal_f u j) x = pd univ j (conformal_f u i) x := by
    rw [conformal_pd_f hu hu0, conformal_pd_f hu hu0, conformal_pd_comm hu i j]; ring
  have h1 : ∑ k, pd univ k (christoffel univ (confM u G) k i j) x
      = ∑ k, pd univ k (christoffel univ G k i j) x + 2 * pd univ i (conformal_f u j) x
        - ∑ k, pd univ k (fun y => G y i j) x * conformal_F G u k x
        - G x i j * ∑ k, pd univ k (conformal_F G u k) x := by
    simp only [conformal_pd_christoffel hG hu hu0]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [← hdsymm]; ring
  have h2 := conformal_pd_christoffel_trace hG hu hu0 i j
  simp only at hquad hdiv
  unfold ricci
  rw [h1, h2]
  simp only [hΓ']
  rw [hquad, hdiv, ← hdsymm]
  simp only [← hcompat]
  ring

theorem ricci_conformal {G : MetricField} {u : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) (i j : Fin 3) :
    ricci univ (confM u G) i j x = ricci univ G i j x - 2 / u x * hessian univ G u i j x
      + 6 / u x ^ 2 * (pd univ i u x * pd univ j u x)
      - (2 / u x ^ 2 * gradSq univ G u x + 2 / u x * laplacian univ G u x) * G x i j := by
  have hH : ∀ i j, pd univ i (conformal_f u j) x
      - ∑ k, christoffel univ G k i j x * conformal_f u k x
      = 2 / u x * hessian univ G u i j x - 2 / u x ^ 2 * (pd univ i u x * pd univ j u x) := by
    intro i j
    have : ∑ k, christoffel univ G k i j x * conformal_f u k x
        = 2 / u x * ∑ k, christoffel univ G k i j x * pd univ k u x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by unfold conformal_f; ring
    rw [conformal_pd_f hu hu0, this, hessian]; ring
  have hfF : ∑ k, conformal_f u k x * conformal_F G u k x = 4 / u x ^ 2 * gradSq univ G u x := by
    unfold conformal_F gradSq
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    unfold conformal_f; ring
  have hD : ∑ k, ∑ l, (G x)⁻¹ k l * (2 / u x * hessian univ G u k l x
      - 2 / u x ^ 2 * (pd univ k u x * pd univ l u x))
      = 2 / u x * laplacian univ G u x - 2 / u x ^ 2 * gradSq univ G u x := by
    unfold laplacian gradSq
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [conformal_ricci_f hG hu hu0]
  simp only [hH]
  rw [hfF, hD]
  unfold conformal_f
  ring

theorem scalarCurv_conformal {G : MetricField} {u : E3 → ℝ} {x : E3} (hG : SmoothMetricAt G x)
    (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) :
    scalarCurv univ (confM u G) x
      = (scalarCurv univ G x - 8 / u x * laplacian univ G u x) / u x ^ 4 := by
  have hdet : IsUnit (G x).det := hG.posDef.self_of_nhds.det_pos.ne'.isUnit
  have hsymm : ∀ i j, G x i j = G x j i := conformal_posDef_symm hG.posDef.self_of_nhds
  have htr : ∑ i, ∑ j, (G x)⁻¹ i j * G x i j = 3 := by
    have : ∀ i, ∑ j, (G x)⁻¹ i j * G x i j = 1 := fun i => by
      have := conformal_inv_mul hdet i i
      rw [ite_eq_left rfl] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [hsymm]
    simp [this]
  have key : scalarCurv univ (confM u G) x = (u x ^ 4)⁻¹ * (scalarCurv univ G x
      - 2 / u x * laplacian univ G u x + 6 / u x ^ 2 * gradSq univ G u x
      - (2 / u x ^ 2 * gradSq univ G u x + 2 / u x * laplacian univ G u x)
        * ∑ i, ∑ j, (G x)⁻¹ i j * G x i j) := by
    generalize hL : 2 / u x ^ 2 * gradSq univ G u x + 2 / u x * laplacian univ G u x = L
    have hR : ∀ i j, ricci univ (confM u G) i j x = ricci univ G i j x
        - 2 / u x * hessian univ G u i j x
        + 6 / u x ^ 2 * (pd univ i u x * pd univ j u x) - L * G x i j := by
      intro i j; rw [ricci_conformal hG hu hu0, hL]
    unfold scalarCurv laplacian gradSq
    simp only [hR, conformal_inv_confM hdet hu0.ne', Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [key, htr]
  have := hu0.ne'
  field_simp
  ring

/-! ### Remaining statements -/

theorem smoothMetricAt_conformal {G : MetricField} {u : E3 → ℝ} {x : E3}
    (hG : SmoothMetricAt G x) (hu : ContDiffAt ℝ ∞ u x) (hu0 : 0 < u x) :
    SmoothMetricAt (confM u G) x := by
  refine ⟨fun i j => ?_, ?_⟩
  · exact (hu.pow 4).mul (hG.smooth i j)
  · have h3 : ∀ᶠ y in 𝓝 x, 0 < u y := hu.continuousAt.eventually (lt_mem_nhds hu0)
    filter_upwards [hG.posDef, h3] with y hy hy3
    exact hy.smul (pow_pos hy3 4)

theorem christoffel_flat (s : Set E3) (k i j : Fin 3) (x : E3) :
    christoffel s (fun _ => 1) k i j x = 0 := by
  simp [christoffel, pd]

theorem ricci_flat (s : Set E3) (i j : Fin 3) (x : E3) : ricci s (fun _ => 1) i j x = 0 := by
  have h : ∀ k i j, christoffel s (fun _ => 1) k i j = fun _ => 0 := by
    intro k i j; funext y; exact christoffel_flat s k i j y
  simp [ricci, h, pd]

theorem conformal_christoffel_congr {G G' : MetricField} {x : E3} (h : G =ᶠ[𝓝 x] G')
    (k i j : Fin 3) : christoffel univ G k i j x = christoffel univ G' k i j x := by
  have h' : ∀ a b m, pd univ m (fun y => G y a b) x = pd univ m (fun y => G' y a b) x := by
    intro a b m
    refine conformal_pd_congr ?_ m
    filter_upwards [h] with y hy
    rw [hy]
  simp only [christoffel, h', h.self_of_nhds]

theorem conformal_christoffel_congr_ev {G G' : MetricField} {x : E3} (h : G =ᶠ[𝓝 x] G')
    (k i j : Fin 3) : christoffel univ G k i j =ᶠ[𝓝 x] christoffel univ G' k i j := by
  filter_upwards [h.eventuallyEq_nhds] with y hy using conformal_christoffel_congr hy k i j

theorem ricci_congr {G G' : MetricField} {x : E3} (h : G =ᶠ[𝓝 x] G') (i j : Fin 3) :
    ricci univ G i j x = ricci univ G' i j x := by
  have h1 : ∀ m k i j, pd univ m (christoffel univ G k i j) x
      = pd univ m (christoffel univ G' k i j) x := fun m k i j =>
    conformal_pd_congr (conformal_christoffel_congr_ev h k i j) m
  simp only [ricci, h1, conformal_christoffel_congr h]

theorem hessian_congr {G G' : MetricField} {f f' : E3 → ℝ} {x : E3} (h : G =ᶠ[𝓝 x] G')
    (hf : f =ᶠ[𝓝 x] f') (i j : Fin 3) :
    hessian univ G f i j x = hessian univ G' f' i j x := by
  have h1 : pd univ i (pd univ j f) x = pd univ i (pd univ j f') x :=
    conformal_pd_congr (conformal_pd_congr_ev hf j) i
  simp only [hessian, h1, conformal_christoffel_congr h, conformal_pd_congr hf]

theorem laplacian_congr {G G' : MetricField} {f f' : E3 → ℝ} {x : E3} (h : G =ᶠ[𝓝 x] G')
    (hf : f =ᶠ[𝓝 x] f') : laplacian univ G f x = laplacian univ G' f' x := by
  simp only [laplacian, hessian_congr h hf, h.self_of_nhds]

theorem conformal_pd_affine (f : E3 → ℝ) (a b : ℝ) (i : Fin 3) (x : E3) :
    pd univ i (fun y => a + b * f y) x = b * pd univ i f x := by
  simp only [conformal_pd_univ]
  rw [fderiv_const_add]
  have : (fun y => b * f y) = b • f := rfl
  rw [this, fderiv_const_smul_field]
  rfl

theorem conformal_hessian_affine {G : MetricField} (f : E3 → ℝ) (x : E3) (a b : ℝ) (i j : Fin 3) :
    hessian univ G (fun y => a + b * f y) i j x = b * hessian univ G f i j x := by
  have h1 : pd univ j (fun y => a + b * f y) = fun y => 0 + b * pd univ j f y := by
    funext y; rw [conformal_pd_affine, zero_add]
  unfold hessian
  rw [h1, conformal_pd_affine, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conformal_pd_affine]; ring

/-- `Δ` annihilates constants and is linear: `Δ((a + b f)/c) = (b/c) Δ f`. -/
theorem laplacian_affine {G : MetricField} {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x)
    (a b : ℝ) : laplacian univ G (fun y => a + b * f y) x = b * laplacian univ G f x := by
  unfold laplacian
  simp only [conformal_hessian_affine, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Near a point where `G` is a smooth metric, `G` is a metric of any prescribed finite
regularity. (With Mathlib's pointwise `ContDiffAt ℝ ∞`, which allows the neighbourhood to depend on
the order of differentiation, `∞` itself does not propagate to a neighbourhood.) -/
theorem SmoothMetricAt.eventually_nat {G : MetricField} {x : E3} (h : SmoothMetricAt G x) (n : ℕ) :
    ∀ᶠ y in 𝓝 x, (∀ i j, ContDiffAt ℝ n (fun z => G z i j) y) ∧ ∀ᶠ z in 𝓝 y, (G z).PosDef := by
  refine Filter.Eventually.and ?_ h.posDef.eventually_nhds
  rw [eventually_all]; intro i
  rw [eventually_all]; intro j
  exact (((h.smooth i j).of_le (by exact_mod_cast le_top)).eventually (by simp))

/-- If moreover the components are smooth on a neighbourhood `U` of `x`, then `G` is a smooth metric
at all points near `x`. -/
theorem SmoothMetricAt.eventually_of_contDiffOn {G : MetricField} {x : E3} (h : SmoothMetricAt G x)
    {U : Set E3} (hU : U ∈ 𝓝 x) (hs : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) :
    ∀ᶠ y in 𝓝 x, SmoothMetricAt G y := by
  filter_upwards [h.posDef.eventually_nhds, eventually_mem_nhds_iff.mpr hU] with y hy hyU
  exact ⟨fun i j => (hs i j).contDiffAt hyU, hy⟩

end StaticUniqueness
