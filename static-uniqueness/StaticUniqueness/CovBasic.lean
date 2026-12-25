import StaticUniqueness.Conformal

/-!
# Auxiliary calculus for the change of coordinates
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-! ### Calculus with `pd` -/

theorem cov_pd_univ (i : Fin 3) (f : E3 → ℝ) (x : E3) :
    pd univ i f x = fderiv ℝ f x (bv i) := by
  simp [pd, fderivWithin_univ]

theorem cov_pd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f x = pd univ i g x := by
  rw [cov_pd_univ, cov_pd_univ, h.fderiv_eq]

theorem cov_pd_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y + g y) x = pd univ i f x + pd univ i g x := by
  simp only [cov_pd_univ]
  rw [fderiv_fun_add hf hg]; rfl

theorem cov_pd_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y * g y) x = pd univ i f x * g x + f x * pd univ i g x := by
  simp only [cov_pd_univ]
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]; ring

theorem cov_pd_sum {f : Fin 3 → E3 → ℝ} {x : E3}
    (hf : ∀ k, DifferentiableAt ℝ (f k) x) (i : Fin 3) :
    pd univ i (fun y => ∑ k, f k y) x = ∑ k, pd univ i (f k) x := by
  simp only [cov_pd_univ]
  rw [fderiv_fun_sum fun k _ => hf k]
  simp

theorem cov_contDiffAt_pd {f : E3 → ℝ} {x : E3} {n m : WithTop ℕ∞} (hf : ContDiffAt ℝ n f x)
    (hmn : m + 1 ≤ n) (i : Fin 3) : ContDiffAt ℝ m (pd univ i f) x := by
  have h : ContDiffAt ℝ m (fderiv ℝ f) x := hf.fderiv_right hmn
  have : pd univ i f = fun y => fderiv ℝ f y (bv i) := by
    funext y; exact cov_pd_univ i f y
  rw [this]
  exact h.clm_apply contDiffAt_const

theorem cov_pd_comm {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    pd univ i (pd univ j f) x = pd univ j (pd univ i f) x := by
  have hs : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have key : ∀ a b : Fin 3, pd univ a (pd univ b f) x = fderiv ℝ (fderiv ℝ f) x (bv a) (bv b) := by
    intro a b
    have : pd univ b f = fun y => fderiv ℝ f y (bv b) := by
      funext y; exact cov_pd_univ b f y
    rw [cov_pd_univ, this, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

/-! ### The Jacobian matrix and the chain rule -/

/-- `J_iᵃ = ∂_iτᵃ`. -/
def cov_J (τ : E3 → E3) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i a => pd univ i (fun z => τ z a) y

theorem cov_J_apply (τ : E3 → E3) (y : E3) (i a : Fin 3) :
    cov_J τ y i a = pd univ i (fun z => τ z a) y := rfl

theorem cov_J_fderiv {τ : E3 → E3} {y : E3} (h : DifferentiableAt ℝ τ y) (i a : Fin 3) :
    cov_J τ y i a = (fderiv ℝ τ y (bv i)) a := by
  rw [cov_J_apply, cov_pd_univ]
  have := (EuclideanSpace.proj (𝕜 := ℝ) a : E3 →L[ℝ] ℝ).hasFDerivAt.comp y h.hasFDerivAt
  rw [show (fun z => τ z a) = (EuclideanSpace.proj (𝕜 := ℝ) a : E3 →L[ℝ] ℝ) ∘ τ from rfl,
    this.fderiv]
  rfl

theorem cov_sum_bv (v : E3) : v = ∑ i, v i • bv i := by
  ext k
  simp [Fin.sum_univ_three]
  fin_cases k <;> simp

theorem cov_chain {τ : E3 → E3} {y : E3} {f : E3 → ℝ} (hτ : DifferentiableAt ℝ τ y)
    (hf : DifferentiableAt ℝ f (τ y)) (i : Fin 3) :
    pd univ i (fun z => f (τ z)) y = ∑ a, cov_J τ y i a * pd univ a f (τ y) := by
  rw [cov_pd_univ, show (fun z => f (τ z)) = f ∘ τ from rfl, fderiv_comp y hf hτ]
  simp only [ContinuousLinearMap.comp_apply, cov_J_fderiv hτ, cov_pd_univ]
  conv_lhs => rw [cov_sum_bv (fderiv ℝ τ y (bv i))]
  simp [map_sum]

theorem cov_J_det {τ : E3 → E3} {y : E3} (hτ : DifferentiableAt ℝ τ y)
    (hτ' : Function.Injective (fderiv ℝ τ y)) : (cov_J τ y).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hv ?_
  have h1 : fderiv ℝ τ y (∑ i, v i • bv i) = 0 := by
    ext a
    have := congrFun hv0 a
    simp only [Matrix.vecMul, dotProduct, cov_J_fderiv hτ] at this
    simpa [map_sum] using this
  have h2 : (∑ i, v i • bv i : E3) = 0 := hτ' (by rw [h1, map_zero])
  funext k
  have := congrArg (fun w : E3 => w k) h2
  fin_cases k <;> simpa [Fin.sum_univ_three] using this

theorem cov_contDiffAt_comp {τ : E3 → E3} {y : E3} {n : WithTop ℕ∞} (hτ : ContDiffAt ℝ n τ y)
    (a : Fin 3) : ContDiffAt ℝ n (fun z => τ z a) y :=
  contDiffAt_euclidean.1 hτ a

theorem cov_contDiffAt_J {τ : E3 → E3} {y : E3} {n m : WithTop ℕ∞} (hτ : ContDiffAt ℝ n τ y)
    (hmn : m + 1 ≤ n) (i a : Fin 3) : ContDiffAt ℝ m (fun z => cov_J τ z i a) y :=
  cov_contDiffAt_pd (cov_contDiffAt_comp hτ a) hmn i

theorem cov_contDiffAt_det {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {x : E3} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) x) : ContDiffAt ℝ n (fun y => (A y).det) x := by
  simp only [Matrix.det_fin_three]
  have := h
  fun_prop (disch := assumption)

theorem cov_contDiffAt_inv {G : MetricField} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x) (h0 : (G x).det ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => (G y)⁻¹ i j) x := by
  have hd := cov_contDiffAt_det h
  have ha : ContDiffAt ℝ ∞ (fun y => (G y).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    refine cov_contDiffAt_det fun a b => ?_
    by_cases hab : a = j
    · subst hab; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hab]; exact h a b
  have : (fun y => (G y)⁻¹ i j) = fun y => ((G y).det)⁻¹ * (G y).adjugate i j := by
    funext y; simp [Matrix.inv_def]
  rw [this]
  exact (hd.inv h0).mul ha

theorem cov_contDiffAt_christoffel {G : MetricField} {x : E3}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x) (h0 : (G x).det ≠ 0) (k i j : Fin 3) :
    ContDiffAt ℝ ∞ (christoffel univ G k i j) x := by
  unfold christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun l _ => ?_)
  refine (cov_contDiffAt_inv h h0 k l).mul ?_
  exact ((cov_contDiffAt_pd (h l j) (by simp) i).add
    (cov_contDiffAt_pd (h l i) (by simp) j)).sub (cov_contDiffAt_pd (h i j) (by simp) l)

theorem cov_christoffel_symm {s : Set E3} {G : MetricField} {x : E3}
    (hs' : ∀ k i j, pd s k (fun y => G y i j) x = pd s k (fun y => G y j i) x) (k i j : Fin 3) :
    christoffel s G k i j x = christoffel s G k j i x := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hs' l i j]; ring

theorem cov_posDef_symm {A : Matrix (Fin 3) (Fin 3) ℝ} (h : A.PosDef) (i j : Fin 3) :
    A i j = A j i := by
  have := congrFun (congrFun h.isHermitian i) j
  simpa [Matrix.conjTranspose_apply] using this.symm

theorem cov_pd_symm {G : MetricField} {x : E3} (h : ∀ᶠ y in 𝓝 x, (G y).PosDef) (k i j : Fin 3) :
    pd univ k (fun y => G y i j) x = pd univ k (fun y => G y j i) x :=
  cov_pd_congr (h.mono fun _ hy => cov_posDef_symm hy i j) k

end StaticUniqueness
