import StaticUniqueness.CovBasic

/-!
# Transformation law of the Christoffel symbols and of the Hessian
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-! ### Algebra -/

theorem cov_alg_lower (Jl Ji Jj Til Tij Tjl : Fin 3 → ℝ) (g : Fin 3 → Fin 3 → ℝ)
    (hg : ∀ a b, g a b = g b a) (d : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (1 / 2) * ((∑ a, ∑ b, ((Til a * Jj b + Jl a * Tij b) * g a b
          + Jl a * Jj b * ∑ c, Ji c * d c a b))
        + (∑ a, ∑ b, ((Tjl a * Ji b + Jl a * Tij b) * g a b
          + Jl a * Ji b * ∑ c, Jj c * d c a b))
        - (∑ a, ∑ b, ((Til a * Jj b + Ji a * Tjl b) * g a b
          + Ji a * Jj b * ∑ c, Jl c * d c a b)))
      = ∑ e, Jl e * (∑ a, g e a * Tij a
          + ∑ b, ∑ c, (1 / 2) * (d b e c + d c e b - d e b c) * (Ji b * Jj c)) := by
  have g10 := hg 1 0
  have g20 := hg 2 0
  have g21 := hg 2 1
  simp only [Fin.sum_univ_three, g10, g20, g21]
  ring

/-- `Jᵀ (J G Jᵀ)⁻¹ J G = 1`. -/
theorem cov_inv_cancel {J g : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.det ≠ 0) :
    Jᵀ * (J * g * Jᵀ)⁻¹ * J = g⁻¹ := by
  have hJ' : IsUnit J.det := hJ.isUnit
  have hJT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJT,
    Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hJ', Matrix.mul_one]


/-- The metric in the new coordinates, `G' = J (G ∘ τ) Jᵀ` (this is `changeCoord τ G`). -/
def cov_cc (τ : E3 → E3) (G : MetricField) : MetricField := fun y =>
  cov_J τ y * G (τ y) * (cov_J τ y)ᵀ

theorem cov_cc_apply (τ : E3 → E3) (G : MetricField) (y : E3) (i j : Fin 3) :
    cov_cc τ G y i j = ∑ a, ∑ b, cov_J τ y i a * cov_J τ y j b * G (τ y) a b := by
  simp only [cov_cc, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem cov_inv_eq {τ : E3 → E3} {G : MetricField} {y : E3} (hJ : (cov_J τ y).det ≠ 0) :
    (cov_J τ y)ᵀ * (cov_cc τ G y)⁻¹ * cov_J τ y = (G (τ y))⁻¹ := by
  rw [cov_cc, cov_inv_cancel hJ]

/-- `T_ijᵃ = ∂_i∂_jτᵃ`. -/
def cov_T (τ : E3 → E3) (i j a : Fin 3) (y : E3) : ℝ :=
  pd univ i (fun z => cov_J τ z j a) y

theorem cov_T_symm {τ : E3 → E3} {y : E3} (hτ : ContDiffAt ℝ 2 τ y) (i j a : Fin 3) :
    cov_T τ i j a y = cov_T τ j i a y :=
  cov_pd_comm (cov_contDiffAt_comp hτ a) i j

theorem cov_diff_J {τ : E3 → E3} {y : E3} (hτ : ContDiffAt ℝ 2 τ y) (i a : Fin 3) :
    DifferentiableAt ℝ (fun z => cov_J τ z i a) y :=
  (cov_contDiffAt_J (m := 1) hτ (by norm_num) i a).differentiableAt (by simp)

theorem cov_diff_τ {τ : E3 → E3} {y : E3} (hτ : ContDiffAt ℝ 2 τ y) : DifferentiableAt ℝ τ y :=
  hτ.differentiableAt (by simp)

theorem cov_pd_cc {τ : E3 → E3} {G : MetricField} {y : E3} (hτ : ContDiffAt ℝ 2 τ y)
    (hG : ∀ i j, DifferentiableAt ℝ (fun x => G x i j) (τ y)) (k i j : Fin 3) :
    pd univ k (fun z => cov_cc τ G z i j) y
      = ∑ a, ∑ b, ((cov_T τ k i a y * cov_J τ y j b + cov_J τ y i a * cov_T τ k j b y)
          * G (τ y) a b
          + cov_J τ y i a * cov_J τ y j b * ∑ c, cov_J τ y k c * pd univ c (fun x => G x a b) (τ y))
      := by
  have hd := cov_diff_τ hτ
  have hJ := cov_diff_J hτ
  have hc : ∀ a b, DifferentiableAt ℝ (fun z => G (τ z) a b) y := fun a b =>
    DifferentiableAt.comp y (hG a b) hd
  simp only [cov_cc_apply]
  rw [cov_pd_sum (fun a => by
    have := hc a; have := hJ i a; have := hJ j
    fun_prop)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cov_pd_sum (f := fun b z => cov_J τ z i a * cov_J τ z j b * G (τ z) a b)
    (fun b => ((hJ i a).mul (hJ j b)).mul (hc a b))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cov_pd_mul (f := fun z => cov_J τ z i a * cov_J τ z j b) (g := fun z => G (τ z) a b)
    ((hJ i a).mul (hJ j b)) (hc a b), cov_pd_mul (hJ i a) (hJ j b),
    cov_chain hd (hG a b)]
  rfl

/-- `X = Σ_c J_cᵃ Γ'ᶜ_ij` solves `J G X = Γ'_{·,ij}`. -/
theorem cov_solve {J g : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.det ≠ 0) (hg : g.det ≠ 0)
    (X : Fin 3 → ℝ) : Jᵀ *ᵥ ((J * g * Jᵀ)⁻¹ *ᵥ (J *ᵥ (g *ᵥ X))) = X := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    cov_inv_cancel hJ, Matrix.nonsing_inv_mul _ hg.isUnit, Matrix.one_mulVec]

/-- The transformation law of the Christoffel symbols:
`Σ_c J_cᵃ Γ'ᶜ_ij = ∂_i∂_jτᵃ + Σ_bc Γᵃ_bc J_iᵇ J_jᶜ`. -/
theorem cov_key {τ : E3 → E3} {G : MetricField} {y : E3} (hτ : ContDiffAt ℝ 2 τ y)
    (hG : ∀ i j, DifferentiableAt ℝ (fun x => G x i j) (τ y))
    (hP : ∀ᶠ x in 𝓝 (τ y), (G x).PosDef) (hJ : (cov_J τ y).det ≠ 0) (i j a : Fin 3) :
    ∑ c, cov_J τ y c a * christoffel univ (cov_cc τ G) c i j y
      = cov_T τ i j a y
        + ∑ b, ∑ c, christoffel univ G a b c (τ y) * (cov_J τ y i b * cov_J τ y j c) := by
  have hg : (G (τ y)).det ≠ 0 := hP.self_of_nhds.det_pos.ne'
  have hs := fun a b => cov_posDef_symm hP.self_of_nhds a b
  set X : Fin 3 → ℝ := fun a => cov_T τ i j a y
        + ∑ b, ∑ c, christoffel univ G a b c (τ y) * (cov_J τ y i b * cov_J τ y j c) with hX
  set L : Fin 3 → Fin 3 → Fin 3 → ℝ := fun e b c => (1 / 2) * (pd univ b (fun x => G x e c) (τ y)
    + pd univ c (fun x => G x e b) (τ y) - pd univ e (fun x => G x b c) (τ y)) with hL
  have hLX : ∀ b c, G (τ y) *ᵥ (fun a => christoffel univ G a b c (τ y)) = fun e => L e b c := by
    intro b c
    have : (fun a => christoffel univ G a b c (τ y)) = (G (τ y))⁻¹ *ᵥ fun e => L e b c := by
      funext a
      simp only [christoffel, Matrix.mulVec, dotProduct, hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hg.isUnit, Matrix.one_mulVec]
  have hGX : G (τ y) *ᵥ X = fun e => ∑ a, G (τ y) e a * cov_T τ i j a y
      + ∑ b, ∑ c, L e b c * (cov_J τ y i b * cov_J τ y j c) := by
    funext e
    have h2 : ∀ b c, L e b c = ∑ a, G (τ y) e a * christoffel univ G a b c (τ y) :=
      fun b c => (congrFun (hLX b c) e).symm
    simp only [h2, hX, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hlow : (fun l => (1 / 2) * (pd univ i (fun z => cov_cc τ G z l j) y
      + pd univ j (fun z => cov_cc τ G z l i) y - pd univ l (fun z => cov_cc τ G z i j) y))
      = cov_J τ y *ᵥ (G (τ y) *ᵥ X) := by
    funext l
    rw [hGX]
    simp only [cov_pd_cc hτ hG]
    have := cov_alg_lower (fun a => cov_J τ y l a) (fun a => cov_J τ y i a)
      (fun a => cov_J τ y j a) (fun a => cov_T τ i l a y) (fun a => cov_T τ i j a y)
      (fun a => cov_T τ j l a y) (G (τ y)) hs (fun c a b => pd univ c (fun x => G x a b) (τ y))
    simp only [cov_T_symm hτ j i, cov_T_symm hτ l i, cov_T_symm hτ l j]
    simp only [Matrix.mulVec, dotProduct, hL]
    exact this
  have hsol := congrFun (cov_solve hJ hg X) a
  rw [← hlow] at hsol
  refine Eq.trans ?_ hsol
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, christoffel]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [cov_cc]
  ring

/-! ### The Hessian and the Laplacian -/

theorem cov_hessian {τ : E3 → E3} {G : MetricField} {f : E3 → ℝ} {y : E3}
    (hτ : ContDiffAt ℝ 2 τ y) (hG : ∀ i j, DifferentiableAt ℝ (fun x => G x i j) (τ y))
    (hP : ∀ᶠ x in 𝓝 (τ y), (G x).PosDef) (hJ : (cov_J τ y).det ≠ 0)
    (hf : ContDiffAt ℝ 2 f (τ y)) (i j : Fin 3) :
    hessian univ (cov_cc τ G) (f ∘ τ) i j y
      = ∑ a, ∑ b, cov_J τ y i a * cov_J τ y j b * hessian univ G f a b (τ y) := by
  have hd := cov_diff_τ hτ
  have hJd := cov_diff_J hτ
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f (τ z) :=
    hd.continuousAt.eventually ((hf.eventually (by simp)).mono fun x hx =>
      hx.differentiableAt (by simp))
  have hτ1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ τ z :=
    (hτ.eventually (by simp)).mono fun z hz => cov_diff_τ hz
  have hpf : ∀ a, DifferentiableAt ℝ (pd univ a f) (τ y) := fun a =>
    (cov_contDiffAt_pd (m := 1) hf (by norm_num) a).differentiableAt (by simp)
  have hpfc : ∀ a, DifferentiableAt ℝ (fun z => pd univ a f (τ z)) y := fun a =>
    DifferentiableAt.comp y (hpf a) hd
  have h1 : ∀ k, pd univ k (f ∘ τ) y = ∑ a, cov_J τ y k a * pd univ a f (τ y) := fun k =>
    cov_chain hd hf1.self_of_nhds k
  have h2 : pd univ i (pd univ j (f ∘ τ)) y = ∑ a, (cov_T τ i j a y * pd univ a f (τ y)
      + cov_J τ y j a * ∑ b, cov_J τ y i b * pd univ b (pd univ a f) (τ y)) := by
    have : pd univ j (f ∘ τ) =ᶠ[𝓝 y] fun z => ∑ a, cov_J τ z j a * pd univ a f (τ z) := by
      filter_upwards [hf1, hτ1] with z hz hz' using cov_chain hz' hz j
    rw [cov_pd_congr this, cov_pd_sum (f := fun a z => cov_J τ z j a * pd univ a f (τ z))
      (fun a => (hJd j a).mul (hpfc a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [cov_pd_mul (hJd j a) (hpfc a), cov_chain hd (hpf a)]
    rfl
  have h3 : ∑ k, christoffel univ (cov_cc τ G) k i j y * pd univ k (f ∘ τ) y
      = ∑ a, (cov_T τ i j a y + ∑ b, ∑ c, christoffel univ G a b c (τ y)
          * (cov_J τ y i b * cov_J τ y j c)) * pd univ a f (τ y) := by
    simp only [h1, ← cov_key hτ hG hP hJ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [hessian]
  rw [h2, h3]
  simp only [Fin.sum_univ_three]
  ring

theorem cov_alg_trace (Ji' gi J H : Matrix (Fin 3) (Fin 3) ℝ) (h : Jᵀ * Ji' * J = gi) :
    ∑ i, ∑ j, Ji' i j * ∑ a, ∑ b, J i a * J j b * H a b = ∑ a, ∑ b, gi a b * H a b := by
  subst h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

theorem cov_laplacian {τ : E3 → E3} {G : MetricField} {f : E3 → ℝ} {y : E3}
    (hτ : ContDiffAt ℝ 2 τ y) (hG : ∀ i j, DifferentiableAt ℝ (fun x => G x i j) (τ y))
    (hP : ∀ᶠ x in 𝓝 (τ y), (G x).PosDef) (hJ : (cov_J τ y).det ≠ 0)
    (hf : ContDiffAt ℝ 2 f (τ y)) :
    laplacian univ (cov_cc τ G) (f ∘ τ) y = laplacian univ G f (τ y) := by
  simp only [laplacian, cov_hessian hτ hG hP hJ hf]
  exact cov_alg_trace _ _ _ (Matrix.of fun a b => hessian univ G f a b (τ y)) (cov_inv_eq hJ)

end StaticUniqueness
