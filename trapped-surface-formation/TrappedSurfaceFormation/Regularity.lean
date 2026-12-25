import TrappedSurfaceFormation.Raychaudhuri
import TrappedSurfaceFormation.Focusing

/-!
# Regularity of the Gram matrix, the expansion and the shear
-/

open Bundle Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Matrix

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl}

/-! ### Regularity of the Gram matrix, the expansion and the shear -/

theorem ang_sum (p : Cyl) (x : Fin 2 → ℝ) :
    ∑ i, x i • ang p (bas p.2.2 i) = ang p (∑ i, x i • bas p.2.2 i) := by
  simp only [Fin.sum_univ_two]
  have key : ∀ b c : E2, x 0 • ((0, 0, b) : ℝ × ℝ × E2) + x 1 • ((0, 0, c) : ℝ × ℝ × E2) =
      (0, 0, x 0 • b + x 1 • c) := by
    intro b c
    simp [Prod.smul_mk, Prod.mk_add_mk]
  exact key _ _

theorem bas_sum_ne_zero (θ : S2) {x : Fin 2 → ℝ} (hx : x ≠ 0) : ∑ i, x i • bas θ i ≠ 0 := by
  intro h
  apply hx
  have h' : (∑ i, x i • (EuclideanSpace.single i (1 : ℝ) : E2)) = 0 := h
  funext j
  have := congrArg (fun w : E2 ↦ w j) h'
  fin_cases j <;> simpa [Fin.sum_univ_two] using this

theorem gram_isSymm (S : Spacetime IC Cyl) (p : Cyl) : (gram S p).IsSymm := by
  ext i j
  simp [gram, S.symm p (ang p (bas p.2.2 j))]

theorem gram_posDef (N : DoubleNull S) (p : Cyl) : (gram S p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [gram, S.symm p (ang p (bas p.2.2 j))]
  · intro x hx
    have h := N.spacelike p _ (bas_sum_ne_zero p.2.2 hx)
    rw [← ang_sum] at h
    simp only [Fin.sum_univ_two, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul] at h
    simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, Fin.sum_univ_two, Pi.star_apply,
      star_trivial]
    linarith

theorem gram_det_pos (N : DoubleNull S) (p : Cyl) : 0 < (gram S p).det := (gram_posDef N p).det_pos

theorem hasDerivAt_gram (S : Spacetime IC Cyl) (u v : ℝ) (θ : S2) (i j : Fin 2) :
    HasDerivAt (fun s ↦ gram S (u, s, θ) i j)
      (fderiv ℝ (fun z : ℝ × ℝ ↦ gram S (z.1, z.2, θ) i j) (u, v) (0, 1)) v := by
  have h := ((contDiff_gram S θ i j).differentiable (by simp) (u, v)).hasFDerivAt
  have hc : HasDerivAt (fun s : ℝ ↦ (u, s)) (0, 1) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  exact h.comp_hasDerivAt v hc

theorem contDiff_nullForm (N : DoubleNull S) (θ : S2) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ nullForm S dv (z.1, z.2, θ) i j) := by
  have h : (fun z : ℝ × ℝ ↦ nullForm S dv (z.1, z.2, θ) i j) = fun z ↦
      fderiv ℝ (fun z : ℝ × ℝ ↦ gram S (z.1, z.2, θ) i j) z (0, 1) / 2 := by
    funext z
    rw [nullForm_dv N, (hasDerivAt_gram S z.1 z.2 θ i j).deriv]
  rw [h]
  exact (((contDiff_gram S θ i j).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiff_const).div_const 2

theorem nullForm_dv_isSymm (N : DoubleNull S) (p : Cyl) : (nullForm S dv p).IsSymm := by
  obtain ⟨u, v, θ⟩ := p
  ext i j
  rw [Matrix.transpose_apply, nullForm_dv N, nullForm_dv N]
  congr 2
  funext s
  exact (gram_isSymm S _).apply i j

/-- Explicit formula for the trace. -/
theorem gTr_eq (G K : Matrix (Fin 2) (Fin 2) ℝ) :
    gTr G K = (G.det)⁻¹ * (G 1 1 * K 0 0 - G 0 1 * K 1 0 - G 1 0 * K 0 1 + G 0 0 * K 1 1) := by
  simp only [gTr, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Explicit formula for the squared norm of the shear. -/
theorem gShearSq_eq (G K : Matrix (Fin 2) (Fin 2) ℝ) :
    gShearSq G K = (G.det)⁻¹ ^ 2 *
      ((G 1 1 * K 0 0 - G 0 1 * K 1 0) ^ 2
        + 2 * (G 1 1 * K 0 1 - G 0 1 * K 1 1) * (G 0 0 * K 1 0 - G 1 0 * K 0 0)
        + (G 0 0 * K 1 1 - G 1 0 * K 0 1) ^ 2) - (gTr G K) ^ 2 / 2 := by
  simp only [gShearSq, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem contDiff_shearSq (N : DoubleNull S) (θ : S2) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ shearSq S dv (z.1, z.2, θ)) := by
  have hG := contDiff_gram S θ
  have hK := contDiff_nullForm N θ
  have hd : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ ((gram S (z.1, z.2, θ)).det)⁻¹) := by
    refine ContDiff.inv ?_ fun z ↦ (gram_det_pos N _).ne'
    simp only [Matrix.det_fin_two]
    exact ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hT : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦
      gTr (gram S (z.1, z.2, θ)) (nullForm S dv (z.1, z.2, θ))) := by
    simp only [gTr_eq]
    exact hd.mul (((((hG 1 1).mul (hK 0 0)).sub ((hG 0 1).mul (hK 1 0))).sub
      ((hG 1 0).mul (hK 0 1))).add ((hG 0 0).mul (hK 1 1)))
  simp only [shearSq, gShearSq_eq]
  refine ContDiff.sub (ContDiff.mul (hd.pow 2) ?_) ((hT.pow 2).div_const 2)
  exact (((((hG 1 1).mul (hK 0 0)).sub ((hG 0 1).mul (hK 1 0))).pow 2).add
    ((contDiff_const.mul (((hG 1 1).mul (hK 0 1)).sub ((hG 0 1).mul (hK 1 1)))).mul
      (((hG 0 0).mul (hK 1 0)).sub ((hG 1 0).mul (hK 0 0))))).add
    ((((hG 0 0).mul (hK 1 1)).sub ((hG 1 0).mul (hK 0 1))).pow 2)

attribute [local irreducible] shearSq in
theorem continuous_shearSq_v (N : DoubleNull S) (u : ℝ) (θ : S2) :
    Continuous fun v ↦ shearSq S dv (u, v, θ) := by
  have h1 : Continuous fun v : ℝ ↦ ((u, v) : ℝ × ℝ) := by fun_prop
  have h2 : Continuous fun v ↦ (fun z : ℝ × ℝ ↦ shearSq S dv (z.1, z.2, θ)) (u, v) :=
    (contDiff_shearSq N θ).continuous.comp h1
  exact h2

attribute [local irreducible] shearSq in
theorem differentiable_shearSq_u (N : DoubleNull S) (v : ℝ) (θ : S2) :
    Differentiable ℝ fun u ↦ shearSq S dv (u, v, θ) := by
  have h1 : Differentiable ℝ fun u : ℝ ↦ ((u, v) : ℝ × ℝ) := by fun_prop
  have h2 : Differentiable ℝ fun u ↦ (fun z : ℝ × ℝ ↦ shearSq S dv (z.1, z.2, θ)) (u, v) :=
    ((contDiff_shearSq N θ).differentiable (by simp)).comp h1
  exact h2

theorem shearSq_nonneg (N : DoubleNull S) (p : Cyl) : 0 ≤ shearSq S dv p :=
  gShearSq_nonneg (gram_posDef N p) (nullForm_dv_isSymm N p)

end ShortPulse
