import TrappedSurfaceFormation.CurvatureSymmetry

/-!
# Linear algebra of the shear

The norm of the traceless part of a symmetric `2 × 2` matrix `K` with respect to a metric `G` as a
rational function, its independence of the basis, and its derivative.
-/

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl}

namespace Null

open Ray

/-! ### Matrix computations -/

/-- `det G · tr_G K`. -/
def nTr (G K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  G 1 1 * K 0 0 - G 0 1 * K 1 0 - G 1 0 * K 0 1 + G 0 0 * K 1 1

theorem gTr_eq (G K : Matrix (Fin 2) (Fin 2) ℝ) : gTr G K = nTr G K / G.det := by
  simp only [gTr, nTr, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.det_fin_two]
  ring

/-- `(det G)² · tr (G⁻¹ K G⁻¹ L)`. -/
def nPair (G K L : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (G 1 1 * K 0 0 - G 0 1 * K 1 0) * (G 1 1 * L 0 0 - G 0 1 * L 1 0) +
  (G 1 1 * K 0 1 - G 0 1 * K 1 1) * (G 0 0 * L 1 0 - G 1 0 * L 0 0) +
  (G 0 0 * K 1 0 - G 1 0 * K 0 0) * (G 1 1 * L 0 1 - G 0 1 * L 1 1) +
  (G 0 0 * K 1 1 - G 1 0 * K 0 1) * (G 0 0 * L 1 1 - G 1 0 * L 0 1)

theorem trace_pair (G K L : Matrix (Fin 2) (Fin 2) ℝ) :
    (G⁻¹ * K * (G⁻¹ * L)).trace = nPair G K L / G.det ^ 2 := by
  simp only [nPair, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem gPair_eq (G K L : Matrix (Fin 2) (Fin 2) ℝ) :
    gPair G K L = (nPair G K L - nTr G K * nTr G L / 2) / G.det ^ 2 := by
  rw [gPair, gTr_eq, gTr_eq, trace_pair]
  ring

theorem gShearSq_eq {G : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.det ≠ 0)
    (K : Matrix (Fin 2) (Fin 2) ℝ) :
    gShearSq G K = nTr G K ^ 2 / (2 * G.det ^ 2) - 2 * K.det / G.det := by
  rw [gShearSq, gTr_eq, trace_pair]
  field_simp
  simp only [nPair, nTr, Matrix.det_fin_two]
  ring

/-- The norm of the shear does not depend on the basis. -/
theorem gShearSq_basis {G G' K K' A : Matrix (Fin 2) (Fin 2) ℝ} (hG : G'.det ≠ 0)
    (h1 : G' = A * G * A.transpose) (h2 : K' = A * K * A.transpose) :
    gShearSq G' K' = gShearSq G K := by
  have hd : G'.det = A.det ^ 2 * G.det := by
    rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hk : K'.det = A.det ^ 2 * K.det := by
    rw [h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hn : nTr G' K' = A.det ^ 2 * nTr G K := by
    rw [h1, h2]
    simp only [nTr, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.det_fin_two]
    ring
  have hA : A.det ≠ 0 := by
    intro h; apply hG; rw [hd, h]; ring
  have hG0 : G.det ≠ 0 := by
    intro h; apply hG; rw [hd, h]; ring
  rw [gShearSq_eq hG, gShearSq_eq hG0, hd, hk, hn]
  field_simp

/-- The derivative of `det` at `K` in the direction `K'`. -/
def dDet (K K' : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  K' 0 0 * K 1 1 + K 0 0 * K' 1 1 - (K' 0 1 * K 1 0 + K 0 1 * K' 1 0)

/-- The derivative of `gShearSq` at `(G, K)` in the direction `(G', K')`. -/
def dShear (G K G' K' : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (nTr G K * (nTr G' K + nTr G K') * G.det - nTr G K ^ 2 * dDet G G'
    - 2 * dDet K K' * G.det ^ 2 + 2 * K.det * dDet G G' * G.det) / G.det ^ 3

theorem hasDerivAt_gShearSq {G K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    {G' K' : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : ∀ i j, HasDerivAt (fun s ↦ G s i j) (G' i j) t)
    (hK : ∀ i j, HasDerivAt (fun s ↦ K s i j) (K' i j) t) (hdet : (G t).det ≠ 0) :
    HasDerivAt (fun s ↦ gShearSq (G s) (K s)) (dShear (G t) (K t) G' K') t := by
  have hd : ∀ {K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {K' : Matrix (Fin 2) (Fin 2) ℝ},
      (∀ i j, HasDerivAt (fun s ↦ K s i j) (K' i j) t) →
      HasDerivAt (fun s ↦ (K s).det) (dDet (K t) K') t := by
    intro K K' hK
    simp only [Matrix.det_fin_two]
    exact ((hK 0 0).mul (hK 1 1)).sub ((hK 0 1).mul (hK 1 0))
  have hn : HasDerivAt (fun s ↦ nTr (G s) (K s)) (nTr G' (K t) + nTr (G t) K') t := by
    refine ((((hG 1 1).mul (hK 0 0)).sub ((hG 0 1).mul (hK 1 0))).sub
      ((hG 1 0).mul (hK 0 1))).add ((hG 0 0).mul (hK 1 1)) |>.congr_deriv ?_
    simp only [nTr]
    ring
  have hev : ∀ᶠ s in 𝓝 t, (G s).det ≠ 0 := (hd hG).continuousAt.eventually_ne hdet
  have h := ((hn.pow 2).div (((hd hG).pow 2).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hdet))).sub
    (((hd hK).const_mul 2).div (hd hG) hdet)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hev] with s hs
    exact gShearSq_eq hs _
  · simp only [dShear, Pi.pow_apply]
    field_simp
    ring

/-- The derivative of the norm of the shear when `G' = K̲ + K̲ᵀ + c G + (c G)ᵀ` and
`K' = R + T + a K̲ᵀ + c K + (c K)ᵀ`, with `K = a G` and the symmetric part of `R` a multiple of
`G`. -/
theorem dShear_eq {G K Kb R T a c G' K' : Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (hdet : G.det ≠ 0) (sG : G 1 0 = G 0 1) (sK : K 1 0 = K 0 1) (sB : Kb 1 0 = Kb 0 1)
    (hR : ∀ i j, R i j + R j i = r * G i j)
    (ha : ∀ i j, K i j = a i 0 * G 0 j + a i 1 * G 1 j)
    (hG' : ∀ i j, G' i j = Kb i j + Kb j i + (c i 0 * G 0 j + c i 1 * G 1 j) +
      (c j 0 * G 0 i + c j 1 * G 1 i))
    (hK' : ∀ i j, K' i j = R i j + T i j + (a i 0 * Kb j 0 + a i 1 * Kb j 1) +
      (c i 0 * K j 0 + c i 1 * K j 1) + (c j 0 * K i 0 + c j 1 * K i 1)) :
    dShear G K G' K' =
      -(gTr G Kb * gShearSq G K) - gTr G K * gPair G K Kb + 2 * gPair G K T := by
  have ha0 : ∀ i, a i 0 = (K i 0 * G 1 1 - K i 1 * G 1 0) / G.det := by
    intro i
    rw [eq_div_iff hdet, ha i 0, ha i 1, Matrix.det_fin_two]
    ring
  have ha1 : ∀ i, a i 1 = (K i 1 * G 0 0 - K i 0 * G 0 1) / G.det := by
    intro i
    rw [eq_div_iff hdet, ha i 0, ha i 1, Matrix.det_fin_two]
    ring
  have r0 : R 0 0 = r * G 0 0 / 2 := by linarith [hR 0 0]
  have r1 : R 1 1 = r * G 1 1 / 2 := by linarith [hR 1 1]
  have r2 : R 1 0 = r * G 0 1 - R 0 1 := by linarith [hR 0 1]
  rw [gTr_eq, gTr_eq, gShearSq_eq hdet, gPair_eq, gPair_eq, dShear]
  simp only [nTr, nPair, dDet, hG', hK', ha0, ha1, r0, r1, r2, sG, sK, sB]
  have hD : G.det = G 0 0 * G 1 1 - G 0 1 * G 0 1 := by rw [Matrix.det_fin_two, sG]
  have hDK : K.det = K 0 0 * K 1 1 - K 0 1 * K 0 1 := by rw [Matrix.det_fin_two, sK]
  field_simp
  rw [hD, hDK]
  ring

end Null
end ShortPulse
