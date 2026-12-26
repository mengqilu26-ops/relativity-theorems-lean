import BDNK.Shock.Defs
import BDNK.Linearize

/-! # The two fluxes of a plane-symmetric stationary field -/

noncomputable section
namespace BDNK.Shock
open BDNK

theorem pd_planar {f : ℝ → ℝ} {f' : ℝ} (i : Fin 4) (p : Pt) (hf : HasDerivAt f f' (p 1)) :
    pd i (fun y => f (y 1)) p = if i = 1 then f' else 0 := by
  have h1 : HasFDerivAt (fun y : Pt => y 1) (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 4)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (1 : Fin 4)).hasFDerivAt
  have h2 := (hf.comp_hasFDerivAt p h1).fderiv
  simp only [Function.comp_def] at h2
  unfold pd
  rw [h2]
  fin_cases i <;> simp

private theorem planar_sqrt_sq (x : ℝ) : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem planar_sqrt_pos (x : ℝ) : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)

private theorem planar_sqrt_deriv {v : ℝ → ℝ} {x D : ℝ} (hv : HasDerivAt v D x) :
    HasDerivAt (fun y => √(1 + v y ^ 2)) (v x * D / √(1 + v x ^ 2)) x := by
  have h := ((hv.fun_pow 2).const_add 1).sqrt (by positivity : 1 + v x ^ 2 ≠ 0)
  refine h.congr_deriv ?_
  have := (planar_sqrt_pos (v x)).ne'
  simp
  field_simp

/-- `∇_a u^m` of a planar field. -/
theorem planar_covU {ε v : ℝ → ℝ} (p : Pt) {D : ℝ} (hv : HasDerivAt v D (p 1)) (a m : Fin 4) :
    (planar ε v).covU a m p =
      if a = 1 then (![v (p 1) * D / √(1 + v (p 1) ^ 2), D, 0, 0] : Fin 4 → ℝ) m else 0 := by
  have hc : ∀ l, christoffel (planar ε v).g m a l p = 0 := fun l => christoffel_const mink m a l p
  simp only [Fields.covU, hc, zero_mul, Finset.sum_const_zero, add_zero]
  fin_cases m
  · simpa [planar] using pd_planar a p (planar_sqrt_deriv hv)
  · simpa [planar] using pd_planar a p hv
  · simp [planar, pd_const]
  · simp [planar, pd_const]

theorem planar_expansion {ε v : ℝ → ℝ} (p : Pt) {D : ℝ} (hv : HasDerivAt v D (p 1)) :
    (planar ε v).expansion p = D := by
  simp [Fields.expansion, planar_covU p hv]

theorem planar_dotEps {ε v : ℝ → ℝ} (p : Pt) {A : ℝ} (hε : HasDerivAt ε A (p 1)) :
    (planar ε v).dotEps p = v (p 1) * A := by
  have h : ∀ a, pd a (planar ε v).ε p = if a = 1 then A else 0 := fun a => pd_planar a p hε
  simp only [Fields.dotEps, h]
  simp [planar]

theorem planar_accel {ε v : ℝ → ℝ} (p : Pt) {D : ℝ} (hv : HasDerivAt v D (p 1)) (m : Fin 4) :
    (planar ε v).accel m p =
      v (p 1) * (![v (p 1) * D / √(1 + v (p 1) ^ 2), D, 0, 0] : Fin 4 → ℝ) m := by
  simp only [Fields.accel, planar_covU p hv]
  simp [planar]

theorem planar_projUp {ε v : ℝ → ℝ} (p : Pt) (m n : Fin 4) :
    (planar ε v).projUp m n p = mink m n
      + (![√(1 + v (p 1) ^ 2), v (p 1), 0, 0] : Fin 4 → ℝ) m
        * (![√(1 + v (p 1) ^ 2), v (p 1), 0, 0] : Fin 4 → ℝ) n := by
  simp only [Fields.projUp, planar, mink_inv]

theorem planar_gradUp {ε v : ℝ → ℝ} (p : Pt) {A : ℝ} (hε : HasDerivAt ε A (p 1)) (m : Fin 4) :
    ∑ n, (planar ε v).projUp m n p * pd n (planar ε v).ε p = (planar ε v).projUp m 1 p * A := by
  have h : ∀ a, pd a (planar ε v).ε p = if a = 1 then A else 0 := fun a => pd_planar a p hε
  simp [h]

private theorem planar_uLow {ε v : ℝ → ℝ} (p : Pt) (a : Fin 4) :
    (planar ε v).uLow a p = (![-√(1 + v (p 1) ^ 2), v (p 1), 0, 0] : Fin 4 → ℝ) a := by
  fin_cases a <;> simp [Fields.uLow, planar, mink, Matrix.diagonal]

private theorem planar_covULow {ε v : ℝ → ℝ} (p : Pt) {D : ℝ} (hv : HasDerivAt v D (p 1))
    (a b : Fin 4) : (planar ε v).covULow a b p =
      if a = 1 then (![-(v (p 1) * D / √(1 + v (p 1) ^ 2)), D, 0, 0] : Fin 4 → ℝ) b else 0 := by
  simp only [Fields.covULow, planar_covU p hv]
  fin_cases a <;> fin_cases b <;> simp [planar, mink, Matrix.diagonal]

theorem planar_shear_one_one {ε v : ℝ → ℝ} (p : Pt) {D : ℝ} (hv : HasDerivAt v D (p 1)) :
    (planar ε v).shear 1 1 p = 2 / 3 * (1 + v (p 1) ^ 2) * D := by
  have h2 := planar_sqrt_sq (v (p 1))
  have h0 := (planar_sqrt_pos (v (p 1))).ne'
  have hW : √(1 + v (p 1) ^ 2) * (v (p 1) * D / √(1 + v (p 1) ^ 2)) = v (p 1) * D := by
    field_simp
  simp only [Fields.shear, planar_projUp, planar_covULow p hv, Fields.projLow, planar_uLow,
    planar_expansion p hv]
  clear hv
  generalize v (p 1) * D / √(1 + v (p 1) ^ 2) = W at *
  generalize √(1 + v (p 1) ^ 2) = s at *
  generalize v (p 1) = w at *
  simp [planar, mink, Matrix.diagonal, Fin.sum_univ_four]
  grind

theorem planar_shear_zero_one {ε v : ℝ → ℝ} (p : Pt) {D : ℝ} (hv : HasDerivAt v D (p 1)) :
    (planar ε v).shear 0 1 p = 2 / 3 * v (p 1) * √(1 + v (p 1) ^ 2) * D := by
  have h2 := planar_sqrt_sq (v (p 1))
  have h0 := (planar_sqrt_pos (v (p 1))).ne'
  have hW : √(1 + v (p 1) ^ 2) * (v (p 1) * D / √(1 + v (p 1) ^ 2)) = v (p 1) * D := by
    field_simp
  simp only [Fields.shear, planar_projUp, planar_covULow p hv, Fields.projLow, planar_uLow,
    planar_expansion p hv]
  clear hv
  generalize v (p 1) * D / √(1 + v (p 1) ^ 2) = W at *
  generalize √(1 + v (p 1) ^ 2) = s at *
  generalize v (p 1) = w at *
  simp [planar, mink, Matrix.diagonal, Fin.sum_univ_four]
  grind


/-- `T¹¹` of the full BDNK stress tensor on planar fields, with the sign of the viscous part that
`Fields.stress` gives: `T = F + η₀ ε^{3/4} B ψ'`. -/
theorem planar_stress_one_one {e η₀ : ℝ} (he : 0 < e) (he1 : e < 1) {ε v : ℝ → ℝ} (p : Pt)
    (hε : 0 < ε (p 1)) (dε : DifferentiableAt ℝ ε (p 1)) (dv : DifferentiableAt ℝ v (p 1)) :
    (planar ε v).stress (sharpFluid e η₀) 1 1 p =
      ε (p 1) * (4 * v (p 1) ^ 2 + 1) / 3 + η₀ * ε (p 1) ^ (3 / 4 : ℝ) *
        (4 * v (p 1) * S5 e (v (p 1) ^ 2) / (e * (4 - e)) * (deriv ε (p 1) / (4 * ε (p 1)))
          + 4 * P0 e (v (p 1) ^ 2) / (3 * (e * (4 - e))) * deriv v (p 1)) := by
  have he0 : e ≠ 0 := he.ne'
  have he4 : 4 - e ≠ 0 := by linarith
  have hs2 := planar_sqrt_sq (v (p 1))
  have hs0 := (planar_sqrt_pos (v (p 1))).ne'
  have hε0 := hε.ne'
  simp only [Fields.stress, Fields.corrA, Fields.corrPi, Fields.corrQ, planar_gradUp p dε.hasDerivAt]
  simp only [
    planar_shear_one_one p dv.hasDerivAt, planar_accel p dv.hasDerivAt, planar_dotEps p dε.hasDerivAt,
    planar_expansion p dv.hasDerivAt, planar_projUp]
  simp [planar, sharpFluid, mink, Matrix.diagonal]
  simp only [S5, P0]
  generalize ε (p 1) ^ (3 / 4 : ℝ) = E at *
  generalize deriv ε (p 1) = A at *
  generalize deriv v (p 1) = D at *
  generalize ε (p 1) = r at *
  generalize √(1 + v (p 1) ^ 2) = s at *
  generalize v (p 1) = w at *
  field_simp
  grind

/-- `T⁰¹` of the full BDNK stress tensor on planar fields, with the sign of the viscous part that
`Fields.stress` gives: `T = F + η₀ ε^{3/4} B ψ'`. -/
theorem planar_stress_zero_one {e η₀ : ℝ} (he : 0 < e) (he1 : e < 1) {ε v : ℝ → ℝ} (p : Pt)
    (hε : 0 < ε (p 1)) (dε : DifferentiableAt ℝ ε (p 1)) (dv : DifferentiableAt ℝ v (p 1)) :
    (planar ε v).stress (sharpFluid e η₀) 0 1 p =
      4 / 3 * ε (p 1) * v (p 1) * √(1 + v (p 1) ^ 2) + η₀ * ε (p 1) ^ (3 / 4 : ℝ) *
        (4 * √(1 + v (p 1) ^ 2) * S3 e (v (p 1) ^ 2) / (e * (4 - e))
            * (deriv ε (p 1) / (4 * ε (p 1)))
          + 4 * v (p 1) * P1 e (v (p 1) ^ 2) / (3 * (e * (4 - e)) * √(1 + v (p 1) ^ 2))
            * deriv v (p 1)) := by
  have he0 : e ≠ 0 := he.ne'
  have he4 : 4 - e ≠ 0 := by linarith
  have hs2 := planar_sqrt_sq (v (p 1))
  have hs0 := (planar_sqrt_pos (v (p 1))).ne'
  have hε0 := hε.ne'
  simp only [Fields.stress, Fields.corrA, Fields.corrPi, Fields.corrQ, planar_gradUp p dε.hasDerivAt]
  simp only [
    planar_shear_zero_one p dv.hasDerivAt, planar_accel p dv.hasDerivAt, planar_dotEps p dε.hasDerivAt,
    planar_expansion p dv.hasDerivAt, planar_projUp]
  simp [planar, sharpFluid, mink, Matrix.diagonal]
  simp only [S3, P1]
  generalize ε (p 1) ^ (3 / 4 : ℝ) = E at *
  generalize deriv ε (p 1) = A at *
  generalize deriv v (p 1) = D at *
  generalize ε (p 1) = r at *
  generalize √(1 + v (p 1) ^ 2) = s at *
  generalize v (p 1) = w at *
  field_simp
  grind

end BDNK.Shock
