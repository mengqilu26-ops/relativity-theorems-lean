import Smarr.Defs
/-!
# The Kerr–Newman black hole: horizon quantities from the metric, and Smarr's formula

Ingoing coordinates `x = (v, r, θ, φ)`, which are regular at the future horizon `r = r₊`.
-/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Smarr
namespace KerrNewman

/-- `Σ = r² + a² cos² θ`. -/
def Sig (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * Real.cos θ ^ 2
/-- `Δ = r² - 2Mr + a² + Q²`. -/
def Del (M a Q r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2

/-- Kerr–Newman metric in Boyer–Lindquist coordinates `(t, r, θ, φ)`. -/
def metricBL (M a Q : ℝ) (x : R4) : Mat4 :=
  let r := x 1; let θ := x 2; let s := Real.sin θ
  let S := Sig a r θ; let D := Del M a Q r
  !![-(D - a ^ 2 * s ^ 2) / S, 0, 0, -(a * s ^ 2 * (r ^ 2 + a ^ 2 - D)) / S;
     0, S / D, 0, 0;
     0, 0, S, 0;
     -(a * s ^ 2 * (r ^ 2 + a ^ 2 - D)) / S, 0, 0,
       ((r ^ 2 + a ^ 2) ^ 2 - D * a ^ 2 * s ^ 2) / S * s ^ 2]

/-- Kerr–Newman metric in ingoing coordinates `(v, r, θ, φ)`,
`dv = dt + (r² + a²)/Δ dr`, `dφ = dφ_BL + a/Δ dr`. -/
def metric (M a Q : ℝ) (x : R4) : Mat4 :=
  let r := x 1; let θ := x 2; let s := Real.sin θ
  let S := Sig a r θ; let D := Del M a Q r
  !![-(D - a ^ 2 * s ^ 2) / S, 1, 0, -(a * s ^ 2 * (r ^ 2 + a ^ 2 - D)) / S;
     1, 0, 0, -(a * s ^ 2);
     0, 0, S, 0;
     -(a * s ^ 2 * (r ^ 2 + a ^ 2 - D)) / S, -(a * s ^ 2), 0,
       ((r ^ 2 + a ^ 2) ^ 2 - D * a ^ 2 * s ^ 2) / S * s ^ 2]

/-- Electromagnetic potential `A = -(Q r / Σ) (dv - a sin² θ dφ)`, which vanishes at infinity. -/
def potential (a Q : ℝ) (x : R4) : R4 :=
  ![-(Q * x 1 / Sig a (x 1) (x 2)), 0, 0,
    Q * x 1 / Sig a (x 1) (x 2) * (a * Real.sin (x 2) ^ 2)]

/-- `r₊ = M + √(M² - a² - Q²)`. -/
def rPlus (M a Q : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2 - Q ^ 2)
/-- `r₋ = M - √(M² - a² - Q²)`. -/
def rMinus (M a Q : ℝ) : ℝ := M - √(M ^ 2 - a ^ 2 - Q ^ 2)
/-- Horizon area `A = 4π (r₊² + a²)`. -/
def horizonArea (M a Q : ℝ) : ℝ := 4 * Real.pi * (rPlus M a Q ^ 2 + a ^ 2)
/-- Horizon angular velocity `Ω_H = a / (r₊² + a²)`. -/
def horizonOmega (M a Q : ℝ) : ℝ := a / (rPlus M a Q ^ 2 + a ^ 2)
/-- Surface gravity `κ = (r₊ - r₋) / (2 (r₊² + a²))`. -/
def surfaceGravity (M a Q : ℝ) : ℝ :=
  (rPlus M a Q - rMinus M a Q) / (2 * (rPlus M a Q ^ 2 + a ^ 2))
/-- Electrostatic potential `Φ_H = Q r₊ / (r₊² + a²)`. -/
def horizonPhi (M a Q : ℝ) : ℝ := Q * rPlus M a Q / (rPlus M a Q ^ 2 + a ^ 2)

/-- The stationary Killing field `∂_v` (`= ∂_t`). -/
def dt : R4 → R4 := fun _ => ![1, 0, 0, 0]
/-- The axial Killing field `∂_φ`. -/
def dφ : R4 → R4 := fun _ => ![0, 0, 0, 1]

variable {M a Q : ℝ}

private theorem rPlus_pos_aux (hM : 0 < M) : 0 < rPlus M a Q := by
  unfold rPlus; positivity

private theorem rPlus_quad (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    rPlus M a Q ^ 2 - 2 * M * rPlus M a Q + a ^ 2 + Q ^ 2 = 0 := by
  have := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 - Q ^ 2 by linarith)
  unfold rPlus
  linear_combination this

private theorem Del_rPlus (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) : Del M a Q (rPlus M a Q) = 0 :=
  rPlus_quad h

private theorem Sig_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) : 0 < Sig a r θ := by
  unfold Sig; positivity

/-- **Smarr 1973**, in the form of the roadmap page: `M = 2 Ω_H J + κ A / 4π + Φ_H Q`, `J = a M`. -/
theorem smarr_formula_explicit (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    M = 2 * horizonOmega M a Q * (a * M)
      + surfaceGravity M a Q * horizonArea M a Q / (4 * Real.pi) + horizonPhi M a Q * Q := by
  have hr := rPlus_pos_aux (a := a) (Q := Q) hM
  have hq := rPlus_quad h
  have hm : rMinus M a Q = 2 * M - rPlus M a Q := by unfold rMinus rPlus; ring
  have hp : 0 < rPlus M a Q ^ 2 + a ^ 2 := by positivity
  have hpi := Real.pi_pos
  unfold horizonOmega surfaceGravity horizonArea horizonPhi
  rw [hm]
  generalize rPlus M a Q = r at *
  field_simp
  linear_combination (-2 * r) * hq

theorem rPlus_pos (hM : 0 < M) : 0 < rPlus M a Q := rPlus_pos_aux hM

theorem Del_eq (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (r : ℝ) :
    Del M a Q r = (r - rPlus M a Q) * (r - rMinus M a Q) := by
  have := Real.sq_sqrt (show 0 ≤ M ^ 2 - a ^ 2 - Q ^ 2 by linarith)
  unfold Del rPlus rMinus
  linear_combination this

/-- The ingoing metric is the Boyer–Lindquist metric in new coordinates: with `J` the Jacobian of
`(t, r, θ, φ_BL) ↦ (v, r, θ, φ)`, `Jᵀ g J = g_BL`. -/
theorem metric_eq_metricBL (x : R4) (hS : Sig a (x 1) (x 2) ≠ 0) (hD : Del M a Q (x 1) ≠ 0) :
    let J : Mat4 := !![1, (x 1 ^ 2 + a ^ 2) / Del M a Q (x 1), 0, 0; 0, 1, 0, 0; 0, 0, 1, 0;
      0, a / Del M a Q (x 1), 0, 1]
    Jᵀ * metric M a Q x * J = metricBL M a Q x := by
  intro J
  have hs : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := Real.sin_sq _
  have hDd : Del M a Q (x 1) = x 1 ^ 2 - 2 * M * x 1 + a ^ 2 + Q ^ 2 := rfl
  have hSd : Sig a (x 1) (x 2) = x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 := rfl
  have hsS : a ^ 2 * Real.sin (x 2) ^ 2 = x 1 ^ 2 + a ^ 2 - Sig a (x 1) (x 2) := by
    rw [hs, hSd]; ring
  ext i j
  simp only [J, metric, metricBL, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  clear hDd hSd hs
  generalize Sig a (x 1) (x 2) = S at *
  generalize Del M a Q (x 1) = D at *
  generalize Real.sin (x 2) = s at *
  generalize x 1 = r at *
  have hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2 := by linarith
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> (try subst hS') <;> ring

theorem det_metric (x : R4) (hS : Sig a (x 1) (x 2) ≠ 0) :
    (metric M a Q x).det = -(Sig a (x 1) (x 2) * Real.sin (x 2)) ^ 2 := by
  have hS' : Sig a (x 1) (x 2) = x 1 ^ 2 + a ^ 2 - a ^ 2 * Real.sin (x 2) ^ 2 := by
    rw [Real.sin_sq]; unfold Sig; ring
  simp only [metric]
  generalize Sig a (x 1) (x 2) = S at *
  generalize Del M a Q (x 1) = D at *
  generalize Real.sin (x 2) = s at *
  generalize x 1 = r at *
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  field_simp
  subst hS'
  ring

/-- The partial derivative of a function that is constant along the coordinate line is zero
(also where the function is not differentiable, as `fderiv` is then zero). -/
private theorem pd_eq_zero {f : R4 → ℝ} {i : Fin 4} {x : R4}
    (hf : ∀ t : ℝ, f (x + t • Pi.single i 1) = f x) : pd i f x = 0 := by
  unfold pd
  by_cases hd : DifferentiableAt ℝ f x
  · rw [← hd.lineDeriv_eq_fderiv]
    simp [lineDeriv, hf]
  · simp [fderiv_zero_of_not_differentiableAt hd]

private theorem pd_const (i : Fin 4) (k : ℝ) (x : R4) : pd i (fun _ => k) x = 0 :=
  pd_eq_zero fun _ => rfl

private theorem metric_shift0 (x : R4) (t : ℝ) :
    metric M a Q (x + t • Pi.single 0 1) = metric M a Q x := by
  simp [metric]

private theorem metric_shift3 (x : R4) (t : ℝ) :
    metric M a Q (x + t • Pi.single 3 1) = metric M a Q x := by
  simp [metric]

/-- `∂_v` and `∂_φ` are Killing fields. -/
theorem killing_dt (x : R4) (b c : Fin 4) : lieMetric (metric M a Q) dt b c x = 0 := by
  have h0 : pd 0 (fun y => metric M a Q y b c) x = 0 :=
    pd_eq_zero fun t => by rw [metric_shift0]
  simp [lieMetric, dt, pd_const, Fin.sum_univ_four, h0]

theorem killing_dφ (x : R4) (b c : Fin 4) : lieMetric (metric M a Q) dφ b c x = 0 := by
  have h0 : pd 3 (fun y => metric M a Q y b c) x = 0 :=
    pd_eq_zero fun t => by rw [metric_shift3]
  simp [lieMetric, dφ, pd_const, Fin.sum_univ_four, h0]

/-- `g(∂_v + Ω ∂_φ, ∂_v + Ω ∂_φ)` as an explicit function. -/
private theorem ip_field (Ω : ℝ) (y : R4) :
    ip (metric M a Q y) (dt y + Ω • dφ y) (dt y + Ω • dφ y) =
      (Real.sin (y 2) ^ 2 * (a - (y 1 ^ 2 + a ^ 2) * Ω) ^ 2
        - Del M a Q (y 1) * (1 - a * Ω * Real.sin (y 2) ^ 2) ^ 2) / Sig a (y 1) (y 2) := by
  simp [ip, metric, dt, dφ, Fin.sum_univ_four]
  ring

/-- `Ω_H` is the unique `Ω` for which `∂_v + Ω ∂_φ` is null on the horizon `r = r₊`. -/
theorem null_iff_omega (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (Ω : ℝ) :
    (∀ x : R4, x 1 = rPlus M a Q → ip (metric M a Q x) (dt x + Ω • dφ x) (dt x + Ω • dφ x) = 0) ↔
      Ω = horizonOmega M a Q := by
  have hr := rPlus_pos_aux (a := a) (Q := Q) hM
  have hp : 0 < rPlus M a Q ^ 2 + a ^ 2 := by positivity
  constructor
  · intro H
    have := H ![0, rPlus M a Q, Real.pi / 2, 0] rfl
    rw [ip_field] at this
    have hS := (Sig_pos (a := a) hr (Real.pi / 2)).ne'
    simp [Del_rPlus h, hS] at this
    unfold horizonOmega
    field_simp
    linarith
  · rintro rfl x hx
    have h1 : a - (rPlus M a Q ^ 2 + a ^ 2) * horizonOmega M a Q = 0 := by
      unfold horizonOmega; field_simp; ring
    rw [ip_field, hx, Del_rPlus h, h1]
    simp

/-- `χ = ∂_v + Ω_H ∂_φ` is normal to the horizon: on `r = r₊`, `χ♭ = (Σ/(r₊²+a²)) dr`. -/
theorem flat_horizonField (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (x : R4)
    (hx : x 1 = rPlus M a Q) (b : Fin 4) :
    flat (metric M a Q) (fun y => dt y + horizonOmega M a Q • dφ y) b x =
      if b = 1 then Sig a (x 1) (x 2) / (rPlus M a Q ^ 2 + a ^ 2) else 0 := by
  have hr := rPlus_pos_aux (a := a) (Q := Q) hM
  have hp : 0 < rPlus M a Q ^ 2 + a ^ 2 := by positivity
  have hS := (Sig_pos (a := a) hr (x 2)).ne'
  have hS' : Sig a (rPlus M a Q) (x 2)
      = rPlus M a Q ^ 2 + a ^ 2 - a ^ 2 * Real.sin (x 2) ^ 2 := by
    rw [Real.sin_sq]; unfold Sig; ring
  simp only [flat, metric, dt, dφ, Fin.sum_univ_four, hx, Del_rPlus h, horizonOmega]
  generalize Sig a (rPlus M a Q) (x 2) = S at *
  generalize Real.sin (x 2) = s at *
  generalize rPlus M a Q = r at *
  fin_cases b <;> simp <;> field_simp <;> (try subst hS') <;> ring

/-- The surface gravity of the horizon, defined by `∇(χ·χ) = -2κ χ`, is
`(r₊ - r₋)/(2(r₊² + a²))`. -/
theorem isSurfaceGravityAt_iff (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (x : R4)
    (hx : x 1 = rPlus M a Q) (κ : ℝ) :
    IsSurfaceGravityAt (metric M a Q) (fun y => dt y + horizonOmega M a Q • dφ y) κ x ↔
      κ = surfaceGravity M a Q := by
  have hr := rPlus_pos_aux (a := a) (Q := Q) hM
  have hp : 0 < rPlus M a Q ^ 2 + a ^ 2 := by positivity
  have hS := Sig_pos (a := a) hr (x 2)
  have h1 : a - (rPlus M a Q ^ 2 + a ^ 2) * horizonOmega M a Q = 0 := by
    unfold horizonOmega; field_simp; ring
  have h2 : 1 - a * horizonOmega M a Q * Real.sin (x 2) ^ 2
      = Sig a (rPlus M a Q) (x 2) / (rPlus M a Q ^ 2 + a ^ 2) := by
    unfold horizonOmega Sig
    rw [Real.sin_sq]; field_simp; ring
  have hN : (fun y : R4 => ip (metric M a Q y) (dt y + horizonOmega M a Q • dφ y)
      (dt y + horizonOmega M a Q • dφ y)) = _ := funext (ip_field (horizonOmega M a Q))
  -- along the horizon the norm is identically zero
  have hz : ∀ i : Fin 4, i ≠ 1 → pd i (fun y : R4 => ip (metric M a Q y)
      (dt y + horizonOmega M a Q • dφ y) (dt y + horizonOmega M a Q • dφ y)) x = 0 := by
    intro i hi
    refine pd_eq_zero fun t => ?_
    have e : (x + t • (Pi.single i 1 : R4)) 1 = rPlus M a Q := by
      simp [hi.symm, hx]
    simp only [ip_field, e, hx, Del_rPlus h, h1]
    simp
  -- the radial derivative
  have h3 : pd 1 (fun y : R4 => ip (metric M a Q y)
      (dt y + horizonOmega M a Q • dφ y) (dt y + horizonOmega M a Q • dφ y)) x
      = -(rPlus M a Q - rMinus M a Q) * Sig a (rPlus M a Q) (x 2)
          / (rPlus M a Q ^ 2 + a ^ 2) ^ 2 := by
    have hd : DifferentiableAt ℝ (fun y : R4 => ip (metric M a Q y)
        (dt y + horizonOmega M a Q • dφ y) (dt y + horizonOmega M a Q • dφ y)) x := by
      rw [hN]
      have hS2 : Sig a (x 1) (x 2) ≠ 0 := by rw [hx]; exact hS.ne'
      unfold Sig at hS2
      unfold Del Sig
      fun_prop (disch := assumption)
    unfold pd
    rw [← hd.lineDeriv_eq_fderiv, hN]
    have e : ∀ t : ℝ, (x + t • (Pi.single 1 1 : R4)) 1 = rPlus M a Q + t ∧
        (x + t • (Pi.single 1 1 : R4)) 2 = x 2 := fun t => by simp [hx]
    simp only [lineDeriv, (e _).1, (e _).2]
    have d0 : HasDerivAt (fun t : ℝ => rPlus M a Q + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (rPlus M a Q)
    have dA : HasDerivAt (fun t : ℝ => a - ((rPlus M a Q + t) ^ 2 + a ^ 2) * horizonOmega M a Q)
        (-(2 * rPlus M a Q * horizonOmega M a Q)) 0 := by
      convert (((d0.pow 2).add_const (a ^ 2)).mul_const (horizonOmega M a Q)).const_sub a using 1
      simp
    have dD : HasDerivAt (fun t : ℝ => Del M a Q (rPlus M a Q + t))
        (rPlus M a Q - rMinus M a Q) 0 := by
      unfold Del
      convert (((d0.pow 2).sub (d0.const_mul (2 * M))).add_const (a ^ 2)).add_const (Q ^ 2) using 1
      simp [rMinus, rPlus]; ring
    have dS : HasDerivAt (fun t : ℝ => Sig a (rPlus M a Q + t) (x 2)) (2 * rPlus M a Q) 0 := by
      unfold Sig
      convert (d0.pow 2).add_const (a ^ 2 * Real.cos (x 2) ^ 2) using 1
      simp
    have := (((dA.pow 2).const_mul (Real.sin (x 2) ^ 2)).sub (dD.mul_const
      ((1 - a * horizonOmega M a Q * Real.sin (x 2) ^ 2) ^ 2))).div dS (by simpa using hS.ne')
    refine this.deriv.trans ?_
    simp only [Pi.sub_apply, Pi.pow_apply, add_zero, h1, Del_rPlus h, h2]
    field_simp
    ring
  have hc : 0 < Sig a (rPlus M a Q) (x 2) / (rPlus M a Q ^ 2 + a ^ 2) := by positivity
  unfold IsSurfaceGravityAt
  simp only [flat_horizonField hM h x hx]
  constructor
  · intro H
    have := H 1
    rw [h3, ite_eq_left rfl, hx] at this
    unfold surfaceGravity
    field_simp at this ⊢
    linarith
  · rintro rfl i
    by_cases hi : i = 1
    · subst hi
      rw [h3, ite_eq_left rfl, hx]
      unfold surfaceGravity
      field_simp
    · rw [hz i hi, ite_eq_right hi]; simp

/-- The area of the horizon cross-section `v = const, r = r₊`. -/
theorem area_eq (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) (v : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        √(metric M a Q ![v, rPlus M a Q, θ, φ] 2 2 * metric M a Q ![v, rPlus M a Q, θ, φ] 3 3
          - metric M a Q ![v, rPlus M a Q, θ, φ] 2 3 ^ 2)
      = horizonArea M a Q := by
  have hr := rPlus_pos_aux (a := a) (Q := Q) hM
  have hp : 0 < rPlus M a Q ^ 2 + a ^ 2 := by positivity
  have key : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi),
        √(metric M a Q ![v, rPlus M a Q, θ, φ] 2 2 * metric M a Q ![v, rPlus M a Q, θ, φ] 3 3
          - metric M a Q ![v, rPlus M a Q, θ, φ] 2 3 ^ 2))
      = 2 * Real.pi * (rPlus M a Q ^ 2 + a ^ 2) * Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_mem_Icc hθ
    have hS := (Sig_pos (a := a) hr θ).ne'
    have e : ∀ φ : ℝ, √(metric M a Q ![v, rPlus M a Q, θ, φ] 2 2
          * metric M a Q ![v, rPlus M a Q, θ, φ] 3 3
          - metric M a Q ![v, rPlus M a Q, θ, φ] 2 3 ^ 2)
        = (rPlus M a Q ^ 2 + a ^ 2) * Real.sin θ := by
      intro φ
      rw [← Real.sqrt_sq (mul_nonneg hp.le hs)]
      congr 1
      simp [metric, Del_rPlus h]
      field_simp
    simp only [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul, integral_sin]
  simp [horizonArea]
  ring

/-- The electrostatic potential `-A(χ)` is constant on the horizon, equal to `Φ_H`. -/
theorem potential_horizon (hM : 0 < M) (x : R4) (hx : x 1 = rPlus M a Q) :
    -(potential a Q x ⬝ᵥ (dt x + horizonOmega M a Q • dφ x)) = horizonPhi M a Q := by
  have hr := rPlus_pos_aux (a := a) (Q := Q) hM
  have hp : 0 < rPlus M a Q ^ 2 + a ^ 2 := by positivity
  have hS := (Sig_pos (a := a) hr (x 2)).ne'
  have hS' : Sig a (rPlus M a Q) (x 2)
      = rPlus M a Q ^ 2 + a ^ 2 - a ^ 2 * Real.sin (x 2) ^ 2 := by
    rw [Real.sin_sq]; unfold Sig; ring
  simp only [potential, dt, dφ, dotProduct, Fin.sum_univ_four, hx, horizonOmega, horizonPhi]
  generalize Sig a (rPlus M a Q) (x 2) = S at *
  generalize Real.sin (x 2) = s at *
  generalize rPlus M a Q = r at *
  simp
  field_simp
  subst hS'
  ring

end KerrNewman
end Smarr
