import KerrModeStability.Defs

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

/-- The algebraic identity behind separation of variables. -/
theorem separation_alg {D r M a ω m s lam sn cs : ℂ} (hD : D ≠ 0) (hDe : D = r ^ 2 - 2 * M * r + a ^ 2)
    (hsc : sn ^ 2 + cs ^ 2 = 1) :
    ((r ^ 2 + a ^ 2) ^ 2 / D - a ^ 2 * sn ^ 2) * (-ω ^ 2) + (4 * M * a * r / D) * (ω * m)
      + (a ^ 2 / D - 1 / sn ^ 2) * (-m ^ 2)
      + ((((r ^ 2 + a ^ 2) * ω - a * m) ^ 2
            - 2 * Complex.I * s * (r - M) * ((r ^ 2 + a ^ 2) * ω - a * m)) / D
          + 4 * Complex.I * s * ω * r - lam)
      + (a ^ 2 * ω ^ 2 * cs ^ 2 - m ^ 2 / sn ^ 2 - 2 * a * ω * s * cs - 2 * m * s * cs / sn ^ 2
          - s ^ 2 * (cs / sn) ^ 2 + s + (lam - a ^ 2 * ω ^ 2 + 2 * a * m * ω))
      - 2 * s * (a * (r - M) / D + Complex.I * cs / sn ^ 2) * (Complex.I * m)
      - 2 * s * (M * (r ^ 2 - a ^ 2) / D - r - Complex.I * a * cs) * (-(Complex.I * ω))
      + (s ^ 2 * (cs / sn) ^ 2 - s) = 0 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 : (a ^ 2 * ω ^ 2 * sn ^ 2 + a ^ 2 * ω ^ 2 * cs ^ 2 - a ^ 2 * ω ^ 2) = 0 := by
    linear_combination a ^ 2 * ω ^ 2 * hsc
  have h2 : (-(r ^ 2 + a ^ 2) ^ 2 * ω ^ 2 + 4 * M * a * r * (ω * m) - a ^ 2 * m ^ 2
      + (((r ^ 2 + a ^ 2) * ω - a * m) ^ 2
            - 2 * Complex.I * s * (r - M) * ((r ^ 2 + a ^ 2) * ω - a * m))
      - 2 * s * (a * (r - M)) * (Complex.I * m)
      + 2 * s * (M * (r ^ 2 - a ^ 2)) * (Complex.I * ω)) / D
      + 2 * Complex.I * s * ω * r + 2 * a * m * ω = 0 := by
    rw [div_add' _ _ _ hD, div_add' _ _ _ hD, div_eq_zero_iff]
    left
    rw [hDe]; ring
  linear_combination h1 + h2 + (-2 * s * a * cs * ω - 2 * s * m * cs / sn ^ 2) * hI

/-- `Δ > 0` on the exterior. -/
theorem separation_Delta_pos {M a r : ℝ} (ha : |a| < M) (hr : rPlus M a < r) :
    0 < Delta M a r := by
  have h0 : 0 ≤ M ^ 2 - a ^ 2 := by
    have := sq_lt_sq' (by linarith [abs_nonneg a]) ha
    rw [sq_abs] at this
    linarith
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  unfold rPlus at hr
  unfold Delta
  nlinarith

/-- Derivative of `x ↦ c₁ e^{αx} c₂`. -/
theorem separation_deriv_exp (α c : ℂ) :
    deriv (fun x : ℝ => Complex.exp (α * (x : ℂ)) * c) =
      fun x : ℝ => α * (Complex.exp (α * (x : ℂ)) * c) := by
  funext x
  have h : HasDerivAt (fun x : ℝ => α * (x : ℂ)) α x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
  rw [(h.cexp.mul_const c).deriv]
  ring

/-- Second derivative of `x ↦ e^{αx} c`. -/
theorem separation_deriv2_exp (α c : ℂ) (x : ℝ) :
    deriv (fun x₁ : ℝ => deriv (fun x : ℝ => Complex.exp (α * (x : ℂ)) * c) x₁) x =
      α ^ 2 * (Complex.exp (α * (x : ℂ)) * c) := by
  rw [separation_deriv_exp, deriv_const_mul_field, separation_deriv_exp]
  ring

/-- A Sturm–Liouville type operator only sees the factor depending on its variable. -/
theorem separation_sturm {f R : ℝ → ℂ} {w : ℝ → ℂ} {c : ℂ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ∀ x ∈ U, f x = c * R x) {x : ℝ} (hx : x ∈ U) :
    deriv (fun y : ℝ => w y * deriv (fun z : ℝ => f z) y) x =
      c * deriv (fun y : ℝ => w y * deriv R y) x := by
  have h1 : ∀ y ∈ U, deriv (fun z : ℝ => f z) y = c * deriv R y := by
    intro y hy
    have : (fun z : ℝ => f z) =ᶠ[𝓝 y] fun z => c * R z :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hf
    rw [this.deriv_eq, deriv_const_mul_field]
  have h2 : (fun y : ℝ => w y * deriv (fun z : ℝ => f z) y) =ᶠ[𝓝 x]
      fun y => c * (w y * deriv R y) := by
    refine Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => ?_
    show w y * deriv (fun z : ℝ => f z) y = c * (w y * deriv R y)
    rw [h1 y hy]; ring
  rw [h2.deriv_eq, deriv_const_mul_field]

/-- Consistency check of the definitions: every mode solution solves Teukolsky's master equation
on the exterior (away from the axis, where Boyer–Lindquist coordinates degenerate). -/
theorem teukolsky_of_isModeSolution {M a : ℝ} (ha : |a| < M) {s m : ℤ} {ω : ℂ}
    {ψ : ℝ → ℝ → ℝ → ℝ → ℂ} (hψ : IsModeSolution M a s ω m ψ) {t r θ φ : ℝ}
    (hr : rPlus M a < r) (hθ : θ ∈ Ioo 0 Real.pi) : teukolskyOp M a s ψ t r θ φ = 0 := by
  obtain ⟨lam, S, R, hS, hR, hform⟩ := hψ
  have hD : ((Delta M a r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (separation_Delta_pos ha hr).ne'
  have hDe : ((Delta M a r : ℝ) : ℂ) = (r : ℂ) ^ 2 - 2 * (M : ℂ) * (r : ℂ) + (a : ℂ) ^ 2 := by
    simp [Delta]
  have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have odeR := hR.ode r hr
  have odeS := hS.ode θ hθ
  set E : ℝ → ℝ → ℂ := fun t φ => Complex.exp (-(Complex.I * ω * (t : ℂ))) *
    Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) with hE
  -- the `t` and `φ` profiles
  have ht : ∀ φ' : ℝ, (fun t' : ℝ => ψ t' r θ φ') = fun t' : ℝ =>
      Complex.exp (-(Complex.I * ω) * (t' : ℂ)) *
        (Complex.exp (Complex.I * (m : ℂ) * (φ' : ℂ)) * S θ * R r) := by
    intro φ'; funext t'
    rw [hform t' r θ φ' hr hθ, neg_mul]; ring
  have hp : ∀ t' : ℝ, (fun φ' : ℝ => ψ t' r θ φ') = fun φ' : ℝ =>
      Complex.exp (Complex.I * (m : ℂ) * (φ' : ℂ)) *
        (Complex.exp (-(Complex.I * ω) * (t' : ℂ)) * S θ * R r) := by
    intro t'; funext φ'
    rw [hform t' r θ φ' hr hθ, neg_mul]; ring
  have e0 : ψ t r θ φ = E t φ * S θ * R r := hform t r θ φ hr hθ
  have e0' : Complex.exp (-(Complex.I * ω) * (t : ℂ)) *
        (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * S θ * R r) = E t φ * S θ * R r := by
    rw [hE, neg_mul]; ring
  have e0'' : Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) *
        (Complex.exp (-(Complex.I * ω) * (t : ℂ)) * S θ * R r) = E t φ * S θ * R r := by
    rw [hE, neg_mul]; ring
  have et : deriv (fun t₁ : ℝ => ψ t₁ r θ φ) t =
      -(Complex.I * ω) * (E t φ * S θ * R r) := by
    rw [ht, separation_deriv_exp, ← e0']
  have ett : deriv (fun t₁ : ℝ => deriv (fun t₂ : ℝ => ψ t₂ r θ φ) t₁) t =
      (-(Complex.I * ω)) ^ 2 * (E t φ * S θ * R r) := by
    rw [ht, separation_deriv2_exp, e0']
  have ep : deriv (fun φ₁ : ℝ => ψ t r θ φ₁) φ =
      (Complex.I * (m : ℂ)) * (E t φ * S θ * R r) := by
    rw [hp, separation_deriv_exp, ← e0'']
  have epp : deriv (fun φ₁ : ℝ => deriv (fun φ₂ : ℝ => ψ t r θ φ₂) φ₁) φ =
      (Complex.I * (m : ℂ)) ^ 2 * (E t φ * S θ * R r) := by
    rw [hp, separation_deriv2_exp, e0'']
  have etp : deriv (fun t₁ : ℝ => deriv (fun φ₁ : ℝ => ψ t₁ r θ φ₁) φ) t =
      (Complex.I * (m : ℂ)) * (-(Complex.I * ω) * (E t φ * S θ * R r)) := by
    have : (fun t₁ : ℝ => deriv (fun φ₁ : ℝ => ψ t₁ r θ φ₁) φ) =
        fun t₁ : ℝ => (Complex.I * (m : ℂ)) * ψ t₁ r θ φ := by
      funext t₁
      rw [hp, separation_deriv_exp, hform t₁ r θ φ hr hθ, neg_mul]; ring
    rw [this, deriv_const_mul_field, et]
  have er : deriv (fun r₁ : ℝ => ((Delta M a r₁ : ℝ) : ℂ) ^ (s + 1) *
        deriv (fun r₂ : ℝ => ψ t r₂ θ φ) r₁) r =
      (E t φ * S θ) * deriv (fun x : ℝ => ((Delta M a x : ℝ) : ℂ) ^ (s + 1) * deriv R x) r :=
    separation_sturm (f := fun r₂ => ψ t r₂ θ φ)
      (w := fun x => ((Delta M a x : ℝ) : ℂ) ^ (s + 1)) isOpen_Ioi
      (fun x hx => hform t x θ φ hx hθ) hr
  have eθ : deriv (fun θ₁ : ℝ => (Real.sin θ₁ : ℂ) * deriv (fun θ₂ : ℝ => ψ t r θ₂ φ) θ₁) θ =
      (E t φ * R r) * deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv S x) θ :=
    separation_sturm (f := fun θ₂ => ψ t r θ₂ φ) (w := fun x => (Real.sin x : ℂ)) isOpen_Ioo
      (fun x hx => by
        show ψ t r x φ = E t φ * R r * S x
        rw [hform t r x φ hr hx]; ring) hθ
  have key := separation_alg (r := r) (M := M) (a := a) (ω := ω) (m := m) (s := s) (lam := lam)
    hD hDe hsc
  have i1 : (-(Complex.I * ω)) ^ 2 = -ω ^ 2 := by
    linear_combination ω ^ 2 * Complex.I_sq
  have i2 : (Complex.I * (m : ℂ)) ^ 2 = -(m : ℂ) ^ 2 := by
    linear_combination (m : ℂ) ^ 2 * Complex.I_sq
  have i3 : (Complex.I * (m : ℂ)) * (-(Complex.I * ω) * (E t φ * S θ * R r)) =
      ω * (m : ℂ) * (E t φ * S θ * R r) := by
    linear_combination -(ω * (m : ℂ) * (E t φ * S θ * R r)) * Complex.I_sq
  rw [i1] at ett
  rw [i2] at epp
  rw [i3] at etp
  unfold teukolskyOp
  rw [ett, etp, epp, er, eθ, ep, et, e0]
  unfold Kr at odeR
  push_cast at odeR odeS key ⊢
  linear_combination (E t φ * S θ * R r) * key - (E t φ * S θ) * odeR - (E t φ * R r) * odeS

end KerrModeStability
