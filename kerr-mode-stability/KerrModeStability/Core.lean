import Mathlib

/-!
# Auxiliary objects for the proof

`z = r - r₋ ∈ (d, ∞)`, `d = r₊ - r₋ > 0`.  Writing `R = Δ^{-s} e^{-iΦ} f` with `Φ' = K/Δ`, the
radial Teukolsky equation becomes the polynomial-coefficient equation
`z (z-d) f'' + P f' + Q f = 0`.
-/

open Set Filter Topology

noncomputable section

namespace KerrModeStability

/-- `K` as a function of `z = r - r₋`; `κ = K(r₋)`. -/
def KK (rm : ℝ) (ω κ : ℂ) (z : ℝ) : ℂ := ω * ((z : ℂ) ^ 2 + 2 * (rm : ℂ) * z) + κ

/-- First-order coefficient `(1-s) Δ' - 2iK`. -/
def Pz (d rm : ℝ) (ω κ : ℂ) (s : ℤ) (z : ℝ) : ℂ :=
  (1 - (s : ℂ)) * (2 * (z : ℂ) - d) - 2 * Complex.I * KK rm ω κ z

/-- Zeroth-order coefficient `2i(2s-1)ωr - Λ - s`, where `Λ = λ + s`. -/
def Qz (rm : ℝ) (ω Lam : ℂ) (s : ℤ) (z : ℝ) : ℂ :=
  2 * Complex.I * (2 * (s : ℂ) - 1) * ω * ((z : ℂ) + rm) - Lam - s

/-- `F 0` is a solution, smooth up to the horizon `z = d`, and `F n` is its `n`-th derivative. -/
structure IsSol (d rm : ℝ) (ω κ Lam : ℂ) (s : ℤ) (F : ℕ → ℝ → ℂ) : Prop where
  cont : ∀ n, ContinuousOn (F n) (Ici d)
  deriv : ∀ n, ∀ z, d < z → HasDerivAt (F n) (F (n + 1) z) z
  ode : ∀ z, d < z →
    (z : ℂ) * ((z : ℂ) - d) * F 2 z + Pz d rm ω κ s z * F 1 z + Qz rm ω Lam s z * F 0 z = 0

/-- `v = e^{-2iΦ}`, `Φ' = K/Δ`. -/
structure IsWeight (d rm : ℝ) (ω κ : ℂ) (v : ℝ → ℂ) : Prop where
  deriv : ∀ z, d < z →
    HasDerivAt v (-(2 * Complex.I * KK rm ω κ z / ((z : ℂ) * ((z : ℂ) - d))) * v z) z
  ne_zero : ∀ z, d < z → v z ≠ 0
  bdd : ∃ C, ∀ z ∈ Ioc d (d + 1), ‖v z‖ ≤ C
  growth : ∃ c, 0 < c ∧ ∀ z, d + 1 ≤ z → c * Real.exp (2 * ω.im * z) ≤ ‖v z‖

/-- `v h` grows at most polynomially at infinity. -/
def PolyBdd (v h : ℝ → ℂ) : Prop :=
  ∃ N : ℕ, (fun z : ℝ => v z * h z) =O[atTop] (fun z : ℝ => z ^ N)

/-- Moments of the Laplace-type transform `∫_d^∞ z^j e^{c y z} W(z) dz`. -/
def Lap (d : ℝ) (c : ℂ) (W : ℝ → ℂ) (j : ℕ) (y : ℝ) : ℂ :=
  ∫ z in Ioi d, (z : ℂ) ^ j * Complex.exp (c * y * z) * W z

end KerrModeStability
