import Mathlib
/-!
# The isothermal Euler–Poisson system on `ℝ³` and its self-similar reduction

Units: `G = 1`, unit sound speed (`p = ρ`).
-/
open Set Filter Topology
open scoped InnerProductSpace Gradient ContDiff Laplacian

namespace LarsonPenston

/-- Physical space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Divergence of a vector field on `ℝ³`: `∑ᵢ ∂ᵢ vᵢ`. -/
noncomputable def divergence (v : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i

/-- `(ρ, u, p, Φ)` solves the isothermal Euler–Poisson system for all times in `T`:

* `∂ₜρ + ∇·(ρu) = 0`,
* `ρ(∂ₜu + (u·∇)u) + ∇p + ρ∇Φ = 0`,
* `ΔΦ = 4πρ`,
* `p = ρ`. -/
structure IsothermalEulerPoisson (T : Set ℝ) (ρ p Φ : ℝ → E3 → ℝ) (u : ℝ → E3 → E3) : Prop where
  mass : ∀ t ∈ T, ∀ x, deriv (fun s => ρ s x) t + divergence (fun z => ρ t z • u t z) x = 0
  momentum : ∀ t ∈ T, ∀ x,
    ρ t x • (deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x)) + ∇ (p t) x
      + ρ t x • ∇ (Φ t) x = 0
  poisson : ∀ t ∈ T, ∀ x, (Δ (Φ t)) x = 4 * Real.pi * ρ t x
  state : ∀ t ∈ T, ∀ x, p t x = ρ t x

/-- Self-similar density `ρ(t,x) = (-t)⁻² ρ̃(|x|/(-t))`. -/
noncomputable def ssDensity (ρt : ℝ → ℝ) (t : ℝ) (x : E3) : ℝ := ((-t) ^ 2)⁻¹ * ρt (‖x‖ / (-t))

/-- Self-similar radial velocity `u(t,x) = ũ(|x|/(-t)) x/|x|` (equal to `0` at `x = 0`). -/
noncomputable def ssVelocity (ut : ℝ → ℝ) (t : ℝ) (x : E3) : E3 :=
  ut (‖x‖ / (-t)) • (‖x‖⁻¹ • x)

/-- The self-similar ODE system at `y > 0`, obtained from the radial Euler–Poisson system after
eliminating the potential through the enclosed mass, before dividing by `1 - (ũ+y)²`. -/
structure SelfSimilarODE (ρt ut : ℝ → ℝ) (y : ℝ) : Prop where
  mass : (ut y + y) * deriv ρt y + ρt y * deriv ut y + 2 * ρt y + 2 * ρt y * ut y / y = 0
  momentum : (ut y + y) * deriv ut y + deriv ρt y / ρt y + 4 * Real.pi * ρt y * (ut y + y) = 0

end LarsonPenston
