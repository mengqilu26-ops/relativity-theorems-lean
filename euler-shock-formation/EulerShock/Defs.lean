import Mathlib

/-!
# Relativistic perfect fluids on Minkowski space: definitions

Signature `(-,+,+,+)`, units `c = 1`.  Space-time points are pairs `(t, x) : ℝ × E3`.
An isentropic fluid state is a pair `(n, U)`: the particle density `n > 0` and the spatial part
`U ∈ ℝ³` of the four-velocity.  The four-velocity is `u = (√(1+|U|²), U)`, which parametrises
exactly the future-directed vectors with `η(u,u) = -1` (`fourVel_unit`, `exists_fourVel_eq`).
-/

open MeasureTheory Set

namespace RelEuler

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The Minkowski metric `diag(-1,1,1,1)` (which is its own inverse). -/
def mink : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

/-- An isentropic equation of state: the energy density `ρ` as a function of the particle
density `n > 0`.  The enthalpy per particle is `h = ρ'`, the pressure is `p = n h - ρ`, and the
squared sound speed is `c_s² = dp/dρ = n h'/h`.  The conditions say `h > 0` and `0 < c_s < 1`. -/
structure EOS where
  /-- energy density as a function of particle density -/
  rho : ℝ → ℝ
  contDiffOn : ContDiffOn ℝ 3 rho (Ioi 0)
  enthalpy_pos : ∀ n, 0 < n → 0 < deriv rho n
  sound_pos : ∀ n, 0 < n → 0 < deriv (deriv rho) n
  sound_lt_one : ∀ n, 0 < n → n * deriv (deriv rho) n < deriv rho n

namespace EOS

variable (eos : EOS)

/-- Enthalpy per particle `h = dρ/dn = (ρ+p)/n`. -/
noncomputable def h (n : ℝ) : ℝ := deriv eos.rho n

/-- Pressure `p = n h - ρ`. -/
noncomputable def p (n : ℝ) : ℝ := n * eos.h n - eos.rho n

/-- Squared sound speed `c_s² = n h'/h` (this equals `dp/dρ`, see `cs2_eq_dp_drho`). -/
noncomputable def cs2 (n : ℝ) : ℝ := n * deriv eos.h n / eos.h n

/-- Sound speed. -/
noncomputable def cs (n : ℝ) : ℝ := √(eos.cs2 n)

/-- The function `F = (1 - c_s²)/(h² c_s²)` for which the inverse acoustical metric is
`η^{μν} - F ∂^μφ ∂^νφ`. -/
noncomputable def acousticalF (n : ℝ) : ℝ := (1 - eos.cs2 n) / (eos.h n ^ 2 * eos.cs2 n)

/-- Christodoulou's function `H = (1 - c_s²)/h²`, for which the acoustical metric is
`η_{μν} + H ∂_μφ ∂_νφ`.  The equation of state is the exceptional one iff `H` is constant, and the
genuine nonlinearity coefficient at a constant state is (a nonzero multiple of) `dH/dn` there. -/
noncomputable def acousticalH (n : ℝ) : ℝ := (1 - eos.cs2 n) / eos.h n ^ 2

end EOS

/-- Time component of the four-velocity (Lorentz factor). -/
noncomputable def lorentz (U : E3) : ℝ := √(1 + ‖U‖ ^ 2)

/-- The four-velocity `u^μ` with spatial part `U`. -/
noncomputable def fourVel (U : E3) : Fin 4 → ℝ := Fin.cons (lorentz U) (fun i => U i)

/-- Energy-momentum tensor `T^{μν} = (ρ+p) u^μ u^ν + p η^{μν}`. -/
noncomputable def stress (eos : EOS) (n : ℝ) (U : E3) (μ ν : Fin 4) : ℝ :=
  (eos.rho n + eos.p n) * fourVel U μ * fourVel U ν + eos.p n * mink μ ν

/-- Particle current `n u^μ`. -/
noncomputable def current (n : ℝ) (U : E3) (μ : Fin 4) : ℝ := n * fourVel U μ

/-- The coordinate vectors `∂_t, ∂_1, ∂_2, ∂_3` of `ℝ × ℝ³`. -/
noncomputable def e4 : Fin 4 → ℝ × E3 :=
  Fin.cons (1, 0) (fun i => (0, EuclideanSpace.single i 1))

/-- The coordinate derivative `∂_μ f` at a space-time point. -/
noncomputable def pd (μ : Fin 4) (f : ℝ × E3 → ℝ) (z : ℝ × E3) : ℝ := fderiv ℝ f z (e4 μ)

/-- The space-time slab `[0,T) × ℝ³`. -/
def slab (T : ℝ) : Set (ℝ × E3) := Ico 0 T ×ˢ univ

/-- `(n, U)` is a `C¹` solution on `[0,T) × ℝ³` of the relativistic Euler equations
`∂_μ T^{μν} = 0`, `∂_μ (n u^μ) = 0`. No symmetry and no irrotationality is assumed. -/
structure IsC1Solution (eos : EOS) (T : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) : Prop where
  pos : ∀ z ∈ slab T, 0 < n z
  contDiffOn_n : ContDiffOn ℝ 1 n (slab T)
  contDiffOn_U : ContDiffOn ℝ 1 U (slab T)
  energy_momentum : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T → ∀ ν : Fin 4,
    ∑ μ : Fin 4, pd μ (fun w => stress eos (n w) (U w) μ ν) z = 0
  particle : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T →
    ∑ μ : Fin 4, pd μ (fun w => current (n w) (U w) μ) z = 0

/-- The data at `t = 0` coincide with the constant state `(nb, 0)` outside the unit ball. -/
def ConstantOutsideUnitBall (nb : ℝ) (n₀ : E3 → ℝ) (U₀ : E3 → E3) : Prop :=
  ∀ x, 1 ≤ ‖x‖ → n₀ x = nb ∧ U₀ x = 0

/-- Energy density relative to the constant state `(nb, 0)`:
`T⁰⁰ - ρ̄ - h̄ (n u⁰ - n̄)`.  It is nonnegative and quadratic in the perturbation. -/
noncomputable def relEnergy (eos : EOS) (nb n : ℝ) (U : E3) : ℝ :=
  stress eos n U 0 0 - eos.rho nb - eos.h nb * (current n U 0 - nb)

/-- The density `ω_i T^{0i} + c̄_s (T⁰⁰ - ρ̄)` of the part of the perturbation that is
outgoing in the direction `ω`. -/
noncomputable def outgoing (eos : EOS) (nb : ℝ) (ω : E3) (n : ℝ) (U : E3) : ℝ :=
  ∑ i : Fin 3, ω i * stress eos n U 0 i.succ + eos.cs nb * (stress eos n U 0 0 - eos.rho nb)

/-- Total relative energy of a perturbation. -/
noncomputable def totalEnergy (eos : EOS) (nb : ℝ) (n₀ : E3 → ℝ) (U₀ : E3 → E3) : ℝ :=
  ∫ x, relEnergy eos nb (n₀ x) (U₀ x)

/-- The explicit shock functional of the data: the weighted amount
`∫_{x·ω > q} (x·ω - q)² (ω_i T^{0i} + c̄_s (T⁰⁰ - ρ̄)) dx` of outgoing perturbation ahead of the
plane `x·ω = q`. -/
noncomputable def shockFunctional (eos : EOS) (nb : ℝ) (ω : E3) (q : ℝ)
    (n₀ : E3 → ℝ) (U₀ : E3 → E3) : ℝ :=
  ∫ x, (max (inner ℝ x ω - q) 0) ^ 2 * outgoing eos nb ω (n₀ x) (U₀ x)

end RelEuler
