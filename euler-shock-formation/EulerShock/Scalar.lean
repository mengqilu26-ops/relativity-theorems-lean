import EulerShock.Defs

/-!
# Scalar reduction of the charge densities and fluxes

For a unit direction `ω` everything we need depends on the state only through `n`, the Lorentz
factor `g` and the component `a = U·ω`, subject to `a² + 1 ≤ g²`.
-/

open MeasureTheory Set

namespace RelEuler

/-- Conserved density `s (ω·M + c̄ (T⁰⁰-ρ̄)) - K J⁰`, where `J⁰` is the relative energy. -/
noncomputable def chargeDens (eos : EOS) (nb : ℝ) (ω : E3) (s K n : ℝ) (U : E3) : ℝ :=
  s * outgoing eos nb ω n U - K * relEnergy eos nb n U

/-- The flux of `chargeDens`, normalised to vanish on the constant state. -/
noncomputable def chargeFlux (eos : EOS) (nb : ℝ) (ω : E3) (s K n : ℝ) (U : E3) (i : Fin 3) : ℝ :=
  s * (∑ j : Fin 3, ω j * (stress eos n U i.succ j.succ - eos.p nb * mink i.succ j.succ)
      + eos.cs nb * stress eos n U 0 i.succ)
    - K * (stress eos n U 0 i.succ - eos.h nb * current n U i.succ)

/-- Scalar form of `relEnergy`. -/
noncomputable def relEnergyS (eos : EOS) (nb n g : ℝ) : ℝ :=
  n * eos.h n * g ^ 2 - eos.h nb * n * g + eos.p nb - eos.p n

/-- Scalar form of `chargeDens`. -/
noncomputable def densS (eos : EOS) (nb s K n a g : ℝ) : ℝ :=
  s * (n * eos.h n * g * a + eos.cs nb * (n * eos.h n * g ^ 2 - eos.p n - eos.rho nb))
    - K * relEnergyS eos nb n g

/-- Scalar form of `ω·chargeFlux - c̄ chargeDens`, the production density. -/
noncomputable def prodS (eos : EOS) (nb s K n a g : ℝ) : ℝ :=
  s * (n * eos.h n * a ^ 2 + eos.p n - eos.p nb
      - eos.cs2 nb * (n * eos.h n * g ^ 2 - eos.p n - eos.rho nb))
    - K * (n * eos.h n * g * a - eos.h nb * n * a - eos.cs nb * relEnergyS eos nb n g)

/-- The pointwise coercivity inequality that drives the breakdown argument, on the set of states
satisfying `P n g`. -/
def KeyIneq (eos : EOS) (nb s K K' C : ℝ) (P : ℝ → ℝ → Prop) : Prop :=
  ∀ n a g : ℝ, 0 < n → 0 < g → a ^ 2 + 1 ≤ g ^ 2 → P n g → ∀ m : ℝ, 0 ≤ m →
    m * densS eos nb s K' n a g ≤ prodS eos nb s K n a g + C * m ^ 2

end RelEuler
