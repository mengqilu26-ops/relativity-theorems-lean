import BDNK.Defs

/-!
# The symbol in the rest frame of the fluid

`restT`, `restX` are the time and space components of the principal symbol of the fluid equations
in an orthonormal frame whose time leg is the fluid velocity.  They are proved elsewhere to be the
components of `fluidSymbol`; here they are only introduced, over any field containing `ℝ`, because
the same expressions are needed over `ℝ` and over `ℂ`.
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix

variable {K : Type*} [Field K] [Algebra ℝ K]

local notation "⟪" x "⟫" => algebraMap ℝ K x

/-- Time component.  `b = u·ξ`, `κ` = spatial components of `ξ`. -/
def Coef.restT (c : Coef) (b : K) (κ : Fin 3 → K) (E : K) (U : Fin 3 → K) : K :=
  (⟪c.τε⟫ * b ^ 2 + ⟪c.βε⟫ * ∑ j, κ j ^ 2) * E
    + ⟪c.ρ⟫ * (⟪c.τε⟫ + ⟪c.τQ⟫) * b * ∑ j, κ j * U j

/-- Space components. -/
def Coef.restX (c : Coef) (b : K) (κ : Fin 3 → K) (E : K) (U : Fin 3 → K) (i : Fin 3) : K :=
  ((⟪c.τP⟫ + ⟪c.βε⟫) * b * E + (⟪c.ρ⟫ * ⟪c.τP⟫ - ⟪c.ζ⟫ - ⟪c.η⟫ / 3) * ∑ j, κ j * U j) * κ i
    + (⟪c.ρ⟫ * ⟪c.τQ⟫ * b ^ 2 - ⟪c.η⟫ * ∑ j, κ j ^ 2) * U i

/-- The sound-channel form `A b⁴ - B b² y + D y²`. -/
def Coef.sound (c : Coef) (b y : K) : K :=
  ⟪c.quadA⟫ * b ^ 4 - ⟪c.quadB⟫ * b ^ 2 * y + ⟪c.quadD⟫ * y ^ 2

/-- The shear-channel form `ρ τ_Q b² - η y`. -/
def Coef.shearForm (c : Coef) (b y : K) : K := ⟪c.ρ⟫ * ⟪c.τQ⟫ * b ^ 2 - ⟪c.η⟫ * y

end BDNK
