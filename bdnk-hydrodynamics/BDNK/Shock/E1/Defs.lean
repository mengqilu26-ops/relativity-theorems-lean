import BDNK.Shock.Defs

/-!
# The end point `e = 1`: the reduced planar system in the three-velocity

`V = v/√(1+v²)`, `a = ε/T¹¹`, `q = T⁰¹/T¹¹`. A profile solves `z' = κ(z) • dir q z` for `z = (V, a)`,
with a positive smooth factor `κ`.
-/

noncomputable section
namespace BDNK.Shock.E1

def MM (q V a : ℝ) : ℝ := -(a * (3 * V ^ 2 - 1)) + 9 * q * V * (1 + V ^ 2) - 3 * (1 + 5 * V ^ 2)
def NN (q V a : ℝ) : ℝ := a * (3 * V ^ 2 - 2) + 3 * V ^ 2 + 6 - 9 * q * V
/-- The direction field of the reduced system. -/
def dir (q : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (MM q z.1 z.2, 4 * z.1 * z.2 * NN q z.1 z.2 / (1 - z.1 ^ 2))
/-- The flux ratio of the ideal state with three-velocity `V`. -/
def QQ (V : ℝ) : ℝ := 4 * V / (1 + 3 * V ^ 2)
/-- The scaled energy density of the ideal state with three-velocity `V`. -/
def rst (V : ℝ) : ℝ := 3 * (1 - V ^ 2) / (1 + 3 * V ^ 2)
/-- The physical region `0 < V < 1`, `a > 0`. -/
def Om : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2}

/-- The downstream and upstream three-velocities `p < m` of a shock with flux ratio `q`. -/
structure Par (p m q : ℝ) : Prop where
  p_gt : 1 / 3 < p
  p_lt : 3 * p ^ 2 < 1
  pm : 3 * p * m = 1
  q_eq : q = QQ p

/-- `Z = a/((1-V²)(1-3V²))`. -/
def ZZ (z : ℝ × ℝ) : ℝ := z.2 / ((1 - z.1 ^ 2) * (1 - 3 * z.1 ^ 2))
def LL (V : ℝ) : ℝ := (1 - V ^ 2) * (1 - 3 * V ^ 2) ^ 2
def FF (q V : ℝ) : ℝ := (3 * (1 + 5 * V ^ 2) - 9 * q * V * (1 + V ^ 2)) / LL V
def GG (q V : ℝ) : ℝ :=
  36 * V ^ 2 * (1 + 3 * V ^ 2) * (QQ V - q) / ((1 - V ^ 2) * (1 - 3 * V ^ 2) ^ 3)

end BDNK.Shock.E1
