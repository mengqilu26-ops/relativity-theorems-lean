import Mathlib

/-!
# Reduced self-similar system

With `y = r/(-t)`, `ω = (ũ+y)/y`, `g = 2π ρ̃`, sonic point `y⋆ = lam`, we use the independent
variable `q = (y/lam)^2` and the unknowns `M = 1/(lam ω)`, `P = y² ω g`.
The system becomes, for `q > 0`, `M² ≠ q`,

  `2 q M' = M (1 - lam M) + 2 M³ (1 - P)/(M² - q)`,   `2 q P' = P (lam M - 1)`,

and the sonic line is `M² = q`.
-/

namespace LarsonPenston

/-- right-hand side of the equation for `M` -/
noncomputable def fM (lam q M P : ℝ) : ℝ :=
  (M * (1 - lam * M) + 2 * M ^ 3 * (1 - P) / (M ^ 2 - q)) / (2 * q)

/-- right-hand side of the equation for `P` -/
noncomputable def fP (lam q M P : ℝ) : ℝ := P * (lam * M - 1) / (2 * q)

/-- `(M,P)` satisfies the reduced system at the point `q`. -/
structure SolAt (lam : ℝ) (M P : ℝ → ℝ) (q : ℝ) : Prop where
  hM : HasDerivAt M (fM lam q (M q) (P q)) q
  hP : HasDerivAt P (fP lam q (M q) (P q)) q

/-- A family of analytic solutions through the sonic point `q = 1`, one for each `lam ∈ [2,3]`,
of Larson–Penston type (`M' (1) = 1 - lam/2`). -/
structure SonicFamily (r : ℝ) (M P : ℝ → ℝ → ℝ) : Prop where
  r_pos : 0 < r
  r_le : r ≤ 1 / 2
  contM : ContinuousOn (Function.uncurry M) (Set.Icc 2 3 ×ˢ Set.Ioo (1 - r) (1 + r))
  contP : ContinuousOn (Function.uncurry P) (Set.Icc 2 3 ×ˢ Set.Ioo (1 - r) (1 + r))
  anM : ∀ lam ∈ Set.Icc (2:ℝ) 3, AnalyticOnNhd ℝ (M lam) (Set.Ioo (1 - r) (1 + r))
  anP : ∀ lam ∈ Set.Icc (2:ℝ) 3, AnalyticOnNhd ℝ (P lam) (Set.Ioo (1 - r) (1 + r))
  M_one : ∀ lam ∈ Set.Icc (2:ℝ) 3, M lam 1 = 1
  P_one : ∀ lam ∈ Set.Icc (2:ℝ) 3, P lam 1 = 1
  dM_one : ∀ lam ∈ Set.Icc (2:ℝ) 3, HasDerivAt (M lam) (1 - lam / 2) 1
  dP_one : ∀ lam ∈ Set.Icc (2:ℝ) 3, HasDerivAt (P lam) ((lam - 1) / 2) 1
  posM : ∀ lam ∈ Set.Icc (2:ℝ) 3, ∀ q ∈ Set.Ioo (1 - r) (1 + r), 0 < M lam q
  posP : ∀ lam ∈ Set.Icc (2:ℝ) 3, ∀ q ∈ Set.Ioo (1 - r) (1 + r), 0 < P lam q
  left : ∀ lam ∈ Set.Icc (2:ℝ) 3, ∀ q ∈ Set.Ioo (1 - r) 1, q < M lam q ^ 2
  right : ∀ lam ∈ Set.Icc (2:ℝ) 3, ∀ q ∈ Set.Ioo 1 (1 + r), M lam q ^ 2 < q
  sol : ∀ lam ∈ Set.Icc (2:ℝ) 3, ∀ q ∈ Set.Ioo (1 - r) (1 + r), q ≠ 1 →
    SolAt lam (M lam) (P lam) q
  crit : ∃ d ∈ Set.Ioo (1 - r) 1, ∀ q ∈ Set.Ioo d 1, M 2 q < 1

end LarsonPenston
