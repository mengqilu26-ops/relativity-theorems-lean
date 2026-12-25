import LP.Main
open LarsonPenston Set Filter Topology
open scoped InnerProductSpace Gradient ContDiff Laplacian
#print axioms larson_penston_collapse
#print axioms exists_reduced_solution
#print axioms euler_poisson_of_profile
-- the statement of the theorem, written out in full
example :
    ∃ ρt ut : ℝ → ℝ,
      AnalyticOnNhd ℝ ρt (Ici 0) ∧ AnalyticOnNhd ℝ ut (Ici 0) ∧
      (∀ y, 0 ≤ y → 0 < ρt y) ∧ ut 0 = 0 ∧
      (∀ y, 0 < y → SelfSimilarODE ρt ut y) ∧
      (∃ ystar : ℝ, 2 < ystar ∧ ystar < 3 ∧ (∀ y, 0 ≤ y → ((ut y + y) ^ 2 = 1 ↔ y = ystar)) ∧
        HasDerivAt ut (-1 / ystar) ystar) ∧
      (∃ a : ℝ, 0 < a ∧ Tendsto (fun y => y ^ 2 * ρt y) atTop (𝓝 a) ∧
        ∀ x : E3, x ≠ 0 → Tendsto (fun t => ssDensity ρt t x) (𝓝[<] 0) (𝓝 (a / ‖x‖ ^ 2))) ∧
      (∃ b : ℝ, b ≠ 0 ∧ Tendsto ut atTop (𝓝 b)) ∧
      (∃ Φ : ℝ → E3 → ℝ,
        ContDiffOn ℝ ∞ (fun z : ℝ × E3 => ssDensity ρt z.1 z.2) (Iio 0 ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E3 => ssVelocity ut z.1 z.2) (Iio 0 ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Φ z.1 z.2) (Iio 0 ×ˢ univ) ∧
        IsothermalEulerPoisson (Iio 0) (ssDensity ρt) (ssDensity ρt) Φ (ssVelocity ut)) ∧
      (∀ t < 0, ssDensity ρt t 0 = ρt 0 * ((-t) ^ 2)⁻¹) ∧
      Tendsto (fun t => ssDensity ρt t 0) (𝓝[<] 0) atTop := larson_penston_collapse
