import StaticUniqueness.Conformal
import StaticUniqueness.MaxPDecay

/-!
# Maximum principles for the Laplace–Beltrami operator in coordinates
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- Hopf's strong maximum principle, local form. -/
theorem strong_max_local {Ω : Set E3} (hΩ : IsOpen Ω) {a : MetricField} {b : Fin 3 → E3 → ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) Ω) (hb : ∀ k, ContinuousOn (b k) Ω)
    (hpos : ∀ x ∈ Ω, (a x).PosDef) {u : E3 → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hL : ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * pd univ i (pd univ j u) x + ∑ k, b k x * pd univ k u x = 0)
    {A : ℝ} (hA : ∀ x ∈ Ω, u x ≤ A) {x₀ : E3} (hx₀ : x₀ ∈ Ω) (hmax : u x₀ = A) :
    ∀ᶠ y in 𝓝 x₀, u y = A := by
  exact maxp_strong hΩ ha hb hpos hu hL hA hx₀ hmax

/-- Strong maximum principle for `Δ_G f = 0`, local form. -/
theorem harmonic_strong_max {Ω : Set E3} (hΩ : IsOpen Ω) {G : MetricField}
    (hG : ∀ x ∈ Ω, SmoothMetricAt G x) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hL : ∀ x ∈ Ω, laplacian univ G f x = 0) {A : ℝ} (hA : ∀ x ∈ Ω, f x ≤ A) {x₀ : E3}
    (hx₀ : x₀ ∈ Ω) (hmax : f x₀ = A) : ∀ᶠ y in 𝓝 x₀, f y = A := by
  exact maxp_harmonic hΩ hG hf hL hA hx₀ hmax

/-- A positive harmonic function on an asymptotically flat end which tends to `0` at infinity is
bounded below by a positive multiple of `1/|x|`. -/
theorem exterior_lower_bound {G : MetricField} {v : E3 → ℝ} {R : ℝ}
    (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (hv : ∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ v x) (hL : ∀ x, R < ‖x‖ → laplacian univ G v x = 0)
    (hpos : ∀ x, R < ‖x‖ → 0 < v x) (hlim : Tendsto v (cocompact E3) (𝓝 0)) :
    ∃ c R' : ℝ, 0 < c ∧ ∀ x, R' < ‖x‖ → c / ‖x‖ ≤ v x := by
  exact maxp_exterior hG hAF hv hL hpos hlim

end StaticUniqueness
