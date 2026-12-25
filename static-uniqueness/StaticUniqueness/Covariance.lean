import StaticUniqueness.Conformal
import StaticUniqueness.CovRicci

/-!
# Behaviour of curvature under a change of coordinates

The coordinate formulas for the Hessian and the Ricci tensor define tensors.  Hence the static
vacuum equations hold in every coordinate system as soon as they hold in one near each point.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- Components of the metric `G` in the coordinates `y`, where `x = τ y`:
`G'ᵢⱼ = ∂ᵢτᵃ ∂ⱼτᵇ Gₐ_b ∘ τ`. -/
def changeCoord (τ : E3 → E3) (G : MetricField) : MetricField := fun y =>
  Matrix.of fun i j => ∑ a, ∑ b,
    pd univ i (fun z => τ z a) y * pd univ j (fun z => τ z b) y * G (τ y) a b

theorem cov_changeCoord_eq (τ : E3 → E3) (G : MetricField) : changeCoord τ G = cov_cc τ G := by
  funext y
  ext i j
  rw [cov_cc_apply]
  rfl

theorem smoothMetricAt_changeCoord {τ : E3 → E3} {G : MetricField} {y : E3}
    (hG : SmoothMetricAt G (τ y)) (hτ : ContDiffAt ℝ ∞ τ y)
    (hτ' : Function.Injective (fderiv ℝ τ y)) : SmoothMetricAt (changeCoord τ G) y := by
  rw [cov_changeCoord_eq]
  exact cov_smoothMetricAt hG hτ (cov_J_det (cov_diff_τ (hτ.of_le cov_two_le)) hτ')

theorem hessian_changeCoord {τ : E3 → E3} {G : MetricField} {f : E3 → ℝ} {y : E3}
    (hG : SmoothMetricAt G (τ y)) (hτ : ContDiffAt ℝ ∞ τ y)
    (hτ' : Function.Injective (fderiv ℝ τ y)) (hf : ContDiffAt ℝ ∞ f (τ y)) (i j : Fin 3) :
    hessian univ (changeCoord τ G) (f ∘ τ) i j y
      = ∑ a, ∑ b, pd univ i (fun z => τ z a) y * pd univ j (fun z => τ z b) y *
          hessian univ G f a b (τ y) := by
  rw [cov_changeCoord_eq]
  exact cov_hessian (hτ.of_le cov_two_le) (fun i j => (hG.smooth i j).differentiableAt (by simp))
    hG.posDef (cov_J_det (cov_diff_τ (hτ.of_le cov_two_le)) hτ')
    (hf.of_le cov_two_le) i j

theorem laplacian_changeCoord {τ : E3 → E3} {G : MetricField} {f : E3 → ℝ} {y : E3}
    (hG : SmoothMetricAt G (τ y)) (hτ : ContDiffAt ℝ ∞ τ y)
    (hτ' : Function.Injective (fderiv ℝ τ y)) (hf : ContDiffAt ℝ ∞ f (τ y)) :
    laplacian univ (changeCoord τ G) (f ∘ τ) y = laplacian univ G f (τ y) := by
  rw [cov_changeCoord_eq]
  exact cov_laplacian (hτ.of_le cov_two_le) (fun i j => (hG.smooth i j).differentiableAt (by simp))
    hG.posDef (cov_J_det (cov_diff_τ (hτ.of_le cov_two_le)) hτ')
    (hf.of_le cov_two_le)

theorem ricci_changeCoord {τ : E3 → E3} {G : MetricField} {y : E3}
    (hG : SmoothMetricAt G (τ y)) (hτ : ContDiffAt ℝ ∞ τ y)
    (hτ' : Function.Injective (fderiv ℝ τ y)) (i j : Fin 3) :
    ricci univ (changeCoord τ G) i j y
      = ∑ a, ∑ b, pd univ i (fun z => τ z a) y * pd univ j (fun z => τ z b) y *
          ricci univ G a b (τ y) := by
  rw [cov_changeCoord_eq]
  have hJ := cov_J_det (cov_diff_τ (hτ.of_le cov_two_le)) hτ'
  exact cov_ricci hG hτ hJ (cov_smoothMetricAt hG hτ hJ) i j

end StaticUniqueness
