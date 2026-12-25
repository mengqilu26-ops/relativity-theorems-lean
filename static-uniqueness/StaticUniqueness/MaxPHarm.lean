import StaticUniqueness.MaxPHopf

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem maxp_two_le : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

theorem maxp_inv_continuousAt {G : MetricField} {x : E3}
    (hG : ∀ i j, ContinuousAt (fun y => G y i j) x) (hdet : (G x).det ≠ 0) (i j : Fin 3) :
    ContinuousAt (fun y => (G y)⁻¹ i j) x := by
  have h1 : ContinuousAt G x := continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hG i j
  have h2 : ContinuousAt (fun y => (G y).det) x :=
    (Continuous.matrix_det continuous_id).continuousAt.comp h1
  have h3 : ContinuousAt (fun y => (G y).adjugate i j) x :=
    ((Continuous.matrix_adjugate continuous_id).matrix_elem i j).continuousAt.comp h1
  have h4 : (fun y => (G y)⁻¹ i j) = fun y => ((G y).det)⁻¹ * (G y).adjugate i j := by
    funext y
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [h4]
  exact (h2.inv₀ hdet).mul h3

theorem maxp_pd_continuousAt {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ 2 f x) (i : Fin 3) :
    ContinuousAt (pd univ i f) x := (maxp_pd_diff hf i).continuousAt

theorem maxp_metric_facts {G : MetricField} {x : E3} (hG : SmoothMetricAt G x) :
    (G x).PosDef ∧ (G x).det ≠ 0 ∧ ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x :=
  ⟨hG.posDef.self_of_nhds, hG.posDef.self_of_nhds.det_pos.ne',
    fun i j => (hG.smooth i j).of_le maxp_two_le⟩

theorem maxp_christoffel_continuousAt {G : MetricField} {x : E3} (hG : SmoothMetricAt G x)
    (k i j : Fin 3) : ContinuousAt (christoffel univ G k i j) x := by
  obtain ⟨-, h2, h3⟩ := maxp_metric_facts hG
  unfold christoffel
  refine continuousAt_const.mul (tendsto_finsetSum _ fun l _ => ?_)
  exact (maxp_inv_continuousAt (fun i j => (h3 i j).continuousAt) h2 k l).mul
    (((maxp_pd_continuousAt (h3 l j) i).add (maxp_pd_continuousAt (h3 l i) j)).sub
      (maxp_pd_continuousAt (h3 i j) l))

theorem maxp_harmonic {Ω : Set E3} (hΩ : IsOpen Ω) {G : MetricField}
    (hG : ∀ x ∈ Ω, SmoothMetricAt G x) {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    (hL : ∀ x ∈ Ω, laplacian univ G f x = 0) {A : ℝ} (hA : ∀ x ∈ Ω, f x ≤ A) {x₀ : E3}
    (hx₀ : x₀ ∈ Ω) (hmax : f x₀ = A) : ∀ᶠ y in 𝓝 x₀, f y = A := by
  refine maxp_strong hΩ (a := fun x => (G x)⁻¹)
    (b := fun k x => -∑ i, ∑ j, (G x)⁻¹ i j * christoffel univ G k i j x)
    (fun i j x hx => ?_) (fun k x hx => ?_) (fun x hx => (maxp_metric_facts (hG x hx)).1.inv)
    (hf.of_le maxp_two_le) (fun x hx => ?_) hA hx₀ hmax
  · obtain ⟨-, h2, h3⟩ := maxp_metric_facts (hG x hx)
    exact (maxp_inv_continuousAt (fun i j => (h3 i j).continuousAt) h2 i j).continuousWithinAt
  · obtain ⟨-, h2, h3⟩ := maxp_metric_facts (hG x hx)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.neg ?_)
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (maxp_inv_continuousAt (fun i j => (h3 i j).continuousAt) h2 i j).mul
        (maxp_christoffel_continuousAt (hG x hx) k i j)
  · rw [← maxp_laplacian_eq]; exact hL x hx

end StaticUniqueness
