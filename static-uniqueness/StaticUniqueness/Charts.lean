import StaticUniqueness.Conformal
import StaticUniqueness.ChartsAux4

/-!
# Coordinates on a 3-manifold with boundary: smoothness, restriction, conformal metrics
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The conformal metric `φ⁴ γ` on the manifold. -/
def conformalMetric (γ : Metric M) (φ : M → ℝ) (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ p, 0 < φ p) : Metric M where
  inner p := (φ p) ^ 4 • γ.inner p
  symm p v w := by
    change (φ p) ^ 4 * γ.inner p v w = (φ p) ^ 4 * γ.inner p w v
    rw [γ.symm]
  pos p v hv := by
    change 0 < (φ p) ^ 4 * γ.inner p v v
    exact mul_pos (pow_pos (hpos p) 4) (γ.pos p v hv)
  isVonNBounded p := by
    have h4 : (0:ℝ) < (φ p) ^ 2 := pow_pos (hpos p) 2
    refine ((γ.isVonNBounded p).image
      (((φ p) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ 3) p))).subset ?_
    intro v hv
    have hv' : (φ p) ^ 4 * γ.inner p v v < 1 := hv
    refine ⟨(φ p) ^ 2 • v, ?_, ?_⟩
    · change γ.inner p ((φ p) ^ 2 • v) ((φ p) ^ 2 • v) < 1
      rw [map_smul, map_smul]
      change (φ p) ^ 2 * ((φ p) ^ 2 * γ.inner p v v) < 1
      calc _ = (φ p) ^ 4 * γ.inner p v v := by ring
        _ < 1 := hv'
    · change ((φ p) ^ 2)⁻¹ • (φ p) ^ 2 • v = v
      exact inv_smul_smul₀ h4.ne' v
  contMDiff := charts_smul_contMDiff γ (hφ.pow 4)

theorem conformalMetric_inner (γ : Metric M) (φ : M → ℝ) (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ p, 0 < φ p) (p : M) (v w : TangentSpace (𝓡∂ 3) p) :
    (conformalMetric γ φ hφ hpos).inner p v w = (φ p) ^ 4 * γ.inner p v w := rfl

theorem metricIn_conformal (γ : Metric M) (φ : M → ℝ) (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ p, 0 < φ p) (e : OpenPartialHomeomorph M E3) :
    metricIn (conformalMetric γ φ hφ hpos) e = confM (φ ∘ e.symm) (metricIn γ e) := by
  rfl

theorem metricInBdry_conformal (γ : Metric M) (φ : M → ℝ) (hφ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ φ)
    (hpos : ∀ p, 0 < φ p) (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    metricInBdry (conformalMetric γ φ hφ hpos) c
      = confM (φ ∘ (c.extend (𝓡∂ 3)).symm) (metricInBdry γ c) := by
  rfl

theorem smoothMetricAt_metricIn (γ : Metric M) {e : OpenPartialHomeomorph M E3} (he : IsCoord e)
    {x : E3} (hx : x ∈ e.target) : SmoothMetricAt (metricIn γ e) x := by
  refine ⟨fun i j => ?_, ?_⟩
  · exact (charts_pullback_contDiffOn γ (fun x hx => charts_target_eventuallyEq_univ e hx)
      e.open_target.uniqueDiffOn he.smooth_symm i j).contDiffAt (e.open_target.mem_nhds hx)
  · filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact charts_pullback_posDef γ
      (Function.LeftInverse.injective (charts_mfderiv_apply_symm he hy))

theorem contDiffOn_metricInBdry (γ : Metric M) {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => metricInBdry γ c x i j) (c.extend (𝓡∂ 3)).target :=
  charts_pullback_contDiffOn γ (fun _ hx => charts_extend_target_eventuallyEq c hx)
    (charts_extend_target_uniqueDiffOn c) (charts_contMDiffOn_extend_symm hc) i j

theorem posDef_metricInBdry (γ : Metric M) {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target) :
    (metricInBdry γ c x).PosDef := by
  have hs := (c.extend (𝓡∂ 3)).map_target hx
  rw [OpenPartialHomeomorph.extend_source] at hs
  have ht := charts_extend_target_eventuallyEq c hx
  refine charts_pullback_posDef γ (Function.LeftInverse.injective
    (charts_mfderivWithin_injective (g := c.extend (𝓡∂ 3)) (c.extend_target_subset_range hx)
      ((𝓡∂ 3).uniqueDiffOn x (c.extend_target_subset_range hx)) ?_ ?_ ?_))
  · exact ((mdifferentiableWithinAt_congr_set ht).1
      ((charts_contMDiffOn_extend_symm hc x hx).mdifferentiableWithinAt (by simp)))
  · exact (c.contMDiffAt_extend hc hs).mdifferentiableAt (by simp)
  · have : (c.extend (𝓡∂ 3)).target ∈ 𝓝[range (𝓡∂ 3)] x := by
      rw [← nhdsWithin_eq_iff_eventuallyEqSet.2 ht]
      exact self_mem_nhdsWithin
    filter_upwards [this] with y hy using (c.extend (𝓡∂ 3)).right_inv hy

/-- The interior part of a half-space chart is a coordinate system with values in `ℝ³`. -/
theorem exists_interior_coord {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) :
    ∃ e : OpenPartialHomeomorph M E3, IsCoord e ∧ e.source = c.source ∩ (𝓡∂ 3).interior M ∧
      e.target = (c.extend (𝓡∂ 3)).target ∩ {x | 0 < x 0} ∧
      (∀ x ∈ e.target, e.symm x = (c.extend (𝓡∂ 3)).symm x) ∧
      ∀ γ : Metric M, ∀ x ∈ e.target, metricIn γ e x = metricInBdry γ c x := by
  refine ⟨chartsInteriorCoord c hc, ⟨?_, ?_⟩, rfl, rfl, fun _ _ => rfl, fun γ x hx => ?_⟩
  · exact (charts_contMDiffOn_extend hc).mono inter_subset_left
  · exact (charts_contMDiffOn_extend_symm hc).mono inter_subset_left
  · refine charts_pullback_congr γ (c.extend (𝓡∂ 3)).symm ?_
    have h2 : x ∈ interior (range (𝓡∂ 3)) := by
      rw [charts_interior_range]
      exact hx.2
    exact eventuallyEqSet_univ.2 (mem_interior_iff_mem_nhds.1 h2)

theorem exists_coord_at {p : M} (hp : p ∈ (𝓡∂ 3).interior M) :
    ∃ e : OpenPartialHomeomorph M E3, IsCoord e ∧ p ∈ e.source ∧
      e.source ⊆ (𝓡∂ 3).interior M := by
  obtain ⟨e, he, hs, -⟩ := exists_interior_coord
    (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 3) (n := ∞) p)
  exact ⟨e, he, hs ▸ ⟨mem_chart_source _ p, hp⟩, hs ▸ inter_subset_right⟩

theorem IsCoord.restr {e : OpenPartialHomeomorph M E3} (he : IsCoord e) (U : Set M) :
    IsCoord (e.restr U) := by
  refine ⟨he.smooth.mono ?_, he.smooth_symm.mono ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx
    exact hx.1

theorem IsCoord.contDiffOn_comp {e : OpenPartialHomeomorph M E3} (he : IsCoord e) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
  (hf.comp_contMDiffOn he.smooth_symm).contDiffOn

/-- A smooth injective map `Φ : M → ℝ³` pulling back the Euclidean metric to a Riemannian metric is
a coordinate system on the interior, in which the components of the metric are `δᵢⱼ`.
(`M` must be nonempty, since an `OpenPartialHomeomorph M E3` contains a map `ℝ³ → M`.) -/
theorem exists_coord_of_isometry [Nonempty M] (g : Metric M) {Φ : M → E3}
    (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ) (hinj : Function.Injective Φ)
    (hiso : ∀ (p : M) (v w : TangentSpace (𝓡∂ 3) p), g.inner p v w =
      inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3)) :
    ∃ e : OpenPartialHomeomorph M E3, IsCoord e ∧ e.source = (𝓡∂ 3).interior M ∧
      (∀ p, e p = Φ p) ∧ ∀ x ∈ e.target, metricIn g e x = 1 := by
  have himm := charts_mfderiv_injective_of_isometry g hiso
  have he := charts_isCoord_immersionCoord hΦ himm hinj
  exact ⟨chartsImmersionCoord hΦ himm hinj, he, rfl, fun _ => rfl,
    fun x hx => charts_metricIn_of_isometry g hiso he rfl hx⟩

/-- `|∇f|²` does not depend on the coordinate system. -/
theorem gradSq_coord_invariant (γ : Metric M) {e e' : OpenPartialHomeomorph M E3} (he : IsCoord e)
    (he' : IsCoord e') {p : M} (hp : p ∈ e.source) (hp' : p ∈ e'.source) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) :
    gradSq univ (metricIn γ e) (f ∘ e.symm) (e p)
      = gradSq univ (metricIn γ e') (f ∘ e'.symm) (e' p) := by
  obtain ⟨ξ, h1, h2⟩ := charts_gradSq γ he (e.map_source hp) hf (e.left_inv hp)
  obtain ⟨ξ', h1', h2'⟩ := charts_gradSq γ he' (e'.map_source hp') hf (e'.left_inv hp')
  have hξ : ξ = ξ' := charts_dual_unique (γ.inner p) (γ.pos p) fun w =>
    (h1 w).trans (h1' w).symm
  rw [h2, h2', hξ]

theorem dense_interior : Dense ((𝓡∂ 3).interior M) :=
  charts_dense_interior

theorem isPreconnected_interior [ConnectedSpace M] : IsPreconnected ((𝓡∂ 3).interior M) :=
  charts_isPreconnected_of_dense charts_dense_interior charts_exists_nhds_preconnected

end StaticUniqueness
