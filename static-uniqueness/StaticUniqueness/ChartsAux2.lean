import StaticUniqueness.ChartsAux1

/-!
# Auxiliary lemmas for `Charts.lean`: half-space charts and interior points
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem charts_target_eventuallyEq_univ (e : OpenPartialHomeomorph M E3) {x : E3}
    (hx : x ∈ e.target) : e.target =ᶠ[𝓝 x] (univ : Set E3) :=
  eventuallyEqSet_univ.2 (e.open_target.mem_nhds hx)

theorem charts_mfderiv_apply_symm {e : OpenPartialHomeomorph M E3} (he : IsCoord e)
    {x : E3} (hx : x ∈ e.target) (v : E3) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) e (e.symm x)
      (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) e.symm univ x v) = v := by
  refine charts_mfderivWithin_injective (mem_univ x) uniqueDiffWithinAt_univ ?_ ?_ ?_ v
  · exact ((he.smooth_symm.contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt
  · exact (he.smooth.contMDiffAt (e.open_source.mem_nhds (e.map_target hx))).mdifferentiableAt
      (by simp)
  · rw [nhdsWithin_univ]
    exact e.eventually_right_inverse hx

theorem charts_extend_target_uniqueDiffOn (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    UniqueDiffOn ℝ (c.extend (𝓡∂ 3)).target := by
  rw [OpenPartialHomeomorph.extend_target]
  exact (𝓡∂ 3).uniqueDiffOn_preimage c.open_target

theorem charts_extend_target_eventuallyEq (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target) :
    (c.extend (𝓡∂ 3)).target =ᶠ[𝓝 x] range (𝓡∂ 3) := by
  have h := (c.extend (𝓡∂ 3)).map_target hx
  rw [OpenPartialHomeomorph.extend_source] at h
  have h2 := c.extend_target_eventuallyEqSet (I := 𝓡∂ 3) h
  rwa [(c.extend (𝓡∂ 3)).right_inv hx] at h2

theorem charts_contMDiffOn_extend_symm {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) :
    ContMDiffOn 𝓘(ℝ, E3) (𝓡∂ 3) ∞ (c.extend (𝓡∂ 3)).symm (c.extend (𝓡∂ 3)).target := by
  have h := contMDiffOn_extend_symm hc
  rwa [← c.extend_target'] at h

theorem charts_contMDiffOn_extend {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, E3) ∞ (c.extend (𝓡∂ 3)) c.source :=
  c.contMDiffOn_extend hc

theorem charts_interior_range : interior (range (𝓡∂ 3)) = {x : E3 | 0 < x 0} :=
  interior_range_modelWithCornersEuclideanHalfSpace 3

theorem charts_interior_invariant {c c' : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) (hc' : c' ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M)
    {p : M} (hp : p ∈ c.source) (hp' : p ∈ c'.source)
    (h : c.extend (𝓡∂ 3) p ∈ interior (range (𝓡∂ 3))) :
    c'.extend (𝓡∂ 3) p ∈ interior (range (𝓡∂ 3)) := by
  let φ := (𝓡∂ 3).extendCoordChange c c'
  have hφ : ContDiffOn ℝ ∞ φ φ.source := ModelWithCorners.contDiffOn_extendCoordChange hc hc'
  have hpe : p ∈ (c.extend (𝓡∂ 3)).source := by rwa [c.extend_source]
  have hpe' : p ∈ (c'.extend (𝓡∂ 3)).source := by rwa [c'.extend_source]
  have hx : c.extend (𝓡∂ 3) p ∈ φ.source := by
    refine ⟨(c.extend (𝓡∂ 3)).map_source hpe, ?_⟩
    change (c.extend (𝓡∂ 3)).symm (c.extend (𝓡∂ 3) p) ∈ (c'.extend (𝓡∂ 3)).source
    rwa [(c.extend (𝓡∂ 3)).left_inv hpe]
  have hφx : φ.source ∈ 𝓝 (c.extend (𝓡∂ 3) p) := by
    have h1 : (c.extend (𝓡∂ 3)).target ∈ 𝓝 (c.extend (𝓡∂ 3) p) := by
      rw [← mem_interior_iff_mem_nhds]
      exact c.mem_interior_extend_target (c.map_source hp) h
    simp_rw [φ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, Filter.inter_mem_iff, h1, true_and, c'.extend_source]
    exact c.extend_preimage_mem_nhds hp <| c'.open_source.mem_nhds hp'
  have hsurj : Function.Surjective (fderiv ℝ φ (c.extend (𝓡∂ 3) p)) := by
    rw [← fderivWithin_of_mem_nhds hφx]
    exact (ModelWithCorners.isInvertible_fderivWithin_extendCoordChange (n := ∞) (by simp)
      hc hc' hx).surjective
  have hφp : c'.extend (𝓡∂ 3) p = φ (c.extend (𝓡∂ 3) p) := by
    change _ = c'.extend (𝓡∂ 3) ((c.extend (𝓡∂ 3)).symm (c.extend (𝓡∂ 3) p))
    rw [(c.extend (𝓡∂ 3)).left_inv hpe]
  rw [hφp]
  exact ((hφ.differentiableOn (by simp)).differentiableAt
    hφx).mem_interior_convex_of_surjective_fderiv hφx (𝓡∂ 3).convex_range (𝓡∂ 3).isClosed_range
    (𝓡∂ 3).nonempty_interior
    (φ.mapsTo.mono_right <| by
      simp [φ, ModelWithCorners.extendCoordChange, inter_assoc]) hsurj

theorem charts_mem_interior_iff {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {p : M} (hp : p ∈ c.source) :
    p ∈ (𝓡∂ 3).interior M ↔ 0 < (c.extend (𝓡∂ 3) p) 0 := by
  have h0 : 0 < (c.extend (𝓡∂ 3) p) 0 ↔ c.extend (𝓡∂ 3) p ∈ interior (range (𝓡∂ 3)) := by
    rw [charts_interior_range]; rfl
  rw [h0]
  have hc' : chartAt (EuclideanHalfSpace 3) p ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M :=
    IsManifold.chart_mem_maximalAtlas p
  exact ⟨fun h => charts_interior_invariant hc' hc (mem_chart_source _ p) hp h,
    fun h => charts_interior_invariant hc hc' hp (mem_chart_source _ p) h⟩

theorem charts_symm_mem_interior {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target) :
    (c.extend (𝓡∂ 3)).symm x ∈ (𝓡∂ 3).interior M ↔ 0 < x 0 := by
  have hs := (c.extend (𝓡∂ 3)).map_target hx
  rw [OpenPartialHomeomorph.extend_source] at hs
  rw [charts_mem_interior_iff hc hs, (c.extend (𝓡∂ 3)).right_inv hx]

theorem charts_isOpen_pos : IsOpen {x : E3 | 0 < x 0} :=
  isOpen_lt continuous_const (by fun_prop)

theorem charts_isOpen_interior : IsOpen ((𝓡∂ 3).interior M) :=
  (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)

/-- The interior part of a half-space chart, as a chart with values in `ℝ³`. -/
def chartsInteriorCoord (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) : OpenPartialHomeomorph M E3 where
  toFun := c.extend (𝓡∂ 3)
  invFun := (c.extend (𝓡∂ 3)).symm
  source := c.source ∩ (𝓡∂ 3).interior M
  target := (c.extend (𝓡∂ 3)).target ∩ {x | 0 < x 0}
  map_source' p hp := ⟨(c.extend (𝓡∂ 3)).map_source (by simpa using hp.1),
    (charts_mem_interior_iff hc hp.1).1 hp.2⟩
  map_target' x hx := ⟨by simpa using (c.extend (𝓡∂ 3)).map_target hx.1,
    (charts_symm_mem_interior hc hx.1).2 hx.2⟩
  left_inv' p hp := (c.extend (𝓡∂ 3)).left_inv (by simpa using hp.1)
  right_inv' x hx := (c.extend (𝓡∂ 3)).right_inv hx.1
  open_source := c.open_source.inter charts_isOpen_interior
  open_target := by
    have : (c.extend (𝓡∂ 3)).target ∩ {x : E3 | 0 < x 0}
        = (𝓡∂ 3).symm ⁻¹' c.target ∩ {x : E3 | 0 < x 0} := by
      rw [c.extend_target, inter_assoc]
      congr 1
      refine inter_eq_right.2 ?_
      rw [← charts_interior_range]
      exact interior_subset
    rw [this]
    exact (c.open_target.preimage (𝓡∂ 3).continuous_symm).inter charts_isOpen_pos
  continuousOn_toFun := by
    have := c.continuousOn_extend (I := 𝓡∂ 3)
    rw [c.extend_source] at this
    exact this.mono inter_subset_left
  continuousOn_invFun := (c.continuousOn_extend_symm (I := 𝓡∂ 3)).mono inter_subset_left

end StaticUniqueness
