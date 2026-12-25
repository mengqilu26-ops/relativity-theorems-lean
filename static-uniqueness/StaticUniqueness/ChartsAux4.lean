import StaticUniqueness.ChartsAux3

/-!
# Auxiliary lemmas for `Charts.lean`: the interior is dense and connected
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Every point has a neighbourhood whose interior part is connected. -/
theorem charts_exists_nhds_preconnected (p : M) :
    ∃ N ∈ 𝓝 p, IsPreconnected (N ∩ (𝓡∂ 3).interior M) := by
  set c := chartAt (EuclideanHalfSpace 3) p with hcdef
  have hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source _ p
  have ht := c.extend_target_mem_nhdsWithin (I := 𝓡∂ 3) hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 ht
  refine ⟨c.source ∩ c.extend (𝓡∂ 3) ⁻¹' Metric.ball (c.extend (𝓡∂ 3) p) r, ?_, ?_⟩
  · refine inter_mem (c.open_source.mem_nhds hp) ?_
    exact (c.continuousAt_extend (I := 𝓡∂ 3) hp).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  · have hsub : ∀ x ∈ Metric.ball (c.extend (𝓡∂ 3) p) r ∩ {x : E3 | 0 < x 0},
        x ∈ (c.extend (𝓡∂ 3)).target := fun x hx => hball ⟨hx.1, interior_subset (by
          rw [charts_interior_range]; exact hx.2)⟩
    have himg : c.source ∩ c.extend (𝓡∂ 3) ⁻¹' Metric.ball (c.extend (𝓡∂ 3) p) r
        ∩ (𝓡∂ 3).interior M = (c.extend (𝓡∂ 3)).symm ''
          (Metric.ball (c.extend (𝓡∂ 3) p) r ∩ {x : E3 | 0 < x 0}) := by
      ext q
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hq3⟩
        exact ⟨c.extend (𝓡∂ 3) q, ⟨hq2, (charts_mem_interior_iff hc hq1).1 hq3⟩,
          c.extend_left_inv hq1⟩
      · rintro ⟨x, hx, rfl⟩
        have hxt := hsub x hx
        have hs := (c.extend (𝓡∂ 3)).map_target hxt
        rw [c.extend_source] at hs
        refine ⟨⟨hs, ?_⟩, (charts_symm_mem_interior hc hxt).2 hx.2⟩
        rw [mem_preimage, (c.extend (𝓡∂ 3)).right_inv hxt]
        exact hx.1
    rw [himg]
    refine IsPreconnected.image ?_ _ ((c.continuousOn_extend_symm (I := 𝓡∂ 3)).mono hsub)
    refine Convex.isPreconnected ((convex_ball _ _).inter ?_)
    rw [← charts_interior_range]
    exact (𝓡∂ 3).convex_range.interior

theorem charts_dense_interior : Dense ((𝓡∂ 3).interior M) := by
  intro p
  set c := chartAt (EuclideanHalfSpace 3) p with hcdef
  have hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source _ p
  have hx : c.extend (𝓡∂ 3) p ∈ closure (interior (range (𝓡∂ 3))) :=
    (𝓡∂ 3).range_subset_closure_interior
      (c.extend_target_subset_range ((c.extend (𝓡∂ 3)).map_source (by rwa [c.extend_source])))
  have hne : (𝓝[interior (range (𝓡∂ 3))] (c.extend (𝓡∂ 3) p)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hx
  have hle : 𝓝[interior (range (𝓡∂ 3))] (c.extend (𝓡∂ 3) p)
      ≤ 𝓝[range (𝓡∂ 3)] (c.extend (𝓡∂ 3) p) := nhdsWithin_mono _ interior_subset
  have hT : Tendsto (c.extend (𝓡∂ 3)).symm (𝓝[interior (range (𝓡∂ 3))] (c.extend (𝓡∂ 3) p))
      (𝓝 p) := by
    refine Tendsto.mono_left ?_ hle
    exact (c.map_extend_symm_nhdsWithin_range (I := 𝓡∂ 3) hp).le
  refine mem_closure_of_tendsto hT ?_
  filter_upwards [hle (c.extend_target_mem_nhdsWithin (I := 𝓡∂ 3) hp), self_mem_nhdsWithin]
    with x hx1 hx2
  rw [charts_interior_range] at hx2
  exact (charts_symm_mem_interior hc hx1).2 hx2

/-- A dense subset which is locally connected at every point of a connected space is
connected. -/
theorem charts_isPreconnected_of_dense {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {S : Set X} (hd : Dense S)
    (hloc : ∀ p : X, ∃ N ∈ 𝓝 p, IsPreconnected (N ∩ S)) : IsPreconnected S := by
  intro u v hu hv huv hSu hSv
  by_contra hne
  have hcov : (univ : Set X) ⊆ closure (S ∩ u) ∪ closure (S ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv, hd.closure_eq]
  obtain ⟨p, -, hpu, hpv⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := X))
    _ _ isClosed_closure isClosed_closure hcov
    (by simpa using hSu.closure) (by simpa using hSv.closure)
  obtain ⟨N, hN, hNS⟩ := hloc p
  obtain ⟨a, haN, haS, hau⟩ := mem_closure_iff_nhds.1 hpu N hN
  obtain ⟨b, hbN, hbS, hbv⟩ := mem_closure_iff_nhds.1 hpv N hN
  obtain ⟨z, ⟨-, hzS⟩, hz⟩ := hNS u v hu hv (inter_subset_right.trans huv)
    ⟨a, ⟨haN, haS⟩, hau⟩ ⟨b, ⟨hbN, hbS⟩, hbv⟩
  exact hne ⟨z, hzS, hz⟩

end StaticUniqueness
