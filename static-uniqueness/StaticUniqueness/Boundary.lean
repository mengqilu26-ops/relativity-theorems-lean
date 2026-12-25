import StaticUniqueness.Lapse
import StaticUniqueness.LapseCoord

/-!
# The horizon is totally geodesic, and `γ₊`, `γ₋` match along it
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem lapse_range : range (𝓡∂ 3) = {y : E3 | 0 ≤ y 0} :=
  range_modelWithCornersEuclideanHalfSpace 3

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem lapse_isOpen_preimage (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    IsOpen ((𝓡∂ 3).symm ⁻¹' c.target) :=
  c.open_target.preimage (𝓡∂ 3).continuous_symm

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem lapse_extend_target (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    (c.extend (𝓡∂ 3)).target = range (𝓡∂ 3) ∩ (𝓡∂ 3).symm ⁻¹' c.target := by
  rw [c.extend_target, inter_comm]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Smooth functions on `M` are smooth, up to the boundary, in half-space charts. -/
theorem lapse_contDiffOn_bdry {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (f ∘ (c.extend (𝓡∂ 3)).symm) (c.extend (𝓡∂ 3)).target := by
  rw [← contMDiffOn_iff_contDiffOn, c.extend_target']
  exact hf.comp_contMDiffOn (contMDiffOn_extend_symm hc)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem lapse_differentiableWithinAt {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f (c.extend (𝓡∂ 3)).target) {x : E3}
    (hx : x ∈ (c.extend (𝓡∂ 3)).target) : DifferentiableWithinAt ℝ f (range (𝓡∂ 3)) x := by
  refine ((hf x hx).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin ?_
  rw [lapse_extend_target] at hx ⊢
  exact inter_mem_nhdsWithin _ ((lapse_isOpen_preimage c).mem_nhds hx.2)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A function with non-zero differential has non-zero differential in a half-space chart. -/
theorem lapse_fderivWithin_ne {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hd : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f ((c.extend (𝓡∂ 3)).symm x) ≠ 0) :
    fderivWithin ℝ (f ∘ (c.extend (𝓡∂ 3)).symm) (range (𝓡∂ 3)) x ≠ 0 := by
  intro h0
  apply hd
  set p := (c.extend (𝓡∂ 3)).symm x with hp
  have hpc : p ∈ c.source := by
    have := (c.extend (𝓡∂ 3)).map_target hx
    rwa [c.extend_source] at this
  have hpx : c.extend (𝓡∂ 3) p = x := (c.extend (𝓡∂ 3)).right_inv hx
  have h1 : HasFDerivWithinAt (f ∘ (c.extend (𝓡∂ 3)).symm) (0 : E3 →L[ℝ] ℝ) (range (𝓡∂ 3))
      (c.extend (𝓡∂ 3) p) := by
    rw [hpx, ← h0]
    exact (lapse_differentiableWithinAt (lapse_contDiffOn_bdry hc hf) hx).hasFDerivWithinAt
  have h2 : HasMFDerivWithinAt (𝓡∂ 3) 𝓘(ℝ, E3) (c.extend (𝓡∂ 3)) univ p
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (c.extend (𝓡∂ 3)) p) :=
    (((c.contMDiffAt_extend hc hpc).mdifferentiableAt (by simp)).hasMFDerivAt).hasMFDerivWithinAt
  have h3 := HasMFDerivWithinAt.comp p h1.hasMFDerivWithinAt h2
    (fun q _ => mem_range_self _)
  rw [hasMFDerivWithinAt_univ] at h3
  have h4 : f =ᶠ[𝓝 p] (f ∘ (c.extend (𝓡∂ 3)).symm) ∘ (c.extend (𝓡∂ 3)) := by
    filter_upwards [c.open_source.mem_nhds hpc] with q hq
    simp only [Function.comp_apply, c.extend_left_inv hq]
  have h5 := (h3.congr_of_eventuallyEq h4).mfderiv
  exact h5.trans (ContinuousLinearMap.ext fun v => rfl)

/-- A point of a half-space chart with `x⁰ = 0` is a boundary point. -/
theorem lapse_symm_mem_boundary {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hx0 : x 0 = 0) : (c.extend (𝓡∂ 3)).symm x ∈ (𝓡∂ 3).boundary M := by
  have h : (c.extend (𝓡∂ 3)).symm x ∈ (𝓡∂ 3).interior M ∪ (𝓡∂ 3).boundary M := by
    rw [ModelWithCorners.interior_union_boundary_eq_univ]; trivial
  refine h.resolve_left fun hint => ?_
  obtain ⟨e, -, hs, ht, hsymm, -⟩ := exists_interior_coord hc
  have hpc : (c.extend (𝓡∂ 3)).symm x ∈ c.source := by
    have := (c.extend (𝓡∂ 3)).map_target hx
    rwa [c.extend_source] at this
  have hpe : (c.extend (𝓡∂ 3)).symm x ∈ e.source := by rw [hs]; exact ⟨hpc, hint⟩
  have hz := e.map_source hpe
  have h1 := hsymm _ hz
  rw [e.left_inv hpe] at h1
  rw [ht] at hz
  have h2 := (c.extend (𝓡∂ 3)).symm.injOn hx hz.1 h1
  have h3 : 0 < (e ((c.extend (𝓡∂ 3)).symm x)) 0 := hz.2
  rw [← h2, hx0] at h3
  exact lt_irrefl _ h3

namespace StaticVacuumBlackHole

variable (S : StaticVacuumBlackHole M)

theorem lapse_W_zero {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hx0 : x 0 = 0) : S.V ((c.extend (𝓡∂ 3)).symm x) = 0 :=
  S.V_boundary _ (lapse_symm_mem_boundary hc hx hx0)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem lapse_mem_target {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)} {y : E3}
    (hy : y ∈ (𝓡∂ 3).symm ⁻¹' c.target) (hy0 : 0 ≤ y 0) : y ∈ (c.extend (𝓡∂ 3)).target := by
  rw [lapse_extend_target, lapse_range]
  exact ⟨hy0, hy⟩

/-- Tangential derivatives of the lapse vanish along the horizon. -/
theorem lapse_pd_W {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hx0 : x 0 = 0) {k : Fin 3} (hk : k ≠ 0) :
    pd (range (𝓡∂ 3)) k (S.V ∘ (c.extend (𝓡∂ 3)).symm) x = 0 := by
  have hd := lapse_differentiableWithinAt (lapse_contDiffOn_bdry hc S.V_smooth) hx
  rw [lapse_range] at hd ⊢
  refine lapse_pd_tangential (lapse_isOpen_preimage c) ?_ hx0 hd ?_ hk
  · rw [lapse_extend_target] at hx
    exact hx.2
  · exact fun z hz hz0 => S.lapse_W_zero hc (lapse_mem_target hz hz0.ge) hz0

theorem lapse_pd_W_ne {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hx0 : x 0 = 0) : pd (range (𝓡∂ 3)) 0 (S.V ∘ (c.extend (𝓡∂ 3)).symm) x ≠ 0 := by
  intro h0
  refine lapse_fderivWithin_ne hc S.V_smooth hx
    (S.nondegenerate _ (lapse_symm_mem_boundary hc hx hx0)) ?_
  have h1 := S.lapse_pd_W hc hx hx0 (k := 1) (by decide)
  have h2 := S.lapse_pd_W hc hx hx0 (k := 2) (by decide)
  unfold pd at h0 h1 h2
  ext v
  have hv : v = v 0 • bv 0 + v 1 • bv 1 + v 2 • bv 2 := by
    ext i; fin_cases i <;> simp
  rw [hv]
  simp only [map_add, map_smul, h0, h1, h2, smul_zero, add_zero, _root_.zero_apply]

/-- The static equation in the open part of a half-space chart. -/
theorem lapse_static_bdry {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {y : E3} (hy : y ∈ (𝓡∂ 3).symm ⁻¹' c.target)
    (hy0 : 0 < y 0) (i j : Fin 3) :
    (S.V ∘ (c.extend (𝓡∂ 3)).symm) y * ricci (range (𝓡∂ 3)) (metricInBdry S.γ c) i j y
      = hessian (range (𝓡∂ 3)) (metricInBdry S.γ c) (S.V ∘ (c.extend (𝓡∂ 3)).symm) i j y := by
  obtain ⟨e, he, hs, ht, hsymm, hmet⟩ := exists_interior_coord hc
  have hint : e.source ⊆ (𝓡∂ 3).interior M := by rw [hs]; exact inter_subset_right
  have hye : y ∈ e.target := by rw [ht]; exact ⟨lapse_mem_target hy hy0.le, hy0⟩
  have hsub : e.target ⊆ range (𝓡∂ 3) := by
    rw [ht, lapse_extend_target]; exact fun z hz => hz.1.1
  have h1 := S.static e he hint y hye i j
  rw [lapse_ricci_congr e.open_target hsub (hmet S.γ) i j y hye,
    lapse_hessian_congr e.open_target hsub (hmet S.γ)
      (g := S.V ∘ (c.extend (𝓡∂ 3)).symm)
      (fun z hz => by simp only [Function.comp_apply, hsymm z hz]) i j y hye] at h1
  have hV : S.V (e.symm y) ≠ 0 := (S.V_pos _ (hint (e.map_target hye))).ne'
  rw [h1, Function.comp_apply, ← hsymm y hye, ← mul_assoc, mul_inv_cancel₀ hV, one_mul]

/-- The horizon is totally geodesic: `Γ⁰ₐ_b = 0` on `{x⁰ = 0}` for tangential `a, b`. -/
theorem christoffel_horizon_eq_zero {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hx0 : x 0 = 0) {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    christoffel (range (𝓡∂ 3)) (metricInBdry S.γ c) 0 a b x = 0 := by
  have hT := lapse_extend_target c
  refine lapse_christoffel_zero lapse_range (𝓡∂ 3).uniqueDiffOn (lapse_isOpen_preimage c)
    (W := S.V ∘ (c.extend (𝓡∂ 3)).symm) ?_ ?_ ?_ ?_ ?_ ?_ hx0 (S.lapse_pd_W_ne hc hx hx0) ha hb
  · intro i j; rw [← hT]; exact contDiffOn_metricInBdry S.γ hc i j
  · intro y hy; rw [← hT] at hy; exact (posDef_metricInBdry S.γ hc hy).det_pos.ne'
  · rw [← hT]; exact lapse_contDiffOn_bdry hc S.V_smooth
  · exact fun y hy hy0 => S.lapse_W_zero hc (lapse_mem_target hy hy0.ge) hy0
  · exact fun y hy hy0 i j => S.lapse_static_bdry hc hy hy0 i j
  · rw [hT] at hx; exact hx.2

theorem gPlus_eq_gMinus_boundary [ConnectedSpace M] {p : M} (hp : p ∈ (𝓡∂ 3).boundary M) :
    S.gPlus.inner p = S.gMinus.inner p := by
  show ((1 + S.V p) / 2) ^ 4 • S.γ.inner p = ((1 - S.V p) / 2) ^ 4 • S.γ.inner p
  rw [S.V_boundary p hp, add_zero, sub_zero]

/-- `Γ⁰ₐ_b` of `u⁴ γ` along the horizon, for `u = (1 + ε V)/2`. -/
theorem lapse_christoffel_conf {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hx0 : x 0 = 0) {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) (ε : ℝ) {u : E3 → ℝ}
    (hu : ∀ y, u y = 1 / 2 + ε * (S.V ∘ (c.extend (𝓡∂ 3)).symm) y) :
    christoffel (range (𝓡∂ 3)) (confM u (metricInBdry S.γ c)) 0 a b x
      = - ε * (4 * (metricInBdry S.γ c x a b * ∑ l, (metricInBdry S.γ c x)⁻¹ 0 l
          * pd (range (𝓡∂ 3)) l (S.V ∘ (c.extend (𝓡∂ 3)).symm) x)) := by
  have hHx : UniqueDiffWithinAt ℝ (range (𝓡∂ 3)) x :=
    (𝓡∂ 3).uniqueDiffOn x ((lapse_extend_target c ▸ hx).1)
  have hWd := lapse_differentiableWithinAt (lapse_contDiffOn_bdry hc S.V_smooth) hx
  have hW0 : (S.V ∘ (c.extend (𝓡∂ 3)).symm) x = 0 := S.lapse_W_zero hc hx hx0
  have huf : u = fun y => 1 / 2 + ε * (S.V ∘ (c.extend (𝓡∂ 3)).symm) y := funext hu
  have hud : DifferentiableWithinAt ℝ u (range (𝓡∂ 3)) x := by
    rw [huf]; exact (hWd.const_mul ε).const_add _
  have hux : u x = 1 / 2 := by rw [hu, hW0]; ring
  have hpd : ∀ l, pd (range (𝓡∂ 3)) l u x
      = ε * pd (range (𝓡∂ 3)) l (S.V ∘ (c.extend (𝓡∂ 3)).symm) x := by
    intro l
    unfold pd
    rw [huf, fderivWithin_const_add, fderivWithin_const_mul hHx hWd]
    rfl
  rw [christoffel_conformal hHx
    (fun i j => lapse_differentiableWithinAt (contDiffOn_metricInBdry S.γ hc i j) hx)
    (posDef_metricInBdry S.γ hc hx).det_pos.ne'.isUnit hud (by rw [hux]; norm_num),
    S.christoffel_horizon_eq_zero hc hx hx0 ha hb, ite_eq_right ha.symm, ite_eq_right hb.symm, hux]
  simp only [hpd, Fin.sum_univ_three]
  ring

theorem secondFundamentalForm_opposite [ConnectedSpace M]
    {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {x : E3} (hx : x ∈ (c.extend (𝓡∂ 3)).target)
    (hx0 : x 0 = 0) {a b : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0) :
    secondFundamentalForm S.gPlus c a b x = - secondFundamentalForm S.gMinus c a b x := by
  have hW0 : S.V ((c.extend (𝓡∂ 3)).symm x) = 0 := S.lapse_W_zero hc hx hx0
  have hP : metricInBdry S.gPlus c
      = confM ((fun p => (1 + S.V p) / 2) ∘ (c.extend (𝓡∂ 3)).symm) (metricInBdry S.γ c) :=
    metricInBdry_conformal _ _ _ _ _
  have hM : metricInBdry S.gMinus c
      = confM ((fun p => (1 - S.V p) / 2) ∘ (c.extend (𝓡∂ 3)).symm) (metricInBdry S.γ c) :=
    metricInBdry_conformal _ _ _ _ _
  have hx1 : metricInBdry S.gPlus c x = metricInBdry S.gMinus c x := by
    rw [hP, hM]
    simp only [confM, Function.comp_apply, hW0, add_zero, sub_zero]
  unfold secondFundamentalForm
  rw [hx1, ← neg_div]
  congr 1
  rw [hP, hM,
    S.lapse_christoffel_conf hc hx hx0 ha hb (1/2)
      (fun y => by simp only [Function.comp_apply]; ring),
    S.lapse_christoffel_conf hc hx hx0 ha hb (-(1/2))
      (fun y => by simp only [Function.comp_apply]; ring)]
  ring

/-- `u⁴ γ` is scalar flat where `u = 1/2 + ε V > 0`. -/
theorem lapse_scalar_flat {e : OpenPartialHomeomorph M E3} (he : IsCoord e)
    (hes : e.source ⊆ (𝓡∂ 3).interior M) {x : E3} (hx : x ∈ e.target) (ε : ℝ) {u : E3 → ℝ}
    (hu : ∀ y, u y = 1 / 2 + ε * (S.V ∘ e.symm) y) (hpos : 0 < u x) :
    scalarCurv univ (confM u (metricIn S.γ e)) x = 0 := by
  have hV : ContDiffAt ℝ ∞ (S.V ∘ e.symm) x :=
    (he.contDiffOn_comp S.V_smooth).contDiffAt (e.open_target.mem_nhds hx)
  have huf : u = fun y => 1 / 2 + ε * (S.V ∘ e.symm) y := funext hu
  have huc : ContDiffAt ℝ ∞ u x := by
    rw [huf]; exact contDiffAt_const.add (contDiffAt_const.mul hV)
  have hharm := S.harmonic e he hes x hx
  have hL : laplacian univ (metricIn S.γ e) u x = 0 := by
    rw [huf, laplacian_affine hV, hharm, mul_zero]
  have hR : scalarCurv univ (metricIn S.γ e) x = 0 := by
    have h1 : scalarCurv univ (metricIn S.γ e) x
        = (S.V (e.symm x))⁻¹ * laplacian univ (metricIn S.γ e) (S.V ∘ e.symm) x := by
      unfold scalarCurv laplacian
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [S.static e he hes x hx i j]
      ring
    rw [h1, hharm, mul_zero]
  rw [scalarCurv_conformal (smoothMetricAt_metricIn S.γ he hx) huc hpos, hL, hR]
  simp

theorem isScalarFlat_gPlus : IsScalarFlat S.gPlus := by
  intro e he hes x hx
  have hP : metricIn S.gPlus e
      = confM ((fun p => (1 + S.V p) / 2) ∘ e.symm) (metricIn S.γ e) :=
    metricIn_conformal _ _ _ _ _
  rw [hP]
  refine S.lapse_scalar_flat he hes hx (1/2) (fun y => by simp only [Function.comp_apply]; ring) ?_
  have := S.V_nonneg (e.symm x)
  simp only [Function.comp_apply]
  linarith

theorem isScalarFlat_gMinus [ConnectedSpace M] : IsScalarFlat S.gMinus := by
  intro e he hes x hx
  have hP : metricIn S.gMinus e
      = confM ((fun p => (1 - S.V p) / 2) ∘ e.symm) (metricIn S.γ e) :=
    metricIn_conformal _ _ _ _ _
  rw [hP]
  refine S.lapse_scalar_flat he hes hx (-(1/2))
    (fun y => by simp only [Function.comp_apply]; ring) ?_
  have := S.V_lt_one (e.symm x)
  simp only [Function.comp_apply]
  linarith

end StaticVacuumBlackHole

end StaticUniqueness
