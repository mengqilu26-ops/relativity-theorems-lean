import Birkhoff.Coord
/-! # Manifold tools: the metric and its Ricci tensor in a parametrisation, inverse function
theorem, coordinates on the sphere -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

/-- partial diffeomorphism from the inverse function theorem in vector spaces -/
theorem ManifoldToolsAux.ift_vector {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (h : (fderiv ℝ f x).IsInvertible) {O : Set E}
    (hO : O ∈ 𝓝 x) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞, x ∈ Φ.source ∧ Φ.source ⊆ O ∧ ⇑Φ = f := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨A, hA⟩ := h
  have hx : ContDiffAt ℝ ∞ f x := hf.self_of_nhds
  have hd : HasFDerivAt f (A : E →L[ℝ] F) x := by
    rw [hA]; exact (hx.differentiableAt (by simp)).hasFDerivAt
  let e := hx.toOpenPartialHomeomorph f hd (by simp)
  have he : ⇑e = f := hx.toOpenPartialHomeomorph_coe hd (by simp)
  have hxe : x ∈ e.source := hx.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hinv : ∀ᶠ y in 𝓝 x, (fderiv ℝ f y).IsInvertible := by
    have hc : ContinuousAt (fderiv ℝ f) x :=
      (hx.fderiv_right (m := 0) (by simp)).continuousAt
    have := hc.eventually (by rw [← hA]; exact ContinuousLinearEquiv.nhds A)
    filter_upwards [this] with y hy
    exact hy
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hf.and (hinv.and hO))
  let e' := e.restrOpen U hUo
  have hs : e'.source = e.source ∩ U := rfl
  refine ⟨{ toPartialEquiv := e'.toPartialEquiv, open_source := e'.open_source,
            open_target := e'.open_target, contMDiffOn_toFun := ?_, contMDiffOn_invFun := ?_ },
          ⟨hxe, hxU⟩, fun y hy ↦ (hU y hy.2).2.2, he⟩
  · intro y hy
    have : ContDiffAt ℝ ∞ f y := (hU y hy.2).1
    exact (this.contMDiffAt).contMDiffWithinAt
  · intro z hz
    have hy : e'.symm z ∈ e.source ∩ U := e'.map_target hz
    obtain ⟨B, hB⟩ := (hU _ hy.2).2.1
    have h1 : ContDiffAt ℝ ∞ f (e'.symm z) := (hU _ hy.2).1
    have : ContDiffAt ℝ ∞ e'.symm z := by
      refine e'.contDiffAt_symm (f₀' := B) hz ?_ ?_
      · rw [hB]
        exact (h1.differentiableAt (by simp)).hasFDerivAt
      · exact h1
    exact (this.contMDiffAt).contMDiffWithinAt

section IFT
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- the extended chart as a partial diffeomorphism -/
def ManifoldToolsAux.chartDiffeo (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    (p : M) : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ where
  toPartialEquiv := extChartAt I p
  open_source := isOpen_extChartAt_source p
  open_target := isOpen_extChartAt_target p
  contMDiffOn_toFun := by
    have := contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)
    rwa [← extChartAt_source I] at this
  contMDiffOn_invFun := contMDiffOn_extChartAt_symm p

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ N] in
theorem ManifoldToolsAux.fderiv_written {f : M → N} {p : M} (hf : MDifferentiableAt I J f p) :
    fderiv ℝ (writtenInExtChartAt I J p f) (extChartAt I p p) = mfderiv I J f p := by
  rw [mfderiv, ite_eq_left hf, I.range_eq_univ, fderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [J.Boundaryless] in
theorem ManifoldToolsAux.contDiffAt_written {f : M → N} {p : M}
    (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt I J ∞ f q) :
    ∀ᶠ x in 𝓝 (extChartAt I p p), ContDiffAt ℝ ∞ (writtenInExtChartAt I J p f) x := by
  have hp : ContMDiffAt I J ∞ f p := hf.self_of_nhds
  have h1 : ∀ᶠ q in 𝓝 p, ContMDiffAt I J ∞ f q ∧ f q ∈ (extChartAt J (f p)).source :=
    hf.and (hp.continuousAt.eventually_mem (extChartAt_source_mem_nhds (f p)))
  have h2 : Filter.Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
    have := continuousAt_extChartAt_symm (I := I) p
    rwa [ContinuousAt, extChartAt_to_inv] at this
  filter_upwards [h2.eventually h1, (isOpen_extChartAt_target (I := I) p).mem_nhds
    (mem_extChartAt_target p)] with x hx hxt
  have ha : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm x :=
    (contMDiffOn_extChartAt_symm p x hxt).contMDiffAt
      ((isOpen_extChartAt_target (I := I) p).mem_nhds hxt)
  have hb : ContMDiffAt J 𝓘(ℝ, F) ∞ (extChartAt J (f p)) (f ((extChartAt I p).symm x)) :=
    contMDiffAt_extChartAt' (by simpa using hx.2)
  exact (hb.comp x (hx.1.comp x ha)).contDiffAt

/-- Inverse function theorem on manifolds. -/
theorem isLocalDiffeomorphAt_of_bijective {f : M → N} {p : M} (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt I J ∞ f q)
    (h : Function.Bijective (mfderiv I J f p)) : IsLocalDiffeomorphAt I J ∞ f p := by
  have hp : ContMDiffAt I J ∞ f p := hf.self_of_nhds
  have hmd : MDifferentiableAt I J f p := hp.mdifferentiableAt (by simp)
  have hinv : (fderiv ℝ (writtenInExtChartAt I J p f) (extChartAt I p p)).IsInvertible := by
    rw [ManifoldToolsAux.fderiv_written hmd]
    let A : E →L[ℝ] F := mfderiv I J f p
    let L : E ≃ₗ[ℝ] F := LinearEquiv.ofBijective A.toLinearMap h
    exact ⟨L.toContinuousLinearEquiv, by ext v; rfl⟩
  have h2 : Filter.Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
    have := continuousAt_extChartAt_symm (I := I) p
    rwa [ContinuousAt, extChartAt_to_inv] at this
  have hO := h2.eventually (hp.continuousAt.eventually_mem (extChartAt_source_mem_nhds (I := J) (f p)))
  obtain ⟨Φ, hxΦ, hΦO, hΦ⟩ := ManifoldToolsAux.ift_vector (ManifoldToolsAux.contDiffAt_written hf)
    hinv hO
  refine ⟨((ManifoldToolsAux.chartDiffeo I p).trans Φ).trans
    (ManifoldToolsAux.chartDiffeo J (f p)).symm, ?_, ?_⟩
  · refine ⟨⟨mem_extChartAt_source p, hxΦ⟩, ?_⟩
    show Φ (extChartAt I p p) ∈ (extChartAt J (f p)).target
    rw [hΦ]
    simp [writtenInExtChartAt]
  · intro q hq
    have hq1 : q ∈ (extChartAt I p).source := hq.1.1
    have hq2 : extChartAt I p q ∈ Φ.source := hq.1.2
    show f q = (extChartAt J (f p)).symm (Φ (extChartAt I p q))
    have hq3 : f ((extChartAt I p).symm (extChartAt I p q)) ∈ (extChartAt J (f p)).source :=
      hΦO hq2
    rw [hΦ]
    simp only [writtenInExtChartAt, Function.comp]
    rw [(extChartAt J (f p)).left_inv hq3, (extChartAt I p).left_inv hq1]

/-- Same, with injectivity and equality of dimensions. -/
theorem isLocalDiffeomorphAt_of_injective {f : M → N} {p : M} (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt I J ∞ f q)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : Function.Injective (mfderiv I J f p)) : IsLocalDiffeomorphAt I J ∞ f p := by
  refine isLocalDiffeomorphAt_of_bijective hf ⟨h, ?_⟩
  let A : E →ₗ[ℝ] F := (show E →L[ℝ] F from mfderiv I J f p).toLinearMap
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A) hd).1 h
end IFT

theorem ManifoldToolsAux.contDiffAt_clm {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} {f : D → E →L[ℝ] F} {x : D}
    (h : ∀ u, ContDiffAt ℝ n (fun y ↦ f y u) x) : ContDiffAt ℝ n f x :=
  contDiffWithinAt_clm_apply.2 h

/-- on vector spaces `mfderiv` is `fderiv` -/
theorem ManifoldToolsAux.mfderiv_apply_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x u : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x u : F) = fderiv ℝ f x u := by
  rw [mfderiv_eq_fderiv]; rfl

section Pullback
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem ManifoldToolsAux.contMDiffAt_push {ψ : E → M} {y : E}
    (hψ : ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ ψ y) (u : E) :
    ContMDiffAt 𝓘(ℝ, E) ((𝓡 4).prod 𝓘(ℝ, E4)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' E4 (E := TangentSpace (𝓡 4)) (ψ z) (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ z u)) y := by
  have h0 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) z (u : TangentSpace 𝓘(ℝ, E) z)) y :=
    contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have : IsManifold (𝓡 4) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h1 := ContMDiffAt.contMDiffAt_tangentMap (m := ∞) (n := ∞)
    (X := (Bundle.TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) y (u : TangentSpace 𝓘(ℝ, E) y))) hψ (by simp)
  exact h1.comp y h0

/-- The coordinate expression of `g` in a smooth parametrisation is smooth. -/
theorem LorentzMetric.contDiffAt_pullback (g : LorentzMetric M) {ψ : E → M} {y : E}
    (hψ : ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ ψ y) : ContDiffAt ℝ ∞ (g.pullback ψ) y := by
  refine ManifoldToolsAux.contDiffAt_clm fun u ↦ ManifoldToolsAux.contDiffAt_clm fun v ↦ ?_
  have : ContMDiffAt 𝓘(ℝ, E) ((𝓡 4).prod 𝓘(ℝ, ℝ)) ∞
      (fun z ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (ψ z)
        (g.val (ψ z) (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ z u) (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ z v))) y := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := E4) (F₂ := E4)
    · exact ContMDiffAt.comp y g.contMDiff.contMDiffAt hψ
    · exact ManifoldToolsAux.contMDiffAt_push hψ u
    · exact ManifoldToolsAux.contMDiffAt_push hψ v
  simp only [Bundle.contMDiffAt_totalSpace] at this
  exact this.2.contDiffAt

omit [FiniteDimensional ℝ E] in
theorem ManifoldToolsAux.pullback_symm (g : LorentzMetric M) (ψ : E → M) (y u v : E) :
    g.pullback ψ y u v = g.pullback ψ y v u := by
  rw [g.pullback_apply, g.pullback_apply]; exact (g.isLorentzForm _).symm _ _

/-- invertibility of the pulled back metric -/
theorem ManifoldToolsAux.pullback_isInvertible (g : LorentzMetric M) {ψ : E → M} {y : E}
    (h : Function.Bijective (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y)) : (g.pullback ψ y).IsInvertible := by
  refine isInvertible_of_nondegenerate fun u hu ↦ ?_
  refine h.1 (Eq.trans ?_ (ContinuousLinearMap.map_zero _).symm)
  refine @IsLorentzForm.nondegenerate E4 _ _ _ (g.val (ψ y)) (g.isLorentzForm (ψ y)) _ fun w ↦ ?_
  obtain ⟨v, rfl⟩ := h.2 w
  exact hu v

theorem ManifoldToolsAux.mfderiv_extChartAt_symm_self (p : M) :
    mfderiv 𝓘(ℝ, E4) (𝓡 4) (extChartAt (𝓡 4) p).symm (extChartAt (𝓡 4) p p) =
      ContinuousLinearMap.id ℝ E4 := by
  have : IsManifold (𝓡 4) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 4) (x := p)
  rwa [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h

omit [FiniteDimensional ℝ E] in
theorem ManifoldToolsAux.pullback_eventuallyEq (g : LorentzMetric M) {ψ : E → M} {y : E}
    (hψ : ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ ψ y) :
    g.pullback ψ =ᶠ[𝓝 y] fun z ↦
      (g.pullback (extChartAt (𝓡 4) (ψ y)).symm ((extChartAt (𝓡 4) (ψ y) ∘ ψ) z)).bilinearComp
        (fderiv ℝ (extChartAt (𝓡 4) (ψ y) ∘ ψ) z) (fderiv ℝ (extChartAt (𝓡 4) (ψ y) ∘ ψ) z) := by
  have hM : IsManifold (𝓡 4) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h1 : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E) (𝓡 4) 1 ψ z :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hψ.of_le (n := ∞) (m := 1) (by simp))
  have h2 : ∀ᶠ z in 𝓝 y, ψ z ∈ (extChartAt (𝓡 4) (ψ y)).source :=
    hψ.continuousAt.eventually_mem (extChartAt_source_mem_nhds (ψ y))
  filter_upwards [h1.eventually_nhds, h2.eventually_nhds] with z hz1 hz2
  have hz1' := hz1.self_of_nhds
  have hz2' := hz2.self_of_nhds
  set φ := extChartAt (𝓡 4) (ψ y) with hφ
  have hmψ : MDifferentiableAt 𝓘(ℝ, E) (𝓡 4) ψ z := hz1'.mdifferentiableAt (by simp)
  have hmφ : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E4) φ (ψ z) :=
    (contMDiffAt_extChartAt' (n := 1) (by simpa [hφ] using hz2')).mdifferentiableAt (by simp)
  have ht : φ (ψ z) ∈ φ.target := φ.map_source hz2'
  have hms : MDifferentiableAt 𝓘(ℝ, E4) (𝓡 4) φ.symm ((φ ∘ ψ) z) :=
    ((contMDiffOn_extChartAt_symm (n := 1) (ψ y) _ ht).contMDiffAt
      ((isOpen_extChartAt_target (ψ y)).mem_nhds ht)).mdifferentiableAt (by simp)
  have he : ψ =ᶠ[𝓝 z] φ.symm ∘ (φ ∘ ψ) := by
    filter_upwards [hz2] with w hw
    exact (φ.left_inv hw).symm
  have hd (u : E) : mfderiv 𝓘(ℝ, E) (𝓡 4) ψ z u =
      mfderiv 𝓘(ℝ, E4) (𝓡 4) φ.symm ((φ ∘ ψ) z) (fderiv ℝ (φ ∘ ψ) z u) := by
    rw [← ManifoldToolsAux.mfderiv_apply_eq]
    refine Eq.trans ?_ (mfderiv_comp_apply z hms (hmφ.comp z hmψ) u)
    rw [he.mfderiv_eq]
    rfl
  ext u v
  rw [g.pullback_apply, hd, hd]
  show _ = g.pullback φ.symm ((φ ∘ ψ) z) (fderiv ℝ (φ ∘ ψ) z u) (fderiv ℝ (φ ∘ ψ) z v)
  rw [g.pullback_apply]
  have hz : φ.symm ((φ ∘ ψ) z) = ψ z := φ.left_inv hz2'
  rw [hz]

/-- The Ricci tensor of `g` can be computed in every smooth local parametrisation of `M`. -/
theorem LorentzMetric.ricci_pullback (g : LorentzMetric M) {ψ : E → M} {y : E}
    (hψ : ContMDiffAt 𝓘(ℝ, E) (𝓡 4) ∞ ψ y)
    (hψ' : Function.Bijective (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y)) (u v : E) :
    ricci (g.pullback ψ) y u v =
      g.ricciTensor (ψ y) (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y u) (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y v) := by
  have hM : IsManifold (𝓡 4) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [ricci_congr (ManifoldToolsAux.pullback_eventuallyEq g hψ)]
  set φ := extChartAt (𝓡 4) (ψ y) with hφ
  have hs : ContMDiffAt 𝓘(ℝ, E4) (𝓡 4) ∞ φ.symm (φ (ψ y)) :=
    (contMDiffOn_extChartAt_symm (ψ y) _ (mem_extChartAt_target (ψ y))).contMDiffAt
      ((isOpen_extChartAt_target (ψ y)).mem_nhds (mem_extChartAt_target (ψ y)))
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ φ (ψ y) := contMDiffAt_extChartAt
  have hθ : ContDiffAt ℝ ∞ (φ ∘ ψ) y := (hc.comp y hψ).contDiffAt
  have hd : fderiv ℝ (φ ∘ ψ) y = mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y := by
    ext1 w
    rw [← ManifoldToolsAux.mfderiv_apply_eq]
    refine (mfderiv_comp_apply y (hc.mdifferentiableAt (by simp))
      (hψ.mdifferentiableAt (by simp)) w).trans ?_
    rw [hφ, mfderiv_extChartAt_self]
    rfl
  rw [ricci_comp (ψ := φ ∘ ψ) (g.contDiffAt_pullback hs)
    (Filter.Eventually.of_forall fun z a b ↦ ManifoldToolsAux.pullback_symm g _ z a b) ?_ hθ ?_ u v, hd]
  · rfl
  · refine ManifoldToolsAux.pullback_isInvertible g ?_
    have := ManifoldToolsAux.mfderiv_extChartAt_symm_self (ψ y)
    rw [Function.comp_apply, hφ, this]
    exact Function.bijective_id
  · rw [hd]
    let A : E →L[ℝ] E4 := mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y
    let L : E ≃ₗ[ℝ] E4 := LinearEquiv.ofBijective A.toLinearMap hψ'
    exact ⟨L.toContinuousLinearEquiv, by ext v; rfl⟩
end Pullback

theorem ManifoldToolsAux.fact_finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

/-- `dι n` is injective with image the orthogonal complement of `n`. -/
theorem dι_injective (n : S2) : Function.Injective (dι n) :=
  have := ManifoldToolsAux.fact_finrank_E3
  injective_mvfderiv_subtypeVal_sphere n

theorem ManifoldToolsAux.range_dι (n : S2) : (dι n).range = (Submodule.span ℝ {(n : E3)})ᗮ :=
  have := ManifoldToolsAux.fact_finrank_E3
  range_mvfderiv_subtypeVal n

theorem inner_dι (n : S2) (w : EuclideanSpace ℝ (Fin 2)) : ⟪(n : E3), dι n w⟫ = 0 := by
  have h : dι n w ∈ (dι n).range := ⟨w, rfl⟩
  rw [ManifoldToolsAux.range_dι] at h
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

theorem exists_dι_eq (n : S2) {y : E3} (hy : ⟪(n : E3), y⟫ = 0) : ∃ w, dι n w = y := by
  have h : y ∈ (dι n).range := by
    rw [ManifoldToolsAux.range_dι]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hy
  exact h

theorem ManifoldToolsAux.exists_frame (e : S2) : ∃ a b : E3, ⟪a, a⟫ = 1 ∧ ⟪b, b⟫ = 1 ∧
    ⟪(e : E3), (e : E3)⟫ = 1 ∧ ⟪a, b⟫ = 0 ∧ ⟪a, (e : E3)⟫ = 0 ∧ ⟪b, (e : E3)⟫ = 0 := by
  have := ManifoldToolsAux.fact_finrank_E3
  let B := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 (ne_zero_of_mem_unit_sphere e)
  have h := B.orthonormal
  have hn (i : Fin 2) : ⟪(B i : E3), (B i : E3)⟫ = 1 := by
    have := h.1 i
    rw [real_inner_self_eq_norm_sq]
    have h2 : ‖(B i : E3)‖ = 1 := this
    rw [h2]; norm_num
  have he (i : Fin 2) : ⟪(B i : E3), (e : E3)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.1 (B i).2
  refine ⟨B 0, B 1, hn 0, hn 1, ?_, ?_, he 0, he 1⟩
  · rw [real_inner_self_eq_norm_sq]; simp
  · exact h.2 (by decide : (0 : Fin 2) ≠ 1)

/-- Conformal (stereographic) coordinates on the sphere centred at an arbitrary point `e`. -/
theorem exists_sphere_param (e : S2) : ∃ σ : ℝ × ℝ → S2, σ 0 = e ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ ∧
    ∀ y a b : ℝ × ℝ, ⟪dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y a),
        dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y b)⟫ =
      4 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 * (a.1 * b.1 + a.2 * b.2) := by
  have := ManifoldToolsAux.fact_finrank_E3
  obtain ⟨a₁, a₂, h11, h22, h33, h12, h13, h23⟩ := ManifoldToolsAux.exists_frame e
  have h21 : ⟪a₂, a₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪(e : E3), a₁⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪(e : E3), a₂⟫ = 0 := by rw [real_inner_comm]; exact h23
  have hpos (y : ℝ × ℝ) : 1 + y.1 ^ 2 + y.2 ^ 2 ≠ 0 := by positivity
  let q : ℝ × ℝ → ℝ := fun y ↦ (1 + y.1 ^ 2 + y.2 ^ 2)⁻¹
  let s : ℝ × ℝ → E3 := fun y ↦ (2 * y.1 * q y) • a₁ + (2 * y.2 * q y) • a₂ +
    ((1 - y.1 ^ 2 - y.2 ^ 2) * q y) • (e : E3)
  have hq : ContDiff ℝ ∞ q := ContDiff.inv (by fun_prop) hpos
  have hs : ContDiff ℝ ∞ s := by fun_prop
  have hinner (c₁ c₂ c₃ d₁ d₂ d₃ : ℝ) :
      ⟪c₁ • a₁ + c₂ • a₂ + c₃ • (e : E3), d₁ • a₁ + d₂ • a₂ + d₃ • (e : E3)⟫ =
        c₁ * d₁ + c₂ * d₂ + c₃ * d₃ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h11, h22, h33, h12, h13, h23, h21, h31, h32]
    ring
  have hmem (y : ℝ × ℝ) : s y ∈ Metric.sphere (0 : E3) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, hinner]
    have := hpos y
    simp only [q]
    field_simp
    ring
  let σ : ℝ × ℝ → S2 := Set.codRestrict s _ hmem
  have hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ := hs.contMDiff.codRestrict_sphere hmem
  refine ⟨σ, ?_, hσ, ?_⟩
  · apply Subtype.ext
    show s 0 = e
    simp [s, q]
  · intro y a b
    have hdq : HasFDerivAt q (-(q y) ^ 2 • ((2 * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) y := by
      have h1 : HasFDerivAt (fun y : ℝ × ℝ ↦ 1 + y.1 ^ 2 + y.2 ^ 2)
          ((2 * y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) y := by
        have := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).pow 2).const_add 1 |>.add
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).pow 2)
        convert this using 1
        simp
      have := (hasDerivAt_inv (hpos y)).comp_hasFDerivAt y h1
      have h2 : (-(q y) ^ 2 : ℝ) = -((1 + y.1 ^ 2 + y.2 ^ 2) ^ 2)⁻¹ := by simp [q]
      rw [h2]
      exact this
    have hds (c : ℝ × ℝ) : fderiv ℝ s y c =
        (2 * c.1 * q y - 2 * y.1 * (q y ^ 2 * (2 * y.1 * c.1 + 2 * y.2 * c.2))) • a₁ +
        (2 * c.2 * q y - 2 * y.2 * (q y ^ 2 * (2 * y.1 * c.1 + 2 * y.2 * c.2))) • a₂ +
        ((-2 * y.1 * c.1 - 2 * y.2 * c.2) * q y -
          (1 - y.1 ^ 2 - y.2 ^ 2) * (q y ^ 2 * (2 * y.1 * c.1 + 2 * y.2 * c.2))) • (e : E3) := by
      have hf : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
        hasFDerivAt_fst
      have hg : HasFDerivAt (fun y : ℝ × ℝ ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
        hasFDerivAt_snd
      have h1 := (((hf.const_mul 2).mul hdq).smul_const a₁).add
        (((hg.const_mul 2).mul hdq).smul_const a₂) |>.add
        (((((hf.pow 2).const_sub 1).sub (hg.pow 2)).mul hdq).smul_const (e : E3))
      have h2 : HasFDerivAt s _ y := h1
      rw [h2.fderiv]
      simp
      congr 1
      · congr 1
        · congr 1
          ring
        · congr 1
          ring
      · congr 1
        ring
    have hcomp (c : ℝ × ℝ) : dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y c) = fderiv ℝ s y c := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y := (hσ y).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (σ y) :=
        (contMDiff_coe_sphere (m := ∞) (σ y)).mdifferentiableAt (by simp)
      have h3 := mfderiv_comp_apply y h2 h1 c
      have h4 : (Subtype.val : S2 → E3) ∘ σ = s := rfl
      rw [h4, mfderiv_eq_fderiv] at h3
      exact h3.symm
    rw [hcomp, hcomp, hds, hds, hinner]
    have := hpos y
    simp only [q]
    field_simp
    ring

end Birkhoff
