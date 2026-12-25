import KerrCauchyHorizon.Defs

/-! # Lorentzian metrics on open subsets of ℝ⁴ and isometric embeddings between them -/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

open TopologicalSpace (Opens)

private theorem opens_source {U : Opens E4} (x₀ x : U) : x ∈ (chartAt E4 x₀).source := by
  simp [TopologicalSpace.Opens.chartAt_eq]

private theorem extChart_opens {U : Opens E4} (x₀ x : U) : extChartAt (𝓡 4) x₀ x = (x : E4) := by
  simp [TopologicalSpace.Opens.chartAt_eq, extChartAt]

private theorem extChart_symm_opens {U : Opens E4} (x₀ : U) {p : E4} (hp : p ∈ U) :
    (((extChartAt (𝓡 4) x₀).symm p : U) : E4) = p := by
  have h := (extChartAt (𝓡 4) x₀).left_inv
    (show (⟨p, hp⟩ : U) ∈ (extChartAt (𝓡 4) x₀).source by
      rw [extChartAt_source]; exact opens_source _ _)
  rw [extChart_opens] at h
  exact congrArg Subtype.val h

/-- coordinate changes between the charts of an open subset of `ℝ⁴` have derivative `1`. -/
private theorem coordChange_opens {U : Opens E4} (x₀ x₁ x : U) :
    (tangentBundleCore (𝓡 4) U).coordChange (achart E4 x₀) (achart E4 x₁) x = (1 : E4 →L[ℝ] E4) := by
  rw [tangentBundleCore_coordChange_achart, extChart_opens]
  have hr : range (𝓡 4) = univ := by simp
  rw [hr, fderivWithin_univ]
  have : (extChartAt (𝓡 4) x₁ ∘ (extChartAt (𝓡 4) x₀).symm) =ᶠ[𝓝 (x : E4)] id := by
    filter_upwards [U.isOpen.mem_nhds x.2] with p hp
    simp only [Function.comp_apply, extChart_opens, extChart_symm_opens x₀ hp, id]
  rw [this.fderiv_eq]
  exact fderiv_id

private theorem trivMap_opens {U : Opens E4} (x₀ x : U) :
    (trivializationAt E4 (TangentSpace (𝓡 4)) x₀).continuousLinearMapAt ℝ x = (1 : E4 →L[ℝ] E4) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (opens_source x₀ x)]
  exact coordChange_opens _ _ _

private theorem trivSymm_opens {U : Opens E4} (x₀ x : U) :
    (trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL ℝ x = (1 : E4 →L[ℝ] E4) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (opens_source x₀ x)]
  exact coordChange_opens _ _ _

private theorem mem_baseSet_opens {U : Opens E4} (x₀ x : U) :
    x ∈ (trivializationAt E4 (TangentSpace (𝓡 4)) x₀).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet]
  exact opens_source x₀ x

private theorem trivSymm_opens_apply {U : Opens E4} (x₀ x : U) (v : E4) :
    ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symm x v : E4) = v :=
  ((trivializationAt E4 (TangentSpace (𝓡 4)) x₀).symmL_apply (R := ℝ)
    (mem_baseSet_opens x₀ x) v).symm.trans
    (congrArg (fun L : E4 →L[ℝ] E4 ↦ L v) (trivSymm_opens x₀ x))

/-- The trivialization of the bundle of bilinear forms over an open subset of `ℝ⁴` is the
identity. -/
private theorem triv_form {U : Opens E4} (x₀ x : U)
    (B : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) :
    ((trivializationAt (E4 →L[ℝ] E4 →L[ℝ] ℝ)
      (fun x : U ↦ TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ) x₀) ⟨x, B⟩).2
      = (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) := by
  rw [hom_trivializationAt_apply]
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  refine (inCoordinates_apply_eq₂ (E₃ := fun _ : U ↦ ℝ) (mem_baseSet_opens x₀ x)
    (mem_baseSet_opens x₀ x) (by simp)).trans ?_
  rw [trivSymm_opens_apply x₀ x v, trivSymm_opens_apply x₀ x w]
  simp
  rfl

private theorem nondeg_of_lorentz {B : Form} (hB : IsLorentzForm B) {v : E4}
    (h : ∀ w, B v w = 0) : v = 0 := by
  obtain ⟨_, e, he⟩ := hB
  apply e.repr.map_eq_zero_iff.mp
  ext j
  have h1 := h (e j)
  rw [← e.sum_repr v] at h1
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    he, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  have h2 : etaSign j ≠ 0 := by fin_cases j <;> simp [etaSign]
  simpa using (mul_eq_zero.mp h1).resolve_right h2

/-- The manifold derivative of a map between open subsets of `ℝ⁴` is the usual derivative. -/
private theorem mfderiv_opens {U V : Opens E4} (φ : E4 → E4) (hmaps : ∀ p ∈ U, φ p ∈ V) (x : U)
    (hd : MDifferentiableAt (𝓡 4) (𝓡 4) (fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V)) x) (v : E4) :
    (mfderiv (𝓡 4) (𝓡 4) (fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V)) x : E4 →L[ℝ] E4) v
      = fderiv ℝ φ x v := by
  have key : fderivWithin ℝ (writtenInExtChartAt (𝓡 4) (𝓡 4) x
      (fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V))) (range (𝓡 4)) (extChartAt (𝓡 4) x x)
      = fderiv ℝ φ x := by
    have hr : range (𝓡 4) = univ := by simp
    rw [hr, fderivWithin_univ, extChart_opens]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [U.isOpen.mem_nhds x.2] with p hp
    simp only [writtenInExtChartAt, Function.comp_apply, extChart_opens, extChart_symm_opens x hp]
  rw [mfderiv, ite_eq_left hd, ← key]
  rfl

private theorem toField_mk {k : ℕ∞ω} {U : Opens E4} (g : LorentzMetric k U) (x : U) :
    g.toField x = g.form x :=
  dite_eq_left x.2

/-- A `C^k` field of Lorentzian forms on an open subset of `ℝ⁴` defines a `C^k` Lorentzian metric on
that open subset, considered as a manifold. -/
def LorentzMetric.ofField {k : ℕ∞ω} (U : Opens E4) (G : E4 → Form)
    (hL : ∀ p ∈ U, IsLorentzForm (G p)) (hG : ContDiffOn ℝ k G U) : LorentzMetric k U where
  form x := G x
  lorentz x := hL x x.2
  contMDiff := by
    intro x
    refine (contMDiffAt_section x).mpr ?_
    have h : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) k (fun y : U ↦ G y) x :=
      contMDiffAt_subtype_iff.mpr
        (hG.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ triv_form x y (G y))

theorem LorentzMetric.ofField_toField {k : ℕ∞ω} (U : Opens E4) (G : E4 → Form)
    (hL : ∀ p ∈ U, IsLorentzForm (G p)) (hG : ContDiffOn ℝ k G U) {p : E4} (hp : p ∈ U) :
    (LorentzMetric.ofField U G hL hG).toField p = G p :=
  toField_mk (LorentzMetric.ofField U G hL hG) ⟨p, hp⟩

theorem LorentzMetric.isLorentzForm_toField {k : ℕ∞ω} {U : Opens E4} (g : LorentzMetric k U)
    {p : E4} (hp : p ∈ U) : IsLorentzForm (g.toField p) := by
  rw [toField_mk g ⟨p, hp⟩]
  exact g.lorentz ⟨p, hp⟩

theorem LorentzMetric.contDiffOn_toField {k : ℕ∞ω} {U : Opens E4} (g : LorentzMetric k U) :
    ContDiffOn ℝ k g.toField U := by
  intro p hp
  have h := (contMDiffAt_section (⟨p, hp⟩ : U)).mp (g.contMDiff ⟨p, hp⟩)
  have h' : ContMDiffAt (𝓡 4) 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ) k (fun y : U ↦ g.toField y) ⟨p, hp⟩ :=
    h.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (toField_mk g y).trans (triv_form _ y (g.form y)).symm)
  exact (contMDiffAt_subtype_iff.mp h').contDiffAt.contDiffWithinAt

/-- A smooth injective map between open subsets of `ℝ⁴` that pulls the metric back correctly is an
isometric embedding. -/
theorem isIsometricEmbedding_of_field {k k' : ℕ∞ω} {U V : Opens E4} (g : LorentzMetric k U)
    (g' : LorentzMetric k' V) (φ : E4 → E4) (hφ : ContDiffOn ℝ ∞ φ U)
    (hmaps : ∀ p ∈ U, φ p ∈ V) (hinj : InjOn φ U)
    (hiso : ∀ p ∈ U, ∀ v w, g'.toField (φ p) (fderiv ℝ φ p v) (fderiv ℝ φ p w) = g.toField p v w) :
    IsIsometricEmbedding g g' (fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V)) := by
  have hsm : ContMDiff (𝓡 4) (𝓡 4) ∞ (fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V)) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro x
    exact contMDiffAt_subtype_iff.mpr (hφ.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt
  have hopen : IsOpenMap (fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V)) := by
    refine IsOpenMap.of_nhds_le fun x S hS ↦ ?_
    have hinj' : Function.Injective (fderiv ℝ φ x) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      refine nondeg_of_lorentz (g.isLorentzForm_toField x.2) fun w ↦ ?_
      rw [← hiso x x.2 v w, hv]
      simp
    have hsurj : (fderiv ℝ φ x).range = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj')
    have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ x) x :=
      (hφ.contDiffAt (U.isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
    have h1 : Subtype.val '' ((fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V)) ⁻¹' S) ∈ 𝓝 (x : E4) :=
      U.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hS
    have h2 : φ '' (Subtype.val '' ((fun x : U ↦ (⟨φ x, hmaps x x.2⟩ : V)) ⁻¹' S)) ∈ 𝓝 (φ x) := by
      rw [← hstrict.map_nhds_eq_of_surj hsurj]
      exact image_mem_map h1
    refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds h2) ?_
    rintro ⟨q, hq⟩ ⟨_, ⟨y, hy, rfl⟩, hyq⟩
    have : (⟨φ y, hmaps y y.2⟩ : V) = ⟨q, hq⟩ := Subtype.ext hyq
    rw [← this]
    exact hy
  refine ⟨hsm, .of_continuous_injective_isOpenMap hsm.continuous ?_ hopen, ?_⟩
  · intro x y hxy
    exact Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  · intro x v w
    have hd := (hsm x).mdifferentiableAt (by simp)
    have h := hiso x x.2 v w
    rw [toField_mk g x, toField_mk g' ⟨φ x, hmaps x x.2⟩] at h
    have hv := mfderiv_opens φ hmaps x hd v
    have hw := mfderiv_opens φ hmaps x hd w
    refine Eq.trans ?_ h
    exact congrArg₂ (fun a b : E4 ↦ (g'.form ⟨φ x, hmaps x x.2⟩ : Form) a b) hv hw

/-- An isometric embedding into a connected open subset of `ℝ⁴` that is not surjective witnesses
`C⁰`-extendibility. -/
theorem c0Extendible_of_embedding {k k' : ℕ∞ω} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] {V : Opens E4} (hV : IsConnected (V : Set E4))
    (g : LorentzMetric k M) (g' : LorentzMetric k' V) (ι : M → V)
    (h : IsIsometricEmbedding g g' ι) (hne : range ι ≠ univ) : C0Extendible g := by
  have hc : ConnectedSpace V := isConnected_iff_connectedSpace.mp hV
  exact ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hc,
    ⟨g'.form, g'.lorentz, g'.contMDiff.of_le bot_le⟩, ι,
    ⟨h.contMDiff, h.isOpenEmbedding, h.isometry⟩, hne⟩

end KerrCH
