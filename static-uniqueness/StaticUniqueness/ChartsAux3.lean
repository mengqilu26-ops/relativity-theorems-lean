import StaticUniqueness.ChartsAux2

/-!
# Auxiliary lemmas for `Charts.lean`: isometric immersions, gradients
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem charts_isCoord_interiorCoord {c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) : IsCoord (chartsInteriorCoord c hc) :=
  ⟨(charts_contMDiffOn_extend hc).mono inter_subset_left,
    (charts_contMDiffOn_extend_symm hc).mono inter_subset_left⟩

theorem charts_exists_coord_at {p : M} (hp : p ∈ (𝓡∂ 3).interior M) :
    ∃ e : OpenPartialHomeomorph M E3, IsCoord e ∧ p ∈ e.source ∧
      e.source ⊆ (𝓡∂ 3).interior M :=
  ⟨chartsInteriorCoord _ (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 3) (n := ∞) p),
    charts_isCoord_interiorCoord _, ⟨mem_chart_source _ p, hp⟩, inter_subset_right⟩

theorem charts_symm_mdifferentiableAt {e : OpenPartialHomeomorph M E3} (he : IsCoord e)
    {x : E3} (hx : x ∈ e.target) : MDifferentiableAt 𝓘(ℝ, E3) (𝓡∂ 3) e.symm x :=
  (he.smooth_symm.contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)

/-- Chain rule for `f ∘ e⁻¹`. -/
theorem charts_fderiv_comp_symm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph M E3} (he : IsCoord e)
    {x : E3} (hx : x ∈ e.target) {f : M → F} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, F) ∞ f) (v : E3) :
    fderiv ℝ (f ∘ e.symm) x v = mfderiv (𝓡∂ 3) 𝓘(ℝ, F) f (e.symm x)
      (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) e.symm univ x v) := by
  have h := mfderiv_comp x (hf.contMDiffAt.mdifferentiableAt (by simp))
    (charts_symm_mdifferentiableAt he hx)
  rw [mfderiv_eq_fderiv, ← mfderivWithin_univ (f := e.symm)] at h
  exact DFunLike.congr_fun h v

theorem charts_comp_symm_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : OpenPartialHomeomorph M E3} (he : IsCoord e)
    {x : E3} (hx : x ∈ e.target) {f : M → F} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, F) ∞ f) :
    ContDiffAt ℝ ∞ (f ∘ e.symm) x :=
  (hf.contMDiffAt.comp x
    (he.smooth_symm.contMDiffAt (e.open_target.mem_nhds hx))).contDiffAt

theorem charts_mfderivWithin_symm_injective {e : OpenPartialHomeomorph M E3} (he : IsCoord e)
    {x : E3} (hx : x ∈ e.target) :
    Function.Injective (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) e.symm univ x) :=
  Function.LeftInverse.injective (charts_mfderiv_apply_symm he hx)

theorem charts_mfderiv_injective_of_isometry (g : Metric M) {Φ : M → E3}
    (hiso : ∀ (p : M) (v w : TangentSpace (𝓡∂ 3) p), g.inner p v w =
      inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3)) (p : M) :
    Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra h
  have h1 := g.pos p v h
  rw [hiso p v v, hv] at h1
  exact absurd h1 (by
    change ¬ (0 < inner ℝ (0 : E3) (0 : E3))
    simp)

/-- An immersion `M → ℝ³` is invertible to first order in any coordinate system. -/
theorem charts_exists_equiv {Φ : M → E3} (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
    (himm : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p))
    {e : OpenPartialHomeomorph M E3} (he : IsCoord e) {x : E3} (hx : x ∈ e.target) :
    ∃ L : E3 ≃L[ℝ] E3, HasFDerivAt (Φ ∘ e.symm) (L : E3 →L[ℝ] E3) x := by
  have hd := (charts_comp_symm_contDiffAt he hx hΦ).differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ (Φ ∘ e.symm) x : E3 →ₗ[ℝ] E3) := by
    intro v w hvw
    have h : fderiv ℝ (Φ ∘ e.symm) x v = fderiv ℝ (Φ ∘ e.symm) x w := hvw
    rw [charts_fderiv_comp_symm he hx hΦ, charts_fderiv_comp_symm he hx hΦ] at h
    exact charts_mfderivWithin_symm_injective he hx (himm _ h)
  refine ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, ?_⟩
  convert hd.hasFDerivAt using 1
  ext1 v
  rfl

theorem charts_map_nhds {Φ : M → E3} (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
    (himm : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p)) {p : M}
    (hp : p ∈ (𝓡∂ 3).interior M) : map Φ (𝓝 p) = 𝓝 (Φ p) := by
  obtain ⟨e, he, hpe, -⟩ := charts_exists_coord_at hp
  have hx := e.map_source hpe
  obtain ⟨L, hL⟩ := charts_exists_equiv hΦ himm he hx
  have h1 := ((charts_comp_symm_contDiffAt he hx hΦ).hasStrictFDerivAt' hL
    (by simp)).map_nhds_eq_of_equiv
  rw [← Filter.map_map, e.symm_map_nhds_eq hpe] at h1
  rw [h1, Function.comp_apply, e.left_inv hpe]

theorem charts_isOpenMap_restrict {Φ : M → E3} (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
    (himm : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p)) :
    IsOpenMap (((𝓡∂ 3).interior M).domRestrict Φ) := by
  refine isOpenMap_iff_nhds_le.2 fun p => ?_
  have h1 : map (Subtype.val : (𝓡∂ 3).interior M → M) (𝓝 p) = 𝓝 (p : M) :=
    map_nhds_subtype_coe_eq_nhds p.2 (charts_isOpen_interior.mem_nhds p.2)
  have h2 : map (((𝓡∂ 3).interior M).domRestrict Φ) (𝓝 p) = map Φ (𝓝 (p : M)) := by
    rw [← h1, Filter.map_map]
    rfl
  rw [h2, charts_map_nhds hΦ himm p.2]
  rfl

/-- An injective immersion `M → ℝ³`, as a coordinate system on the interior. -/
def chartsImmersionCoord [Nonempty M] {Φ : M → E3} (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
    (himm : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p))
    (hinj : Function.Injective Φ) : OpenPartialHomeomorph M E3 :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hinj.injOn (s := (𝓡∂ 3).interior M)).toPartialEquiv Φ _) hΦ.continuous.continuousOn
    (charts_isOpenMap_restrict hΦ himm) charts_isOpen_interior

theorem charts_isCoord_immersionCoord [Nonempty M] {Φ : M → E3}
    (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
    (himm : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p))
    (hinj : Function.Injective Φ) : IsCoord (chartsImmersionCoord hΦ himm hinj) := by
  refine ⟨hΦ.contMDiffOn, fun y hy => ?_⟩
  set e := chartsImmersionCoord hΦ himm hinj with he
  have hp : e.symm y ∈ (𝓡∂ 3).interior M := e.map_target hy
  obtain ⟨e₀, he₀, hpe, -⟩ := charts_exists_coord_at hp
  have hx := e₀.map_source hpe
  obtain ⟨L, hL⟩ := charts_exists_equiv hΦ himm he₀ hx
  let f : OpenPartialHomeomorph E3 E3 := e₀.symm.trans e
  have hyf : y ∈ f.target := by
    refine ⟨hy, ?_⟩
    exact hpe
  have h1 : ContDiffAt ℝ ∞ f.symm y :=
    f.contDiffAt_symm hyf hL (charts_comp_symm_contDiffAt he₀ hx hΦ)
  have h2 : ContMDiffAt 𝓘(ℝ, E3) (𝓡∂ 3) ∞ (e₀.symm ∘ f.symm) y :=
    ContMDiffAt.comp y (he₀.smooth_symm.contMDiffAt (e₀.open_target.mem_nhds hx))
      h1.contMDiffAt
  refine (h2.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [f.open_target.mem_nhds hyf] with z hz
  exact (e₀.left_inv hz.2).symm

theorem charts_inner_bv (i j : Fin 3) :
    inner ℝ (bv i) (bv j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  simp [Matrix.one_apply, EuclideanSpace.inner_single_left]

theorem charts_metricIn_of_isometry (g : Metric M) {Φ : M → E3}
    (hiso : ∀ (p : M) (v w : TangentSpace (𝓡∂ 3) p), g.inner p v w =
      inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3))
    {e : OpenPartialHomeomorph M E3} (he : IsCoord e) (heΦ : (e : M → E3) = Φ) {x : E3}
    (hx : x ∈ e.target) : metricIn g e x = 1 := by
  subst heΦ
  ext i j
  change g.inner (e.symm x) _ _ = _
  rw [hiso, charts_mfderiv_apply_symm he hx, charts_mfderiv_apply_symm he hx]
  exact charts_inner_bv i j

/-! ### Gradients -/

/-- `Gⁱʲ αᵢ αⱼ = α(ξ)` where `ξ` is the vector dual to `α`. -/
theorem charts_dual_vector (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (L : E3 →L[ℝ] E3) (hL : Function.Injective L)
    (α : E3 →L[ℝ] ℝ) :
    ∃ ξ : E3, (∀ w, B ξ w = α w) ∧
      ∑ i, ∑ j, (Matrix.of fun i j : Fin 3 => B (L (bv i)) (L (bv j)))⁻¹ i j
        * α (L (bv i)) * α (L (bv j)) = α ξ := by
  set G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 => B (L (bv i)) (L (bv j)) with hG
  have hdet : IsUnit G.det := (charts_gram_posDef B hsymm hpos L hL).det_pos.ne'.isUnit
  set a : Fin 3 → ℝ := fun i => α (L (bv i)) with ha
  have hα : ∀ v : Fin 3 → ℝ, α (L (WithLp.toLp 2 v)) = v ⬝ᵥ a := fun v => by
    rw [← charts_sum_bv v]
    simp [dotProduct, ha]
  refine ⟨L (WithLp.toLp 2 (G⁻¹ *ᵥ a)), fun w => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := LinearMap.surjective_of_injective (f := (L : E3 →ₗ[ℝ] E3)) hL w
    change B _ (L u) = α (L u)
    have hu : u = WithLp.toLp 2 (WithLp.ofLp u) := rfl
    rw [hsymm, hu, hα, ← charts_gram_apply]
    have : a = G *ᵥ (G⁻¹ *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    conv_rhs => rw [this]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hG, Matrix.of_apply, mul_assoc]
  · rw [hα, dotProduct_comm]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change _ * a i * a j = _
    ring

theorem charts_dual_unique (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hpos : ∀ v, v ≠ 0 → 0 < B v v) {ξ ξ' : E3}
    (h : ∀ w, B ξ w = B ξ' w) : ξ = ξ' := by
  by_contra hne
  have h3 := hpos (ξ - ξ') (sub_ne_zero.2 hne)
  have h4 : B (ξ - ξ') = B ξ - B ξ' := map_sub B ξ ξ'
  rw [h4, sub_apply, h, sub_self] at h3
  exact lt_irrefl _ h3

theorem charts_gradSq (γ : Metric M) {e : OpenPartialHomeomorph M E3} (he : IsCoord e) {x : E3}
    (hx : x ∈ e.target) {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f) {p : M}
    (hp : e.symm x = p) :
    ∃ ξ : TangentSpace (𝓡∂ 3) p, (∀ w, γ.inner p ξ w = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p w) ∧
      gradSq univ (metricIn γ e) (f ∘ e.symm) x = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p ξ := by
  subst hp
  obtain ⟨ξ, h1, h2⟩ := charts_dual_vector (γ.inner (e.symm x)) (γ.symm _) (γ.pos _)
    (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) e.symm univ x) (charts_mfderivWithin_symm_injective he hx)
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (e.symm x))
  refine ⟨ξ, h1, Eq.trans ?_ h2⟩
  unfold gradSq pd
  simp only [fderivWithin_univ, charts_fderiv_comp_symm he hx hf]
  rfl

end StaticUniqueness
