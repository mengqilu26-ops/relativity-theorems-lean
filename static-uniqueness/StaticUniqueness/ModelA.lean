import StaticUniqueness.Defs

/-!
# The manifold with boundary `{x ∈ ℝ³ : a ≤ |x|}`
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-! ### Coordinates of `ℝ³` which straighten the spheres `|x| = a` -/

/-- `y ↦ (|y|² - a², y₁, y₂)`. -/
def modelFwd (a : ℝ) (y : E3) : E3 := WithLp.toLp 2 ![‖y‖ ^ 2 - a ^ 2, y 1, y 2]

/-- `z ↦ (√(a² + z₀ - z₁² - z₂²), z₁, z₂)`. -/
def modelBwd (a : ℝ) (z : E3) : E3 :=
  WithLp.toLp 2 ![Real.sqrt (a ^ 2 + z 0 - z 1 ^ 2 - z 2 ^ 2), z 1, z 2]

theorem model_norm_sq (y : E3) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

theorem modelFwd_zero (a : ℝ) (y : E3) : modelFwd a y 0 = ‖y‖ ^ 2 - a ^ 2 := rfl
theorem modelFwd_one (a : ℝ) (y : E3) : modelFwd a y 1 = y 1 := rfl
theorem modelFwd_two (a : ℝ) (y : E3) : modelFwd a y 2 = y 2 := rfl
theorem modelBwd_zero (a : ℝ) (z : E3) :
    modelBwd a z 0 = Real.sqrt (a ^ 2 + z 0 - z 1 ^ 2 - z 2 ^ 2) := rfl
theorem modelBwd_one (a : ℝ) (z : E3) : modelBwd a z 1 = z 1 := rfl
theorem modelBwd_two (a : ℝ) (z : E3) : modelBwd a z 2 = z 2 := rfl

theorem modelFwd_contDiff (a : ℝ) : ContDiff ℝ ∞ (modelFwd a) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_norm_sq ℝ).sub contDiff_const)
  · exact (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff

/-- The domain of `modelBwd`. -/
def modelTgt (a : ℝ) : Set E3 := {z | 0 < a ^ 2 + z 0 - z 1 ^ 2 - z 2 ^ 2}

theorem model_poly_contDiff (a : ℝ) :
    ContDiff ℝ ∞ (fun z : E3 => a ^ 2 + z 0 - z 1 ^ 2 - z 2 ^ 2) := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : E3 => z i) := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  exact ((contDiff_const.add (h 0)).sub ((h 1).pow 2)).sub ((h 2).pow 2)

theorem modelTgt_isOpen (a : ℝ) : IsOpen (modelTgt a) :=
  isOpen_lt continuous_const (model_poly_contDiff a).continuous

theorem modelBwd_contDiffOn (a : ℝ) : ContDiffOn ℝ ∞ (modelBwd a) (modelTgt a) := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · exact (model_poly_contDiff a).contDiffOn.sqrt fun z hz => ne_of_gt hz
  · exact (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffOn
  · exact (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffOn

theorem modelBwd_continuous (a : ℝ) : Continuous (modelBwd a) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (model_poly_contDiff a).continuous.sqrt
  · exact (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  · exact (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous

theorem modelBwd_norm_sq (a : ℝ) {z : E3} (hz : 0 ≤ a ^ 2 + z 0 - z 1 ^ 2 - z 2 ^ 2) :
    ‖modelBwd a z‖ ^ 2 = a ^ 2 + z 0 := by
  rw [model_norm_sq, modelBwd_zero, modelBwd_one, modelBwd_two, Real.sq_sqrt hz]
  ring

theorem modelBwd_le (a : ℝ) {z : E3} (hz : 0 ≤ z 0) : a ≤ ‖modelBwd a z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rcases le_total 0 (a ^ 2 + z 0 - z 1 ^ 2 - z 2 ^ 2) with h | h
  · rw [modelBwd_norm_sq a h]; linarith
  · rw [model_norm_sq, modelBwd_zero, modelBwd_one, modelBwd_two, Real.sqrt_eq_zero_of_nonpos h]
    nlinarith

theorem modelFwd_mem {a : ℝ} {y : E3} (hy : 0 < y 0) : modelFwd a y ∈ modelTgt a := by
  show 0 < a ^ 2 + modelFwd a y 0 - modelFwd a y 1 ^ 2 - modelFwd a y 2 ^ 2
  rw [modelFwd_zero, modelFwd_one, modelFwd_two, model_norm_sq]
  nlinarith

theorem modelBwd_pos {a : ℝ} {z : E3} (hz : z ∈ modelTgt a) : 0 < modelBwd a z 0 :=
  Real.sqrt_pos.2 hz

theorem modelBwd_modelFwd (a : ℝ) {y : E3} (hy : 0 < y 0) : modelBwd a (modelFwd a y) = y := by
  ext i
  fin_cases i
  · show modelBwd a (modelFwd a y) 0 = y 0
    rw [modelBwd_zero, modelFwd_zero, modelFwd_one, modelFwd_two, model_norm_sq]
    rw [show a ^ 2 + (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - a ^ 2) - y 1 ^ 2 - y 2 ^ 2 = y 0 ^ 2 by ring]
    exact Real.sqrt_sq hy.le
  · rfl
  · rfl

theorem modelFwd_modelBwd (a : ℝ) {z : E3} (hz : z ∈ modelTgt a) :
    modelFwd a (modelBwd a z) = z := by
  ext i
  fin_cases i
  · show modelFwd a (modelBwd a z) 0 = z 0
    rw [modelFwd_zero, modelBwd_norm_sq a (le_of_lt hz)]
    ring
  · rfl
  · rfl

/-! ### Rotating a point to the first axis -/

/-- An isometry of `ℝ³` taking `p` to `|p| e₀`. -/
def modelRot (p : E3) : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (p - ‖p‖ • bv 0))ᗮ.reflection

theorem modelRot_apply (p : E3) : modelRot p p = ‖p‖ • bv 0 :=
  Submodule.reflection_sub (by simp [norm_smul])

theorem modelRot_pos {p : E3} (hp : p ≠ 0) : 0 < modelRot p p 0 := by
  rw [modelRot_apply]
  simpa using hp

/-! ### The manifold -/

/-- `{x ∈ ℝ³ : a ≤ |x|}`. -/
def ModelM (a : ℝ) : Type := {x : E3 // a ≤ ‖x‖}

namespace ModelM

variable {a : ℝ}

/-- the inclusion in `ℝ³` -/
def val (p : ModelM a) : E3 := Subtype.val p

instance : TopologicalSpace (ModelM a) := instTopologicalSpaceSubtype
instance : T2Space (ModelM a) := inferInstanceAs (T2Space {x : E3 // a ≤ ‖x‖})
instance : SecondCountableTopology (ModelM a) :=
  inferInstanceAs (SecondCountableTopology {x : E3 // a ≤ ‖x‖})

theorem val_le (p : ModelM a) : a ≤ ‖p.val‖ := p.2

theorem val_continuous : Continuous (val : ModelM a → E3) := continuous_subtype_val

theorem val_injective : Function.Injective (val : ModelM a → E3) := Subtype.val_injective

theorem val_isClosedEmbedding : Topology.IsClosedEmbedding (val : ModelM a → E3) :=
  (isClosed_le continuous_const continuous_norm).isClosedEmbedding_subtypeVal

theorem range_val : range (val : ModelM a → E3) = {x | a ≤ ‖x‖} := Subtype.range_val

theorem val_ne [h : Fact (0 < a)] (p : ModelM a) : p.val ≠ 0 :=
  norm_pos_iff.1 (h.out.trans_le p.val_le)

/-- The chart around the direction of `q`, as a map. -/
def chartFwd [h : Fact (0 < a)] (q : E3) (p : ModelM a) : EuclideanHalfSpace 3 :=
  ⟨modelFwd a (modelRot q p.val), by
    rw [modelFwd_zero, LinearIsometryEquiv.norm_map]
    have := pow_le_pow_left₀ h.out.le p.val_le 2
    linarith⟩

/-- The inverse of `chartFwd`. -/
def chartBwd (a : ℝ) (q : E3) (z : EuclideanHalfSpace 3) : ModelM a :=
  ⟨(modelRot q).symm (modelBwd a z.1), by
    rw [LinearIsometryEquiv.norm_map]
    exact modelBwd_le a z.2⟩

/-- The chart around the direction of `q`. -/
def chart [h : Fact (0 < a)] (q : E3) :
    OpenPartialHomeomorph (ModelM a) (EuclideanHalfSpace 3) where
  toFun := chartFwd q
  invFun := chartBwd a q
  source := {p | 0 < modelRot q p.val 0}
  target := {z | z.1 ∈ modelTgt a}
  map_source' p hp := modelFwd_mem hp
  map_target' z hz := by
    show 0 < modelRot q ((modelRot q).symm (modelBwd a z.1)) 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact modelBwd_pos hz
  left_inv' p hp := by
    apply Subtype.ext
    show (modelRot q).symm (modelBwd a (modelFwd a (modelRot q p.val))) = p.val
    rw [modelBwd_modelFwd a hp, LinearIsometryEquiv.symm_apply_apply]
  right_inv' z hz := by
    apply Subtype.ext
    show modelFwd a (modelRot q ((modelRot q).symm (modelBwd a z.1))) = z.1
    rw [LinearIsometryEquiv.apply_symm_apply, modelFwd_modelBwd a hz]
  open_source := isOpen_lt continuous_const (((EuclideanSpace.proj (0 : Fin 3) :
    E3 →L[ℝ] ℝ).continuous.comp (modelRot q).continuous).comp val_continuous)
  open_target := (modelTgt_isOpen a).preimage continuous_subtype_val
  continuousOn_toFun := (Continuous.subtype_mk (((modelFwd_contDiff a).continuous.comp
    (modelRot q).continuous).comp val_continuous) _).continuousOn
  continuousOn_invFun := (Continuous.subtype_mk ((modelRot q).symm.continuous.comp
    ((modelBwd_continuous a).comp continuous_subtype_val)) _).continuousOn

theorem chart_val [Fact (0 < a)] (q : E3) (p : ModelM a) :
    (chart q p).1 = modelFwd a (modelRot q p.val) := rfl

theorem chart_symm_val [Fact (0 < a)] (q : E3) (z : EuclideanHalfSpace 3) :
    ((chart (a := a) q).symm z).val = (modelRot q).symm (modelBwd a z.1) := rfl

instance [Fact (0 < a)] : ChartedSpace (EuclideanHalfSpace 3) (ModelM a) where
  atlas := range fun q : E3 => chart q
  chartAt p := chart p.val
  mem_chart_source p := modelRot_pos p.val_ne
  chart_mem_atlas _ := mem_range_self _

theorem chartAt_eq [Fact (0 < a)] (p : ModelM a) :
    chartAt (EuclideanHalfSpace 3) p = chart p.val := rfl

theorem symm_contDiffOn [Fact (0 < a)] (q : E3) :
    ContDiffOn ℝ ∞ (fun x : E3 => ((chart (a := a) q).symm ((𝓡∂ 3).symm x)).val)
      ((𝓡∂ 3).symm ⁻¹' (chart (a := a) q).target ∩ range (𝓡∂ 3)) := by
  have h : ContDiffOn ℝ ∞ (fun x : E3 => (modelRot q).symm (modelBwd a x)) (modelTgt a) :=
    (modelRot q).symm.contDiff.comp_contDiffOn (modelBwd_contDiffOn a)
  have h0 : ∀ x ∈ range (𝓡∂ 3), ((𝓡∂ 3).symm x).1 = x := fun x hx => (𝓡∂ 3).right_inv hx
  refine (h.mono ?_).congr ?_
  · rintro x ⟨hx, hx2⟩
    have : ((𝓡∂ 3).symm x).1 ∈ modelTgt a := hx
    rwa [h0 x hx2] at this
  · rintro x ⟨hx, hx2⟩
    rw [chart_symm_val, h0 x hx2]

instance [Fact (0 < a)] : IsManifold (𝓡∂ 3) ∞ (ModelM a) := by
  refine isManifold_of_contDiffOn (𝓡∂ 3) ∞ (ModelM a) ?_
  rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
  have h : ContDiff ℝ ∞ (fun x : E3 => modelFwd a (modelRot q' x)) :=
    (modelFwd_contDiff a).comp (modelRot q').contDiff
  refine (h.comp_contDiffOn (symm_contDiffOn (a := a) q)).mono ?_
  rintro x ⟨hx, hx2⟩
  exact ⟨hx.1, hx2⟩

end ModelM

end StaticUniqueness
