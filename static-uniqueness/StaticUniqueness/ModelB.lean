import StaticUniqueness.ModelA

/-!
# The inclusion of `{x ∈ ℝ³ : a ≤ |x|}`: smoothness, interior and boundary
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

namespace ModelM

variable {a : ℝ}

theorem extChartAt_apply [Fact (0 < a)] (p q : ModelM a) :
    extChartAt (𝓡∂ 3) q p = modelFwd a (modelRot q.val p.val) := rfl

theorem val_contMDiff [Fact (0 < a)] :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ (val : ModelM a → E3) := by
  intro p
  have h1 : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, E3) ∞ (extChartAt (𝓡∂ 3) p) p := contMDiffAt_extChartAt
  have hp : 0 < modelRot p.val p.val 0 := modelRot_pos p.val_ne
  have h2 : ContDiffAt ℝ ∞ (fun z => (modelRot p.val).symm (modelBwd a z))
      (extChartAt (𝓡∂ 3) p p) :=
    (modelRot p.val).symm.contDiff.contDiffAt.comp _
      ((modelBwd_contDiffOn a).contDiffAt ((modelTgt_isOpen a).mem_nhds (modelFwd_mem hp)))
  refine (h2.contMDiffAt.comp p h1).congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ p' : ModelM a in 𝓝 p, p' ∈ (chart p.val).source :=
    (chart (a := a) p.val).open_source.mem_nhds hp
  filter_upwards [h3] with p' hp'
  show p'.val = (modelRot p.val).symm (modelBwd a (modelFwd a (modelRot p.val p'.val)))
  rw [modelBwd_modelFwd a hp', LinearIsometryEquiv.symm_apply_apply]

theorem mdifferentiableAt_val [Fact (0 < a)] (p : ModelM a) :
    MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p :=
  (val_contMDiff p).mdifferentiableAt (by simp)

theorem mfderiv_val_injective [Fact (0 < a)] (p : ModelM a) :
    Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p) := by
  have h1 : (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (extChartAt (𝓡∂ 3) p) p).IsInvertible :=
    isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)
  have h2 : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ (fun x : E3 => modelFwd a (modelRot p.val x)) :=
    ((modelFwd_contDiff a).comp (modelRot p.val).contDiff).contMDiff
  have h3 : mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (extChartAt (𝓡∂ 3) p) p
      = (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun x : E3 => modelFwd a (modelRot p.val x)) p.val).comp
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p) :=
    mfderiv_comp p ((h2 p.val).mdifferentiableAt (by simp)) (mdifferentiableAt_val p)
  intro v w hvw
  apply h1.injective
  rw [h3]
  exact congrArg (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3)
    (fun x : E3 => modelFwd a (modelRot p.val x)) p.val) hvw

theorem mfderiv_val_surjective [Fact (0 < a)] (p : ModelM a) :
    Function.Surjective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p) := by
  let L : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p
  have h : Function.Injective L.toLinearMap := mfderiv_val_injective p
  exact LinearMap.surjective_of_injective h

theorem mem_interior_iff [h : Fact (0 < a)] (p : ModelM a) :
    p ∈ (𝓡∂ 3).interior (ModelM a) ↔ a < ‖p.val‖ := by
  have h1 : p ∈ (𝓡∂ 3).interior (ModelM a) ↔ extChartAt (𝓡∂ 3) p p ∈ interior (range (𝓡∂ 3)) :=
    Iff.rfl
  rw [h1, interior_range_modelWithCornersEuclideanHalfSpace, extChartAt_apply]
  show 0 < modelFwd a (modelRot p.val p.val) 0 ↔ _
  rw [modelFwd_zero, LinearIsometryEquiv.norm_map, sub_pos]
  exact pow_lt_pow_iff_left₀ h.out.le (norm_nonneg _) two_ne_zero

theorem mem_boundary_iff [Fact (0 < a)] (p : ModelM a) :
    p ∈ (𝓡∂ 3).boundary (ModelM a) ↔ ‖p.val‖ = a := by
  rw [← (𝓡∂ 3).compl_interior, mem_compl_iff, mem_interior_iff, not_lt]
  exact ⟨fun h => le_antisymm h p.val_le, fun h => le_of_eq h⟩

theorem isCompact_le [Fact (0 < a)] (R : ℝ) : IsCompact {p : ModelM a | ‖p.val‖ ≤ R} := by
  have := val_isClosedEmbedding (a := a).isCompact_preimage (isCompact_closedBall (0 : E3) R)
  convert this using 1
  ext p
  simp

theorem isCompact_boundary [Fact (0 < a)] : IsCompact ((𝓡∂ 3).boundary (ModelM a)) := by
  convert isCompact_le (a := a) a using 1
  ext p
  rw [mem_boundary_iff]
  exact ⟨fun h => le_of_eq h, fun h => le_antisymm h p.val_le⟩

theorem nonempty_boundary [h : Fact (0 < a)] : ((𝓡∂ 3).boundary (ModelM a)).Nonempty := by
  have h1 : ‖(a • bv 0 : E3)‖ = a := by simp [norm_smul, abs_of_pos h.out]
  exact ⟨(⟨a • bv 0, h1.ge⟩ : {x : E3 // a ≤ ‖x‖}), (mem_boundary_iff _).2 h1⟩

instance [h : Fact (0 < a)] : ConnectedSpace (ModelM a) := by
  have h1 : IsConnected (Metric.sphere (0 : E3) 1) :=
    isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one
  have h2 := (isConnected_Ici (a := a)).prod h1
  have h3 := h2.image (fun q : ℝ × E3 => q.1 • q.2) (by fun_prop)
  have h4 : (fun q : ℝ × E3 => q.1 • q.2) '' (Ici a ×ˢ Metric.sphere (0 : E3) 1)
      = {x : E3 | a ≤ ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨r, w⟩, ⟨hr, hw⟩, rfl⟩
      have hr' : a ≤ r := hr
      have hw' : ‖w‖ = 1 := by simpa using hw
      show a ≤ ‖r • w‖
      rw [norm_smul, hw', mul_one, Real.norm_of_nonneg (h.out.le.trans hr')]
      exact hr'
    · intro hx
      have hx' : 0 < ‖x‖ := h.out.trans_le hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp [norm_smul, hx'.ne']
      · simp [smul_smul, hx'.ne']
  rw [h4] at h3
  exact isConnected_iff_connectedSpace.1 h3

end ModelM

end StaticUniqueness
