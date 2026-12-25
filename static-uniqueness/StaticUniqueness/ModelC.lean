import StaticUniqueness.Defs

/-!
# The pullback of the Euclidean metric by an immersion into `ℝ³`
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

set_option linter.unusedSectionVars false

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- the bilinear form `(v, w) ↦ ⟪L v, L w⟫` -/
def modelForm (L : E3 →L[ℝ] E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (innerSL ℝ : E3 →L[ℝ] E3 →L[ℝ] ℝ).bilinearComp L L

theorem modelForm_apply (L : E3 →L[ℝ] E3) (v w : E3) : modelForm L v w = inner ℝ (L v) (L w) := rfl

theorem modelForm_contDiff : ContDiff ℝ ∞ modelForm := by
  rw [contDiff_clm_apply_iff]
  intro v
  rw [contDiff_clm_apply_iff]
  intro w
  exact (contDiff_id.clm_apply contDiff_const).inner ℝ (contDiff_id.clm_apply contDiff_const)

theorem modelForm_bounded {L : E3 →L[ℝ] E3} (hL : Function.Injective L) :
    Bornology.IsVonNBounded ℝ {v : E3 | modelForm L v v < 1} := by
  obtain ⟨K, -, hK⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  refine (NormedSpace.isVonNBounded_closedBall ℝ E3 K).subset ?_
  intro v hv
  have hv' : inner ℝ (L v) (L v) < 1 := hv
  rw [real_inner_self_eq_norm_sq] at hv'
  have h1 : ‖L v‖ ≤ 1 := by nlinarith [norm_nonneg (L v)]
  have h2 := hK.le_mul_dist v 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h2
  rw [mem_closedBall_zero_iff]
  calc ‖v‖ ≤ K * ‖L v‖ := h2
    _ ≤ K * 1 := by gcongr
    _ = K := mul_one _

/-- the differential of a map into `ℝ³`, as a linear map `ℝ³ → ℝ³` -/
def modelD (Φ : M → E3) (p : M) : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p

/-- the pullback of the Euclidean metric -/
def modelInner (Φ : M → E3) (p : M) :
    TangentSpace (𝓡∂ 3) p →L[ℝ] TangentSpace (𝓡∂ 3) p →L[ℝ] ℝ := modelForm (modelD Φ p)

theorem modelInner_apply (Φ : M → E3) (p : M) (v w : TangentSpace (𝓡∂ 3) p) :
    modelInner Φ p v w = inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3)
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3) := rfl

theorem model_inTangentCoordinates (Φ : M → E3) {x₀ x : M}
    (hx : x ∈ (trivializationAt E3 (TangentSpace (𝓡∂ 3) : M → Type _) x₀).baseSet) (v : E3) :
    inTangentCoordinates (𝓡∂ 3) 𝓘(ℝ, E3) id Φ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ) x₀ x v
      = mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ x
        ((trivializationAt E3 (TangentSpace (𝓡∂ 3) : M → Type _) x₀).symm x v) := by
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space]
  exact congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ x) (Trivialization.symmL_apply _ hx v)

theorem modelInner_contMDiff {Φ : M → E3} (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ)) ∞
      (fun p : M => TotalSpace.mk' (E3 →L[ℝ] E3 →L[ℝ] ℝ)
        (E := fun p : M => TangentSpace (𝓡∂ 3) p →L[ℝ] TangentSpace (𝓡∂ 3) p →L[ℝ] ℝ)
        p (modelInner Φ p)) := by
  intro x₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h1 := (hΦ x₀).mfderiv_const (m := ∞) (by simp)
  have h2 := modelForm_contDiff.contMDiff.contMDiffAt.comp x₀ h1
  refine h2.congr_of_eventuallyEq ?_
  have h3 := (trivializationAt E3 (TangentSpace (𝓡∂ 3) : M → Type _) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt E3 (TangentSpace (𝓡∂ 3) : M → Type _) x₀)
  filter_upwards [h3] with x hx
  ext v w
  refine (inCoordinates_apply_eq₂ (E₃ := fun _ : M => ℝ) hx hx (mem_univ _)).trans ?_
  show (trivializationAt ℝ (fun _ : M => ℝ) x₀).linearMapAt ℝ x _ = inner ℝ
    (inTangentCoordinates (𝓡∂ 3) 𝓘(ℝ, E3) id Φ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ) x₀ x v)
    (inTangentCoordinates (𝓡∂ 3) 𝓘(ℝ, E3) id Φ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ) x₀ x w)
  rw [model_inTangentCoordinates Φ hx, model_inTangentCoordinates Φ hx, modelInner_apply]
  simp
  rfl

/-- The pullback of the Euclidean metric by an immersion. -/
def modelMetric (Φ : M → E3) (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p)) : Metric M where
  inner := modelInner Φ
  symm p v w := by rw [modelInner_apply, modelInner_apply]; exact real_inner_comm _ _
  pos p v hv := by
    rw [modelInner_apply]
    refine real_inner_self_pos.2 fun h => hv ?_
    exact hinj p (h.trans (map_zero _).symm)
  isVonNBounded p := modelForm_bounded (L := modelD Φ p) (hinj p)
  contMDiff := modelInner_contMDiff hΦ

theorem modelMetric_inner (Φ : M → E3) (hΦ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p)) (p : M)
    (v w : TangentSpace (𝓡∂ 3) p) :
    (modelMetric Φ hΦ hinj).inner p v w = inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3)
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3) := rfl

end StaticUniqueness
