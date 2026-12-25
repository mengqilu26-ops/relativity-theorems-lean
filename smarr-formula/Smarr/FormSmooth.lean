import Mathlib
/-! # Smoothness of pullbacks of alternating forms -/
open scoped ContDiff
namespace Smarr

/-- `y ↦ (g y)^* (f y)` is smooth when the form `f` and the linear map `g` are. -/
theorem contDiffAt_compCLM {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}
    {k : WithTop ℕ∞} {f : E → F [⋀^Fin n]→L[ℝ] ℝ} {g : E → G →L[ℝ] F} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => (f y).compContinuousLinearMap (g y)) x := by
  let A := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n => G) (fun _ => F) ℝ
  have h1 : ContDiffAt ℝ k (fun y => A (fun _ => g y)) x := by
    have hA : ContDiff ℝ k (fun m : Fin n → (G →L[ℝ] F) => A m) := by
      exact ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (E := fun _ : Fin n => G →L[ℝ] F)
        (F := (F [×n]→L[ℝ] ℝ) →L[ℝ] (G [×n]→L[ℝ] ℝ)) A
    have hp : ContDiffAt ℝ k (fun y => (fun _ : Fin n => g y)) x := contDiffAt_pi.mpr fun _ => hg
    exact ContDiffAt.comp x (g := fun m : Fin n → (G →L[ℝ] F) => A m) hA.contDiffAt hp
  have h2 : ContDiffAt ℝ k
      (fun y => ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ (f y)) x :=
    (ContinuousLinearMap.contDiff _).contDiffAt.comp x hf
  have h3 := h1.clm_apply h2
  have h4 := ((ContinuousMultilinearMap.alternatizationL (𝕜 := ℝ) (E := G) (F := ℝ)
    (ι := Fin n)).contDiff.contDiffAt.comp x h3).const_smul ((n.factorial : ℝ)⁻¹)
  refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  have h5 := ((f y).compContinuousLinearMap (g y)).alternatization_toContinuousMultilinearMap
  have h6 : (n.factorial : ℝ) ≠ 0 := by positivity
  change _ = (n.factorial : ℝ)⁻¹ • ContinuousMultilinearMap.alternatization
    ((f y).compContinuousLinearMap (g y)).toContinuousMultilinearMap
  rw [h5, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h6, one_smul]

end Smarr
