import ZerothLaw.Defs
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Flat spacetimes

For a constant bilinear form `b` of signature `(-,+,…,+)` on a finite-dimensional vector space `E`,
the manifold `E` with the metric `b` and the Fréchet derivative as connection is a `Spacetime`, and
its Ricci tensor vanishes. Used only to test the definitions on an example.
-/

open Bundle FiberBundle Filter Set VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw.Flat

open Lorentzian ZerothLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- View a vector field on `E` as a map `E → E`. -/
def toFun (σ : Π x : E, TangentSpace 𝓘(ℝ, E) x) : E → E := σ

theorem differentiableAt_toFun {σ : Π x : E, TangentSpace 𝓘(ℝ, E) x} {x : E}
    (h : MDiffAt (T% σ) x) : DifferentiableAt ℝ (toFun σ) x := by
  have h1 := ((contMDiff_snd_tangentBundle_modelSpace (n := 1) E 𝓘(ℝ, E)).mdifferentiable
    one_ne_zero).mdifferentiableAt.comp x h
  exact h1.differentiableAt

variable (E) in
/-- The flat connection: the Fréchet derivative of vector fields. -/
def flat : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type _) where
  toFun σ x := (fderiv ℝ (toFun σ) x : E →L[ℝ] E)
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ ↦ fderiv_add (differentiableAt_toFun hσ) (differentiableAt_toFun hσ')
      leibniz := by
        intro σ g x hσ hg _
        have h1 := fderiv_smul (𝕜 := ℝ) hg.differentiableAt (differentiableAt_toFun hσ)
        refine h1.trans ?_
        rw [mvfderiv_eq_fderiv]
        rfl }

theorem flat_apply (σ : Π x : E, TangentSpace 𝓘(ℝ, E) x) (x : E) :
    flat E σ x = (fderiv ℝ (toFun σ) x : E →L[ℝ] E) := rfl

theorem flat_smooth : (flat E).ContMDiffCovariantDerivative ∞ where
  contMDiff := by
    refine ⟨fun {σ} hσ ↦ ?_⟩
    have h1 : ContDiff ℝ ∞ (toFun σ) := by
      have h0 := (contMDiffOn_univ.1 hσ).of_le (m := ∞) (by simp)
      exact contMDiff_vectorSpace_iff_contDiff.1 h0
    have h2 : ContDiff ℝ ∞ (fderiv ℝ (toFun σ)) := h1.fderiv_right (by simp)
    intro x _
    refine ContMDiffAt.contMDiffWithinAt ?_
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    convert! h2.contMDiff.contMDiffAt (x := x) with y
    ext v
    simp only [ContinuousLinearMap.inCoordinates, flat_apply,
      TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
    rfl

/-- A constant form of Lorentzian signature. -/
structure IsMinkowski (b : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  symm : ∀ v w, b v w = b w v
  sig : ∃ v, b v v < 0 ∧ ∀ w, b v w = 0 → w ≠ 0 → 0 < b w w

/-- A constant form as a field of forms on the tangent spaces. -/
def constForm (b : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := b

/-- The constant metric. -/
def metric {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsMinkowski b) : LorentzianMetric 𝓘(ℝ, E) E where
  g := constForm b
  symm _ v w := hb.symm v w
  exists_timelike_posDef _ := hb.sig
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contMDiffAt_const (c := b)
    ext v w
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space]
    simp only [ContinuousLinearMap.comp_apply]
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
      ite_eq_left (by simp)]
    erw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space]
    simp
    rfl

theorem extend_eq (x : E) (u : TangentSpace 𝓘(ℝ, E) x) : toFun (extend E u) = fun _ ↦ (u : E) := by
  funext y
  have hy : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).baseSet := by simp
  simp only [toFun, extend]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hy, TangentBundle.symmL_model_space]
  simp only [trivializationAt_model_space_apply]
  rfl

theorem flat_extend (x y : E) (u : TangentSpace 𝓘(ℝ, E) x) : flat E (extend E u) y = 0 := by
  rw [flat_apply, extend_eq]
  exact fderiv_const_apply _

theorem lieBracketWithin_const (e e' y : E) :
    lieBracketWithin ℝ (fun _ : E ↦ e) (fun _ : E ↦ e') univ y = 0 := by
  simp [lieBracketWithin]

theorem bracket_extend (x y : E) (u v : TangentSpace 𝓘(ℝ, E) x) :
    mlieBracket 𝓘(ℝ, E) (extend E u) (extend E v) y = 0 := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  change lieBracketWithin ℝ (toFun (extend E u)) (toFun (extend E v)) univ y = 0
  rw [extend_eq, extend_eq]
  exact lieBracketWithin_const (E := E) u v y

/-- The flat spacetime `(E, b)` with time orientation given by the constant field `T`. -/
def spacetime {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsMinkowski b) (T : E) (hT : b T T < 0) :
    Spacetime 𝓘(ℝ, E) E where
  toLorentzianMetric := metric hb
  connection := flat E
  connection_contMDiff := flat_smooth
  torsion_eq_zero x := by
    ext u v
    rw [CovariantDerivative.torsion_apply_eq_extend, flat_extend, flat_extend, bracket_extend]
    simp
  metric_compatible := by
    intro Y Z x hY hZ v
    have h1 := (differentiableAt_toFun hY).hasFDerivAt
    have h2 := (differentiableAt_toFun hZ).hasFDerivAt
    have h3 := (b.hasFDerivAt.comp x h1).clm_apply h2
    have h4 : d% (fun y ↦ b (toFun Y y) (toFun Z y)) x v
        = b (fderiv ℝ (toFun Y) x v) (toFun Z x) + b (toFun Y x) (fderiv ℝ (toFun Z) x v) := by
      rw [mvfderiv_eq_fderiv]
      have h5 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h3.fderiv
      exact h5.trans (add_comm _ _)
    exact h4
  timeOrientation _ := T
  timeOrientation_contMDiff := contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  timeOrientation_timelike _ := hT

theorem ricci_eq_zero {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : IsMinkowski b) (T : E) (hT : b T T < 0)
    (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) : (spacetime hb T hT).ricci x v w = 0 := by
  have h : ∀ a c : TangentSpace 𝓘(ℝ, E) x, (flat E).extendCurvature x a c w = 0 := by
    intro a c
    have h1 : ∀ a c : TangentSpace 𝓘(ℝ, E) x,
        flat E (fun y ↦ flat E (extend E w) y (extend E c y)) x a = 0 := by
      intro a c
      have h2 : (fun y ↦ flat E (extend E w) y (extend E c y))
          = (0 : Π y : E, TangentSpace 𝓘(ℝ, E) y) := by
        funext y; rw [flat_extend]; rfl
      rw [h2, CovariantDerivative.zero]; rfl
    simp only [CovariantDerivative.extendCurvature]
    rw [h1, h1, flat_extend]
    simp
  change ∑ i, (Module.finBasis ℝ (TangentSpace 𝓘(ℝ, E) x)).coord i
    ((flat E).extendCurvature x _ v w) = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [h, map_zero]

end ZerothLaw.Flat
