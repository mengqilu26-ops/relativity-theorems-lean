import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate vector fields

`FiberBundle.extend E v` for `v ∈ T_pM` is the vector field with constant components in the
preferred chart at `p`. This file proves the facts used later: additivity near `p`, vanishing
of brackets near `p`, and symmetry of second derivatives along such fields.
-/

open Bundle FiberBundle VectorField Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable (I) in
/-- Differential at `q` of the preferred chart at `p`, as a map into the model space. -/
def chartD (p q : M) : TangentSpace I q →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I p) q

/-- A constant vector field on the model space. -/
def constField (e : E) (y : E) : TangentSpace 𝓘(ℝ, E) y := e

theorem chartD_injective {p q : M} (hq : q ∈ (chartAt H p).source) :
    Function.Injective (chartD I p q) :=
  (isInvertible_mfderiv_extChartAt (I := I) (x := p) (y := q) (by simpa using hq)).injective

theorem chartD_eq {p q : M} (hq : q ∈ (chartAt H p).source) :
    chartD I p q = (trivializationAt E (TangentSpace I : M → Type _) p).continuousLinearMapAt ℝ q :=
  (TangentBundle.continuousLinearMapAt_trivializationAt hq).symm

/-- The chart components of the extension are constant. -/
theorem chartD_extend {p q : M} (hq : q ∈ (chartAt H p).source) (v : TangentSpace I p) :
    chartD I p q (extend E v q) = chartD I p p v := by
  have hp : p ∈ (chartAt H p).source := mem_chart_source H p
  rw [chartD_eq hq, chartD_eq hp]
  have hqb : q ∈ (trivializationAt E (TangentSpace I : M → Type _) p).baseSet := by simp [hq]
  have hpb : p ∈ (trivializationAt E (TangentSpace I : M → Type _) p).baseSet := by simp
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.continuousLinearMapAt_apply,
    Trivialization.linearMapAt_apply, Trivialization.linearMapAt_apply, ite_eq_left hqb,
    ite_eq_left hpb]
  simp only [extend]
  rw [Trivialization.apply_mk_symm _ hqb]

theorem extend_eq_mpullback {p q : M} (hq : q ∈ (chartAt H p).source) (v : TangentSpace I p) :
    extend E v q = mpullback I 𝓘(ℝ, E) (extChartAt I p) (constField (chartD I p p v)) q := by
  have hinv := isInvertible_mfderiv_extChartAt (I := I) (x := p) (y := q) (by simpa using hq)
  have h : constField (chartD I p p v) (extChartAt I p q)
      = mfderiv I 𝓘(ℝ, E) (extChartAt I p) q (extend E v q) := (chartD_extend hq v).symm
  rw [mpullback_apply, h]
  exact (hinv.inverse_apply_eq.2 rfl).symm

theorem extend_add_smul {p q : M} (hq : q ∈ (chartAt H p).source) (a : ℝ)
    (u v : TangentSpace I p) :
    extend E (a • u + v) q = a • extend E u q + extend E v q := by
  apply chartD_injective hq
  simp only [map_add, map_smul, chartD_extend hq]

instance instMinSmooth : IsManifold I (minSmoothness ℝ 2) M := by
  rw [minSmoothness_of_isRCLikeNormedField]; infer_instance

theorem lieBracketWithin_const (e e' y : E) :
    lieBracketWithin ℝ (fun _ : E ↦ e) (fun _ : E ↦ e') univ y = 0 := by
  simp [lieBracketWithin]

theorem mvfderiv_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : M → F} {q : M}
    (h : f =ᶠ[𝓝 q] g) : d% f q = d% g q := h.mfderiv_eq

theorem mlieBracket_extend {p q : M} (hq : q ∈ (chartAt H p).source) (u v : TangentSpace I p) :
    mlieBracket I (extend E u) (extend E v) q = 0 := by
  have hnear : ∀ᶠ y in 𝓝 q, y ∈ (chartAt H p).source :=
    (chartAt H p).open_source.mem_nhds hq
  have hU : (extend E u : Π y : M, TangentSpace I y) =ᶠ[𝓝 q]
      mpullback I 𝓘(ℝ, E) (extChartAt I p) (constField (chartD I p p u)) := by
    filter_upwards [hnear] with y hy using extend_eq_mpullback hy u
  have hV : (extend E v : Π y : M, TangentSpace I y) =ᶠ[𝓝 q]
      mpullback I 𝓘(ℝ, E) (extChartAt I p) (constField (chartD I p p v)) := by
    filter_upwards [hnear] with y hy using extend_eq_mpullback hy v
  have hd : ∀ (e y : E), MDiffAt (T% (constField e)) y := by
    intro e y
    have : CMDiffAt 1 (T% (constField e)) y := by
      rw [contMDiffAt_vectorSpace_iff_contDiffAt]
      exact contDiffAt_const
    exact this.mdifferentiableAt one_ne_zero
  rw [hU.mlieBracket_vectorField_eq hV,
    ← mpullback_mlieBracket (n := ∞) (hd _ _) (hd _ _) (contMDiffAt_extChartAt' hq) (by simp)]
  have h0 : mlieBracket 𝓘(ℝ, E) (constField (chartD I p p u)) (constField (chartD I p p v))
      (extChartAt I p q) = 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact lieBracketWithin_const (chartD I p p u) (chartD I p p v) (extChartAt I p q)
  rw [mpullback_apply, h0, map_zero]

theorem eventually_mem_chart (p : M) : ∀ᶠ q in 𝓝 p, q ∈ (chartAt H p).source :=
  (chartAt H p).open_source.mem_nhds (mem_chart_source H p)

/-- The derivative of `h` along a coordinate field, written in the chart. -/
theorem mvfderiv_extend_eq [I.Boundaryless] {p : M} {h : M → ℝ} (hh : CMDiffAt 2 h p)
    (w : TangentSpace I p) :
    (fun q ↦ d% h q (extend E w q)) =ᶠ[𝓝 p]
      (fun y ↦ fderiv ℝ (h ∘ (extChartAt I p).symm) y (chartD I p p w)) ∘ extChartAt I p := by
  set φ := extChartAt I p with hφ
  set k : E → ℝ := h ∘ φ.symm with hk
  have hk2 : ContDiffAt ℝ 2 k (φ p) := by
    have := (contMDiffAt_iff.1 hh).2
    simpa [hk, hφ, I.range_eq_univ, contDiffWithinAt_univ] using this
  have hkd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ k (φ q) := by
    have h1 : ∀ᶠ y in 𝓝 (φ p), ContDiffAt ℝ 1 k y :=
      (hk2.of_le one_le_two).eventually (by simp)
    exact ((continuousAt_extChartAt p).eventually h1).mono fun q hq ↦
      hq.differentiableAt one_ne_zero
  have hloc : ∀ᶠ q in 𝓝 p, h =ᶠ[𝓝 q] k ∘ φ := by
    filter_upwards [eventually_mem_chart (H := H) p] with q hq
    filter_upwards [(chartAt H p).open_source.mem_nhds hq] with y hy
    have : φ.symm (φ y) = y := φ.left_inv (by simpa [hφ] using hy)
    simp only [hk, Function.comp_apply, this]
  filter_upwards [hloc, hkd, eventually_mem_chart (H := H) p] with q h1 h2 h3
  have h5 : MDiffAt φ q := mdifferentiableAt_extChartAt h3
  rw [mvfderiv_congr h1, mvfderiv_comp_apply q h2.mdifferentiableAt h5]
  have h6 := chartD_extend h3 w
  simp only [Function.comp_apply]
  rw [← h6, mvfderiv_eq_fderiv]
  rfl

theorem mvfderiv_extend_aux [I.Boundaryless] {p : M} {h : M → ℝ} (hh : CMDiffAt 2 h p)
    (w : TangentSpace I p) :
    MDiffAt (fun q ↦ d% h q (extend E w q)) p ∧ ∀ w' : TangentSpace I p,
      d% (fun q ↦ d% h q (extend E w q)) p w'
        = fderiv ℝ (fderiv ℝ (h ∘ (extChartAt I p).symm)) (extChartAt I p p)
            (chartD I p p w') (chartD I p p w) := by
  set φ := extChartAt I p with hφ
  set k : E → ℝ := h ∘ φ.symm with hk
  have hk2 : ContDiffAt ℝ 2 k (φ p) := by
    have := (contMDiffAt_iff.1 hh).2
    simpa [hk, hφ, I.range_eq_univ, contDiffWithinAt_univ] using this
  have hφp : MDiffAt φ p := mdifferentiableAt_extChartAt (mem_chart_source H p)
  have h1 : DifferentiableAt ℝ (fderiv ℝ k) (φ p) :=
    (hk2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ k y (chartD I p p w)) (φ p) :=
    h1.clm_apply (differentiableAt_const _)
  refine ⟨(h2.mdifferentiableAt.comp p hφp).congr_of_eventuallyEq (mvfderiv_extend_eq hh w),
    fun w' ↦ ?_⟩
  rw [mvfderiv_congr (mvfderiv_extend_eq hh w),
    mvfderiv_comp_apply p h2.mdifferentiableAt hφp, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun y ↦ fderiv ℝ k y (chartD I p p w)) (φ p) (chartD I p p w') = _
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

/-- The derivative of a `C²` function along a coordinate field is differentiable. -/
theorem mdifferentiableAt_mvfderiv_extend [I.Boundaryless] {p : M} {h : M → ℝ}
    (hh : CMDiffAt 2 h p) (w : TangentSpace I p) :
    MDiffAt (fun q ↦ d% h q (extend E w q)) p := (mvfderiv_extend_aux hh w).1

theorem contMDiffAt_mvfderiv_extend [I.Boundaryless] {p : M} {h : M → ℝ}
    (hh : CMDiffAt 2 h p) (w : TangentSpace I p) :
    CMDiffAt 1 (fun q ↦ d% h q (extend E w q)) p := by
  have hk2 : ContDiffAt ℝ 2 (h ∘ (extChartAt I p).symm) (extChartAt I p p) := by
    have := (contMDiffAt_iff.1 hh).2
    simpa [I.range_eq_univ, contDiffWithinAt_univ] using this
  have h1 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (h ∘ (extChartAt I p).symm) y (chartD I p p w))
      (extChartAt I p p) :=
    (hk2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have h2 : CMDiffAt 1 (extChartAt I p) p := contMDiffAt_extChartAt
  exact (h1.contMDiffAt.comp p h2).congr_of_eventuallyEq (mvfderiv_extend_eq hh w)

/-- Second derivatives along coordinate fields commute. -/
theorem mvfderiv_extend_comm [I.Boundaryless] {p : M} {h : M → ℝ} (hh : CMDiffAt 2 h p)
    (u v : TangentSpace I p) :
    d% (fun q ↦ d% h q (extend E v q)) p u = d% (fun q ↦ d% h q (extend E u q)) p v := by
  rw [(mvfderiv_extend_aux hh v).2, (mvfderiv_extend_aux hh u).2]
  have hk2 : ContDiffAt ℝ 2 (h ∘ (extChartAt I p).symm) (extChartAt I p p) := by
    have := (contMDiffAt_iff.1 hh).2
    simpa [I.range_eq_univ, contDiffWithinAt_univ] using this
  exact (hk2.isSymmSndFDerivAt (by simp)).eq _ _

end ZerothLaw
