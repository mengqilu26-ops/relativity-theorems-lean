import TrappedSurfaceFormation.Regularity

/-!
# Comparison of a development with its characteristic data
-/

open Bundle Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Matrix

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl}

/-! ### Comparison with the characteristic data -/

/-- Evaluation of a differentiable family of bilinear forms. -/
theorem differentiableAt_apply_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {h : ℝ → E → F →L[ℝ] F →L[ℝ] ℝ} {s : ℝ} {x : E}
    (H : DifferentiableAt ℝ (fun z : ℝ × E ↦ h z.1 z.2) (s, x)) (y z : F) :
    DifferentiableAt ℝ (fun t ↦ h t x y z) s := by
  let i1 : NormedAddCommGroup (F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let i2 : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let i3 : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ ((t, x) : ℝ × E)) s := by fun_prop
  have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ h t x) s :=
    DifferentiableAt.comp (g := fun z : ℝ × E ↦ h z.1 z.2) (f := fun t : ℝ ↦ ((t, x) : ℝ × E)) s H h1
  exact (h2.clm_apply (differentiableAt_const y)).clm_apply (differentiableAt_const z)

section Data

variable {r₀ δ a : ℝ} {D : CharDatum r₀ δ} {N : DoubleNull S}

theorem gram_eq_datum (hdev : IsDevelopment D a S N) {v : ℝ} (hv : v ∈ Icc 0 δ) (θ : S2) :
    gram S (0, v, θ) = D.gram v θ := by
  ext i j
  exact hdev.outgoing_metric v hv θ (bas θ i) (bas θ j)

theorem differentiable_datum_gram (D : CharDatum r₀ δ) (θ : S2) (i j : Fin 2) :
    Differentiable ℝ fun s ↦ D.gram s θ i j := by
  intro s
  have hθ : (θ : E3) ≠ 0 := by
    intro h
    have := θ.2
    simp [h] at this
  have hopen : IsOpen {z : ℝ × E3 | z.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  exact differentiableAt_apply_apply
    ((D.smooth.contDiffAt (hopen.mem_nhds hθ)).differentiableAt (by simp)) _ _

theorem nullForm_eq_datum (hδ : 0 < δ) (hdev : IsDevelopment D a S N) {v : ℝ} (hv : v ∈ Icc 0 δ)
    (θ : S2) : nullForm S dv (0, v, θ) = D.chi v θ := by
  ext i j
  rw [nullForm_dv N]
  change _ = deriv (fun s ↦ D.gram s θ i j) v / 2
  congr 1
  have h1 := (hasDerivAt_gram S 0 v θ i j).differentiableAt.hasDerivAt.hasDerivWithinAt
    (s := Icc 0 δ)
  have h2 := (differentiable_datum_gram D θ i j v).hasDerivAt.hasDerivWithinAt (s := Icc 0 δ)
  have h3 := h1.congr (f₁ := fun s ↦ D.gram s θ i j)
    (fun s hs ↦ by rw [gram_eq_datum hdev hs]) (by rw [gram_eq_datum hdev hv])
  exact (uniqueDiffOn_Icc hδ v hv).eq_deriv _ h3 h2

theorem shearSq_eq_datum (hδ : 0 < δ) (hdev : IsDevelopment D a S N) {v : ℝ} (hv : v ∈ Icc 0 δ)
    (θ : S2) : shearSq S dv (0, v, θ) = D.shearSq v θ := by
  rw [shearSq, CharDatum.shearSq, gram_eq_datum hdev hv, nullForm_eq_datum hδ hdev hv]

theorem integral_shearSq_eq (hδ : 0 < δ) (hdev : IsDevelopment D a S N) (θ : S2) :
    ∫ v in (0 : ℝ)..δ, shearSq S dv (0, v, θ) = ∫ v in (0 : ℝ)..δ, D.shearSq v θ := by
  refine intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [uIcc_of_le hδ.le] at hv
  exact shearSq_eq_datum hδ hdev hv θ

/-- On the incoming cone the outgoing expansion is that of the Minkowski cone. -/
theorem expansion_incoming (hdev : IsDevelopment D a S N) (har : a < r₀) {u : ℝ}
    (hu : u ∈ Icc 0 a) (θ : S2) : expansion S dv (u, 0, θ) = 2 / (r₀ - u) := by
  have hρ : 0 < r₀ - u := by linarith [hu.2]
  have hG := gram_det_pos N (u, 0, θ)
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ round θ (bas θ i) (bas θ j) with hR
  have h1 : gram S (u, 0, θ) = (r₀ - u) ^ 2 • R := by
    ext i j
    exact hdev.incoming_metric u hu θ (bas θ i) (bas θ j)
  have h2 : nullForm S dv (u, 0, θ) = (r₀ - u) • R := by
    ext i j
    exact hdev.incoming_chi u hu θ (bas θ i) (bas θ j)
  have hdet : R.det ≠ 0 := by
    intro h
    rw [h1, Matrix.det_smul, h, mul_zero] at hG
    exact lt_irrefl _ hG
  rw [expansion, gTr_eq, h1, h2]
  simp only [Matrix.det_smul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
  rw [Matrix.det_fin_two] at hdet ⊢
  field_simp
  ring

end Data

end ShortPulse
