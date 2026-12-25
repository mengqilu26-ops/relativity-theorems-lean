import ZerothLaw.LocalAnalysis

/-!
# Differentiating along a hypersurface of a manifold

The manifold versions of the two facts of `ZerothLaw.LocalAnalysis`, and the independence of the
tangent space of a hypersurface from the choice of a defining function.
-/

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem IsLocalDefiningFunction.freg {𝓗 U : Set M} {f : M → ℝ}
    (h : IsLocalDefiningFunction I 𝓗 U f) {p : M} (hp : p ∈ U) : FReg I p f := by
  filter_upwards [h.isOpen.mem_nhds hp] with q hq
  exact h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds hq)

theorem IsLocalDefiningFunction.mvfderiv_ne_zero {𝓗 U : Set M} {f : M → ℝ}
    (h : IsLocalDefiningFunction I 𝓗 U f) {p : M} (hp : p ∈ U) (hpH : p ∈ 𝓗) : d% f p ≠ 0 :=
  h.mfderiv_ne_zero p hp hpH

theorem FReg.contMDiffAt {p : M} {h : M → ℝ} (hh : FReg I p h) (n : ℕ) : CMDiffAt n h p :=
  hh.self_of_nhds.of_le (by exact_mod_cast le_top)

variable [I.Boundaryless]

theorem contDiffAt_chart {p : M} {h : M → ℝ} {n : ℕ∞ω} (hh : CMDiffAt n h p) :
    ContDiffAt ℝ n (h ∘ (extChartAt I p).symm) (extChartAt I p p) := by
  have := (contMDiffAt_iff.1 hh).2
  simpa [I.range_eq_univ, contDiffWithinAt_univ] using this

/-- The differential of a function in terms of the preferred chart at a nearby point `p`. -/
theorem mvfderiv_eq_chart {p : M} {h : M → ℝ} (hh : FReg I p h) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p q) ∧
      ∀ w : TangentSpace I q, d% h q w
        = fderiv ℝ (h ∘ (extChartAt I p).symm) (extChartAt I p q) (chartD I p q w) := by
  set φ := extChartAt I p with hφ
  set k : E → ℝ := h ∘ φ.symm with hk
  have hk2 : ContDiffAt ℝ 1 k (φ p) := contDiffAt_chart (hh.contMDiffAt 1)
  have hkd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ k (φ q) := by
    have h1 : ∀ᶠ y in 𝓝 (φ p), ContDiffAt ℝ 1 k y := hk2.eventually (by simp)
    exact ((continuousAt_extChartAt p).eventually h1).mono fun q hq ↦
      hq.differentiableAt one_ne_zero
  have hloc : ∀ᶠ q in 𝓝 p, h =ᶠ[𝓝 q] k ∘ φ := by
    filter_upwards [eventually_mem_chart (H := H) p] with q hq
    filter_upwards [(chartAt H p).open_source.mem_nhds hq] with y hy
    have : φ.symm (φ y) = y := φ.left_inv (by simpa [hφ] using hy)
    simp only [hk, Function.comp_apply, this]
  filter_upwards [hloc, hkd, eventually_mem_chart (H := H) p] with q h1 h2 h3
  refine ⟨h2, fun w ↦ ?_⟩
  have h5 : MDiffAt φ q := mdifferentiableAt_extChartAt h3
  rw [mvfderiv_congr h1, mvfderiv_comp_apply q h2.mdifferentiableAt h5, mvfderiv_eq_fderiv]
  rfl

theorem chartD_surjective {p q : M} (hq : q ∈ (chartAt H p).source) :
    Function.Surjective (chartD I p q) :=
  (isInvertible_mfderiv_extChartAt (I := I) (x := p) (y := q) (by simpa using hq)).surjective

theorem symm_tendsto (p : M) :
    Tendsto (extChartAt I p).symm (𝓝 (extChartAt I p p)) (𝓝 p) := by
  have := (continuousAt_extChartAt_symm (I := I) p).tendsto
  simpa using this

/-- A smooth function vanishing on `𝓗` near `p` has zero derivative in directions tangent to
`𝓗`. -/
theorem tangent_deriv_eq_zero {𝓗 U : Set M} {f : M → ℝ} (hf : IsLocalDefiningFunction I 𝓗 U f)
    {p : M} (hpU : p ∈ U) (hpH : p ∈ 𝓗) {φ : M → ℝ} (hφ : CMDiffAt 1 φ p)
    (h : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → φ q = 0) (w : TangentSpace I p) (hw : d% f p w = 0) :
    d% φ p w = 0 := by
  have hfr := hf.freg hpU
  have hd : ∀ {k : M → ℝ}, CMDiffAt 1 k p → ∀ w : TangentSpace I p, d% k p w
      = fderiv ℝ (k ∘ (extChartAt I p).symm) (extChartAt I p p) (chartD I p p w) := by
    intro k hk w
    have h1 : k =ᶠ[𝓝 p] (k ∘ (extChartAt I p).symm) ∘ extChartAt I p := by
      filter_upwards [eventually_mem_chart (H := H) p] with y hy
      have : (extChartAt I p).symm (extChartAt I p y) = y :=
        (extChartAt I p).left_inv (by simpa using hy)
      simp only [Function.comp_apply, this]
    rw [mvfderiv_congr h1, mvfderiv_comp_apply p
      ((contDiffAt_chart hk).differentiableAt one_ne_zero).mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source H p)), mvfderiv_eq_fderiv]
    rfl
  have hf1 : CMDiffAt 1 f p := by simpa using hfr.contMDiffAt 1
  have hback : (extChartAt I p).symm (extChartAt I p p) = p := by simp
  rw [hd hφ]
  refine flat_tangent (contDiffAt_chart hf1) (contDiffAt_chart hφ) ?_ ?_ ?_ _ ?_
  · simp only [Function.comp_apply, hback]
    exact (hf.mem_iff p hpU).1 hpH
  · intro h0
    refine hf.mvfderiv_ne_zero hpU hpH ?_
    ext v
    rw [hd hf1, h0]; rfl
  · filter_upwards [(symm_tendsto (I := I) p).eventually h,
      (symm_tendsto (I := I) p).eventually (hf.isOpen.mem_nhds hpU)] with x h1 h2 h3
    exact h1 ((hf.mem_iff _ h2).2 h3)
  · rw [← hd hf1]; exact hw

/-- The tangent space of a hypersurface does not depend on the defining function. -/
theorem isTangentTo_iff {𝓗 U : Set M} {f : M → ℝ} (hf : IsLocalDefiningFunction I 𝓗 U f)
    {p : M} (hpU : p ∈ U) (hpH : p ∈ 𝓗) (v : TangentSpace I p) :
    IsTangentTo I 𝓗 p v ↔ mfderiv I 𝓘(ℝ, ℝ) f p v = 0 := by
  refine ⟨?_, fun h ↦ ⟨U, f, hpU, hf, h⟩⟩
  rintro ⟨U', f', hpU', hf', hv⟩
  refine tangent_deriv_eq_zero hf' hpU' hpH (by simpa using (hf.freg hpU).contMDiffAt 1) ?_ v hv
  filter_upwards [hf.isOpen.mem_nhds hpU] with q hq h using (hf.mem_iff q hq).1 h

/-- A smooth function whose derivative vanishes in the directions tangent to `𝓗` is locally constant
on `𝓗`. -/
theorem locallyConst_of_tangent_deriv {𝓗 U : Set M} {f : M → ℝ}
    (hf : IsLocalDefiningFunction I 𝓗 U f) {p : M} (hpU : p ∈ U) (hpH : p ∈ 𝓗) {k : M → ℝ}
    (hk : FReg I p k)
    (h : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → ∀ w : TangentSpace I q, d% f q w = 0 → d% k q w = 0) :
    ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → k q = k p := by
  have hfr := hf.freg hpU
  have hf1 : CMDiffAt 1 f p := by simpa using hfr.contMDiffAt 1
  have hback : (extChartAt I p).symm (extChartAt I p p) = p := by simp
  have hsymm := symm_tendsto (I := I) p
  have htarget : ∀ᶠ x in 𝓝 (extChartAt I p p), x ∈ (extChartAt I p).target :=
    extChartAt_target_mem_nhds (I := I) p
  have key := flat_locallyConst (f := f ∘ (extChartAt I p).symm)
    (k := k ∘ (extChartAt I p).symm) (x₀ := extChartAt I p p) (contDiffAt_chart hf1)
    (by simpa only [Function.comp_apply, hback] using (hf.mem_iff p hpU).1 hpH) ?_ ?_ ?_
  · filter_upwards [(continuousAt_extChartAt (I := I) p).eventually key,
      eventually_mem_chart (H := H) p, hf.isOpen.mem_nhds hpU] with q h1 h2 h3 h4
    have h5 : (extChartAt I p).symm (extChartAt I p q) = q :=
      (extChartAt I p).left_inv (by simpa using h2)
    simp only [Function.comp_apply, h5, hback] at h1
    exact h1 ((hf.mem_iff q h3).1 h4)
  · intro h0
    refine hf.mvfderiv_ne_zero hpU hpH ?_
    ext v
    rw [(mvfderiv_eq_chart hfr).self_of_nhds.2, h0]; rfl
  · filter_upwards [hsymm.eventually (mvfderiv_eq_chart hk), htarget] with x h1 h2
    have := h1.1
    rwa [(extChartAt I p).right_inv h2] at this
  · filter_upwards [hsymm.eventually (mvfderiv_eq_chart hk), htarget,
      hsymm.eventually (mvfderiv_eq_chart hfr), hsymm.eventually h,
      hsymm.eventually (hf.isOpen.mem_nhds hpU),
      hsymm.eventually (eventually_mem_chart (H := H) p)] with x h1 h2 h3 h4 h5 h6 h7 w hw
    obtain ⟨v, rfl⟩ := chartD_surjective (I := I) h6 w
    have h8 := h1.2 v
    have h9 := h3.2 v
    rw [(extChartAt I p).right_inv h2] at h8 h9
    rw [← h8]
    exact h4 ((hf.mem_iff _ h5).2 h7) v (h9.trans hw)

end ZerothLaw
