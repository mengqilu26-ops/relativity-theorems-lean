import ZerothLaw.Regularity
import ZerothLaw.Defs
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiating along a hypersurface

Two facts about a hypersurface `𝓗` with local defining function `f`:

* a function vanishing on `𝓗` has zero derivative in the directions tangent to `𝓗`;
* a function whose derivative vanishes in the directions tangent to `𝓗`, at the points of `𝓗`, is
  locally constant on `𝓗`.
-/

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

/-! ### In a normed space -/

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_tangent {f φ : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) (hφ : ContDiffAt ℝ 1 φ x₀)
    (hf0 : f x₀ = 0) (hd : fderiv ℝ f x₀ ≠ 0) (h : ∀ᶠ x in 𝓝 x₀, f x = 0 → φ x = 0) :
    ∀ w, fderiv ℝ f x₀ w = 0 → fderiv ℝ φ x₀ w = 0 := by
  have hext : IsLocalExtrOn φ {x | f x = f x₀} x₀ := by
    left
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [h] with x hx hx'
    rw [hx (by simpa [hf0] using hx'), h.self_of_nhds hf0]
  obtain ⟨a, b, hab, h0⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt' (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
    (hφ.hasStrictFDerivAt' (hφ.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero)
  intro w hw
  have hb : b ≠ 0 := by
    rintro rfl
    have ha : a ≠ 0 := by rintro rfl; exact hab rfl
    simp only [zero_smul, add_zero] at h0
    exact hd ((smul_eq_zero.1 h0).resolve_left ha)
  have := congrArg (fun L : E →L[ℝ] ℝ ↦ L w) h0
  simp only [add_apply, smul_apply, hw, smul_zero, zero_add, zero_apply] at this
  exact (smul_eq_zero.1 this).resolve_left hb

theorem flat_locallyConst {f k : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0)
    (hd : fderiv ℝ f x₀ ≠ 0) (hk : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ k x)
    (h : ∀ᶠ x in 𝓝 x₀, f x = 0 → ∀ w, fderiv ℝ f x w = 0 → fderiv ℝ k x w = 0) :
    ∀ᶠ x in 𝓝 x₀, f x = 0 → k x = k x₀ := by
  set l := fderiv ℝ f x₀ with hl
  obtain ⟨e, he⟩ : ∃ e, l e = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, l v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hd (ContinuousLinearMap.ext hcon)
    exact ⟨(l v)⁻¹ • v, by simp [hv]⟩
  -- a change of coordinates straightening `f`
  set F : E → E := fun x ↦ x + (f x - l (x - x₀)) • e with hF
  have hF0 : F x₀ = x₀ := by simp [hF, hf0]
  have hlF : ∀ x, l (F x - x₀) = f x := by
    intro x
    simp only [hF, map_sub, map_add, map_smul, he, smul_eq_mul, mul_one]
    ring
  have hFc : ContDiffAt ℝ 1 F x₀ :=
    contDiffAt_id.add ((hf.sub (l.contDiff.contDiffAt.comp x₀
      (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have hF' : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) x₀ := by
    have h1 : HasFDerivAt f l x₀ := (hf.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun x ↦ l (x - x₀)) l x₀ :=
      l.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
    have h3 := (hasFDerivAt_id x₀).add ((h1.sub h2).smul_const e)
    refine h3.congr_fderiv ?_
    ext v
    simp
  set Φ := hFc.toOpenPartialHomeomorph F hF' one_ne_zero with hΦ
  have hΦF : ∀ x, Φ x = F x := fun x ↦ rfl
  have hx₀ : x₀ ∈ Φ.source := hFc.mem_toOpenPartialHomeomorph_source hF' one_ne_zero
  set G := Φ.symm with hG
  have hGx₀ : G x₀ = x₀ := by
    have := Φ.left_inv hx₀
    rwa [hΦF, hF0] at this
  have hx₀t : x₀ ∈ Φ.target := by
    have := Φ.map_source hx₀
    rwa [hΦF, hF0] at this
  have hGc : ContDiffAt ℝ 1 G x₀ := by
    have := hFc.to_localInverse hF' one_ne_zero
    rw [hF0] at this
    exact this
  have hGcont : Tendsto G (𝓝 x₀) (𝓝 x₀) := by
    have := hGc.continuousAt.tendsto
    rwa [hGx₀] at this
  have hfd : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x :=
    (hf.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt one_ne_zero
  have hGd : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ G y :=
    (hGc.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt one_ne_zero
  -- everything good on a ball
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hGcont.eventually hk).and (hGcont.eventually h)).and
      ((hGcont.eventually hfd).and (hGd.and (Φ.open_target.mem_nhds hx₀t))))
  have hfG : ∀ y ∈ Metric.ball x₀ r, f (G y) = l (y - x₀) := by
    intro y hy
    have h1 : F (G y) = y := Φ.right_inv (hball y hy).2.2.2
    rw [← hlF, h1]
  have hFcont : Tendsto F (𝓝 x₀) (𝓝 x₀) := by
    have := hFc.continuousAt.tendsto
    rwa [hF0] at this
  filter_upwards [hFcont.eventually (Metric.ball_mem_nhds x₀ hr), Φ.open_source.mem_nhds hx₀]
    with x hx hxs hfx
  set v := F x - x₀ with hv
  have hlv : l v = 0 := by rw [hv, hlF, hfx]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • v ∈ Metric.ball x₀ r := by
    intro t ht
    have h1 : ‖v‖ < r := by simpa [hv, dist_eq_norm] using hx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) h1
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ k (G (x₀ + t • v))) 0 t := by
    intro t ht
    have hb := hball _ (hseg t ht)
    set y := x₀ + t • v with hy
    have h1 : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    have h2 : HasDerivAt (fun t : ℝ ↦ G (x₀ + t • v)) (fderiv ℝ G y v) t :=
      hb.2.2.1.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t : ℝ ↦ k (G (x₀ + t • v))) (fderiv ℝ k (G y) (fderiv ℝ G y v)) t :=
      hb.1.1.hasFDerivAt.comp_hasDerivAt t h2
    have h4 : f (G y) = 0 := by
      rw [hfG y (hseg t ht), hy]; simp [hlv]
    have h5 : fderiv ℝ f (G y) (fderiv ℝ G y v) = 0 := by
      have h6 : HasFDerivAt (fun z ↦ f (G z)) ((fderiv ℝ f (G y)).comp (fderiv ℝ G y)) y :=
        hb.2.1.hasFDerivAt.comp y hb.2.2.1.hasFDerivAt
      have h7 : HasFDerivAt (fun z ↦ f (G z)) l y := by
        have h8 : HasFDerivAt (fun z ↦ l (z - x₀)) l y :=
          l.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
        refine h8.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds (hseg t ht)] with z hz using hfG z hz
      have := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) (h6.unique h7)
      simpa [hlv] using this
    rwa [hb.1.2 h4 _ h5] at h3
  have hconst := constant_of_has_deriv_right_zero (f := fun t : ℝ ↦ k (G (x₀ + t • v)))
    (a := 0) (b := 1) (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (by simp)
  have h9 : G (F x) = x := Φ.left_inv hxs
  simpa [hv, h9, hGx₀] using hconst

end Flat

end ZerothLaw
