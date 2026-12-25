import StaticUniqueness.Conformal

/-!
# Auxiliary lemmas for `FlatEndgame`: calculus of `pd univ`
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem flat_pd_eq (i : Fin 3) (f : E3 → ℝ) (x : E3) :
    pd univ i f x = fderiv ℝ f x (bv i) := by
  simp [pd, fderivWithin_univ]

theorem flat_pd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f x = pd univ i g x := by
  rw [flat_pd_eq, flat_pd_eq, h.fderiv_eq]

theorem flat_pd_smooth {f : E3 → ℝ} {x : E3} (h : ContDiffAt ℝ ∞ f x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (pd univ i f) x := by
  have : pd univ i f = fun y => fderiv ℝ f y (bv i) := by
    funext y; exact flat_pd_eq i f y
  rw [this]
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem flat_pd_hasFDerivAt {f : E3 → ℝ} {f' : E3 →L[ℝ] ℝ} {x : E3} (h : HasFDerivAt f f' x)
    (i : Fin 3) : pd univ i f x = f' (bv i) := by
  rw [flat_pd_eq, h.fderiv]

theorem flat_pd_comp {f : E3 → ℝ} {g : ℝ → ℝ} {g' : ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : HasDerivAt g g' (f x)) (i : Fin 3) :
    pd univ i (fun y => g (f y)) x = g' * pd univ i f x := by
  refine (flat_pd_hasFDerivAt (hg.comp_hasFDerivAt x hf.hasFDerivAt) i).trans ?_
  rw [flat_pd_eq]
  simp

theorem flat_pd_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y * g y) x = pd univ i f x * g x + f x * pd univ i g x := by
  refine (flat_pd_hasFDerivAt (hf.hasFDerivAt.mul hg.hasFDerivAt) i).trans ?_
  rw [flat_pd_eq, flat_pd_eq]
  simp; ring

theorem flat_pd_sum {f : Fin 3 → E3 → ℝ} {x : E3} (hf : ∀ k, DifferentiableAt ℝ (f k) x)
    (i : Fin 3) : pd univ i (fun y => ∑ k, f k y) x = ∑ k, pd univ i (f k) x := by
  rw [flat_pd_hasFDerivAt (HasFDerivAt.fun_sum fun k _ => (hf k).hasFDerivAt) i]
  simp [flat_pd_eq]

theorem flat_clm_ext {L : E3 →L[ℝ] ℝ} (h : ∀ i, L (bv i) = 0) : L = 0 := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_
  simpa using h i

/-- A function with vanishing partial derivatives on a preconnected open set is constant. -/
theorem flat_const {Ω : Set E3} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {f : E3 → ℝ}
    (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (h : ∀ x ∈ Ω, ∀ i, pd univ i f x = 0)
    {x y : E3} (hx : x ∈ Ω) (hy : y ∈ Ω) : f x = f y := by
  refine hΩ.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hconn
    (fun z hz => (hf z hz).differentiableWithinAt) (fun z hz => ?_) hx hy
  exact flat_clm_ext fun i => by rw [← flat_pd_eq]; exact h z hz i

theorem flat_pd_coord (i j : Fin 3) (x : E3) :
    pd univ i (fun y : E3 => y j) x = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : E3 => y j) (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
  rw [flat_pd_hasFDerivAt h i]
  simp [eq_comm]

theorem flat_diff_coord (j : Fin 3) (x : E3) : DifferentiableAt ℝ (fun y : E3 => y j) x :=
  (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).differentiableAt

end StaticUniqueness
