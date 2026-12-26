import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Reparametrizations of the null coordinates

The area radius `r₀ - u + v` of the spheres of the light cones of Minkowski space vanishes away from
the slab `0 ≤ u ≤ a`, `0 ≤ v`. We replace it by `r₀ - U u + W v`, with increasing smooth functions
`U`, `W` which are the identity near the slab and for which the radius is positive everywhere.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace ShortPulse

/-- A smooth increasing function, bounded above by `3`, which is the identity on `x ≤ 1`. -/
def bend (x : ℝ) : ℝ :=
  x + Real.smoothTransition (x - 1) * (3 - Real.exp (-x) - x)

theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ ↦ Real.smoothTransition (x - 1) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  exact contDiff_id.add
    (h1.mul ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)).sub contDiff_id))

theorem bend_eq {x : ℝ} (hx : x ≤ 1) : bend x = x := by
  rw [bend, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem bend_lt (x : ℝ) : bend x < 3 := by
  have he := Real.exp_pos (-x)
  have h0 := Real.smoothTransition.nonneg (x - 1)
  have h1 := Real.smoothTransition.le_one (x - 1)
  rcases lt_or_ge x 2 with hx | hx
  · rw [bend]
    rcases h1.lt_or_eq with h2 | h2
    · nlinarith [mul_nonneg h0 he.le, mul_pos (sub_pos.2 h2) (show 0 < 3 - x by linarith)]
    · rw [h2]; linarith
  · rw [bend, Real.smoothTransition.one_of_one_le (by linarith)]
    linarith

theorem deriv_bend_pos (x : ℝ) : 0 < deriv bend x := by
  set s : ℝ → ℝ := fun x ↦ Real.smoothTransition (x - 1) with hs
  have hsd : Differentiable ℝ s :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      (contDiff_id.sub contDiff_const)).differentiable (by simp)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have h : HasDerivAt bend (1 + (deriv s x * (3 - Real.exp (-x) - x) +
      s x * (0 - -Real.exp (-x) - 1))) x :=
    (hasDerivAt_id x).add ((hsd x).hasDerivAt.mul
      (((hasDerivAt_const x 3).sub hexp).sub (hasDerivAt_id x)))
  rw [h.deriv]
  have he := Real.exp_pos (-x)
  have h0 : 0 ≤ s x := Real.smoothTransition.nonneg _
  have h1 : s x ≤ 1 := Real.smoothTransition.le_one _
  have hmono : Monotone s := fun y z hyz ↦ Real.smoothTransition.monotone (by linarith)
  have hd : 0 ≤ deriv s x := hmono.deriv_nonneg
  have key : 0 ≤ deriv s x * (3 - Real.exp (-x) - x) := by
    rcases le_or_gt x 1 with hx | hx
    · have hm : IsLocalMin s x := Eventually.of_forall fun y ↦ by
        have : s x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [this]; exact Real.smoothTransition.nonneg _
      rw [IsLocalMin.deriv_eq_zero hm, zero_mul]
    rcases le_or_gt 2 x with hx2 | hx2
    · have hm : IsLocalMax s x := Eventually.of_forall fun y ↦ by
        have : s x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
        rw [this]; exact Real.smoothTransition.le_one _
      rw [IsLocalMax.deriv_eq_zero hm, zero_mul]
    · have : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      exact mul_nonneg hd (by linarith)
  rcases h1.lt_or_eq with h2 | h2
  · nlinarith [mul_nonneg h0 he.le]
  · rw [h2] at *
    linarith

/-- Reparametrizations `U`, `W` of the null coordinates, equal to the identity near the slab, such
that the radius `r₀ - U u + W v` is positive everywhere. -/
structure Reparam (r₀ a : ℝ) where
  U : ℝ → ℝ
  W : ℝ → ℝ
  U_smooth : ContDiff ℝ ∞ U
  W_smooth : ContDiff ℝ ∞ W
  U_pos : ∀ u, 0 < deriv U u
  W_pos : ∀ v, 0 < deriv W v
  U_eq : ∃ c, a < c ∧ ∀ u < c, U u = u
  W_eq : ∃ c < 0, ∀ v > c, W v = v
  radius_pos : ∀ u v, 0 < r₀ - U u + W v

/-- The reparametrizations exist as soon as `a < r₀`. -/
def reparam {r₀ a : ℝ} (har : a < r₀) : Reparam r₀ a :=
  let e := (r₀ - a) / 6
  have he : 0 < e := by simp only [e]; linarith
  have h1 : ∀ x, HasDerivAt bend (deriv bend x) x := fun x ↦
    (contDiff_bend.differentiable (by simp) x).hasDerivAt
  { U := fun u ↦ a + e * bend ((u - a) / e)
    W := fun v ↦ -(e * bend (-v / e))
    U_smooth := contDiff_const.add (contDiff_const.mul
      (contDiff_bend.comp ((contDiff_id.sub contDiff_const).div_const e)))
    W_smooth := (contDiff_const.mul (contDiff_bend.comp (contDiff_neg.div_const e))).neg
    U_pos := fun u ↦ by
      have h2 : HasDerivAt (fun u : ℝ ↦ (u - a) / e) (1 / e) u :=
        ((hasDerivAt_id u).sub_const a).div_const e
      have h := (((h1 _).comp u h2).const_mul e).const_add a
      have h3 := h.deriv
      simp only [Function.comp_def] at h3
      rw [h3]
      have := deriv_bend_pos ((u - a) / e)
      positivity
    W_pos := fun v ↦ by
      have h2 : HasDerivAt (fun v : ℝ ↦ -v / e) (-1 / e) v := (hasDerivAt_neg v).div_const e
      have h := (((h1 _).comp v h2).const_mul e).neg
      have h3 : deriv (fun v ↦ -(e * bend (-v / e))) v = _ := h.deriv
      rw [h3]
      have h4 : -(e * (deriv bend (-v / e) * (-1 / e))) = deriv bend (-v / e) := by field_simp
      rw [h4]
      exact deriv_bend_pos _
    U_eq := ⟨a + e, by linarith, fun u hu ↦ by
      rw [bend_eq ((div_le_one he).2 (by linarith))]
      field_simp
      ring⟩
    W_eq := ⟨-e, by linarith, fun v hv ↦ by
      rw [bend_eq ((div_le_one he).2 (by linarith))]
      field_simp⟩
    radius_pos := fun u v ↦ by
      have h2 := mul_lt_mul_of_pos_left (bend_lt ((u - a) / e)) he
      have h3 := mul_lt_mul_of_pos_left (bend_lt (-v / e)) he
      have h4 : e * 3 = (r₀ - a) / 2 := by simp only [e]; ring
      linarith }

end ShortPulse
