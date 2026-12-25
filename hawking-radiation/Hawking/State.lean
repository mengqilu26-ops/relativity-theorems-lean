import Hawking.Defs

/-! # Cauchy–Schwarz for a state -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

variable {V : ℝ → ℝ} {vs u₁ v₁ : ℝ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Expectation of `N(g + k)` expanded. -/
theorem number_add (F : ModeFieldState V vs u₁ v₁ A) (g k : modeSpace V vs) :
    F.number (g + k) = F.number g + F.number k
      + (F.φ (star (F.a g) * F.a k)).re + (F.φ (star (F.a k) * F.a g)).re := by
  simp only [ModeFieldState.number, map_add, star_add, add_mul, mul_add, Complex.add_re]
  ring

theorem number_nonneg (F : ModeFieldState V vs u₁ v₁ A) (g : modeSpace V vs) :
    0 ≤ F.number g := F.nonneg _

/-- The cross terms are controlled by Cauchy–Schwarz. -/
theorem cross_sq_le (F : ModeFieldState V vs u₁ v₁ A) (g k : modeSpace V vs) :
    ((F.φ (star (F.a g) * F.a k)).re + (F.φ (star (F.a k) * F.a g)).re) ^ 2
      ≤ 4 * F.number g * F.number k := by
  set x := F.a g
  set y := F.a k
  have key : ∀ t : ℝ, 0 ≤ F.number g * (t * t)
      + ((F.φ (star x * y)).re + (F.φ (star y * x)).re) * t + F.number k := by
    intro t
    have h := F.nonneg ((t : ℂ) • x + y)
    have e : star ((t : ℂ) • x + y) * ((t : ℂ) • x + y)
        = ((t * t : ℝ) : ℂ) • (star x * x) + (t : ℂ) • (star x * y) + (t : ℂ) • (star y * x)
          + star y * y := by
      simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
      module
    rw [e] at h
    simp only [map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul] at h
    simp only [ModeFieldState.number]
    change 0 ≤ (F.φ (star x * x)).re * (t * t) + _ * t + (F.φ (star y * y)).re
    linarith
  have := discrim_le_zero key
  rw [discrim] at this
  linarith

/-- The cross terms are complex conjugates of each other (polarisation). -/
theorem cross_re_eq (F : ModeFieldState V vs u₁ v₁ A) (g k : modeSpace V vs) :
    (F.φ (star (F.a k) * F.a g)).re = (F.φ (star (F.a g) * F.a k)).re := by
  set x := F.a g
  set y := F.a k
  have h := F.real (x + I • y)
  have hx := F.real x
  have hy := F.real y
  have e : star (x + I • y) * (x + I • y)
      = star x * x + I • (star x * y) - I • (star y * x) + star y * y := by
    have h1 : I • I • (star y * y) = -(star y * y) := by rw [smul_smul, Complex.I_mul_I]; simp
    simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Complex.star_def, Complex.conj_I, neg_smul, neg_mul, smul_add, smul_neg, h1]
    abel
  rw [e] at h
  simp only [map_add, map_sub, map_smul, smul_eq_mul, Complex.add_im, Complex.sub_im,
    Complex.I_mul_im] at h
  linarith

/-- Modes with asymptotically vanishing occupation can be dropped. -/
theorem number_add_tendsto (F : ModeFieldState V vs u₁ v₁ A) {g k : ℝ → modeSpace V vs} {n : ℝ}
    (hg : Tendsto (fun s => F.number (g s)) atTop (𝓝 n))
    (hk : Tendsto (fun s => F.number (k s)) atTop (𝓝 0)) :
    Tendsto (fun s => F.number (g s + k s)) atTop (𝓝 n) := by
  have h1 : Tendsto (fun s => 4 * F.number (g s) * F.number (k s)) atTop (𝓝 0) := by
    simpa using (hg.const_mul 4).mul hk
  have h2 : Tendsto (fun s => ((F.φ (star (F.a (g s)) * F.a (k s))).re
      + (F.φ (star (F.a (k s)) * F.a (g s))).re) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun s => cross_sq_le F (g s) (k s)) h1
  have h3 : Tendsto (fun s => ((F.φ (star (F.a (g s)) * F.a (k s))).re
      + (F.φ (star (F.a (k s)) * F.a (g s))).re)) atTop (𝓝 0) := by
    have := h2.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 this
  have := (hg.add hk).add h3
  simp only [add_zero] at this
  refine this.congr fun s => ?_
  rw [number_add]; ring

/-- The version with occupied, uncorrelated modes. -/
theorem number_add_tendsto' (F : ModeFieldState V vs u₁ v₁ A) {g k : ℝ → modeSpace V vs} {n m : ℝ}
    (hg : Tendsto (fun s => F.number (g s)) atTop (𝓝 n))
    (hk : Tendsto (fun s => F.number (k s)) atTop (𝓝 m))
    (hx : Tendsto (fun s => F.φ (star (F.a (g s)) * F.a (k s))) atTop (𝓝 0)) :
    Tendsto (fun s => F.number (g s + k s)) atTop (𝓝 (n + m)) := by
  have h3 : Tendsto (fun s => (F.φ (star (F.a (g s)) * F.a (k s))).re) atTop (𝓝 0) := by
    have := (Complex.continuous_re.tendsto 0).comp hx
    rwa [Complex.zero_re] at this
  have := (hg.add hk).add (h3.add h3)
  simp only [add_zero] at this
  refine this.congr fun s => ?_
  rw [number_add, cross_re_eq]; ring

end Hawking
