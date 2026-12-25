import KerrModeStability.RealFreqTransform

/-!
# Real frequencies: energy current of the transformed equation and conclusion for the radial ODE

On the imaginary axis `ζ = -2iωy/d` the pair `(a, b)(y) = (h, g)(ζ)` satisfies
`a' = -b/y`, `((y-d) b)' = 2iω(2(d+r₋) - y) b + (real + 2iω(y-d-r₋)) a`, and
`J = Im((y-d) b ā) - ω (y² - 2(d+r₋)y) |a|²` is constant on `y > 0`.  At `y = d` it is
`ω d (d+2r₋) |a(d)|²`, and `limsup ω J ≤ 0` at infinity because `b → 0` (Riemann-Lebesgue).
Hence `a(d) = 0`, for either sign of `ω (ω - mΩ_H)`.  Uniqueness at the regular singular point
`y = d`, applied in the direction of the open half plane, gives `h = 0`.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

variable {d rm w k L : ℝ}

/-- Coefficient of `h` in the second equation of the system. -/
def rfQ (d rm w k L : ℝ) (ζ : ℂ) : ℂ :=
  ζ * (2 * Complex.I * w * d ^ 2 - d + 4 * Complex.I * w * rm * d + 2 * Complex.I * k)
    - 2 * Complex.I * w * (d + rm) - L

/-- The transform vanishes at `y = d`. -/
theorem rf_energy (hd : 0 < d) (hrm : 0 ≤ rm) (hw : w ≠ 0) {h g : ℂ → ℂ}
    (hh : ContinuousOn h {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0}) (hg : ContinuousOn g {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0})
    (h1 : ∀ ζ : ℂ, 0 < ζ.re → HasDerivAt h (-g ζ / ζ) ζ)
    (h2 : ∀ ζ : ℂ, 0 < ζ.re → HasDerivAt (fun ζ => (ζ + 2 * Complex.I * w) * g ζ)
        ((d * ζ + 4 * Complex.I * w * (d + rm)) * g ζ + rfQ d rm w k L ζ * h ζ) ζ)
    (hlim : Tendsto (fun t : ℝ => g (t * Complex.I)) (cocompact ℝ) (𝓝 0)) :
    h (-(2 * Complex.I * w)) = 0 := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  set ζ : ℝ → ℂ := fun y => ((-(2 * w / d) * y : ℝ) : ℂ) * Complex.I with hζ
  have hζre : ∀ y, (ζ y).re = 0 := fun y => by simp [hζ]
  have hζ0 : ∀ y, 0 < y → ζ y ≠ 0 := fun y hy => by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero (neg_ne_zero.2 ?_) hy.ne'))
      Complex.I_ne_zero
    exact div_ne_zero (mul_ne_zero two_ne_zero hw) hd.ne'
  have hζd : ∀ y, HasDerivAt ζ (((-(2 * w / d) : ℝ) : ℂ) * Complex.I) y := fun y => by
    have := ((hasDerivAt_id y).const_mul (-(2 * w / d))).ofReal_comp.mul_const Complex.I
    simpa [hζ] using this
  have hcomp : ∀ {f φ : ℂ → ℂ}, ContinuousOn f {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} →
      ContinuousOn φ {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} → (∀ ζ : ℂ, 0 < ζ.re → HasDerivAt f (φ ζ) ζ) →
      ∀ y, 0 < y → HasDerivAt (fun y => f (ζ y))
        (((-(2 * w / d) : ℝ) : ℂ) * Complex.I * φ (ζ y)) y := by
    intro f φ hf hφ hfd y hy
    have := (rf_boundary hf hφ hfd (hζre y).ge (hζ0 y hy)).scomp y (hζd y).hasDerivWithinAt
      (s := univ) (fun x _ => (hζre x).ge)
    simpa [Function.comp_def] using this
  set a : ℝ → ℂ := fun y => h (ζ y) with ha
  set b : ℝ → ℂ := fun y => g (ζ y) with hb
  have hφ1 : ContinuousOn (fun ζ => -g ζ / ζ) {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} :=
    hg.neg.div continuousOn_id fun ζ hζ => hζ.2
  have hQc : Continuous (rfQ d rm w k L) := by unfold rfQ; fun_prop
  have hφ2 : ContinuousOn (fun ζ => (d * ζ + 4 * Complex.I * w * (d + rm)) * g ζ +
      rfQ d rm w k L ζ * h ζ) {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} :=
    ((Continuous.continuousOn (by fun_prop)).mul hg).add (hQc.continuousOn.mul hh)
  have hf2 : ContinuousOn (fun ζ => (ζ + 2 * Complex.I * w) * g ζ)
      {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} := (Continuous.continuousOn (by fun_prop)).mul hg
  have da : ∀ y, 0 < y → HasDerivAt a (-b y / y) y := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    refine (hcomp hh hφ1 h1 y hy).congr_deriv ?_
    simp only [hb, hζ]
    generalize g _ = G
    push_cast
    field_simp
  have dB : ∀ y, 0 < y → HasDerivAt (fun y : ℝ => ((y : ℂ) - d) * b y)
      ((-(2 * Complex.I * w * y) + 4 * Complex.I * w * (d + rm)) * b y +
        rfQ d rm w k L (ζ y) * a y) y := by
    intro y hy
    have hc : ((-(2 * w / d) : ℝ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (neg_ne_zero.2
        (div_ne_zero (mul_ne_zero two_ne_zero hw) hd.ne'))) Complex.I_ne_zero
    have key := (hcomp hf2 hφ2 h2 y hy).div_const (((-(2 * w / d) : ℝ) : ℂ) * Complex.I)
    have e : (fun y : ℝ => ((y : ℂ) - d) * b y) = fun y : ℝ =>
        ((ζ y + 2 * Complex.I * w) * g (ζ y)) / (((-(2 * w / d) : ℝ) : ℂ) * Complex.I) := by
      funext x
      rw [eq_div_iff hc]
      simp only [hb, hζ]
      generalize g _ = G
      push_cast
      field_simp
      ring
    rw [e]
    refine key.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hc]
    have e2 : (d : ℂ) * ζ y = -(2 * Complex.I * w * y) := by
      simp only [hζ]; push_cast; field_simp
    simp only [hb, ha]
    rw [e2]
  -- value of the coefficient
  have hQv : ∀ y, rfQ d rm w k L (ζ y) =
      ((4 * w ^ 2 * (d + 2 * rm) * y + 4 * w * k * y / d - L : ℝ) : ℂ) +
        ((2 * w * (y - d - rm) : ℝ) : ℂ) * Complex.I := by
    intro y
    simp only [rfQ, hζ]
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  -- the current
  set J : ℝ → ℝ := fun y => ((((y : ℂ) - d) * b y) * (starRingEnd ℂ) (a y)).im -
    w * (y ^ 2 - 2 * (d + rm) * y) * Complex.normSq (a y) with hJ
  have dJ : ∀ y, 0 < y → HasDerivAt J 0 y := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have a1 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y ((dB y hy).mul (da y hy).star)
    have a2 : HasDerivAt (fun y => Complex.normSq (a y))
        (2 * ((a y).re * (-b y / y).re + (a y).im * (-b y / y).im)) y := by
      have r1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (da y hy)
      have r2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (da y hy)
      have := (r1.mul r1).add (r2.mul r2)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · simp only [Function.comp, Complex.reCLM_apply, Complex.imCLM_apply]; ring
      · simp [Complex.normSq_apply]
    have a3 : HasDerivAt (fun y : ℝ => w * (y ^ 2 - 2 * (d + rm) * y))
        (w * (2 * y - 2 * (d + rm))) y := by
      have := (((hasDerivAt_id y).pow 2).sub ((hasDerivAt_id y).const_mul (2 * (d + rm)))).const_mul w
      refine this.congr_deriv ?_
      simp
    refine (a1.sub (a3.mul a2)).congr_deriv ?_
    rw [hQv]
    have e : -b y / (y : ℂ) = ((y⁻¹ : ℝ) : ℂ) * (-b y) := by push_cast; field_simp
    rw [e]
    have hy1 : y ≠ 0 := hy.ne'
    simp only [Complex.imCLM_apply, Complex.star_def, Complex.normSq_apply, Complex.mul_im,
      Complex.mul_re, Complex.add_im, Complex.add_re, Complex.neg_re, Complex.neg_im,
      Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    generalize (b y).re = p
    generalize (b y).im = q
    generalize (a y).re = r
    generalize (a y).im = s
    field_simp
    ring
  have hconst : ∀ y, 0 < y → J y = J d := by
    intro y hy
    have := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := J)
      (f' := fun _ => 0) (C := 0) (fun x hx => (dJ x hx).hasDerivWithinAt) (by simp)
      (mem_Ioi.2 hd) (mem_Ioi.2 hy)
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hJd : w * J d = w ^ 2 * (d * (d + 2 * rm)) * Complex.normSq (a d) := by
    simp only [hJ, sub_self, zero_mul, Complex.zero_im]
    ring
  have hub : ∀ y, 4 * (d + rm) ≤ y → w * J y ≤ ‖b y‖ ^ 2 / 2 := by
    intro y hy
    have hy0 : 0 < y := by linarith
    have hn : Complex.normSq (a y) = ‖a y‖ ^ 2 := Complex.normSq_eq_norm_sq _
    have t1 : w * ((((y : ℂ) - d) * b y) * (starRingEnd ℂ) (a y)).im ≤
        |w| * (y * ‖b y‖ * ‖a y‖) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) (abs_nonneg _)
      rw [norm_mul, norm_mul, RCLike.norm_conj, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      gcongr
      linarith
    have t2 : w ^ 2 * (y ^ 2 / 2) * ‖a y‖ ^ 2 ≤
        w ^ 2 * (y ^ 2 - 2 * (d + rm) * y) * ‖a y‖ ^ 2 := by
      gcongr
      nlinarith
    have t3 : w * J y = w * ((((y : ℂ) - d) * b y) * (starRingEnd ℂ) (a y)).im -
        w ^ 2 * (y ^ 2 - 2 * (d + rm) * y) * ‖a y‖ ^ 2 := by
      simp only [hJ]; rw [hn]; ring
    rw [t3]
    have t4 := sq_nonneg (|w| * y * ‖a y‖ - ‖b y‖)
    have t5 : (|w| * y * ‖a y‖) ^ 2 = w ^ 2 * y ^ 2 * ‖a y‖ ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    nlinarith
  have hblim : Tendsto (fun y => ‖b y‖ ^ 2 / 2) atTop (𝓝 0) := by
    have hs : Tendsto (fun y : ℝ => -(2 * w / d) * y) atTop (cocompact ℝ) :=
      ((Homeomorph.mulLeft₀ (-(2 * w / d)) (neg_ne_zero.2
        (div_ne_zero (mul_ne_zero two_ne_zero hw) hd.ne'))).isClosedEmbedding.tendsto_cocompact).comp
        atTop_le_cocompact
    have := (((hlim.comp hs).norm).pow 2).div_const 2
    simpa [Function.comp_def, hb, hζ] using this
  have hle : w * J d ≤ 0 := by
    refine ge_of_tendsto hblim ?_
    filter_upwards [eventually_ge_atTop (4 * (d + rm)), eventually_gt_atTop 0] with y hy hy0
    rw [← hconst y hy0]
    exact hub y hy
  rw [hJd] at hle
  have hpos : 0 < w ^ 2 * (d * (d + 2 * rm)) := by positivity
  have hz : Complex.normSq (a d) = 0 :=
    le_antisymm (by by_contra hcon; push Not at hcon; nlinarith [mul_pos hpos hcon])
      (Complex.normSq_nonneg _)
  have := Complex.normSq_eq_zero.1 hz
  simp only [ha, hζ] at this
  convert this using 2
  push_cast
  field_simp

/-- Uniqueness at the regular singular point `ζ₀ = -2iω`, into the open half plane. -/
theorem rf_unique (hd : 0 < d) (hw : w ≠ 0) {h g : ℂ → ℂ}
    (hh : ContinuousOn h {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0}) (hg : ContinuousOn g {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0})
    (h1 : ∀ ζ : ℂ, 0 < ζ.re → HasDerivAt h (-g ζ / ζ) ζ)
    (h2 : ∀ ζ : ℂ, 0 < ζ.re → HasDerivAt (fun ζ => (ζ + 2 * Complex.I * w) * g ζ)
        ((d * ζ + 4 * Complex.I * w * (d + rm)) * g ζ + rfQ d rm w k L ζ * h ζ) ζ)
    (h0 : h (-(2 * Complex.I * w)) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, 0 < x → x < ε → h (-(2 * Complex.I * w) + x) = 0 := by
  set p : ℝ → ℂ := fun x => -(2 * Complex.I * w) + x with hp
  have hpre : ∀ x, (p x).re = x := fun x => by simp [hp]
  have hpim : ∀ x, (p x).im = -(2 * w) := fun x => by simp [hp]
  have hpn : ∀ x, 2 * |w| ≤ ‖p x‖ := fun x => by
    have := Complex.abs_im_le_norm (p x)
    rw [hpim, abs_neg, abs_mul, abs_two] at this
    exact this
  have hw0 : 0 < 2 * |w| := by have := abs_pos.2 hw; positivity
  have hp0 : ∀ x, p x ≠ 0 := fun x hx => by
    have := hpn x; rw [hx, norm_zero] at this; linarith
  have hpd : ∀ x, HasDerivAt p 1 x := fun x => (rf_ofReal x).const_add _
  have hpc : Continuous p := by fun_prop
  have hmaps : MapsTo p (Icc 0 1) {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} := fun x hx =>
    ⟨by rw [hpre]; exact hx.1, hp0 x⟩
  have hcomp : ∀ {f φ : ℂ → ℂ}, ContinuousOn f {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} →
      ContinuousOn φ {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} → (∀ ζ : ℂ, 0 < ζ.re → HasDerivAt f (φ ζ) ζ) →
      ∀ x, 0 ≤ x → HasDerivWithinAt (fun x => f (p x)) (φ (p x)) (Ici 0) x := by
    intro f φ hf hφ hfd x hx
    have := (rf_boundary hf hφ hfd (by rw [hpre]; exact hx) (hp0 x)).scomp x
      (hpd x).hasDerivWithinAt (s := Ici 0)
      (fun y (hy : 0 ≤ y) => show 0 ≤ (p y).re by rw [hpre]; exact hy)
    simpa [Function.comp_def] using this
  have hφ1 : ContinuousOn (fun ζ => -g ζ / ζ) {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} :=
    hg.neg.div continuousOn_id fun ζ hζ => hζ.2
  have hQc : Continuous (rfQ d rm w k L) := by unfold rfQ; fun_prop
  have hφ2 : ContinuousOn (fun ζ => (d * ζ + 4 * Complex.I * w * (d + rm)) * g ζ +
      rfQ d rm w k L ζ * h ζ) {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} :=
    ((Continuous.continuousOn (by fun_prop)).mul hg).add (hQc.continuousOn.mul hh)
  have hf2 : ContinuousOn (fun ζ => (ζ + 2 * Complex.I * w) * g ζ)
      {ζ : ℂ | 0 ≤ ζ.re ∧ ζ ≠ 0} := (Continuous.continuousOn (by fun_prop)).mul hg
  set u : ℝ → ℂ := fun x => h (p x) with hu
  set b : ℝ → ℂ := fun x => g (p x) with hb
  have hu0 : u 0 = 0 := by simp only [hu, hp]; simpa using h0
  have hbc : ContinuousOn b (Icc 0 1) := hg.comp hpc.continuousOn hmaps
  have du := hcomp hh hφ1 h1
  have dB : ∀ x, 0 ≤ x → HasDerivWithinAt (fun x : ℝ => (x : ℂ) * b x)
      ((d * x + ((2 * w * (d + 2 * rm) : ℝ) : ℂ) * Complex.I) * b x +
        rfQ d rm w k L (p x) * u x) (Ici 0) x := by
    intro x hx
    have := hcomp hf2 hφ2 h2 x hx
    have e : (fun x : ℝ => (x : ℂ) * b x) = fun x => (p x + 2 * Complex.I * w) * g (p x) := by
      funext y; simp only [hb, hp]; ring
    rw [e]
    refine this.congr_deriv ?_
    simp only [hb, hu]
    have e2 : (d : ℂ) * p x + 4 * Complex.I * w * (d + rm) =
        d * x + ((2 * w * (d + 2 * rm) : ℝ) : ℂ) * Complex.I := by
      simp only [hp]; push_cast; ring
    rw [e2]
  obtain ⟨Q0, hQ0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hQc.comp hpc).continuousOn
  set Q := |Q0| with hQdef
  have hQn : 0 ≤ Q := abs_nonneg _
  have hQ : ∀ x ∈ Icc (0 : ℝ) 1, ‖rfQ d rm w k L (p x)‖ ≤ Q := fun x hx =>
    (hQ0 x hx).trans (le_abs_self _)
  set A := d + Q / (2 * |w|) with hA
  have hA0 : 0 < A := by positivity
  set ε := min 1 (1 / (8 * A)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεA : 8 * A * ε ≤ 1 := by
    have := min_le_right 1 (1 / (8 * A))
    calc 8 * A * ε ≤ 8 * A * (1 / (8 * A)) := by gcongr
      _ = 1 := by field_simp
  have hsub : Icc 0 ε ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hε1
  -- the maximum of `‖b‖`
  obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hε0.le)
    (hbc.mono hsub).norm
  set N := ‖b x0‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hbN : ∀ x ∈ Icc 0 ε, ‖b x‖ ≤ N := fun x hx => hmax hx
  have hub : ∀ x ∈ Icc 0 ε, ‖u x‖ ≤ N / (2 * |w|) * x := by
    intro x hx
    have := (convex_Icc 0 ε).norm_image_sub_le_of_norm_hasDerivWithin_le (f := u)
      (C := N / (2 * |w|)) (fun y hy => (du y hy.1).mono Icc_subset_Ici_self) (fun y hy => ?_)
      (left_mem_Icc.2 hε0.le) hx
    · rw [hu0, sub_zero, sub_zero, Real.norm_of_nonneg hx.1] at this
      exact this
    · rw [norm_div, norm_neg]
      exact div_le_div₀ hN0 (hbN y hy) hw0 (hpn y)
  have hhalf : ∀ x ∈ Ioc 0 ε, ‖b x‖ ≤ N / 2 := by
    intro x hx
    have hder : ∀ y ∈ Icc 0 x, HasDerivWithinAt
        (fun y : ℝ => Complex.normSq ((y : ℂ) * b y))
        (2 * y * ((d * y) * Complex.normSq (b y) +
          (rfQ d rm w k L (p y) * u y * (starRingEnd ℂ) (b y)).re)) (Icc 0 x) y := by
      intro y hy
      have r1 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt y
        ((dB y hy.1).mono (show Icc 0 x ⊆ Ici 0 from Icc_subset_Ici_self))
      have r2 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt y
        ((dB y hy.1).mono (show Icc 0 x ⊆ Ici 0 from Icc_subset_Ici_self))
      have := (r1.mul r1).add (r2.mul r2)
      refine (this.congr_deriv ?_).congr (fun z _ => ?_) ?_
      · simp only [Function.comp, Complex.reCLM_apply, Complex.imCLM_apply]
        generalize rfQ d rm w k L (p y) * u y = q
        simp only [Complex.normSq_apply, Complex.mul_im,
          Complex.mul_re, Complex.add_im, Complex.add_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      · simp [Complex.normSq_apply]
      · simp [Complex.normSq_apply]
    have hbd : ∀ y ∈ Icc 0 x, ‖2 * y * ((d * y) * Complex.normSq (b y) +
          (rfQ d rm w k L (p y) * u y * (starRingEnd ℂ) (b y)).re)‖ ≤ 2 * x * (A * x * N ^ 2) := by
      intro y hy
      have hy' : y ∈ Icc 0 ε := ⟨hy.1, hy.2.trans hx.2⟩
      have hy0 := hy.1
      have hyx := hy.2
      have hx' := hx.1.le
      have t1 : ‖(rfQ d rm w k L (p y) * u y * (starRingEnd ℂ) (b y)).re‖ ≤
          Q * (N / (2 * |w|) * x) * N := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        have := hQ y (hsub hy')
        have := (hub y hy').trans (mul_le_mul_of_nonneg_left hyx (by positivity))
        have := hbN y hy'
        gcongr
      have t2 : ‖(d * y) * Complex.normSq (b y)‖ ≤ d * x * N ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, Real.norm_of_nonneg (by positivity)]
        have := hbN y hy'
        gcongr
      rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * y)]
      have t3 := (norm_add_le ((d * y) * Complex.normSq (b y))
        (rfQ d rm w k L (p y) * u y * (starRingEnd ℂ) (b y)).re).trans (add_le_add t2 t1)
      have t4 : d * x * N ^ 2 + Q * (N / (2 * |w|) * x) * N = A * x * N ^ 2 := by
        rw [hA]; ring
      rw [t4] at t3
      gcongr
    have key := (convex_Icc 0 x).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd
      (left_mem_Icc.2 hx.1.le) (right_mem_Icc.2 hx.1.le)
    simp only [Complex.ofReal_zero, zero_mul, map_zero, sub_zero] at key
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le,
      Real.norm_of_nonneg (by positivity)] at key
    have hx1 := hx.1
    have e1 : x ^ 2 * ‖b x‖ ^ 2 ≤ x ^ 2 * (N / 2) ^ 2 := by
      calc x ^ 2 * ‖b x‖ ^ 2 = (x * ‖b x‖) ^ 2 := by ring
        _ ≤ 2 * x * (A * x * N ^ 2) * x := key
        _ = x ^ 2 * (N ^ 2 / 4) * (8 * A * x) := by ring
        _ ≤ x ^ 2 * (N ^ 2 / 4) * (8 * A * ε) := by have := hx.2; gcongr
        _ ≤ x ^ 2 * (N ^ 2 / 4) * 1 := by gcongr
        _ = _ := by ring
    exact le_of_sq_le_sq (le_of_mul_le_mul_left e1 (by positivity)) (by positivity)
  have hNle : N ≤ N / 2 := by
    rcases eq_or_lt_of_le hx0.1 with h | h
    · have hc : Tendsto (fun x => ‖b x‖) (𝓝[>] 0) (𝓝 ‖b 0‖) :=
        ((hbc 0 (by simp)).norm).mono_left (nhdsWithin_le_iff.2 (by
          filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with x hx using ⟨hx.1.le, hx.2⟩))
      have : ‖b 0‖ ≤ N / 2 := by
        refine le_of_tendsto hc ?_
        filter_upwards [Ioc_mem_nhdsGT hε0] with x hx using hhalf x hx
      rw [hN, ← h]
      rw [hN, ← h] at this
      exact this
    · exact hhalf x0 ⟨h, hx0.2⟩
  have hNz : N = 0 := by linarith
  refine ⟨ε, hε0, fun x hx hxε => ?_⟩
  have := hub x ⟨hx.le, hxε.le⟩
  rw [hNz, zero_div, zero_mul] at this
  exact norm_le_zero_iff.1 this

/-- **The radial equation in polynomial form has no nontrivial solution which is smooth up to the
horizon and outgoing at infinity, for real `ω ≠ 0`, real `κ` and real `Λ`** (`s = 0`). -/
theorem rf_sol_eq_zero (hd : 0 < d) (hrm : 0 ≤ rm) (hw : w ≠ 0) {F : ℕ → ℝ → ℂ} {v : ℝ → ℂ}
    (hF : IsSol d rm w k L 0 F) (hv : IsWeight d rm w k v) (hv1 : ∀ z, d < z → ‖v z‖ = 1) {c : ℂ}
    (hT : Tendsto (fun z : ℝ => (z : ℂ) * (v z * F 0 z)) atTop (𝓝 c)) :
    ∀ z, d < z → F 0 z = 0 := by
  have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨C, hC, hdec⟩ := rf_decay_all hd hrm hwC hF hv.deriv hv1 hT
  have h0 : PolyBdd v (F 0) := by
    refine ⟨0, Asymptotics.IsBigO.of_bound (C / d) ?_⟩
    filter_upwards [eventually_gt_atTop d] with z hz
    rw [norm_mul, hv1 z hz, one_mul, pow_zero, norm_one, mul_one]
    exact (hdec z hz).1.trans (by gcongr)
  obtain ⟨h, g, hh, hg, h1, h2, h3, hlim⟩ := rf_transform hd hF hv hv1 h0 hC hdec
  have h2' : ∀ ζ : ℂ, 0 < ζ.re → HasDerivAt (fun ζ => (ζ + 2 * Complex.I * w) * g ζ)
        ((d * ζ + 4 * Complex.I * w * (d + rm)) * g ζ + rfQ d rm w k L ζ * h ζ) ζ := h2
  have hz := rf_energy hd hrm hw hh hg h1 h2' hlim
  obtain ⟨ε, hε, hu⟩ := rf_unique hd hw hh hg h1 h2' hz
  -- identity theorem
  have hWc := transform_vF_continuousOn hF hv 0
  have hWb : ∀ z, d < z → ‖v z * F 0 z‖ ≤ C / d * (1 + z) ^ 0 := fun z hz => by
    rw [norm_mul, hv1 z hz, one_mul, pow_zero, mul_one]
    exact (hdec z hz).1.trans (by gcongr)
  set G := laplaceG d (fun z => v z * F 0 z) 0 with hG
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ G {w : ℂ | 0 < w.re} := fun w hw =>
    (laplace_hasDerivAt hd hWc hWb 0 hw).differentiableAt.differentiableWithinAt
  have hGz : ∀ x : ℝ, 0 < x → x < ε → G (-(2 * Complex.I * w) + x) = 0 := by
    intro x hx hxε
    have := h3 (-(2 * Complex.I * w) + x) (by simpa using hx)
    rw [hu x hx hxε] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
  have htend : Tendsto (fun x : ℝ => -(2 * Complex.I * w) + (x : ℂ)) (𝓝[≠] (ε / 2))
      (𝓝[≠] (-(2 * Complex.I * w) + ((ε / 2 : ℝ) : ℂ))) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => -(2 * Complex.I * w) + (x : ℂ) := by fun_prop
      exact (this.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy h
      exact hy (by exact_mod_cast add_left_cancel h)
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (-(2 * Complex.I * w) + ((ε / 2 : ℝ) : ℂ)), G ζ = 0 := by
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (half_pos hε) (half_lt_self hε))] with x hx using hGz x hx.1 hx.2
  have hall : EqOn G 0 {w : ℂ | 0 < w.re} :=
    (hdiff.analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_re_gt 0).isPreconnected
      (show 0 < (-(2 * Complex.I * w) + ((ε / 2 : ℝ) : ℂ)).re by simpa using hε) hfreq
  have hinj := lap_injective (c := -1) hd (by simp) hWc hWb (fun y hy => by
    rw [laplace_Lap_eq]
    exact hall (show 0 < (-(-1 : ℂ) * (y : ℂ)).re by simpa using hd.trans hy))
  intro z hz
  exact (mul_eq_zero.1 (hinj z hz)).resolve_left (hv.ne_zero z hz)

end KerrModeStability
