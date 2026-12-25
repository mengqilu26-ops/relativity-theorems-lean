import KerrModeStability.Core

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

variable {d rm : ℝ} {ω κ Lam : ℂ} {F : ℕ → ℝ → ℂ} {v : ℝ → ℂ}

/-- The weighted solution `W = Δ^σ e^{-2iΦ} f` (spin `s = -σ`). -/
def Wfun (d : ℝ) (σ : ℕ) (v : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (z : ℝ) : ℂ :=
  ((z : ℂ) * ((z : ℂ) - d)) ^ σ * v z * F 0 z

theorem transform_vF_continuousOn {s : ℤ} (hF : IsSol d rm ω κ Lam s F)
    (hv : IsWeight d rm ω κ v) (n : ℕ) : ContinuousOn (fun z => v z * F n z) (Ioi d) := by
  intro z hz
  exact ((hv.deriv z hz).continuousAt.mul (hF.deriv n z hz).continuousAt).continuousWithinAt

theorem wfun_continuousOn {σ : ℕ} (hF : IsSol d rm ω κ Lam (-(σ : ℤ)) F)
    (hv : IsWeight d rm ω κ v) : ContinuousOn (Wfun d σ v F) (Ioi d) := by
  have h1 : ContinuousOn (fun z : ℝ => ((z : ℂ) * ((z : ℂ) - d)) ^ σ) (Ioi d) := by fun_prop
  refine (h1.mul (transform_vF_continuousOn hF hv 0)).congr ?_
  intro z _
  simp only [Wfun, Pi.mul_apply, mul_assoc]

theorem transform_vF_bound {s : ℤ} (hd : 0 < d) (hF : IsSol d rm ω κ Lam s F)
    (hv : IsWeight d rm ω κ v) (h0 : PolyBdd v (F 0)) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z, d < z → ‖v z * F 0 z‖ ≤ C * (1 + z) ^ N := by
  obtain ⟨N, hN⟩ := h0
  obtain ⟨A, hA⟩ := hN.bound
  obtain ⟨z0, hz0⟩ := eventually_atTop.1 hA
  obtain ⟨C1, hC1⟩ := hv.bdd
  obtain ⟨C2, hC2⟩ := (isCompact_Icc (a := d) (b := d + 1)).exists_bound_of_continuousOn
    ((hF.cont 0).mono Icc_subset_Ici_self)
  obtain ⟨C3, hC3⟩ := (isCompact_Icc (a := d + 1) (b := z0)).exists_bound_of_continuousOn
    ((transform_vF_continuousOn hF hv 0).mono (fun z hz => by
      have := hz.1
      simp only [mem_Ioi]; linarith))
  refine ⟨|C1| * |C2| + |C3| + |A|, N, by positivity, ?_⟩
  intro z hz
  have hz1 : 1 ≤ 1 + z := by linarith
  have hp : 1 ≤ (1 + z) ^ N := one_le_pow₀ hz1
  have h12 : 0 ≤ |C1| * |C2| := by positivity
  have h3 : 0 ≤ |C3| := abs_nonneg _
  have h4 : 0 ≤ |A| := abs_nonneg _
  have key : ∀ X : ℝ, X ≤ |C1| * |C2| + |C3| →
      X ≤ (|C1| * |C2| + |C3| + |A|) * (1 + z) ^ N := by
    intro X hX
    calc X ≤ |C1| * |C2| + |C3| + |A| := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
  rcases le_total z (d + 1) with h | h
  · apply key
    rw [norm_mul]
    have a1 := (hC1 z ⟨hz, h⟩).trans (le_abs_self C1)
    have a2 := (hC2 z ⟨hz.le, h⟩).trans (le_abs_self C2)
    have := mul_le_mul a1 a2 (norm_nonneg _) (abs_nonneg _)
    linarith
  · rcases le_total z z0 with h' | h'
    · apply key
      have := (hC3 z ⟨h, h'⟩).trans (le_abs_self C3)
      linarith
    · have a1 := hz0 z h'
      have hz' : 0 ≤ z := by linarith
      rw [Real.norm_of_nonneg (by positivity)] at a1
      calc ‖v z * F 0 z‖ ≤ A * z ^ N := a1
        _ ≤ |A| * (1 + z) ^ N := by
          apply mul_le_mul (le_abs_self A) _ (by positivity) (abs_nonneg _)
          exact pow_le_pow_left₀ hz' (by linarith) N
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith

theorem wfun_bound {σ : ℕ} (hd : 0 < d) (hF : IsSol d rm ω κ Lam (-(σ : ℤ)) F)
    (hv : IsWeight d rm ω κ v) (h0 : PolyBdd v (F 0)) :
    ∃ (C : ℝ) (N : ℕ), ∀ z, d < z → ‖Wfun d σ v F z‖ ≤ C * (1 + z) ^ N := by
  obtain ⟨C, N, hC, h⟩ := transform_vF_bound hd hF hv h0
  refine ⟨C, 2 * σ + N, fun z hz => ?_⟩
  have hz' : 0 < z := hd.trans hz
  have h1 : ‖((z : ℂ) * ((z : ℂ) - d))‖ ≤ (1 + z) ^ 2 := by
    have : ((z : ℂ) * ((z : ℂ) - d)) = ((z * (z - d) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hz'.le (by linarith))]
    nlinarith [mul_pos hz' hd]
  have h2 : ‖((z : ℂ) * ((z : ℂ) - d)) ^ σ‖ ≤ (1 + z) ^ (2 * σ) := by
    rw [norm_pow, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 σ
  have : Wfun d σ v F z = ((z : ℂ) * ((z : ℂ) - d)) ^ σ * (v z * F 0 z) := by
    simp only [Wfun, mul_assoc]
  rw [this, norm_mul]
  calc _ ≤ (1 + z) ^ (2 * σ) * (C * (1 + z) ^ N) :=
        mul_le_mul h2 (h z hz) (norm_nonneg _) (by positivity)
    _ = C * (1 + z) ^ (2 * σ + N) := by rw [pow_add]; ring

/-- The boundary term. -/
def transformB (d : ℝ) (σ : ℕ) (c : ℂ) (v : ℝ → ℂ) (F : ℕ → ℝ → ℂ) (y z : ℝ) : ℂ :=
  ((z : ℂ) * ((z : ℂ) - d)) ^ (σ + 1) *
    (Complex.exp (c * y * z) * (c * y * F 0 z - F 1 z)) * v z

theorem transform_alg (σ : ℕ) (D D' K P Q E cy V f0 f1 f2 : ℂ) (hD : D ≠ 0)
    (hP : P = (1 + σ) * D' - 2 * Complex.I * K)
    (hode : D * f2 + P * f1 + Q * f0 = 0) :
    (((σ + 1 : ℕ) : ℂ) * D ^ σ * D' * (E * (cy * f0 - f1)) +
        D ^ (σ + 1) * (E * cy * (cy * f0 - f1) + E * (cy * f1 - f2))) * V +
      D ^ (σ + 1) * (E * (cy * f0 - f1)) * (-(2 * Complex.I * K / D) * V) =
    (cy ^ 2 * D + cy * P + Q) * (E * (D ^ σ * V * f0)) := by
  have h : D ^ (σ + 1) * (E * (cy * f0 - f1)) * (-(2 * Complex.I * K / D) * V) =
      D ^ σ * (E * (cy * f0 - f1)) * (-(2 * Complex.I * K) * V) := by
    rw [pow_succ]; field_simp
  rw [h, pow_succ]
  push_cast
  subst hP
  linear_combination (-(D ^ σ * E * V)) * hode

theorem transform_hasDerivAt {σ : ℕ} (hd : 0 < d) (hF : IsSol d rm ω κ Lam (-(σ : ℤ)) F)
    (hv : IsWeight d rm ω κ v) (c : ℂ) (y : ℝ) {z : ℝ} (hz : d < z) :
    HasDerivAt (transformB d σ c v F y)
      (((c * y) ^ 2 * ((z : ℂ) * ((z : ℂ) - d)) + (c * y) * Pz d rm ω κ (-(σ : ℤ)) z +
        Qz rm ω Lam (-(σ : ℤ)) z) * (Complex.exp (c * y * z) * Wfun d σ v F z)) z := by
  have hz' : 0 < z := hd.trans hz
  have hD : ((z : ℂ) * ((z : ℂ) - d)) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast hz'.ne'
    · rw [sub_ne_zero]; exact_mod_cast hz.ne'
  have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * ((x : ℂ) - d)) (2 * (z : ℂ) - d) z := by
    refine (hid.mul (hid.sub_const (d : ℂ))).congr_deriv ?_
    ring
  have h2 := h1.fun_pow (σ + 1)
  have h3 : HasDerivAt (fun x : ℝ => Complex.exp (c * y * x)) (Complex.exp (c * y * z) * (c * y)) z := by
    refine ((hid.const_mul (c * y)).cexp).congr_deriv ?_
    ring
  have h4 := ((hF.deriv 0 z hz).const_mul (c * y)).fun_sub (hF.deriv 1 z hz)
  have h5 := (h2.fun_mul (h3.fun_mul h4)).fun_mul (hv.deriv z hz)
  refine h5.congr_deriv ?_
  have := transform_alg σ ((z : ℂ) * ((z : ℂ) - d)) (2 * (z : ℂ) - d) (KK rm ω κ z)
    (Pz d rm ω κ (-(σ : ℤ)) z) (Qz rm ω Lam (-(σ : ℤ)) z) (Complex.exp (c * y * z)) (c * y) (v z)
    (F 0 z) (F 1 z) (F 2 z) hD (by simp only [Pz]; push_cast; ring) (hF.ode z hz)
  simpa only [Wfun, Nat.add_sub_cancel] using this

theorem transform_tendsto_d {σ : ℕ} (hF : IsSol d rm ω κ Lam (-(σ : ℤ)) F)
    (hv : IsWeight d rm ω κ v) (c : ℂ) (y : ℝ) :
    Tendsto (transformB d σ c v F y) (𝓝[>] d) (𝓝 0) := by
  have h1 : ContinuousOn (fun z : ℝ => ((z : ℂ) * ((z : ℂ) - d)) ^ (σ + 1) *
      (Complex.exp (c * y * z) * (c * y * F 0 z - F 1 z))) (Ici d) := by
    have a0 := hF.cont 0
    have a1 := hF.cont 1
    fun_prop
  have h2 : Tendsto (fun z : ℝ => ((z : ℂ) * ((z : ℂ) - d)) ^ (σ + 1) *
      (Complex.exp (c * y * z) * (c * y * F 0 z - F 1 z))) (𝓝[>] d) (𝓝 0) := by
    have := (h1 d self_mem_Ici).mono_left (nhdsWithin_mono d Ioi_subset_Ici_self)
    simpa using this
  obtain ⟨C, hC⟩ := hv.bdd
  refine h2.zero_mul_isBoundedUnder_le ?_
  refine isBoundedUnder_of_eventually_le (a := C) ?_
  filter_upwards [Ioc_mem_nhdsGT (show d < d + 1 by linarith)] with z hz
  exact hC z hz

theorem transform_exp_tendsto {b : ℂ} (hb : b.re < 0) (n : ℕ) :
    Tendsto (fun z : ℝ => Complex.exp (b * z) * (z : ℂ) ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := isLittleO_pow_exp_pos_mul_atTop (k := n) (b := -b.re) (by linarith)
  have h' := h.tendsto_div_nhds_zero.norm
  rw [norm_zero] at h'
  refine h'.congr (fun z => ?_)
  rw [norm_mul, Complex.norm_exp, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp,
    div_eq_mul_inv, ← Real.exp_neg, norm_pow, Complex.norm_real, abs_pow, Real.norm_eq_abs]
  have : (b * (z : ℂ)).re = -(-b.re * z) := by simp
  rw [this, mul_comm]

theorem transform_tendsto_atTop {σ : ℕ} (c : ℂ) (y : ℝ) (hc : (c * y).re < 0)
    (h0 : PolyBdd v (F 0)) (h1 : PolyBdd v (F 1)) :
    Tendsto (transformB d σ c v F y) atTop (𝓝 0) := by
  obtain ⟨N0, h0⟩ := h0
  obtain ⟨N1, h1⟩ := h1
  have hz : (fun z : ℝ => (z : ℂ)) =O[atTop] (fun z : ℝ => (z : ℂ)) := Asymptotics.isBigO_refl _ _
  have hconst : (fun _ : ℝ => (d : ℂ)) =O[atTop] (fun z : ℝ => (z : ℂ)) := by
    refine Asymptotics.IsBigO.of_bound |d| ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (hz.trans (le_abs_self z))
  have hD := (hz.mul (hz.sub hconst)).pow (σ + 1)
  have hreal : ∀ N : ℕ, (fun z : ℝ => z ^ N) =O[atTop] (fun z : ℝ => (z : ℂ) ^ N) := by
    intro N
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    simp
  have hE : (fun z : ℝ => Complex.exp (c * y * z)) =O[atTop]
    (fun z : ℝ => Complex.exp (c * y * z)) := Asymptotics.isBigO_refl _ _
  have t0 := ((hE.mul hD).mul ((h0.trans (hreal N0)).const_mul_left (c * y))).trans_tendsto (by
    refine (transform_exp_tendsto hc (2 * (σ + 1) + N0)).congr (fun z => ?_)
    ring)
  have t1 := ((hE.mul hD).mul (h1.trans (hreal N1))).trans_tendsto (by
    refine (transform_exp_tendsto hc (2 * (σ + 1) + N1)).congr (fun z => ?_)
    ring)
  have := t0.sub t1
  rw [sub_zero] at this
  refine this.congr (fun z => ?_)
  simp only [transformB]
  ring

theorem transform_ftc {a : ℝ} {f f' : ℝ → ℂ} (ha : Tendsto f (𝓝[>] a) (𝓝 0))
    (hderiv : ∀ x, a < x → HasDerivAt f (f' x) x) (hint : IntegrableOn f' (Ioi a))
    (hinf : Tendsto f atTop (𝓝 0)) : ∫ x in Ioi a, f' x = 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := Function.update f a 0) (f' := f') (a := a)
    (m := 0) ?_ ?_ hint ?_
  · simpa using h
  · rw [continuousWithinAt_update_same]
    simpa using ha
  · intro x hx
    refine (hderiv x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact Function.update_of_ne (ne_of_gt ht) _ _
  · refine hinf.congr' ?_
    filter_upwards [eventually_gt_atTop a] with t ht
    exact (Function.update_of_ne (ne_of_gt ht) _ _).symm

/-- Integral of a quadratic combination of moments. -/
theorem transform_integral {c : ℂ} {W : ℝ → ℂ} {y : ℝ}
    (hint : ∀ j : ℕ, IntegrableOn
      (fun z : ℝ => (z : ℂ) ^ j * Complex.exp (c * y * z) * W z) (Ioi d)) (a0 a1 a2 : ℂ) :
    IntegrableOn (fun z : ℝ => (a2 * (z : ℂ) ^ 2 + a1 * z + a0) *
      (Complex.exp (c * y * z) * W z)) (Ioi d) ∧
    ∫ z in Ioi d, (a2 * (z : ℂ) ^ 2 + a1 * z + a0) * (Complex.exp (c * y * z) * W z) =
      a2 * Lap d c W 2 y + a1 * Lap d c W 1 y + a0 * Lap d c W 0 y := by
  have i2 := (hint 2).const_mul a2
  have i1 := (hint 1).const_mul a1
  have i0 := (hint 0).const_mul a0
  have e : (fun z : ℝ => (a2 * (z : ℂ) ^ 2 + a1 * z + a0) * (Complex.exp (c * y * z) * W z)) =
      fun z : ℝ => (a2 * ((z : ℂ) ^ 2 * Complex.exp (c * y * z) * W z) +
        a1 * ((z : ℂ) ^ 1 * Complex.exp (c * y * z) * W z)) +
        a0 * ((z : ℂ) ^ 0 * Complex.exp (c * y * z) * W z) := by
    funext z; ring
  rw [e]
  refine ⟨(i2.add i1).add i0, ?_⟩
  have s1 := integral_add (i2.add i1) i0
  have s2 := integral_add i2 i1
  simp only [Pi.add_apply] at s1 s2
  rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul]
  rfl

/-- Whiting's transformation: the transform of a mode solution satisfies the transformed
equation. -/
theorem lap_ode {σ : ℕ} (hd : 0 < d) (hω : 0 < ω.im) (hF : IsSol d rm ω κ Lam (-(σ : ℤ)) F)
    (hv : IsWeight d rm ω κ v) (h0 : PolyBdd v (F 0)) (h1 : PolyBdd v (F 1))
    (hint : ∀ (j : ℕ) (y : ℝ), 0 < y → IntegrableOn
      (fun z : ℝ => (z : ℂ) ^ j * Complex.exp (2 * Complex.I * ω / d * y * z) * Wfun d σ v F z)
      (Ioi d))
    {y : ℝ} (hy : 0 < y) :
    (y : ℂ) * ((y : ℂ) - d) *
        ((2 * Complex.I * ω / d) ^ 2 * Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 2 y) +
      (-(2 * Complex.I * ω) * (y : ℂ) ^ 2 + (2 * (1 + (σ : ℂ)) - 4 * Complex.I * ω * rm) * y -
          (2 * (σ : ℂ) + 1) * d) *
        ((2 * Complex.I * ω / d) * Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 1 y) +
      (-(2 * Complex.I * ω) * y * (1 + (σ : ℂ)) + 4 * ω * y * κ / d -
          2 * Complex.I * (2 * (σ : ℂ) + 1) * ω * rm - Lam + σ) *
        Lap d (2 * Complex.I * ω / d) (Wfun d σ v F) 0 y = 0 := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = 2 * Complex.I * ω / d := ⟨_, rfl⟩
  have hcd : c * d = 2 * Complex.I * ω := by rw [hc]; field_simp
  have hre : (c * y).re < 0 := by
    have : c * y = ((2 * y / d : ℝ) : ℂ) * (Complex.I * ω) := by
      rw [hc]; push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]
    have : 0 < 2 * y / d := by positivity
    nlinarith [mul_pos this hω]
  have hκ : 4 * ω * y * κ / d = -(2 * Complex.I * κ * (c * y)) := by
    rw [hc]
    linear_combination (4 * ω * y * κ / d) * Complex.I_sq
  rw [hκ, ← hc, ← hcd]
  rw [← hc] at hint
  obtain ⟨hi, hI⟩ := transform_integral (fun j => hint j y hy)
    (-(c * y * ((1 + σ) * d + 2 * Complex.I * κ)) - 2 * Complex.I * (2 * σ + 1) * ω * rm - Lam + σ)
    (-(c * y) ^ 2 * d + c * y * (2 * (1 + σ) - 4 * Complex.I * ω * rm) -
      2 * Complex.I * (2 * σ + 1) * ω)
    ((c * y) ^ 2 - 2 * Complex.I * ω * (c * y))
  have hB : ∀ z : ℝ, d < z → HasDerivAt (transformB d σ c v F y)
      ((((c * y) ^ 2 - 2 * Complex.I * ω * (c * y)) * (z : ℂ) ^ 2 +
        (-(c * y) ^ 2 * d + c * y * (2 * (1 + σ) - 4 * Complex.I * ω * rm) -
          2 * Complex.I * (2 * σ + 1) * ω) * z +
        (-(c * y * ((1 + σ) * d + 2 * Complex.I * κ)) - 2 * Complex.I * (2 * σ + 1) * ω * rm -
          Lam + σ)) * (Complex.exp (c * y * z) * Wfun d σ v F z)) z := by
    intro z hz
    refine (transform_hasDerivAt hd hF hv c y hz).congr_deriv ?_
    congr 1
    simp only [Pz, Qz, KK]
    push_cast
    ring
  have h := transform_ftc (transform_tendsto_d hF hv c y) hB hi
    (transform_tendsto_atTop c y hre h0 h1)
  rw [hI] at h
  linear_combination h - (c * y * Lap d c (Wfun d σ v F) 2 y +
    (2 * σ + 1) * Lap d c (Wfun d σ v F) 1 y) * hcd

end KerrModeStability
