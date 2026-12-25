import KerrModeStability.Core

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

variable {d rm : ℝ} {ω κ Lam : ℂ} {s : ℤ} {F : ℕ → ℝ → ℂ} {v : ℝ → ℂ}

/-- Polynomial growth at infinity. -/
def spinflipPB (f : ℝ → ℂ) : Prop := ∃ N : ℕ, f =O[atTop] (fun z : ℝ => z ^ N)

theorem spinflipPB_mono {N M : ℕ} (h : N ≤ M) :
    (fun z : ℝ => z ^ N) =O[atTop] (fun z : ℝ => z ^ M) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  have h0 : (0 : ℝ) ≤ z := by linarith
  rw [Real.norm_of_nonneg (pow_nonneg h0 _), Real.norm_of_nonneg (pow_nonneg h0 _), one_mul]
  exact pow_le_pow_right₀ hz h

theorem spinflipPB_add {f g : ℝ → ℂ} (hf : spinflipPB f) (hg : spinflipPB g) :
    spinflipPB (fun z => f z + g z) := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  exact ⟨max N M, (hN.trans (spinflipPB_mono (le_max_left _ _))).add
    (hM.trans (spinflipPB_mono (le_max_right _ _)))⟩

theorem spinflipPB_mul {f g : ℝ → ℂ} (hf : spinflipPB f) (hg : spinflipPB g) :
    spinflipPB (fun z => f z * g z) := by
  obtain ⟨N, hN⟩ := hf
  obtain ⟨M, hM⟩ := hg
  refine ⟨N + M, ?_⟩
  simpa only [pow_add] using hN.mul hM

theorem spinflipPB_const (c : ℂ) : spinflipPB (fun _ => c) :=
  ⟨0, by simpa using Asymptotics.isBigO_const_const c (one_ne_zero (α := ℝ)) atTop⟩

theorem spinflipPB_id : spinflipPB (fun z => (z : ℂ)) :=
  ⟨1, Asymptotics.IsBigO.of_bound 1 (by simp)⟩

theorem spinflipPB_congr {f g : ℝ → ℂ} (hf : spinflipPB f) (h : ∀ z, d < z → g z = f z) :
    spinflipPB g := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨N, hN.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [eventually_gt_atTop d] with z hz using (h z hz).symm

theorem spinflipPB_zpow (d : ℝ) (k : ℤ) :
    spinflipPB (fun z : ℝ => ((z : ℂ) * ((z : ℂ) - d)) ^ k) := by
  have h1 : spinflipPB (fun z : ℝ => ((z : ℂ) * ((z : ℂ) - d)) ^ k.natAbs) := by
    induction k.natAbs with
    | zero => simpa using spinflipPB_const 1
    | succ n ih =>
      simp only [pow_succ]
      refine spinflipPB_mul ih (spinflipPB_mul spinflipPB_id ?_)
      simpa [sub_eq_add_neg] using spinflipPB_add spinflipPB_id (spinflipPB_const (-(d : ℂ)))
  obtain ⟨N, hN⟩ := h1
  refine ⟨N, Asymptotics.IsBigO.trans ?_ hN⟩
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (d + 1)] with z hz hz'
  have h1 : 1 ≤ ‖(z : ℂ) * ((z : ℂ) - d)‖ := by
    have : (z : ℂ) * ((z : ℂ) - d) = ((z * (z - d) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (by nlinarith) (le_abs_self _)
  rw [norm_zpow, norm_pow, one_mul, ← zpow_natCast]
  exact zpow_le_zpow_right₀ h1 (by omega)

theorem spinflipPB_integral {G G' : ℝ → ℂ} (hG : ∀ z, d < z → HasDerivAt G (G' z) z)
    (h : spinflipPB G') : spinflipPB G := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨C, hC⟩ := hN.bound
  obtain ⟨z1, hz1⟩ := eventually_atTop.1 hC
  set z0 := max (max z1 1) (d + 1) with hz0
  have h1 : z1 ≤ z0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : 1 ≤ z0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : d + 1 ≤ z0 := le_max_right _ _
  have key : ∀ z, z0 ≤ z → ‖G z - G z0‖ ≤ |C| * z ^ (N + 1) := by
    intro z hz
    have hz' : 0 ≤ z := by linarith
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := G) (f' := G')
      (C := |C| * z ^ N) (s := Icc z0 z) (x := z0) (y := z)
      (fun x hx => (hG x (by linarith [hx.1])).hasDerivWithinAt)
      (fun x hx => by
        have hx0 : 0 ≤ x := by linarith [hx.1]
        refine (hz1 x (h1.trans hx.1)).trans ?_
        rw [Real.norm_of_nonneg (pow_nonneg hx0 _)]
        exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hx0 hx.2 _) (pow_nonneg hx0 _)
          (abs_nonneg _))
      (convex_Icc _ _) (left_mem_Icc.2 hz) (right_mem_Icc.2 hz)
    refine this.trans ?_
    rw [pow_succ, ← mul_assoc, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : spinflipPB (fun z => G z - G z0) := by
    refine ⟨N + 1, Asymptotics.IsBigO.of_bound |C| ?_⟩
    filter_upwards [eventually_ge_atTop z0] with z hz
    have hz' : 0 ≤ z := by linarith
    rw [Real.norm_of_nonneg (pow_nonneg hz' _)]
    exact key z hz
  simpa using spinflipPB_add h4 (spinflipPB_const (G z0))

theorem spinflipPB_KK (rm : ℝ) (ω κ : ℂ) : spinflipPB (KK rm ω κ) := by
  unfold KK
  refine spinflipPB_add (spinflipPB_mul (spinflipPB_const _) (spinflipPB_add ?_ ?_))
    (spinflipPB_const _)
  · simpa only [pow_two] using spinflipPB_mul spinflipPB_id spinflipPB_id
  · exact spinflipPB_mul (spinflipPB_const _) spinflipPB_id

theorem spinflipPB_affine (a b : ℂ) : spinflipPB (fun z : ℝ => a * z + b) :=
  spinflipPB_add (spinflipPB_mul (spinflipPB_const _) spinflipPB_id) (spinflipPB_const _)

theorem spinflipPB_Pz (d rm : ℝ) (ω κ : ℂ) (s : ℤ) : spinflipPB (Pz d rm ω κ s) := by
  have := spinflipPB_add (spinflipPB_affine (2 * (1 - (s : ℂ))) (-(1 - (s : ℂ)) * d))
    (spinflipPB_mul (spinflipPB_const (-(2 * Complex.I))) (spinflipPB_KK rm ω κ))
  refine spinflipPB_congr (d := 0) this (fun z _ => ?_)
  unfold Pz; ring

theorem spinflipPB_Qz (rm : ℝ) (ω Lam : ℂ) (s : ℤ) : spinflipPB (Qz rm ω Lam s) := by
  refine spinflipPB_congr (d := 0) (spinflipPB_affine (2 * Complex.I * (2 * (s : ℂ) - 1) * ω)
    (2 * Complex.I * (2 * (s : ℂ) - 1) * ω * rm - Lam - s)) (fun z _ => ?_)
  unfold Qz; ring

/-- The first `F n` coefficients. -/
theorem spinflip_hasDerivAt_ofReal (z : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z :=
  Complex.ofRealCLM.hasDerivAt

theorem spinflip_hasDerivAt_D (d z : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ) * ((x : ℂ) - d)) (2 * (z : ℂ) - d) z := by
  have h := (spinflip_hasDerivAt_ofReal z).mul ((spinflip_hasDerivAt_ofReal z).sub_const (d : ℂ))
  exact h.congr_deriv (by ring)

theorem spinflip_hasDerivAt_Pz (d rm : ℝ) (ω κ : ℂ) (s : ℤ) (z : ℝ) :
    HasDerivAt (Pz d rm ω κ s)
      (2 * (1 - (s : ℂ)) - 2 * Complex.I * ω * (2 * (z : ℂ) + 2 * rm)) z := by
  have h := spinflip_hasDerivAt_ofReal z
  have h1 := (((h.const_mul (2 : ℂ)).sub_const (d : ℂ)).const_mul (1 - (s : ℂ))).sub
    (((((h.pow 2).add (h.const_mul (2 * (rm : ℂ)))).const_mul ω).add_const κ).const_mul
      (2 * Complex.I))
  exact h1.congr_deriv (by push_cast; ring)

theorem spinflip_hasDerivAt_Qz (rm : ℝ) (ω Lam : ℂ) (s : ℤ) (z : ℝ) :
    HasDerivAt (Qz rm ω Lam s) (2 * Complex.I * (2 * (s : ℂ) - 1) * ω) z := by
  have h := spinflip_hasDerivAt_ofReal z
  have h1 := (((h.add_const (rm : ℂ)).const_mul (2 * Complex.I * (2 * (s : ℂ) - 1) * ω)).sub_const
    Lam).sub_const (s : ℂ)
  exact h1.congr_deriv (by ring)

/-- The `n` times differentiated equation. -/
theorem spinflip_ode_n (hF : IsSol d rm ω κ Lam s F) (n : ℕ) : ∀ z, d < z →
    (z : ℂ) * ((z : ℂ) - d) * F (n + 2) z
      + (Pz d rm ω κ s z + n * (2 * (z : ℂ) - d)) * F (n + 1) z
      + (Qz rm ω Lam s z + n * (2 * (1 - (s : ℂ)) - 2 * Complex.I * ω * (2 * (z : ℂ) + 2 * rm))
          + n * (n - 1)) * F n z
      + n * (2 * Complex.I * ω * (2 * s - n)) * F (n - 1) z = 0 := by
  induction n with
  | zero =>
    intro z hz
    have := hF.ode z hz
    simpa using this
  | succ n ih =>
    intro z hz
    have hx := spinflip_hasDerivAt_ofReal z
    have hP' : HasDerivAt (fun x : ℝ => 2 * (1 - (s : ℂ))
        - 2 * Complex.I * ω * (2 * (x : ℂ) + 2 * rm)) (-(4 * Complex.I * ω)) z :=
      (((((hx.const_mul (2 : ℂ)).add_const (2 * (rm : ℂ))).const_mul (2 * Complex.I * ω)).const_sub
        (2 * (1 - (s : ℂ))))).congr_deriv (by ring)
    have hD' : HasDerivAt (fun x : ℝ => (n : ℂ) * (2 * (x : ℂ) - d)) (2 * n) z :=
      ((((hx.const_mul (2 : ℂ)).sub_const (d : ℂ))).const_mul (n : ℂ)).congr_deriv (by ring)
    have hc : HasDerivAt (fun x : ℝ => (n : ℂ) * (2 * Complex.I * ω * (2 * s - n)) * F (n - 1) x)
        ((n : ℂ) * (2 * Complex.I * ω * (2 * s - n)) * F n z) z := by
      rcases n with _ | m
      · simpa using hasDerivAt_const z (0 : ℂ)
      · exact (hF.deriv m z hz).const_mul _
    have h1 := ((((spinflip_hasDerivAt_D d z).mul (hF.deriv (n + 2) z hz)).add
      (((spinflip_hasDerivAt_Pz d rm ω κ s z).add hD').mul (hF.deriv (n + 1) z hz))).add
      ((((spinflip_hasDerivAt_Qz rm ω Lam s z).add (hP'.const_mul (n : ℂ))).add_const
        ((n : ℂ) * (n - 1))).mul (hF.deriv n z hz))).add hc
    have h2 := h1.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ)) (by
      filter_upwards [Ioi_mem_nhds hz] with x hx
      exact (ih x hx).symm)
    have h3 := h2.unique (hasDerivAt_const z (0 : ℂ))
    simp only [Pi.add_apply] at h3
    have e1 : n + 1 + 2 = n + 2 + 1 := by omega
    have e2 : n + 1 - 1 = n := by omega
    rw [e1, e2]
    push_cast
    linear_combination h3

theorem spinflip_D_ne (hd : 0 < d) {z : ℝ} (hz : d < z) : (z : ℂ) * ((z : ℂ) - d) ≠ 0 := by
  have : (z : ℂ) * ((z : ℂ) - d) = ((z * (z - d) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_ne_zero]
  exact (mul_pos (by linarith) (by linarith)).ne'

theorem spinflip_first_deriv (hd : 0 < d) (hF : IsSol d rm ω κ Lam s F)
    (hv : IsWeight d rm ω κ v) (z : ℝ) (hz : d < z) :
    HasDerivAt (fun x : ℝ => ((x : ℂ) * ((x : ℂ) - d)) ^ (1 - s) * (v x * F 1 x))
      (-(((z : ℂ) * ((z : ℂ) - d)) ^ (-s) * (Qz rm ω Lam s z * (v z * F 0 z)))) z := by
  have hD := spinflip_D_ne hd hz
  have h1 : HasDerivAt (fun x : ℝ => ((x : ℂ) * ((x : ℂ) - d)) ^ (1 - s))
      (((1 - s : ℤ) : ℂ) * ((z : ℂ) * ((z : ℂ) - d)) ^ (1 - s - 1) * (2 * (z : ℂ) - d)) z :=
    HasDerivAt.comp (h₂ := fun y : ℂ => y ^ (1 - s)) z (hasDerivAt_zpow (1 - s) _ (Or.inl hD))
      (spinflip_hasDerivAt_D d z)
  have h2 := h1.mul ((hv.deriv z hz).mul (hF.deriv 1 z hz))
  refine h2.congr_deriv ?_
  have e1 : (1 : ℤ) - s - 1 = -s := by ring
  have e2 : ((z : ℂ) * ((z : ℂ) - d)) ^ (1 - s)
      = ((z : ℂ) * ((z : ℂ) - d)) * ((z : ℂ) * ((z : ℂ) - d)) ^ (-s) := by
    rw [show (1 : ℤ) - s = 1 + -s by ring, zpow_add₀ hD, zpow_one]
  have hode := hF.ode z hz
  simp only [Pi.mul_apply]
  rw [e1, e2]
  unfold Pz at hode
  generalize ((z : ℂ) * ((z : ℂ) - d)) ^ (-s) = w at *
  have e3 : ((z : ℂ) * ((z : ℂ) - d)) * (2 * Complex.I * KK rm ω κ z / ((z : ℂ) * ((z : ℂ) - d)))
      = 2 * Complex.I * KK rm ω κ z := mul_div_cancel₀ _ hD
  push_cast
  linear_combination (w * v z) * hode - (w * v z * F 1 z) * e3

theorem spinflip_polyBdd_one (hd : 0 < d) (hF : IsSol d rm ω κ Lam s F)
    (hv : IsWeight d rm ω κ v) (h0 : PolyBdd v (F 0)) : PolyBdd v (F 1) := by
  have h1 : spinflipPB (fun z => v z * F 0 z) := h0
  have h2 := spinflipPB_mul (spinflipPB_const (-1)) (spinflipPB_mul (spinflipPB_zpow d (-s))
    (spinflipPB_mul (spinflipPB_Qz rm ω Lam s) h1))
  have h3 := spinflipPB_integral (d := d) (spinflip_first_deriv hd hF hv) (by simpa using h2)
  have h4 := spinflipPB_mul (spinflipPB_zpow d (-(1 - s))) h3
  refine spinflipPB_congr (d := d) h4 (fun z hz => ?_)
  have hD := spinflip_D_ne hd hz
  rw [← mul_assoc, ← zpow_add₀ hD, neg_add_cancel, zpow_zero, one_mul]

theorem spinflip_polyBdd_step (hd : 0 < d) (hF : IsSol d rm ω κ Lam s F) (n : ℕ)
    (h0 : PolyBdd v (F (n - 1))) (h1 : PolyBdd v (F n)) (h2 : PolyBdd v (F (n + 1))) :
    PolyBdd v (F (n + 2)) := by
  have h0' : spinflipPB (fun z => v z * F (n - 1) z) := h0
  have h1' : spinflipPB (fun z => v z * F n z) := h1
  have h2' : spinflipPB (fun z => v z * F (n + 1) z) := h2
  have a2 := spinflipPB_mul (spinflipPB_add (spinflipPB_Pz d rm ω κ s)
    (spinflipPB_affine (2 * (n : ℂ)) (-(n * d)))) h2'
  have a1 := spinflipPB_mul (spinflipPB_add (spinflipPB_Qz rm ω Lam s)
    (spinflipPB_affine (-(4 * Complex.I * ω * n))
      (n * (2 * (1 - (s : ℂ)) - 4 * Complex.I * ω * rm) + n * (n - 1)))) h1'
  have a0 := spinflipPB_mul (spinflipPB_const (n * (2 * Complex.I * ω * (2 * s - n)))) h0'
  have a := spinflipPB_mul (spinflipPB_mul (spinflipPB_const (-1)) (spinflipPB_zpow d (-1)))
    (spinflipPB_add (spinflipPB_add a2 a1) a0)
  refine spinflipPB_congr (d := d) a (fun z hz => ?_)
  have hD := spinflip_D_ne hd hz
  have h := spinflip_ode_n hF n z hz
  rw [zpow_neg_one]
  generalize (z : ℂ) * ((z : ℂ) - d) = D at hD h ⊢
  have hi : D⁻¹ * D = 1 := inv_mul_cancel₀ hD
  linear_combination (D⁻¹ * v z) * h - (v z * F (n + 2) z) * hi

/-- If `F (n+1) = 0` then `F n = 0`. -/
theorem spinflip_zero_step (hω : 0 < ω.im) (hF : IsSol d rm ω κ Lam s F)
    (hv : IsWeight d rm ω κ v) (n : ℕ) (hb : PolyBdd v (F n))
    (hn : ∀ z, d < z → F (n + 1) z = 0) : ∀ z, d < z → F n z = 0 := by
  have hconst : ∀ z, d < z → F n z = F n (d + 1) := by
    intro z hz
    have := (convex_Ioi d).norm_image_sub_le_of_norm_hasDerivWithin_le (f := F n)
      (f' := F (n + 1)) (C := 0) (x := d + 1) (y := z)
      (fun x hx => (hF.deriv n x hx).hasDerivWithinAt)
      (fun x hx => by rw [hn x hx, norm_zero]) (mem_Ioi.2 (by linarith)) hz
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  obtain ⟨N, hN⟩ := hb
  obtain ⟨c, hc, hg⟩ := hv.growth
  obtain ⟨A, hA⟩ := hN.bound
  have hlim := (isLittleO_pow_exp_pos_mul_atTop N (b := 2 * ω.im) (by linarith)).const_mul_left A
  have h0 : F n (d + 1) = 0 := by
    by_contra hne
    have hpos : 0 < ‖F n (d + 1)‖ := norm_pos_iff.2 hne
    have hb := hlim.bound (c := c * ‖F n (d + 1)‖ / 2) (by positivity)
    obtain ⟨z, hz1, hz2, hz3⟩ := (hA.and (hb.and (eventually_ge_atTop (max (d + 1) 0)))).exists
    have hzd : d + 1 ≤ z := (le_max_left _ _).trans hz3
    have hz0 : 0 ≤ z := (le_max_right _ _).trans hz3
    rw [norm_mul, hconst z (by linarith), Real.norm_of_nonneg (pow_nonneg hz0 _)] at hz1
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hz2
    have h3 := mul_le_mul_of_nonneg_right (hg z hzd) hpos.le
    have h4 := (Real.le_norm_self _).trans hz2
    have h5 : 0 < c * ‖F n (d + 1)‖ * Real.exp (2 * ω.im * z) := by positivity
    nlinarith
  intro z hz
  rw [hconst z hz, h0]

/-- All derivatives of a polynomially controlled solution are polynomially controlled. -/
theorem polyBdd_all (hd : 0 < d) (hF : IsSol d rm ω κ Lam s F) (hv : IsWeight d rm ω κ v)
    (h0 : PolyBdd v (F 0)) (n : ℕ) : PolyBdd v (F n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => exact h0
    | 1, _ => exact spinflip_polyBdd_one hd hF hv h0
    | n + 2, ih =>
      exact spinflip_polyBdd_step hd hF n (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega))

/-- Teukolsky–Starobinsky: the `2n`-th derivative maps spin `n` solutions to spin `-n`
solutions, with the same `Λ = λ + s`. -/
theorem spinFlip {n : ℕ} (hF : IsSol d rm ω κ Lam (n : ℤ) F) :
    IsSol d rm ω κ Lam (-(n : ℤ)) (fun j => F (j + 2 * n)) := by
  refine ⟨fun j => hF.cont _, fun j z hz => ?_, fun z hz => ?_⟩
  · have := hF.deriv (j + 2 * n) z hz
    rwa [show j + 2 * n + 1 = j + 1 + 2 * n by omega] at this
  · have h := spinflip_ode_n hF (2 * n) z hz
    simp only [Nat.zero_add]
    rw [show 2 + 2 * n = 2 * n + 2 by omega, show 1 + 2 * n = 2 * n + 1 by omega]
    unfold Pz Qz at *
    push_cast at h ⊢
    linear_combination h

/-- If some derivative vanishes then the solution is a polynomial, hence zero. -/
theorem eq_zero_of_iterate_eq_zero (hω : 0 < ω.im) (hF : IsSol d rm ω κ Lam s F)
    (hv : IsWeight d rm ω κ v) (hb : ∀ n, PolyBdd v (F n)) (n : ℕ)
    (hn : ∀ z, d < z → F n z = 0) : ∀ z, d < z → F 0 z = 0 := by
  induction n with
  | zero => exact hn
  | succ n ih => exact ih (spinflip_zero_step hω hF hv n (hb n) hn)

end KerrModeStability
