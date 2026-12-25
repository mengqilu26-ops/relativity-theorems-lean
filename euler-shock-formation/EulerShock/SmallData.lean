import EulerShock.Main

/-! # Arbitrarily small smooth data that satisfy the breakdown criterion -/

open MeasureTheory Set Filter Topology

namespace RelEuler

theorem lorentz_zero' : lorentz (0 : E3) = 1 := by simp [lorentz]

theorem outgoing_rest (eos : EOS) (nb n : ℝ) (ω : E3) :
    outgoing eos nb ω n 0 = eos.cs nb * (eos.rho n - eos.rho nb) := by
  simp [outgoing, stress, fourVel, lorentz_zero', mink]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero x).symm]
  ring

theorem relEnergy_rest (eos : EOS) (nb n : ℝ) :
    relEnergy eos nb n 0 = eos.rho n - eos.rho nb - eos.h nb * (n - nb) := by
  simp [relEnergy, stress, current, fourVel, lorentz_zero', mink]

theorem relEnergy_rest_bound (eos : EOS) {nb : ℝ} (hnb : 0 < nb) :
    ∃ L r : ℝ, 0 < L ∧ 0 < r ∧ ∀ n, |n - nb| ≤ r → 0 < n ∧
      0 ≤ eos.rho n - eos.rho nb - eos.h nb * (n - nb) ∧
      eos.rho n - eos.rho nb - eos.h nb * (n - nb) ≤ L * (n - nb) ^ 2 := by
  obtain ⟨L, hL, hb⟩ := (eos.hasDerivAt_h hnb).isBigO_sub.exists_pos
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hb.bound.and (lt_mem_nhds hnb))
  refine ⟨L, r / 2, hL, by positivity, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hb n (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  have h3 := eos.rho_tangent h2 hnb
  have h4 := eos.rho_tangent hnb h2
  refine ⟨h2, by linarith, ?_⟩
  simp only [Real.norm_eq_abs] at h1
  have h5 : (eos.h n - eos.h nb) * (n - nb) ≤ L * (n - nb) ^ 2 := by
    calc _ ≤ |(eos.h n - eos.h nb) * (n - nb)| := le_abs_self _
      _ = |eos.h n - eos.h nb| * |n - nb| := abs_mul _ _
      _ ≤ (L * |n - nb|) * |n - nb| := by gcongr
      _ = L * (n - nb) ^ 2 := by rw [mul_assoc, abs_mul_abs_self]; ring
  linarith

/-- A small static density bump of sign `s` satisfies the criterion of Theorems A and B. -/
theorem bump_criterion (eos : EOS) {nb : ℝ} (hnb : 0 < nb) {s Λ : ℝ} (hs : s = 1 ∨ s = -1)
    (hΛ : 0 < Λ) {η : E3 → ℝ} (hη : Continuous η) (hη0 : ∀ x, 0 ≤ η x)
    (hsupp : ∀ x, 1 ≤ ‖x‖ → η x = 0) (hne : ∃ x, η x ≠ 0) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧ ∀ ε ∈ Ioo 0 ε₀,
      Λ * totalEnergy eos nb (fun x => nb + s * ε * η x) (fun _ => 0)
        < s * shockFunctional eos nb (EuclideanSpace.single 0 1) (-1)
            (fun x => nb + s * ε * η x) (fun _ => 0) ∧
      c * ε ≤ s * shockFunctional eos nb (EuclideanSpace.single 0 1) (-1)
            (fun x => nb + s * ε * η x) (fun _ => 0) := by
  have hcs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E3) 1) (fun x hx => by
      by_contra h
      exact hx (hsupp x (by simpa using (not_le.1 (by simpa using h)).le)))
  obtain ⟨L, r, hL, hr, hJ⟩ := relEnergy_rest_bound eos hnb
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hη
  have hM' : ∀ x, η x ≤ M := fun x => (le_abs_self _).trans (hM x)
  have hM0 : 0 ≤ M := (hη0 0).trans (hM' 0)
  set w : E3 → ℝ := fun x => (max (inner ℝ x (EuclideanSpace.single 0 1) - (-1)) 0) ^ 2 with hw
  have hwc : Continuous w := by fun_prop
  have hw0 : ∀ x, 0 ≤ w x := fun x => by positivity
  have hw4 : ∀ x, ‖x‖ ≤ 1 → w x ≤ 4 := by
    intro x hx
    have h1 : inner ℝ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≤ 1 := by
      refine (real_inner_le_norm _ _).trans ?_
      simpa using hx
    have h2 : max (inner ℝ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) - (-1)) 0 ≤ 2 :=
      max_le (by linarith) (by norm_num)
    calc w x ≤ 2 ^ 2 := by simp only [hw]; gcongr
      _ = 4 := by norm_num
  set I1 := ∫ x, w x * η x with hI1
  set I2 := ∫ x, η x ^ 2 with hI2
  have hI1pos : 0 < I1 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hwc.mul hη)
      hcs.mul_left (fun x => mul_nonneg (hw0 x) (hη0 x)) (x := hne.choose) ?_
    have hx := hne.choose_spec
    have hx1 : ‖hne.choose‖ < 1 := by
      by_contra h; exact hx (hsupp _ (not_lt.1 h))
    refine mul_ne_zero ?_ hx
    have h1 := abs_real_inner_le_norm hne.choose (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    have h2 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)‖ = 1 := by simp
    rw [h2, mul_one] at h1
    have h3 := (abs_le.1 h1).1
    have h4 : 0 < inner ℝ hne.choose (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) - (-1) := by
      linarith
    simp only [hw]
    positivity
  have hI2n : 0 ≤ I2 := integral_nonneg fun x => by positivity
  have hσ := eos.cs_pos hnb
  have hh := eos.h_pos hnb
  set σ := eos.cs nb
  set hb := eos.h nb
  set c := σ * hb * I1 / 2 with hc
  have hcpos : 0 < c := by positivity
  set D := 4 * σ * L * I2 + Λ * L * I2 with hD
  have hDn : 0 ≤ D := by positivity
  refine ⟨min (r / (M + 1)) (c / (D + 1)), c, by positivity, hcpos, fun ε hε => ?_⟩
  have hε0 := hε.1
  have hε1 : ε * (M + 1) < r := (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_left _ _))
  have hε2 : ε * (D + 1) < c := (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_right _ _))
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have habs : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  set J : E3 → ℝ := fun x => eos.rho (nb + s * ε * η x) - eos.rho nb - hb * (s * ε * η x) with hJdef
  have hdist : ∀ x, |nb + s * ε * η x - nb| ≤ r := by
    intro x
    have : nb + s * ε * η x - nb = s * (ε * η x) := by ring
    rw [this, abs_mul, habs, one_mul, abs_of_nonneg (mul_nonneg hε0.le (hη0 x))]
    nlinarith [hM' x]
  have hJ0 : ∀ x, 0 ≤ J x := fun x => by
    have := (hJ _ (hdist x)).2.1
    simpa [hJdef] using this
  have hJ1 : ∀ x, J x ≤ L * ε ^ 2 * η x ^ 2 := fun x => by
    have := (hJ _ (hdist x)).2.2
    have e : L * (nb + s * ε * η x - nb) ^ 2 = L * ε ^ 2 * η x ^ 2 := by
      have : L * (nb + s * ε * η x - nb) ^ 2 = s ^ 2 * (L * ε ^ 2 * η x ^ 2) := by ring
      rw [this, hs2, one_mul]
    rw [e] at this
    simpa [hJdef] using this
  have hJc : Continuous J := by
    have h1 : Continuous fun x => eos.rho (nb + s * ε * η x) := by
      refine continuous_iff_continuousAt.2 fun x => ?_
      have : ContinuousAt eos.rho (nb + s * ε * η x) :=
        (eos.hasDerivAt_rho (hJ _ (hdist x)).1).continuousAt
      exact this.comp (f := fun x => nb + s * ε * η x) (by fun_prop)
    simp only [hJdef]; fun_prop
  have hJs : HasCompactSupport J := by
    refine hcs.mono fun x hx => ?_
    simp only [Function.mem_support] at hx ⊢
    intro h; exact hx (by simp [hJdef, h])
  have hη2i : Integrable fun x => η x ^ 2 :=
    (hη.pow 2).integrable_of_hasCompactSupport (by
      refine hcs.mono fun x hx => ?_
      simp only [Function.mem_support] at hx ⊢
      intro h; exact hx (by simp [h]))
  have hJi : Integrable J := hJc.integrable_of_hasCompactSupport hJs
  have hwJi : Integrable fun x => w x * J x :=
    (hwc.mul hJc).integrable_of_hasCompactSupport hJs.mul_left
  have hwηi : Integrable fun x => w x * η x :=
    (hwc.mul hη).integrable_of_hasCompactSupport hcs.mul_left
  have hE : totalEnergy eos nb (fun x => nb + s * ε * η x) (fun _ => 0) = ∫ x, J x := by
    simp only [totalEnergy, relEnergy_rest, hJdef, add_sub_cancel_left, hb]
  have hE1 : ∫ x, J x ≤ L * ε ^ 2 * I2 := by
    rw [hI2, ← integral_const_mul]
    exact integral_mono hJi (hη2i.const_mul _) hJ1
  have hS : s * shockFunctional eos nb (EuclideanSpace.single 0 1) (-1)
      (fun x => nb + s * ε * η x) (fun _ => 0)
      = σ * hb * ε * I1 + s * σ * ∫ x, w x * J x := by
    simp only [shockFunctional, outgoing_rest]
    rw [hI1, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hwηi.const_mul _) (hwJi.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have : eos.rho (nb + s * ε * η x) - eos.rho nb = hb * (s * ε * η x) + J x := by
      simp only [hJdef]; ring
    simp only [this]
    change s * (w x * (σ * (hb * (s * ε * η x) + J x))) = _
    have : s * (w x * (σ * (hb * (s * ε * η x) + J x)))
      = s ^ 2 * (σ * hb * ε * (w x * η x)) + s * σ * (w x * J x) := by ring
    rw [this, hs2, one_mul]
  have hwJ0 : 0 ≤ ∫ x, w x * J x := integral_nonneg fun x => mul_nonneg (hw0 x) (hJ0 x)
  have hwJ1 : ∫ x, w x * J x ≤ 4 * (L * ε ^ 2 * I2) := by
    rw [hI2, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono hwJi ((hη2i.const_mul _).const_mul _) fun x => ?_
    by_cases hx : ‖x‖ ≤ 1
    · exact mul_le_mul (hw4 x hx) (hJ1 x) (hJ0 x) (by norm_num)
    · have h0 : η x = 0 := hsupp x (not_le.1 hx).le
      simp [hJdef, h0]
  have hslow : -(σ * (4 * (L * ε ^ 2 * I2))) ≤ s * σ * ∫ x, w x * J x := by
    have h1 : 0 ≤ σ * ∫ x, w x * J x := by positivity
    have h2 : σ * ∫ x, w x * J x ≤ σ * (4 * (L * ε ^ 2 * I2)) := by gcongr
    rcases hs with h | h <;> rw [h] <;> linarith
  have key : ε * (D * ε) < c * ε := by
    have : D * ε < c := by nlinarith
    nlinarith
  have hΛL : 0 ≤ Λ * L * I2 * ε ^ 2 := by positivity
  have hsL : 0 ≤ 4 * σ * L * I2 * ε ^ 2 := by positivity
  have hD' : ε * (D * ε) = 4 * σ * L * I2 * ε ^ 2 + Λ * L * I2 * ε ^ 2 := by rw [hD]; ring
  have hc' : σ * hb * ε * I1 = 2 * (c * ε) := by rw [hc]; ring
  rw [hE, hS, hc']
  constructor
  · have : Λ * ∫ x, J x ≤ Λ * (L * ε ^ 2 * I2) := by gcongr
    nlinarith
  · nlinarith

/-- **Corollary A.** For every nonnegative, nonzero continuous (in particular every smooth) bump `η` supported
in the unit ball, the fluid initially at rest with density `nb + ε η` has no `C¹` solution beyond
time `exp(C/ε)/c̄_s`, however small `ε > 0` is. -/
theorem small_data_breakdown (eos : EOS) {nb : ℝ} (hnb : 0 < nb)
    (hF : AntitoneOn eos.acousticalF (Ioi 0)) (hF' : deriv eos.acousticalF nb < 0)
    {η : E3 → ℝ} (hη : Continuous η) (hη0 : ∀ x, 0 ≤ η x)
    (hsupp : ∀ x, 1 ≤ ‖x‖ → η x = 0) (hne : ∃ x, η x ≠ 0) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ∈ Ioo 0 ε₀,
      ∀ (T : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), 0 < T → IsC1Solution eos T n U →
        (∀ x, n (0, x) = nb + ε * η x) → (∀ x, U (0, x) = 0) →
        eos.cs nb * T ≤ Real.exp (C / ε) := by
  obtain ⟨Λ, C, hΛ, hC, H⟩ := finite_lifespan eos hnb hF hF'
  obtain ⟨ε₀, c, hε₀, hc, hb⟩ := bump_criterion eos hnb (Or.inl rfl) hΛ hη hη0 hsupp hne
  refine ⟨ε₀, C / c, hε₀, by positivity, fun ε hε T n U hT sol hn hU => ?_⟩
  have hn' : (fun x => n (0, x)) = fun x => nb + 1 * ε * η x := by funext x; rw [hn, one_mul]
  have hU' : (fun x => U (0, x)) = fun _ => (0 : E3) := by funext x; exact hU x
  obtain ⟨h1, h2⟩ := hb ε hε
  have hpos : 0 < c * ε := mul_pos hc hε.1
  have h3 := H T n U hT sol (fun x hx => by
    refine ⟨?_, hU x⟩
    simp only [hn, hsupp x hx, mul_zero, add_zero]) (EuclideanSpace.single 0 1) (by simp) (-1)
    ⟨le_refl _, by norm_num⟩ (by rw [hn', hU']; simpa only [one_mul] using h1)
  rw [hn', hU'] at h3
  rw [one_mul] at h2
  have h4 : Real.log (1 + eos.cs nb * T) ≤ C / c / ε := by
    refine h3.trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left hC.le hpos h2
  have h5 : 0 < eos.cs nb * T := mul_pos (eos.cs_pos hnb) hT
  have h6 := (Real.log_le_iff_le_exp (by positivity)).1 h4
  linarith

/-- **Corollary B.** The same for every equation of state whose genuine nonlinearity coefficient does not vanish at
the background: a static bump of the sign `s` either breaks down as a `C¹` solution or leaves the
`δ`-neighbourhood of the constant state before time `exp(C/ε)/c̄_s`. -/
theorem small_data_breakdown_nonexceptional (eos : EOS) {nb : ℝ} (hnb : 0 < nb) {s : ℝ}
    (hs : (s = 1 ∧ deriv eos.acousticalH nb < 0) ∨ (s = -1 ∧ 0 < deriv eos.acousticalH nb)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {η : E3 → ℝ}, Continuous η → (∀ x, 0 ≤ η x) →
      (∀ x, 1 ≤ ‖x‖ → η x = 0) → (∃ x, η x ≠ 0) →
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ∈ Ioo 0 ε₀,
        ∀ (T : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), 0 < T → IsC1Solution eos T n U →
          (∀ x, n (0, x) = nb + s * ε * η x) → (∀ x, U (0, x) = 0) →
          (∀ z ∈ slab T, |n z - nb| ≤ δ ∧ ‖U z‖ ≤ δ) →
          eos.cs nb * T ≤ Real.exp (C / ε) := by
  obtain ⟨Λ, C, δ, hΛ, hC, hδ, H⟩ := finite_lifespan_nonexceptional eos hnb hs
  refine ⟨δ, hδ, fun {η} hη hη0 hsupp hne => ?_⟩
  obtain ⟨ε₀, c, hε₀, hc, hb⟩ := bump_criterion eos hnb
    (hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hΛ hη hη0 hsupp hne
  refine ⟨ε₀, C / c, hε₀, by positivity, fun ε hε T n U hT sol hn hU hsm => ?_⟩
  have hn' : (fun x => n (0, x)) = fun x => nb + s * ε * η x := by funext x; rw [hn]
  have hU' : (fun x => U (0, x)) = fun _ => (0 : E3) := by funext x; exact hU x
  obtain ⟨h1, h2⟩ := hb ε hε
  have hpos : 0 < c * ε := mul_pos hc hε.1
  have h3 := H T n U hT sol (fun x hx => by
    refine ⟨?_, hU x⟩
    simp only [hn, hsupp x hx, mul_zero, add_zero]) hsm (EuclideanSpace.single 0 1) (by simp) (-1)
    ⟨le_refl _, by norm_num⟩ (by rw [hn', hU']; exact h1)
  rw [hn', hU'] at h3
  have h4 : Real.log (1 + eos.cs nb * T) ≤ C / c / ε := by
    refine h3.trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_left hC.le hpos h2
  have h5 : 0 < eos.cs nb * T := mul_pos (eos.cs_pos hnb) hT
  have h6 := (Real.log_le_iff_le_exp (by positivity)).1 h4
  linarith

end RelEuler
