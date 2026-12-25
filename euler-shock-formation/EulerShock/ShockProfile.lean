import EulerShock.ShockDefs

/-! # A smooth small profile whose characteristics focus at time `1/16` -/

open MeasureTheory Set Filter Topology ContDiff

namespace RelEuler

/-- A smooth compactly supported function whose derivative has a strict global minimum `-1` at `0`. -/
theorem shockProfile_exists_psi : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, |ψ y| ≤ 1) ∧
    (∀ y, 1 ≤ |y| → ψ y = 0) ∧ ψ 0 = 0 ∧ deriv ψ 0 = -1 ∧ ∀ y, y ≠ 0 → -1 < deriv ψ y := by
  set E := expNegInvGlue with hE
  have hE1 : 0 < E 1 := expNegInvGlue.pos_of_pos one_pos
  have hEs : ContDiff ℝ ∞ E := expNegInvGlue.contDiff
  have hEd : ∀ x, HasDerivAt E (deriv E x) x := fun x =>
    (hEs.differentiable (by simp) x).hasDerivAt
  have hEn : ∀ x, 0 ≤ deriv E x := fun x => expNegInvGlue.monotone.deriv_nonneg
  have hEm : ∀ y : ℝ, E (1 - y ^ 2) ≤ E 1 := fun y =>
    expNegInvGlue.monotone (by nlinarith [sq_nonneg y])
  have hElt : ∀ y : ℝ, y ≠ 0 → E (1 - y ^ 2) < E 1 := by
    intro y hy
    have hy2 : 0 < y ^ 2 := by positivity
    rcases le_or_gt (1 - y ^ 2) 0 with h | h
    · rw [hE, expNegInvGlue.zero_of_nonpos h]; exact hE1
    · simp only [hE, expNegInvGlue, not_le.2 h, not_le.2 (one_pos : (0:ℝ) < 1), ite_false]
      apply Real.exp_lt_exp.2
      apply neg_lt_neg
      exact inv_strictAnti₀ h (by linarith)
  have hd : ∀ y, HasDerivAt (fun y : ℝ => -y * (E (1 - y ^ 2) / E 1))
      (-(E (1 - y ^ 2) / E 1) + 2 * y ^ 2 * (deriv E (1 - y ^ 2) / E 1)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_sub 1
    have h2 : HasDerivAt (fun y : ℝ => E (1 - y ^ 2)) (deriv E (1 - y ^ 2) * (-(2 * y))) y :=
      HasDerivAt.comp (h₂ := E) y (hEd (1 - y ^ 2)) h1
    refine ((hasDerivAt_id y).neg.mul (h2.div_const (E 1))).congr_deriv ?_
    simp only [Pi.neg_apply, id]
    ring
  refine ⟨fun y => -y * (E (1 - y ^ 2) / E 1), ?_, ?_, ?_, by simp, ?_, ?_⟩
  · exact contDiff_id.neg.mul ((hEs.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _)
  · intro y
    rcases le_or_gt (1 - y ^ 2) 0 with h | h
    · simp [hE, expNegInvGlue.zero_of_nonpos h]
    · have h1 : |y| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; linarith
      have h0 : 0 ≤ E (1 - y ^ 2) := expNegInvGlue.nonneg _
      have h2 : |E (1 - y ^ 2) / E 1| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg h0 hE1.le), div_le_one hE1]
        exact hEm y
      rw [abs_mul, abs_neg]
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro y hy
    have h : 1 - y ^ 2 ≤ 0 := by
      have := (one_le_sq_iff_one_le_abs y).2 hy
      linarith
    simp [hE, expNegInvGlue.zero_of_nonpos h]
  · rw [(hd 0).deriv]
    simp [hE1.ne']
  · intro y hy
    rw [(hd y).deriv]
    have h1 : E (1 - y ^ 2) / E 1 < 1 := (div_lt_one hE1).2 (hElt y hy)
    have h2 : 0 ≤ 2 * y ^ 2 * (deriv E (1 - y ^ 2) / E 1) :=
      mul_nonneg (by positivity) (div_nonneg (hEn _) hE1.le)
    linarith

/-- A smooth local right inverse with prescribed neighbourhood of its values. -/
theorem shockProfile_exists_inverse {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {a : ℝ}
    (ha : 0 < a) (hd : deriv f a ≠ 0) {S : Set ℝ} (hS : S ∈ 𝓝 a) :
    ∃ (g : ℝ → ℝ) (r : ℝ), 0 < r ∧ g (f a) = a ∧
      ∀ y, |y - f a| < r → f (g y) = y ∧ g y ∈ S ∧ 0 < g y ∧ ContDiffAt ℝ ∞ g y := by
  have hfa : ∀ x, 0 < x → ContDiffAt ℝ ∞ f x := fun x hx => hf.contDiffAt (Ioi_mem_nhds hx)
  have hs : HasStrictDerivAt f (deriv f a) a := (hfa a ha).hasStrictDerivAt (by simp)
  set P := (hs.hasStrictFDerivAt_equiv hd).toOpenPartialHomeomorph f with hP
  have hPc : (P : ℝ → ℝ) = f := rfl
  have haS : a ∈ P.source := (hs.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  have haT : f a ∈ P.target := P.map_source haS
  have hinv : P.symm (f a) = a := P.left_inv haS
  have hdc : ContinuousAt (deriv f) a :=
    ((hf.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)).continuousAt (Ioi_mem_nhds ha))
  have hdn : ∀ᶠ x in 𝓝 a, deriv f x ≠ 0 := hdc.eventually_ne hd
  have hc : Tendsto P.symm (𝓝 (f a)) (𝓝 a) := by
    have := P.continuousAt_symm haT
    unfold ContinuousAt at this
    rwa [hinv] at this
  have hev : ∀ᶠ y in 𝓝 (f a), y ∈ P.target ∧ deriv f (P.symm y) ≠ 0 ∧ P.symm y ∈ S ∧
      0 < P.symm y :=
    (show ∀ᶠ y in 𝓝 (f a), y ∈ P.target from P.open_target.mem_nhds haT).and
      ((hc.eventually hdn).and ((hc.eventually hS).and (hc.eventually (Ioi_mem_nhds ha))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨P.symm, r, hr, hinv, fun y hy => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hball (by rwa [Real.dist_eq])
  refine ⟨P.right_inv h1, h3, h4, ?_⟩
  exact P.contDiffAt_symm_deriv h2 h1 ((hfa _ h4).differentiableAt (by simp)).hasDerivAt (hfa _ h4)

/-- A smooth density profile of arbitrarily small amplitude whose characteristics
`x₁ = ξ + t Λ(ξ)` focus first at `ξ = 0`, at time `1/16`. -/
theorem exists_profile (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0)) {nb : ℝ} (hnb : 0 < nb)
    (hH : deriv eos.acousticalH nb ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ → ℝ, ContDiff ℝ ∞ N ∧
      (∀ ξ, 0 < N ξ ∧ |N ξ - nb| ≤ ε ∧ |Real.sinh (rapidity eos nb (N ξ))| ≤ ε) ∧
      (∀ ξ, 1 ≤ |ξ| → N ξ = nb) ∧
      deriv (fun ξ => charSpeed eos nb (N ξ)) 0 = -16 ∧
      (∀ ξ, ξ ≠ 0 → -16 < deriv (fun ξ => charSpeed eos nb (N ξ)) ξ) ∧ deriv N 0 ≠ 0 := by
  obtain ⟨ψ, hψ, hψ1, hψ0, hψz, hψd, hψd'⟩ := shockProfile_exists_psi
  have hcs := smooth_charSpeed eos hsm hnb
  have hS : {m : ℝ | |m - nb| ≤ ε ∧ |Real.sinh (rapidity eos nb m)| ≤ ε} ∈ 𝓝 nb := by
    have h1 : ContinuousAt (fun m : ℝ => |m - nb|) nb := by fun_prop
    have h2 : ContinuousAt (fun m : ℝ => |Real.sinh (rapidity eos nb m)|) nb :=
      (Real.continuous_sinh.continuousAt.comp
        ((smooth_rapidity eos hsm hnb).continuousOn.continuousAt (Ioi_mem_nhds hnb))).abs
    have h3 : rapidity eos nb nb = 0 := by simp [rapidity]
    filter_upwards [h1.eventually_lt continuousAt_const (by simpa using hε),
      h2.eventually_lt continuousAt_const (by simpa [h3] using hε)] with m hm1 hm2
    exact ⟨hm1.le, hm2.le⟩
  obtain ⟨g, r, hr, hg0, hg⟩ := shockProfile_exists_inverse hcs hnb
    ((deriv_charSpeed_ne_zero_iff eos hnb hnb).2 hH) hS
  set l := charSpeed eos nb nb with hl
  set δ := min 1 (r / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδr : δ < r := (min_le_right _ _).trans_lt (by linarith)
  set y : ℝ → ℝ := fun ξ => l + δ * ψ (16 / δ * ξ) with hy
  have hyc : ContDiff ℝ ∞ y :=
    contDiff_const.add (contDiff_const.mul (hψ.comp (contDiff_const.mul contDiff_id)))
  have hyr : ∀ ξ, |y ξ - l| < r := by
    intro ξ
    have h : y ξ - l = δ * ψ (16 / δ * ξ) := by simp only [hy]; ring
    rw [h, abs_mul, abs_of_pos hδ0]
    exact (mul_le_of_le_one_right hδ0.le (hψ1 _)).trans_lt hδr
  have hyd : ∀ ξ, deriv y ξ = 16 * deriv ψ (16 / δ * ξ) := by
    intro ξ
    have h1 : HasDerivAt (fun ξ : ℝ => 16 / δ * ξ) (16 / δ) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (16 / δ)
    have h2 : HasDerivAt (fun ξ : ℝ => ψ (16 / δ * ξ)) (deriv ψ (16 / δ * ξ) * (16 / δ)) ξ :=
      ((hψ.differentiable (by simp) _).hasDerivAt).comp ξ h1
    have h3 : HasDerivAt y (δ * (deriv ψ (16 / δ * ξ) * (16 / δ))) ξ :=
      (h2.const_mul δ).const_add l
    rw [h3.deriv]
    field_simp
  have hL : (fun ξ => charSpeed eos nb (g (y ξ))) = y := funext fun ξ => (hg _ (hyr ξ)).1
  have hNs : ContDiff ℝ ∞ (fun ξ => g (y ξ)) := contDiff_iff_contDiffAt.2 fun ξ =>
    (hg _ (hyr ξ)).2.2.2.comp ξ hyc.contDiffAt
  have hd0 : deriv y 0 = -16 := by rw [hyd, mul_zero, hψd]; norm_num
  refine ⟨fun ξ => g (y ξ), hNs, fun ξ => ?_, fun ξ hξ => ?_, ?_, fun ξ hξ => ?_, fun h => ?_⟩
  · obtain ⟨-, h1, h2, -⟩ := hg _ (hyr ξ)
    exact ⟨h2, h1.1, h1.2⟩
  · have h1 : 1 ≤ |16 / δ * ξ| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 16 / δ)]
      have h2 : 1 ≤ 16 / δ := by rw [le_div_iff₀ hδ0]; linarith
      nlinarith
    have h2 : y ξ = l := by simp only [hy, hψ0 _ h1]; ring
    simp only [h2, hg0]
  · rw [hL, hd0]
  · rw [hL, hyd]
    have := hψd' (16 / δ * ξ) (mul_ne_zero (by positivity) hξ)
    linarith
  · have hN0 : 0 < g (y 0) := (hg _ (hyr 0)).2.2.1
    have h1 : HasDerivAt (fun ξ => g (y ξ)) 0 0 := by
      have := (hNs.differentiable (by simp) 0).hasDerivAt
      rwa [h] at this
    have h2 := HasDerivAt.comp (h₂ := charSpeed eos nb) 0
      ((hcs.contDiffAt (Ioi_mem_nhds hN0)).differentiableAt (by simp)).hasDerivAt h1
    have h3 : deriv (fun ξ => charSpeed eos nb (g (y ξ))) 0 = _ := h2.deriv
    rw [hL, hd0, mul_zero] at h3
    norm_num at h3

end RelEuler
