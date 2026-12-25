import EulerShock.EOSLemmas

/-! # The fluids with constant sound speed (`p = k ρ`), including radiation `p = ρ/3` -/

open Set

namespace RelEuler

/-- The equation of state `p = k ρ`, `0 < k < 1`: `ρ(n) = n^(1+k)`. -/
noncomputable def linearEOS (k : ℝ) (hk : 0 < k) (hk1 : k < 1) : EOS := by
  have d1 : ∀ n : ℝ, 0 < n → HasDerivAt (fun n : ℝ => n ^ (1 + k)) ((1 + k) * n ^ k) n := by
    intro n hn
    have := Real.hasDerivAt_rpow_const (x := n) (p := 1 + k) (Or.inl hn.ne')
    simpa using this
  have d2 : ∀ n : ℝ, 0 < n →
      HasDerivAt (deriv fun n : ℝ => n ^ (1 + k)) ((1 + k) * (k * n ^ (k - 1))) n := by
    intro n hn
    have h1 := (Real.hasDerivAt_rpow_const (x := n) (p := k) (Or.inl hn.ne')).const_mul (1 + k)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hn] with m hm using (d1 m hm).deriv
  exact
  { rho := fun n => n ^ (1 + k)
    contDiffOn := fun n hn => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hn)).contDiffWithinAt
    enthalpy_pos := fun n hn => by rw [(d1 n hn).deriv]; positivity
    sound_pos := fun n hn => by rw [(d2 n hn).deriv]; positivity
    sound_lt_one := fun n hn => by
      rw [(d1 n hn).deriv, (d2 n hn).deriv]
      have : n * ((1 + k) * (k * n ^ (k - 1))) = k * ((1 + k) * n ^ k) := by
        rw [Real.rpow_sub_one hn.ne']; field_simp
      rw [this]
      have h2 : 0 < (1 + k) * n ^ k := by positivity
      nlinarith }

variable {k : ℝ} (hk : 0 < k) (hk1 : k < 1)

theorem linearEOS_h {n : ℝ} (hn : 0 < n) : (linearEOS k hk hk1).h n = (1 + k) * n ^ k := by
  have := Real.hasDerivAt_rpow_const (x := n) (p := 1 + k) (Or.inl hn.ne')
  have h2 : HasDerivAt (fun n : ℝ => n ^ (1 + k)) ((1 + k) * n ^ k) n := by simpa using this
  exact h2.deriv

theorem linearEOS_cs2 {n : ℝ} (hn : 0 < n) : (linearEOS k hk hk1).cs2 n = k := by
  have h1 := (Real.hasDerivAt_rpow_const (x := n) (p := k) (Or.inl hn.ne')).const_mul (1 + k)
  have h2 : HasDerivAt (linearEOS k hk hk1).h ((1 + k) * (k * n ^ (k - 1))) n := by
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hn] with m hm using linearEOS_h hk hk1 hm
  rw [EOS.cs2, h2.deriv, linearEOS_h hk hk1 hn, Real.rpow_sub_one hn.ne']
  field_simp

/-- Its pressure is `k ρ`. -/
theorem linearEOS_p {n : ℝ} (hn : 0 < n) :
    (linearEOS k hk hk1).p n = k * (linearEOS k hk hk1).rho n := by
  rw [EOS.p, linearEOS_h hk hk1 hn]
  have : (linearEOS k hk hk1).rho n = n * n ^ k := by
    change n ^ (1 + k) = _
    rw [Real.rpow_add hn, Real.rpow_one]
  rw [this]; ring

theorem linearEOS_F {n : ℝ} (hn : 0 < n) :
    (linearEOS k hk hk1).acousticalF n = (1 - k) / (((1 + k) * n ^ k) ^ 2 * k) := by
  rw [EOS.acousticalF, linearEOS_h hk hk1 hn, linearEOS_cs2 hk hk1 hn]

/-- The hypotheses of Theorem A hold for `p = k ρ` at every background density. -/
theorem linearEOS_hypotheses {nb : ℝ} (hnb : 0 < nb) :
    AntitoneOn (linearEOS k hk hk1).acousticalF (Ioi 0) ∧
      deriv (linearEOS k hk hk1).acousticalF nb < 0 := by
  constructor
  · intro a ha b hb hab
    rw [linearEOS_F hk hk1 ha, linearEOS_F hk hk1 hb]
    have ha' : (0 : ℝ) < a := ha
    have h1 : (0 : ℝ) < a ^ k := by positivity
    have h2 : 0 < 1 - k := by linarith
    gcongr
  · have h1 := (Real.hasDerivAt_rpow_const (x := nb) (p := k) (Or.inl hnb.ne')).const_mul (1 + k)
    have h0 : (0 : ℝ) < nb ^ k := by positivity
    have hne : ((1 + k) * nb ^ k) ^ 2 * k ≠ 0 := by positivity
    have h2 := (((h1.fun_pow 2).mul_const k).fun_inv hne).const_mul (1 - k)
    have h3 : HasDerivAt (linearEOS k hk hk1).acousticalF _ nb := h2.congr_of_eventuallyEq (by
      filter_upwards [lt_mem_nhds hnb] with m hm
      rw [linearEOS_F hk hk1 hm, div_eq_mul_inv])
    rw [h3.deriv]
    have h4 : 0 < 1 - k := by linarith
    have h5 : (0 : ℝ) < nb ^ (k - 1) := by positivity
    refine mul_neg_of_pos_of_neg h4 (div_neg_of_neg_of_pos ?_ (by positivity))
    rw [neg_lt_zero]
    positivity

end RelEuler
