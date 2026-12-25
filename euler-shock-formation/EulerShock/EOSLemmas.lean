import EulerShock.Scalar

/-! # Elementary facts about the equation of state -/

open MeasureTheory Set

namespace RelEuler

/-- A function on `(0,∞)` whose derivative has the sign of `m - n` has its minimum at `n`. -/
theorem eosAux_min {f f' : ℝ → ℝ} {n : ℝ} (hn : 0 < n)
    (hd : ∀ m, 0 < m → HasDerivAt f (f' m) m)
    (h1 : ∀ m, n < m → 0 ≤ f' m) (h2 : ∀ m, 0 < m → m < n → f' m ≤ 0)
    {m : ℝ} (hm : 0 < m) : f n ≤ f m := by
  rcases le_total n m with h | h
  · have : MonotoneOn f (Icc n m) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc n m)
      · intro x hx
        exact (hd x (hn.trans_le hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd x (hn.trans hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd x (hn.trans hx.1)).deriv]
        exact h1 x hx.1
    exact this (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  · have : AntitoneOn f (Icc m n) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc m n)
      · intro x hx
        exact (hd x (hm.trans_le hx.1)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        exact (hd x (hm.trans hx.1)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hd x (hm.trans hx.1)).deriv]
        exact h2 x (hm.trans hx.1) hx.2
    exact this (left_mem_Icc.2 h) (right_mem_Icc.2 h) h

namespace EOS

variable (eos : EOS)

theorem hasDerivAt_rho {n : ℝ} (hn : 0 < n) : HasDerivAt eos.rho (eos.h n) n :=
  ((eos.contDiffOn.differentiableOn (by norm_num)).differentiableAt
    (Ioi_mem_nhds hn)).hasDerivAt

theorem contDiffOn_h : ContDiffOn ℝ 2 eos.h (Ioi 0) :=
  eos.contDiffOn.deriv_of_isOpen isOpen_Ioi (by norm_num)

theorem h_pos {n : ℝ} (hn : 0 < n) : 0 < eos.h n := eos.enthalpy_pos n hn

theorem hasDerivAt_h {n : ℝ} (hn : 0 < n) : HasDerivAt eos.h (deriv eos.h n) n :=
  ((eos.contDiffOn_h.differentiableOn (by norm_num)).differentiableAt
    (Ioi_mem_nhds hn)).hasDerivAt

theorem deriv_h_pos {n : ℝ} (hn : 0 < n) : 0 < deriv eos.h n := eos.sound_pos n hn

theorem h_strictMonoOn : StrictMonoOn eos.h (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) eos.contDiffOn_h.continuousOn
  intro x hx
  rw [interior_Ioi] at hx
  exact eos.deriv_h_pos hx

theorem hasDerivAt_p {n : ℝ} (hn : 0 < n) : HasDerivAt eos.p (n * deriv eos.h n) n := by
  have h := ((hasDerivAt_id n).mul (eos.hasDerivAt_h hn)).sub (eos.hasDerivAt_rho hn)
  refine HasDerivAt.congr_deriv h ?_
  simp

theorem contDiffOn_p : ContDiffOn ℝ 2 eos.p (Ioi 0) :=
  (contDiffOn_id.mul eos.contDiffOn_h).sub (eos.contDiffOn.of_le (by norm_num))

theorem contDiffOn_cs2 : ContDiffOn ℝ 1 eos.cs2 (Ioi 0) := by
  have h1 : ContDiffOn ℝ 1 (deriv eos.h) (Ioi 0) :=
    eos.contDiffOn_h.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact (contDiffOn_id.mul h1).div (eos.contDiffOn_h.of_le (by norm_num))
    (fun x hx => (eos.h_pos hx).ne')

theorem cs2_pos {n : ℝ} (hn : 0 < n) : 0 < eos.cs2 n :=
  div_pos (mul_pos hn (eos.deriv_h_pos hn)) (eos.h_pos hn)

theorem cs2_lt_one {n : ℝ} (hn : 0 < n) : eos.cs2 n < 1 :=
  (div_lt_one (eos.h_pos hn)).2 (eos.sound_lt_one n hn)

theorem cs_pos {n : ℝ} (hn : 0 < n) : 0 < eos.cs n := Real.sqrt_pos.2 (eos.cs2_pos hn)

theorem cs_sq {n : ℝ} (hn : 0 < n) : eos.cs n ^ 2 = eos.cs2 n :=
  Real.sq_sqrt (eos.cs2_pos hn).le

theorem cs_lt_one {n : ℝ} (hn : 0 < n) : eos.cs n < 1 := by
  have h1 := eos.cs_sq hn
  have h2 := eos.cs2_lt_one hn
  have h3 := eos.cs_pos hn
  nlinarith

/-- The squared sound speed is `dp/dρ = p'(n)/ρ'(n)`. -/
theorem cs2_eq_dp_drho {n : ℝ} (hn : 0 < n) :
    eos.cs2 n = deriv eos.p n / deriv eos.rho n := by
  rw [(eos.hasDerivAt_p hn).deriv]
  rfl

/-- `n / h` is increasing because the flow is subluminal (`c_s < 1`). -/
theorem div_h_monotoneOn : MonotoneOn (fun n => n / eos.h n) (Ioi 0) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun n => n / eos.h n)
      ((1 * eos.h x - x * deriv eos.h x) / eos.h x ^ 2) x := fun x hx =>
    (hasDerivAt_id x).div (eos.hasDerivAt_h hx) (eos.h_pos hx).ne'
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    have : x * deriv eos.h x < eos.h x := eos.sound_lt_one x hx
    apply div_nonneg _ (sq_nonneg _)
    linarith

/-- Convexity of `ρ`. -/
theorem rho_tangent {n nb : ℝ} (hn : 0 < n) (hnb : 0 < nb) :
    eos.h nb * (n - nb) ≤ eos.rho n - eos.rho nb := by
  have := eosAux_min (f := fun m => eos.rho m - eos.h nb * m)
    (f' := fun m => eos.h m - eos.h nb * 1) hnb
    (fun m hm => (eos.hasDerivAt_rho hm).sub ((hasDerivAt_id m).const_mul (eos.h nb)))
    (fun m hm => by
      have := eos.h_strictMonoOn hnb (hnb.trans hm : (0:ℝ) < m) hm
      linarith)
    (fun m hm hm' => by
      have := eos.h_strictMonoOn hm hnb hm'
      linarith) hn
  linarith

theorem p_sub_le {n nb : ℝ} (hn : 0 < n) (hnb : 0 < nb) :
    eos.p n - eos.p nb ≤ n * (eos.h n ^ 2 - eos.h nb ^ 2) / (2 * eos.h n) := by
  have hh := eos.h_pos hn
  have key : ∀ m, 0 < m → m * deriv eos.h m - n / (2 * eos.h n) * (2 * eos.h m * deriv eos.h m)
      = deriv eos.h m * eos.h m * (m / eos.h m - n / eos.h n) := by
    intro m hm
    have := (eos.h_pos hm).ne'
    field_simp
  have := eosAux_min (f := fun m => eos.p m - n / (2 * eos.h n) * eos.h m ^ 2)
    (f' := fun m => m * deriv eos.h m - n / (2 * eos.h n) * (2 * eos.h m * deriv eos.h m)) hn
    (fun m hm => by
      have h := (eos.hasDerivAt_p hm).sub (((eos.hasDerivAt_h hm).pow 2).const_mul
        (n / (2 * eos.h n)))
      refine HasDerivAt.congr_deriv h ?_
      simp)
    (fun m hm => by
      have hm0 : 0 < m := hn.trans hm
      rw [key m hm0]
      have h1 : n / eos.h n ≤ m / eos.h m := eos.div_h_monotoneOn hn hm0 hm.le
      exact mul_nonneg (mul_nonneg (eos.deriv_h_pos hm0).le (eos.h_pos hm0).le) (by linarith))
    (fun m hm0 hm => by
      rw [key m hm0]
      have h1 : m / eos.h m ≤ n / eos.h n := eos.div_h_monotoneOn hm0 hn hm.le
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (eos.deriv_h_pos hm0).le (eos.h_pos hm0).le) (by linarith)) hnb
  have e : n * (eos.h n ^ 2 - eos.h nb ^ 2) / (2 * eos.h n)
      = n / (2 * eos.h n) * eos.h n ^ 2 - n / (2 * eos.h n) * eos.h nb ^ 2 := by ring
  rw [e]
  linarith

/-- The relative energy is nonnegative for every state. -/
theorem relEnergyS_nonneg {n nb g : ℝ} (hn : 0 < n) (hnb : 0 < nb) (hg : 1 ≤ g) :
    0 ≤ relEnergyS eos nb n g := by
  have hh := eos.h_pos hn
  have hb := eos.h_pos hnb
  rcases le_total (eos.h nb) (2 * eos.h n) with h | h
  · have hj := eos.rho_tangent hn hnb
    have e : relEnergyS eos nb n g = n * (g - 1) * (eos.h n * (g + 1) - eos.h nb)
        + (eos.rho n - eos.rho nb - eos.h nb * (n - nb)) := by
      unfold relEnergyS p; ring
    rw [e]
    have h1 : 0 ≤ eos.h n * (g + 1) - eos.h nb := by nlinarith
    have h2 : 0 ≤ n * (g - 1) := mul_nonneg hn.le (by linarith)
    have := mul_nonneg h2 h1
    linarith
  · have hp := eos.p_sub_le hn hnb
    have e : relEnergyS eos nb n g = n * eos.h n * (g - eos.h nb / (2 * eos.h n)) ^ 2
        + n / (4 * eos.h n) * (eos.h nb ^ 2 - 2 * eos.h n ^ 2)
        + (n * (eos.h n ^ 2 - eos.h nb ^ 2) / (2 * eos.h n) - (eos.p n - eos.p nb)) := by
      unfold relEnergyS; field_simp; ring
    rw [e]
    have h1 : 0 ≤ n * eos.h n * (g - eos.h nb / (2 * eos.h n)) ^ 2 := by positivity
    have h2 : 0 ≤ n / (4 * eos.h n) * (eos.h nb ^ 2 - 2 * eos.h n ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith

end EOS
end RelEuler
