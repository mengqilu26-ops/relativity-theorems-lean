import BDNK.Shock.Defs

/-! # Algebraic facts about the reduced planar system -/

noncomputable section
namespace BDNK.Shock

theorem hh_sq {w : ℝ} (hw : 0 ≤ w) : hh w ^ 2 = w * (1 + w) := by
  unfold hh
  exact Real.sq_sqrt (by positivity)

private theorem hh_nonneg' (w : ℝ) : 0 ≤ hh w := Real.sqrt_nonneg _

private theorem hh_pos' {w : ℝ} (hw : 0 < w) : 0 < hh w :=
  Real.sqrt_pos.mpr (by positivity)

private theorem qOf_mul' {w : ℝ} (hw : 0 < w) : qOf w * (4 * w + 1) = 4 * hh w := by
  unfold qOf
  exact div_mul_cancel₀ _ (by positivity)

private theorem restA_mul' {w : ℝ} (hw : 0 < w) : restA w * (4 * w + 1) = 3 := by
  unfold restA
  exact div_mul_cancel₀ _ (by positivity)

theorem ws_pos {e : ℝ} (he : 0 < e) (he1 : e < 1) : 0 < ws e := by
  unfold ws
  exact div_pos (by linarith) (by linarith)
theorem ws_lt {e : ℝ} (he : 0 < e) (he1 : e < 1) : ws e < 1 / 8 := by
  unfold ws
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- The flux ratio decreases on `[1/2, ∞)`. -/
theorem qOf_strictAntiOn : StrictAntiOn qOf (Set.Ici (1 / 2)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  unfold qOf
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have key : (hh y * (4 * x + 1)) ^ 2 < (hh x * (4 * y + 1)) ^ 2 := by
    rw [mul_pow, mul_pow, hh_sq hy0.le, hh_sq hx0.le]
    have h1 : 0 < 8 * x * y - x - y - 1 := by nlinarith
    have h2 := mul_pos (sub_pos.mpr hxy) h1
    linear_combination h2
  have := lt_of_pow_lt_pow_left₀ 2
    (mul_nonneg (hh_nonneg' x) (by linarith : (0 : ℝ) ≤ 4 * y + 1)) key
  linarith

theorem one_lt_qOf {w : ℝ} (hw : 1 / 2 ≤ w) : 1 < qOf w := by
  have hw0 : 0 < w := by linarith
  unfold qOf
  rw [one_lt_div (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by norm_num) (hh_nonneg' w)) ?_
  rw [mul_pow, hh_sq hw0.le]
  linarith
theorem qOf_le {w : ℝ} (hw : 1 / 2 ≤ w) : qOf w ≤ 1 + 1 / (4 * w) := by
  have hw0 : 0 < w := by linarith
  have h1 : hh w ≤ w + 1 / 2 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hh_sq hw0.le]
    linarith
  have h2 : qOf w ≤ 1 + 1 / (4 * w + 1) := by
    have h3 : 1 + 1 / (4 * w + 1) = (4 * w + 2) / (4 * w + 1) := by
      field_simp
      ring
    rw [h3]
    unfold qOf
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h4 : 1 / (4 * w + 1) ≤ 1 / (4 * w) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- The downstream state has `1/8 < w₊`. -/
theorem lt_of_qOf_eq {wm wp : ℝ} (hm : 1 / 2 ≤ wm) (hp : 0 < wp) (h : qOf wp = qOf wm) :
    1 / 8 < wp := by
  have h1 := one_lt_qOf hm
  rw [← h] at h1
  unfold qOf at h1
  rw [one_lt_div (by positivity)] at h1
  have h2 : (4 * wp + 1) ^ 2 < (4 * hh wp) ^ 2 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [mul_pow, hh_sq hp.le] at h2
  linarith

/-- `Γ` at flux ratio `q`, in terms of `q - q(w)` and `1 - a(4w+1)/3`. -/
private theorem Gam_identity {e q a w : ℝ} (hw : 0 < w) :
    (4 * w + 1) * Gam e q a w
      = (4 * w + 1) * hh w * S5 e w * (q - qOf w)
        + 3 * e * (1 + w) * (2 * w - 1) * (1 - a * (4 * w + 1) / 3) := by
  have h1 := hh_sq hw.le
  have h2 := qOf_mul' hw
  unfold Gam S5 S3
  linear_combination (hh w * (2 * (e + 8) * w + 5 * e + 4)) * h2
    + (4 * (2 * (e + 8) * w + 5 * e + 4)) * h1

/-- The combination of `Φ` and `Γ` that is a multiple of `1 - a(4w+1)/3`. -/
private theorem Phi_identity (e q a w : ℝ) :
    S5 e w * Phi e q a w + P0 e w * Gam e q a w
      = 3 * e * (4 - e) * ((e + 8) * w - (1 - e)) * (1 - a * (4 * w + 1) / 3) := by
  unfold Phi Gam S5 S3 P0 P1
  ring

/-- Rest points. -/
theorem Gam_rest {e w : ℝ} (hw : 0 < w) : Gam e (qOf w) (restA w) w = 0 := by
  have h := Gam_identity (e := e) (q := qOf w) (a := restA w) hw
  rw [restA_mul' hw] at h
  have h0 : (4 * w + 1) * Gam e (qOf w) (restA w) w = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp h0).resolve_left (by positivity)
theorem Phi_rest {e w : ℝ} (hw : 0 < w) : Phi e (qOf w) (restA w) w = 0 := by
  have h1 := hh_sq hw.le
  have h2 := qOf_mul' hw
  have h3 := restA_mul' hw
  have h0 : (4 * w + 1) * Phi e (qOf w) (restA w) w = 0 := by
    unfold Phi P1 P0
    linear_combination (e * w * ((e + 2) * w + e - 7)) * h3
      - (hh w * ((e + 2) * (e + 8) * w + (1 - e) * (4 - e))) * h2
      - (4 * ((e + 2) * (e + 8) * w + (1 - e) * (4 - e))) * h1
  exact (mul_eq_zero.mp h0).resolve_left (by positivity)

/-- On the line `w = w₋` the only zero of `Γ` is the rest point. -/
theorem eq_restA_of_Gam_eq_zero {e w a : ℝ} (he : 0 < e) (hw : 1 / 2 < w)
    (h : Gam e (qOf w) a w = 0) : a = restA w := by
  have hw0 : 0 < w := by linarith
  have h1 := Gam_identity (e := e) (q := qOf w) (a := a) hw0
  rw [h, sub_self, mul_zero, mul_zero, zero_add] at h1
  have hc : 0 < 3 * e * (1 + w) * (2 * w - 1) :=
    mul_pos (by positivity) (by linarith)
  have h2 := (mul_eq_zero.mp h1.symm).resolve_left hc.ne'
  unfold restA
  rw [eq_div_iff (by positivity)]
  linarith

private theorem S5_pos' {e w : ℝ} (he : 0 < e) (hw : 0 < w) : 0 < S5 e w := by
  unfold S5
  positivity

/-- On `Γ = 0`, `Φ` has the sign of `q(w) - q`. -/
theorem Phi_pos_of_Gam_eq_zero {e wm w a : ℝ} (he : 0 < e) (he1 : e < 1) (hw : 1 / 2 < w)
    (hwm : w < wm) (h : Gam e (qOf wm) a w = 0) : 0 < Phi e (qOf wm) a w := by
  have hw0 : 0 < w := by linarith
  have hS := S5_pos' he hw0
  have hq : qOf wm < qOf w :=
    qOf_strictAntiOn (Set.mem_Ici.mpr hw.le) (Set.mem_Ici.mpr (by linarith)) hwm
  have h1 := Gam_identity (e := e) (q := qOf wm) (a := a) hw0
  have h2 := Phi_identity e (qOf wm) a w
  rw [h, mul_zero] at h1 h2
  have hc : 0 < 3 * e * (1 + w) * (2 * w - 1) := mul_pos (by positivity) (by linarith)
  have hA : 0 < (4 * w + 1) * hh w * S5 e w :=
    mul_pos (mul_pos (by positivity) (hh_pos' hw0)) hS
  have h3 := mul_pos hA (sub_pos.mpr hq)
  have hu : 0 < 1 - a * (4 * w + 1) / 3 :=
    pos_of_mul_pos_right (by linarith) hc.le
  have hd : 0 < 3 * e * (4 - e) * ((e + 8) * w - (1 - e)) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (by nlinarith)
  have h4 := mul_pos hd hu
  exact pos_of_mul_pos_right (by linarith) hS.le
theorem Phi_neg_of_Gam_eq_zero {e wm w a : ℝ} (he : 0 < e) (he1 : e < 1) (hm : 1 / 2 < wm)
    (hwm : wm < w) (h : Gam e (qOf wm) a w = 0) : Phi e (qOf wm) a w < 0 := by
  have hw : 1 / 2 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hS := S5_pos' he hw0
  have hq : qOf w < qOf wm :=
    qOf_strictAntiOn (Set.mem_Ici.mpr hm.le) (Set.mem_Ici.mpr hw.le) hwm
  have h1 := Gam_identity (e := e) (q := qOf wm) (a := a) hw0
  have h2 := Phi_identity e (qOf wm) a w
  rw [h, mul_zero] at h1 h2
  have hc : 0 < 3 * e * (1 + w) * (2 * w - 1) := mul_pos (by positivity) (by linarith)
  have hA : 0 < (4 * w + 1) * hh w * S5 e w :=
    mul_pos (mul_pos (by positivity) (hh_pos' hw0)) hS
  have h3 := mul_pos hA (sub_pos.mpr hq)
  have hu : 0 < -(1 - a * (4 * w + 1) / 3) :=
    pos_of_mul_pos_right (by linarith) hc.le
  have hd : 0 < 3 * e * (4 - e) * ((e + 8) * w - (1 - e)) :=
    mul_pos (mul_pos (by positivity) (by linarith)) (by nlinarith)
  have h4 := mul_pos hd hu
  exact neg_pos.mp (pos_of_mul_pos_right (by linarith) hS.le)

/-- `Φ + ((e+2)/2) Γ = Ψ`. -/
theorem Phi_add_Gam {e q a w : ℝ} (hw : 0 ≤ w) :
    Phi e q a w + (e + 2) / 2 * Gam e q a w
      = e * a * ((e / 2 - 8) * w + (e + 2) / 2)
        + 3 / 2 * e * ((e + 8) * (q * hh w - w) - (e + 2)) := by
  unfold Phi Gam S5 S3 P0 P1
  ring

end BDNK.Shock
