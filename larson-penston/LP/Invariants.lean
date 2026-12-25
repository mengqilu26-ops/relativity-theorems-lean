import LP.Defs
open Set Filter Topology
namespace LarsonPenston

/-- Derivative of the right-hand side of the `M` equation at a critical point of `M`. -/
theorem hasDerivAt_fM_of_crit {lam q : ℝ} {M P : ℝ → ℝ} (h : SolAt lam M P q) (hq : 0 < q)
    (hne : M q ^ 2 ≠ q) (h0 : fM lam q (M q) (P q) = 0) :
    HasDerivAt (fun x => fM lam x (M x) (P x))
      (M q ^ 3 * (1 - P q) * (q - P q * M q ^ 2) / (q ^ 2 * (M q ^ 2 - q) ^ 2)) q := by
  have hD : M q ^ 2 - q ≠ 0 := sub_ne_zero.mpr hne
  have hM := h.hM
  have hP := h.hP
  rw [h0] at hM
  have h1 : M q * (lam * M q - 1) = 2 * M q ^ 3 * (1 - P q) / (M q ^ 2 - q) := by
    unfold fM at h0
    field_simp at h0
    field_simp
    linarith
  have a1 : HasDerivAt (fun x => M x * (1 - lam * M x)) 0 q := by
    have := hM.fun_mul ((hasDerivAt_const q (1:ℝ)).fun_sub (hM.const_mul lam))
    convert this using 1; ring
  have a2 : HasDerivAt (fun x => 2 * M x ^ 3 * (1 - P x))
      (2 * M q ^ 3 * (- fP lam q (M q) (P q))) q := by
    have := ((hM.fun_pow 3).const_mul 2).fun_mul ((hasDerivAt_const q (1:ℝ)).fun_sub hP)
    convert this using 1; ring
  have a3 : HasDerivAt (fun x => M x ^ 2 - x) (-1) q := by
    have := (hM.fun_pow 2).fun_sub (hasDerivAt_id' q)
    convert this using 1; simp
  have a4 : HasDerivAt (fun x : ℝ => 2 * x) 2 q := by
    simpa using (hasDerivAt_id q).const_mul 2
  have key := (a1.fun_add (a2.fun_div a3 hD)).fun_div a4 (by positivity)
  have h0' : M q * (1 - lam * M q) + 2 * M q ^ 3 * (1 - P q) / (M q ^ 2 - q) = 0 := by
    linarith
  unfold fM
  convert key using 1
  rw [h0', fP]
  have h2 : 2 * M q ^ 3 * -(P q * (lam * M q - 1) / (2 * q)) =
      - (P q * M q ^ 2 * (2 * M q ^ 3 * (1 - P q) / (M q ^ 2 - q)) / q) := by
    rw [← h1]; field_simp
  rw [h2]
  field_simp
  ring

/-- `lam M = 3`, `M' = 0` forces the Friedman relation `P M² = q`. -/
theorem crit_relation {lam q m p : ℝ} (hq : 0 < q) (hm : 0 < m) (hne : m ^ 2 ≠ q)
    (h0 : fM lam q m p = 0) : (lam * m - 1) * (m ^ 2 - q) = 2 * m ^ 2 * (1 - p) := by
  have hD : m ^ 2 - q ≠ 0 := sub_ne_zero.mpr hne
  unfold fM at h0
  field_simp at h0
  have : m * (lam * m - 1) * (m ^ 2 - q) = m * (2 * m ^ 2 * (1 - p)) := by linarith
  exact mul_left_cancel₀ hm.ne' ((mul_assoc _ _ _).symm.trans this)

/-- Subsonic side: at a critical point of `M` with `lam M < 3`, `P < 1`, the derivative of `M'` is
negative (strict local maximum of `M`). -/
theorem crit_neg_left {lam q m p : ℝ} (hq : 0 < q) (hm : 0 < m) (hD : q < m ^ 2)
    (hp1 : p < 1) (h3 : lam * m < 3) (h0 : fM lam q m p = 0) :
    m ^ 3 * (1 - p) * (q - p * m ^ 2) / (q ^ 2 * (m ^ 2 - q) ^ 2) < 0 := by
  have h := crit_relation hq hm hD.ne' h0
  have hd : 0 < m ^ 2 - q := sub_pos.mpr hD
  have : q - p * m ^ 2 < 0 := by nlinarith
  have h1 : 0 < 1 - p := by linarith
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact mul_neg_of_pos_of_neg (by positivity) this

/-- Supersonic side: at a critical point of `M` with `lam M < 3`, `P > 1`, the derivative of `M'`
is negative. -/
theorem crit_neg_right {lam q m p : ℝ} (hq : 0 < q) (hm : 0 < m) (hD : m ^ 2 < q)
    (hp1 : 1 < p) (h3 : lam * m < 3) (h0 : fM lam q m p = 0) :
    m ^ 3 * (1 - p) * (q - p * m ^ 2) / (q ^ 2 * (m ^ 2 - q) ^ 2) < 0 := by
  have h := crit_relation hq hm hD.ne h0
  have hd : 0 < q - m ^ 2 := sub_pos.mpr hD
  have h4 : 0 < q - p * m ^ 2 := by nlinarith
  have h1 : 0 < p - 1 := by linarith
  have h5 : m ^ 2 - q ≠ 0 := by linarith
  apply div_neg_of_neg_of_pos _ (by positivity)
  have : 0 < m ^ 3 * (p - 1) * (q - p * m ^ 2) := by positivity
  linarith

end LarsonPenston
