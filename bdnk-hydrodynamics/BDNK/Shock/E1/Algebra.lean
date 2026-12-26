import BDNK.Shock.E1.Defs

/-! # Algebraic facts on the reduced system for `e = 1` -/

noncomputable section
namespace BDNK.Shock.E1

variable {p m q V a : ℝ}

theorem isOpen_Om : IsOpen Om := by
  unfold Om
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd))

namespace Par

theorem q_mul (h : Par p m q) : q * (1 + 3 * p ^ 2) = 4 * p := by
  rw [h.q_eq, QQ]; field_simp

theorem m_pos (h : Par p m q) : 0 < m := by
  have h1 := h.p_gt; have h2 := h.pm
  by_contra hc
  nlinarith [mul_nonneg (show (0:ℝ) ≤ p by linarith) (show 0 ≤ -m by linarith)]

theorem m_lt (h : Par p m q) : m < 1 := by
  have h1 := h.p_gt; have h2 := h.pm; have h3 := h.m_pos
  nlinarith

theorem m_gt (h : Par p m q) : 1 < 3 * m ^ 2 := by
  have h1 := h.p_gt; have h2 := h.pm; have h3 := h.m_pos; have h4 := h.p_lt
  have : (3 * p * m) ^ 2 = 1 := by rw [h2]; norm_num
  nlinarith [mul_pos h3 h3]

theorem p_lt_m (h : Par p m q) : p < m := by
  have h1 := h.p_gt; have h3 := h.m_pos; have h4 := h.p_lt; have h5 := h.m_gt
  nlinarith

theorem q_mul_m (h : Par p m q) : q * (1 + 3 * m ^ 2) = 4 * m := by
  have h1 := h.q_mul; have h2 := h.pm; have hp := h.p_gt
  have hp2 : p ^ 2 ≠ 0 := by positivity
  apply mul_left_cancel₀ (show 3 * p ^ 2 ≠ 0 by positivity)
  linear_combination h1 + (3 * q * p * m + q - 4 * p) * h2

/-- The sign of `Q(V) - q`. -/
theorem q_identity (h : Par p m q) (V : ℝ) :
    (4 * V - q * (1 + 3 * V ^ 2)) * (1 + 3 * p ^ 2) = 12 * p * (V - p) * (m - V) := by
  have h1 := h.q_mul; have h2 := h.pm
  linear_combination (-(1 + 3 * V ^ 2)) * h1 + (-4 * V + 4 * p) * h2

theorem q_lt (h : Par p m q) (h1 : p < V) (h2 : V < m) : q * (1 + 3 * V ^ 2) < 4 * V := by
  have h3 := h.q_identity V; have hp := h.p_gt
  have : 0 < 12 * p * (V - p) * (m - V) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [← h3] at this
  have := pos_of_mul_pos_left this (by positivity)
  linarith

theorem q_gt_of_lt (h : Par p m q) (h1 : V < p) : 4 * V < q * (1 + 3 * V ^ 2) := by
  have h3 := h.q_identity V; have hp := h.p_gt; have := h.p_lt_m
  have : 0 < 12 * p * (p - V) * (m - V) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h4 : 0 < (q * (1 + 3 * V ^ 2) - 4 * V) * (1 + 3 * p ^ 2) := by linarith
  have := pos_of_mul_pos_left h4 (by positivity)
  linarith

theorem q_gt_of_gt (h : Par p m q) (h1 : m < V) : 4 * V < q * (1 + 3 * V ^ 2) := by
  have h3 := h.q_identity V; have hp := h.p_gt; have := h.p_lt_m
  have : 0 < 12 * p * (V - p) * (V - m) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h4 : 0 < (q * (1 + 3 * V ^ 2) - 4 * V) * (1 + 3 * p ^ 2) := by linarith
  have := pos_of_mul_pos_left h4 (by positivity)
  linarith

theorem one_lt_q (h : Par p m q) : 1 < q := by
  have h1 := h.q_mul; have hp := h.p_gt; have := h.p_lt
  have h2 : p < 1 := by nlinarith
  have h3 : 0 < (q - 1) * (1 + 3 * p ^ 2) := by nlinarith
  have := pos_of_mul_pos_left h3 (by positivity)
  linarith

theorem q_sq_lt (h : Par p m q) : 3 * q ^ 2 < 4 := by
  have h1 := h.q_mul; have hp := h.p_gt; have h2 := h.p_lt
  have h3 : 0 < (4 - 3 * q ^ 2) * (1 + 3 * p ^ 2) ^ 2 := by
    have : (4 - 3 * q ^ 2) * (1 + 3 * p ^ 2) ^ 2 = 4 * (1 - 3 * p ^ 2) ^ 2 := by
      linear_combination (-3 * (q * (1 + 3 * p ^ 2) + 4 * p)) * h1
    rw [this]
    have : 0 < 1 - 3 * p ^ 2 := by linarith
    positivity
  have := pos_of_mul_pos_left h3 (by positivity)
  linarith

/-- `M < 0` on the line `3V² = 1`. -/
theorem MM_neg_mid (h : Par p m q) (_hV : 0 < V) (h1 : 3 * V ^ 2 = 1) : MM q V a < 0 := by
  have h2 := h.q_sq_lt; have h3 := h.one_lt_q
  have h4 : q * V < 2 / 3 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow]; nlinarith
  unfold MM
  have : V ^ 2 = 1 / 3 := by linarith
  rw [this]; nlinarith

end Par

theorem MN_identity (q V a : ℝ) : (1 - 3 * V ^ 2) * NN q V a + (2 - 3 * V ^ 2) * MM q V a
    = 9 * V * (1 - V ^ 2) * (q * (1 + 3 * V ^ 2) - 4 * V) := by
  unfold MM NN; ring

/-- Where `M = 0`, the derivative of `M` in the direction of the field, which is
`(1-3V²) · dir₂`, is negative for `p < V < m`. -/
theorem Mdot_neg (h : Par p m q) (h1 : p < V) (h2 : V < m) (ha : 0 < a) (hM : MM q V a = 0) :
    (1 - 3 * V ^ 2) * (dir q (V, a)).2 < 0 := by
  have h3 := h.q_lt h1 h2; have h4 := MN_identity q V a
  have hp := h.p_gt; have hm := h.m_lt
  have hs : 0 < 1 - V ^ 2 := by nlinarith
  have hV : 0 < V := by linarith
  rw [hM, mul_zero, add_zero] at h4
  have : (1 - 3 * V ^ 2) * (dir q (V, a)).2
      = 4 * V * a / (1 - V ^ 2) * ((1 - 3 * V ^ 2) * NN q V a) := by simp only [dir]; ring
  rw [this, h4]
  refine mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) (by linarith))

theorem Mdot_pos (h : Par p m q) (h1 : m < V) (h2 : V < 1) (ha : 0 < a) (hM : MM q V a = 0) :
    0 < (1 - 3 * V ^ 2) * (dir q (V, a)).2 := by
  have h3 := h.q_gt_of_gt h1; have h4 := MN_identity q V a
  have hm := h.m_pos
  have hs : 0 < 1 - V ^ 2 := by nlinarith
  have hV : 0 < V := by linarith
  rw [hM, mul_zero, add_zero] at h4
  have : (1 - 3 * V ^ 2) * (dir q (V, a)).2
      = 4 * V * a / (1 - V ^ 2) * ((1 - 3 * V ^ 2) * NN q V a) := by simp only [dir]; ring
  rw [this, h4]
  exact mul_pos (by positivity) (mul_pos (by positivity) (by linarith))

/-- `M = 0` and `N = 0` in the physical region only at the two states. -/
theorem rest_of_zero (h : Par p m q) (hV : 0 < V) (hV1 : V < 1) (hM : MM q V a = 0)
    (hN : NN q V a = 0) : (V = p ∧ a = rst p) ∨ (V = m ∧ a = rst m) := by
  have h4 := MN_identity q V a
  rw [hM, hN, mul_zero, mul_zero, add_zero] at h4
  have hs : 0 < 1 - V ^ 2 := by nlinarith
  have h5 : q * (1 + 3 * V ^ 2) - 4 * V = 0 :=
    (mul_eq_zero.1 h4.symm).resolve_left (by positivity)
  have h6 := h.q_identity V
  have hp := h.p_gt
  have h7 : 12 * p * (V - p) * (m - V) = 0 := by rw [← h6]; linear_combination (-(1 + 3 * p ^ 2)) * h5
  have ha : a = rst V := by
    unfold rst; rw [eq_div_iff (by positivity)]
    unfold MM at hM; unfold NN at hN
    linear_combination (-(1 + 3 * V ^ 2)) * (hM + hN) + 9 * V ^ 3 * h5
  rcases mul_eq_zero.1 h7 with h8 | h8
  · left
    have : V = p := by
      have := (mul_eq_zero.1 h8).resolve_left (by positivity); linarith
    exact ⟨this, this ▸ ha⟩
  · right
    have : V = m := by linarith
    exact ⟨this, this ▸ ha⟩

theorem MM_rest_p (h : Par p m q) : MM q p (rst p) = 0 ∧ NN q p (rst p) = 0 := by
  have h1 := h.q_mul
  have hq : q = 4 * p / (1 + 3 * p ^ 2) := h.q_eq
  constructor
  · unfold MM rst; rw [hq]; field_simp; ring
  · unfold NN rst; rw [hq]; field_simp; ring

theorem MM_rest_m (h : Par p m q) : MM q m (rst m) = 0 ∧ NN q m (rst m) = 0 := by
  have hq : q = 4 * m / (1 + 3 * m ^ 2) := by rw [eq_div_iff (by positivity)]; exact h.q_mul_m
  constructor
  · unfold MM rst; rw [hq]; field_simp; ring
  · unfold NN rst; rw [hq]; field_simp; ring

/-- Upper barrier `a < 3 - 3qV`: the derivative of `a - (3 - 3qV)` on the barrier. -/
theorem upper_barrier (h : Par p m q) (hV : 0 < V) (hV1 : V < 1) (ha : a = 3 - 3 * q * V)
    (hM : MM q V a < 0) : (dir q (V, a)).2 + 3 * q * (dir q (V, a)).1 < 0 := by
  have hs : 0 < 1 - V ^ 2 := by nlinarith
  have hq := h.one_lt_q
  have : (dir q (V, a)).2 + 3 * q * (dir q (V, a)).1
      = MM q V a * ((3 * q * (1 + V ^ 2) - 6 * V) / (1 - V ^ 2)) := by
    simp only [dir]; rw [ha]; unfold MM NN; field_simp; ring
  rw [this]
  exact mul_neg_of_neg_of_pos hM (div_pos (by nlinarith [sq_nonneg (V - 1)]) hs)

/-- `a = (1-V²)(V+2)/(4V)` is a lower barrier: the derivative of `4Va - (1-V²)(V+2)` on it. -/
theorem lower_barrier (h : Par p m q) (h1 : p ≤ V) (h2 : V < m)
    (ha : 4 * V * a = (1 - V ^ 2) * (V + 2)) :
    0 < 4 * a * (dir q (V, a)).1 + 4 * V * (dir q (V, a)).2
      - (dir q (V, a)).1 * (1 - 4 * V - 3 * V ^ 2) := by
  have hp := h.p_gt; have hm := h.m_lt; have hq := h.one_lt_q
  have hV : 1 / 3 < V := by linarith
  have hV0 : 0 < V := by linarith
  have hs : 0 < 1 - V ^ 2 := by nlinarith
  have hV1 : 0 < 1 - V := by linarith
  have hQ : q * (1 + 3 * V ^ 2) ≤ 4 * V := by
    rcases eq_or_lt_of_le h1 with h3 | h3
    · rw [← h3, h.q_mul]
    · exact (h.q_lt h3 h2).le
  have ha' : a = (1 - V ^ 2) * (V + 2) / (4 * V) := by field_simp; linarith
  let X : ℝ → ℝ := fun q => 4 * a * (dir q (V, a)).1 + 4 * V * (dir q (V, a)).2
      - (dir q (V, a)).1 * (1 - 4 * V - 3 * V ^ 2)
  have x1 : X 1 = (1 - V ^ 2) * (1 - V)
      * (-3 * V ^ 5 + 18 * V ^ 4 + 3 * V ^ 3 + 7 * V ^ 2 - 9 * V + 2) / (2 * V ^ 2) := by
    simp only [X, dir]; rw [ha']; unfold MM NN; field_simp; ring
  have xQ : X (4 * V / (1 + 3 * V ^ 2)) = (1 - V ^ 2) * ((1 - V) ^ 2 * (1 + V)
      * (3 * V ^ 2 + 9 * V - 2) * (3 * V ^ 3 + 9 * V ^ 2 - 1)) / (2 * V ^ 2 * (1 + 3 * V ^ 2)) := by
    simp only [X, dir]; rw [ha']; unfold MM NN; field_simp; ring
  have hR : 0 < -3 * V ^ 5 + 18 * V ^ 4 + 3 * V ^ 3 + 7 * V ^ 2 - 9 * V + 2 := by
    have e1 : -3 * V ^ 5 + 18 * V ^ 4 + 3 * V ^ 3 + 7 * V ^ 2 - 9 * V + 2
        = 3 * V ^ 4 * (1 - V) + 15 * V ^ 4 + 3 * V ^ 3 + 7 * V ^ 2 - 9 * V + 2 := by ring
    have e2 : 0 < 15 * V ^ 4 + 3 * V ^ 3 + 7 * V ^ 2 - 9 * V + 2 := by
      nlinarith [sq_nonneg (V ^ 2 - 1 / 5), sq_nonneg (V - 9 / 20), sq_nonneg (V ^ 2 - V / 2),
        mul_pos hV0 (pow_pos hV0 2), mul_nonneg hV0.le (sq_nonneg (V - 9 / 20))]
    have e3 : 0 < 3 * V ^ 4 * (1 - V) := by positivity
    rw [e1]; linarith
  have h3 : 0 < X 1 := by rw [x1]; positivity
  have h4 : 0 < X (4 * V / (1 + 3 * V ^ 2)) := by
    have f1 : 0 < 3 * V ^ 2 + 9 * V - 2 := by nlinarith
    have f2 : 0 < 3 * V ^ 3 + 9 * V ^ 2 - 1 := by nlinarith [pow_pos hV0 3]
    rw [xQ]; positivity
  have hQ' : q ≤ 4 * V / (1 + 3 * V ^ 2) := by rw [le_div_iff₀ (by positivity)]; exact hQ
  have haff : ∀ s t r : ℝ, (t - s) * X r = (t - r) * X s + (r - s) * X t := by
    intro s t r; simp only [X, dir, MM, NN]; ring
  have h5 := haff 1 (4 * V / (1 + 3 * V ^ 2)) q
  have h6 : 0 < (4 * V / (1 + 3 * V ^ 2) - 1) * X q := by
    rw [h5]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h3.le) (mul_pos (by linarith) h4)
  exact pos_of_mul_pos_right h6 (by linarith)

/-- At the upstream state both barriers hold strictly or with equality. -/
theorem rest_m_barrier (h : Par p m q) :
    rst m = 3 - 3 * q * m ∧ (1 - m ^ 2) * (m + 2) < 4 * m * rst m := by
  have hq : q = 4 * m / (1 + 3 * m ^ 2) := by rw [eq_div_iff (by positivity)]; exact h.q_mul_m
  have h1 := h.m_lt; have h2 := h.m_gt; have h0 := h.m_pos
  have hs : 0 < 1 - m ^ 2 := by nlinarith
  constructor
  · unfold rst; rw [hq]; field_simp; ring
  · have : 4 * m * rst m - (1 - m ^ 2) * (m + 2)
        = (1 - m ^ 2) * ((1 - m) * (3 * m ^ 2 + 9 * m - 2)) / (1 + 3 * m ^ 2) := by
      unfold rst; field_simp; ring
    have h3 : 0 < 4 * m * rst m - (1 - m ^ 2) * (m + 2) := by
      rw [this]
      have f1 : 0 < 3 * m ^ 2 + 9 * m - 2 := by nlinarith
      have f2 : 0 < 1 - m := by linarith
      positivity
    linarith

/-- The funnel is not empty: for `p < V < m` the curve `M = 0` and the upper barrier are ordered. -/
theorem MM_upper_neg (h : Par p m q) (h1 : p < V) (h2 : V < m) : MM q V (3 - 3 * q * V) < 0 := by
  have h3 := h.q_lt h1 h2; have hp := h.p_gt
  have : MM q V (3 - 3 * q * V) = 6 * V * (q * (1 + 3 * V ^ 2) - 4 * V) := by unfold MM; ring
  rw [this]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-! ### The Lyapunov function -/

theorem QQ_sub_sign (h : Par p m q) :
    (0 < V → V < p → GG q V < 0) ∧ (p < V → 3 * V ^ 2 < 1 → 0 < GG q V) := by
  have hp := h.p_gt; have hm := h.m_gt; have hm0 := h.m_pos; have hpl := h.p_lt
  constructor
  · intro h0 h1
    have h2 := h.q_gt_of_lt h1
    have h3 : 0 < 1 - 3 * V ^ 2 := by nlinarith
    have h4 : 0 < 1 - V ^ 2 := by nlinarith
    have : QQ V < q := by unfold QQ; rw [div_lt_iff₀ (by positivity)]; exact h2
    unfold GG
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)
  · intro h1 h3
    have h2 := h.q_lt h1 (by nlinarith)
    have h3 : 0 < 1 - 3 * V ^ 2 := by linarith
    have h4 : 0 < 1 - V ^ 2 := by nlinarith
    have h0 : 0 < V := by linarith
    have : 0 < QQ V - q := by
      have : q < QQ V := by unfold QQ; rw [lt_div_iff₀ (by positivity)]; exact h2
      linarith
    unfold GG; positivity

theorem GG_p (h : Par p m q) : GG q p = 0 := by unfold GG; rw [h.q_eq]; simp

/-- `F(V) - F(p)` has the sign of `V - p`. -/
theorem FF_sub (h : Par p m q) (hV : 0 < V) (hV1 : 3 * V ^ 2 < 1) :
    ∃ H > 0, FF q V - FF q p = (V - p) * H := by
  have hp := h.p_gt; have hpl := h.p_lt
  have hp0 : 0 < p := by linarith
  have d1 : 0 < 1 - 3 * V ^ 2 := by linarith
  have d2 : 0 < 1 - V ^ 2 := by nlinarith
  have d3 : 0 < 1 - 3 * p ^ 2 := by linarith
  have d4 : 0 < 1 - p ^ 2 := by nlinarith
  set t : ℝ := √3 with ht
  have ht2 : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by norm_num)
  set X := t * V with hX
  set r := t * p with hr
  have hX0 : 0 < X := by positivity
  have hr0 : 0 < r := by positivity
  have hX1 : X < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num); rw [hX, mul_pow, ht2]; linarith
  have hr1 : r < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num); rw [hr, mul_pow, ht2]; linarith
  have hH : 0 < X^5 + X^4*r + X^3*r^2 + 5*X^2*r^3 - 5*X^3 - 9*X^2*r - 9*X*r^2 + 3*r^3 + 12*X := by
    have e : X^5 + X^4*r + X^3*r^2 + 5*X^2*r^3 - 5*X^3 - 9*X^2*r - 9*X*r^2 + 3*r^3 + 12*X
        = (1 - X) * (3*r^3) + X * (8*(1-r)^2*(1+r))
          + X * (1 - X) * (4 + 4*X + 8*r - X^3 - X^2*r - X^2 - X*r^2 - X*r - 5*r^3 - r^2) := by ring
    have h1 : X^2 ≤ X := by nlinarith
    have h2 : r^2 ≤ r := by nlinarith
    have h3 : X^3 ≤ X := by nlinarith
    have h4 : r^3 ≤ r := by nlinarith
    have h5 : X^2*r ≤ r := by nlinarith
    have h6 : X*r^2 ≤ X := by nlinarith
    have h7 : X*r ≤ r := by nlinarith
    have e2 : 0 ≤ 4 + 4*X + 8*r - X^3 - X^2*r - X^2 - X*r^2 - X*r - 5*r^3 - r^2 := by linarith
    have : 0 < 1 - X := by linarith
    have : 0 < 1 - r := by linarith
    rw [e]; positivity
  have hK : t * (X^5 + X^4*r + X^3*r^2 + 5*X^2*r^3 - 5*X^3 - 9*X^2*r - 9*X*r^2 + 3*r^3 + 12*X)
      = 27*V^5 + 27*V^4*p + 27*V^3*p^2 - 45*V^3 + 135*V^2*p^3 - 81*V^2*p - 81*V*p^2 + 36*V
        + 27*p^3 := by
    have t4 : t ^ 4 = 9 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; norm_num
    have t6 : t ^ 6 = 27 := by rw [show t ^ 6 = (t ^ 2) ^ 3 by ring, ht2]; norm_num
    rw [hX, hr]
    linear_combination (V^5 + V^4*p + V^3*p^2 + 5*V^2*p^3) * t6
      + (-5*V^3 - 9*V^2*p - 9*V*p^2 + 3*p^3) * t4 + 12*V * ht2
  have hK0 : 0 < 27*V^5 + 27*V^4*p + 27*V^3*p^2 - 45*V^3 + 135*V^2*p^3 - 81*V^2*p - 81*V*p^2
      + 36*V + 27*p^3 := by rw [← hK]; exact mul_pos ht0 hH
  refine ⟨(27*V^5 + 27*V^4*p + 27*V^3*p^2 - 45*V^3 + 135*V^2*p^3 - 81*V^2*p - 81*V*p^2 + 36*V
      + 27*p^3) / (LL V * (1 - 3*p^2) * (1 + 3*p^2)), ?_, ?_⟩
  · unfold LL; positivity
  · have hq : q = 4 * p / (1 + 3 * p ^ 2) := h.q_eq
    unfold FF LL; rw [hq]; field_simp; ring

/-- The value `Z = F(p)` at the downstream state. -/
theorem ZZ_rest_p (h : Par p m q) : ZZ (p, rst p) = FF q p := by
  have hpl := h.p_lt; have hp := h.p_gt
  have d3 : 0 < 1 - 3 * p ^ 2 := by linarith
  have d4 : 0 < 1 - p ^ 2 := by nlinarith
  have hq : q = 4 * p / (1 + 3 * p ^ 2) := h.q_eq
  unfold ZZ FF LL rst; rw [hq]; field_simp; ring

/-- The `V`-equation in the variable `Z`. -/
theorem MM_eq_ZZ (_hV : 0 < V) (hV1 : 3 * V ^ 2 < 1) :
    MM q V a = LL V * (ZZ (V, a) - FF q V) := by
  have d1 : 0 < 1 - 3 * V ^ 2 := by linarith
  have d2 : 0 < 1 - V ^ 2 := by nlinarith
  unfold MM ZZ FF LL; field_simp; ring

/-- The `Z`-equation: the partial derivatives of `Z` applied to the field. -/
theorem ZZ_dot (hV : 0 < V) (hV1 : 3 * V ^ 2 < 1) :
    (dir q (V, a)).2 / ((1 - V ^ 2) * (1 - 3 * V ^ 2))
      + a * (2 * V * (4 - 6 * V ^ 2)) / ((1 - V ^ 2) * (1 - 3 * V ^ 2)) ^ 2 * (dir q (V, a)).1
      = -(LL V * GG q V * ZZ (V, a)) := by
  have d1 : 0 < 1 - 3 * V ^ 2 := by linarith
  have d2 : 0 < 1 - V ^ 2 := by nlinarith
  simp only [dir]
  unfold MM NN ZZ GG LL QQ; field_simp; ring

/-- The lower barrier at `V = p` gives `Z > 21/8`. -/
theorem ZZ_at_p (h : Par p m q) (ha : (1 - p ^ 2) * (p + 2) ≤ 4 * p * a) :
    21 / 8 < ZZ (p, a) := by
  have hpl := h.p_lt; have hp := h.p_gt
  have d3 : 0 < 1 - 3 * p ^ 2 := by linarith
  have d4 : 0 < 1 - p ^ 2 := by nlinarith
  unfold ZZ; simp only
  rw [lt_div_iff₀ (by positivity)]
  have h1 : 21 * p * (1 - 3 * p ^ 2) < 2 * (p + 2) := by nlinarith [mul_pos (show 0 < p by linarith) (show 0 < p - 1/3 by linarith)]
  have h2 : (1 - p ^ 2) * (21 * p * (1 - 3 * p ^ 2)) < (1 - p ^ 2) * (2 * (p + 2)) :=
    mul_lt_mul_of_pos_left h1 d4
  have h3 : 0 < p := by linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8 * p by linarith)
  linarith

theorem FF_quarter (h : Par p m q) : FF q (1 / 4) < 21 / 8 := by
  have := h.one_lt_q
  unfold FF LL; rw [div_lt_iff₀ (by norm_num)]; norm_num; linarith

/-! ### Uniqueness -/

/-- In the funnel the slope `c'/V'` is monotone in the energy density. -/
theorem slope_mono {a₁ a₂ U : ℝ} (hV : 1 < 3 * V ^ 2)
    (hB : 0 ≤ 9 * q * V * (1 + V ^ 2) - 3 * (1 + 5 * V ^ 2)) (h1 : MM q V a₁ < 0)
    (h12 : a₁ ≤ a₂) (h2 : a₂ ≤ U) :
    a₁ * (U - a₁) / MM q V a₁ ≤ a₂ * (U - a₂) / MM q V a₂ := by
  set B := 9 * q * V * (1 + V ^ 2) - 3 * (1 + 5 * V ^ 2) with hBd
  have e : ∀ a, MM q V a = B - a * (3 * V ^ 2 - 1) := by intro a; unfold MM; rw [hBd]; ring
  have hk : 0 < 3 * V ^ 2 - 1 := by linarith
  have h3 : MM q V a₂ < 0 := by rw [e] at h1 ⊢; nlinarith
  rw [e] at h1 h3
  rw [e, e, ← neg_div_neg_eq, ← neg_div_neg_eq (a₂ * (U - a₂)),
    div_le_div_iff₀ (by linarith) (by linarith)]
  have key : a₂ * (U - a₂) * (B - a₁ * (3 * V ^ 2 - 1)) - a₁ * (U - a₁) * (B - a₂ * (3 * V ^ 2 - 1))
      = (a₂ - a₁) * (B * (U - a₁ - a₂) + a₁ * a₂ * (3 * V ^ 2 - 1)) := by ring
  have key2 : (3 * V ^ 2 - 1) * (B * (U - a₁ - a₂) + a₁ * a₂ * (3 * V ^ 2 - 1))
      = (a₁ * (3 * V ^ 2 - 1) - B) * (a₂ * (3 * V ^ 2 - 1) - B) + B * (U * (3 * V ^ 2 - 1) - B) := by
    ring
  have h4 : 0 ≤ B * (U - a₁ - a₂) + a₁ * a₂ * (3 * V ^ 2 - 1) := by
    refine nonneg_of_mul_nonneg_right (a := 3 * V ^ 2 - 1) ?_ hk
    rw [key2]
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hB (by nlinarith))
  have := mul_nonneg (sub_nonneg.2 h12) h4
  linarith

/-- The hypothesis `hB` of `slope_mono` holds strictly at the upstream state. -/
theorem B_pos_m (h : Par p m q) : 0 < 9 * q * m * (1 + m ^ 2) - 3 * (1 + 5 * m ^ 2) := by
  have hq : q = 4 * m / (1 + 3 * m ^ 2) := by rw [eq_div_iff (by positivity)]; exact h.q_mul_m
  have h1 := h.m_lt; have h2 := h.m_gt; have h0 := h.m_pos
  have : 9 * q * m * (1 + m ^ 2) - 3 * (1 + 5 * m ^ 2)
      = 3 * (1 - m ^ 2) * (3 * m ^ 2 - 1) / (1 + 3 * m ^ 2) := by rw [hq]; field_simp; ring
  rw [this]
  have : 0 < 1 - m ^ 2 := by nlinarith
  have : 0 < 3 * m ^ 2 - 1 := by linarith
  positivity

/-- The line `c = c(P₋)` lies below the upper barrier for `V < m`. -/
theorem upstream_line (h : Par p m q) (hV : 0 < V) (h1 : V < m) :
    3 / (1 + 3 * m ^ 2) * (1 - V ^ 2) < 3 - 3 * q * V := by
  have hq : q = 4 * m / (1 + 3 * m ^ 2) := by rw [eq_div_iff (by positivity)]; exact h.q_mul_m
  have h0 := h.m_pos
  have : 3 - 3 * q * V - 3 / (1 + 3 * m ^ 2) * (1 - V ^ 2)
      = 3 * ((m - V) * (3 * m - V)) / (1 + 3 * m ^ 2) := by rw [hq]; field_simp; ring
  have h2 : 0 < 3 * ((m - V) * (3 * m - V)) / (1 + 3 * m ^ 2) := by
    have : 0 < m - V := by linarith
    have : 0 < 3 * m - V := by linarith
    positivity
  linarith

/-- `c = a/(1-V²)` satisfies `c' = 6 V c (3 - 3qV - a)`. -/
theorem cdot (hV : V ^ 2 < 1) : (dir q (V, a)).2 / (1 - V ^ 2)
    + a * (2 * V) / (1 - V ^ 2) ^ 2 * (dir q (V, a)).1
      = 6 * V * (a / (1 - V ^ 2)) * (3 - 3 * q * V - a) := by
  have : 0 < 1 - V ^ 2 := by linarith
  simp only [dir]; unfold MM NN; field_simp; ring

end BDNK.Shock.E1
