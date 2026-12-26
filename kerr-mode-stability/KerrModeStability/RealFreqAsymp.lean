import KerrModeStability.Core

/-!
# Real frequencies: decay at infinity

Input for the real-frequency case (`s = 0`).  If `z v f` converges at infinity (outgoing condition)
then the combination `X = (z-d) f' + (1 - d/z - 2iK/z) f`, which satisfies
`d/dz ((z-d) v f) = v (X + (d/z) f)`, is `O(z⁻²)`.  This makes the integrations by parts in
Whiting's transform absolutely convergent on the real frequency axis.
-/

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

/-- A function whose derivative is `O(z^{-n-2})` varies by `O(z^{-n-1})`. -/
lemma rf_incr {f f' : ℝ → ℂ} {a C : ℝ} (n : ℕ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hd : ∀ z, a < z → HasDerivAt f (f' z) z)
    (hb : ∀ z, a < z → ‖f' z‖ ≤ C / z ^ (n + 2)) {z t : ℝ} (hz : a < z) (hzt : z ≤ t) :
    ‖f t - f z‖ ≤ C / z ^ (n + 1) := by
  have hz0 : 0 < z := ha.trans_lt hz
  have hB : ∀ x, z ≤ x → HasDerivAt (fun x => C * ((z ^ (n + 1))⁻¹ - (x ^ (n + 1))⁻¹))
      (C * (((n + 1 : ℕ) : ℝ) * x ^ n / (x ^ (n + 1)) ^ 2)) x := by
    intro x hx
    have hx0 : 0 < x := hz0.trans_le hx
    refine ((((hasDerivAt_pow (n + 1) x).fun_inv (by positivity)).const_sub
      ((z ^ (n + 1))⁻¹)).const_mul C).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := z) (b := t)
    (f := fun x => f x - f z) (f' := f')
    (B := fun x => C * ((z ^ (n + 1))⁻¹ - (x ^ (n + 1))⁻¹))
    (B' := fun x => C * (((n + 1 : ℕ) : ℝ) * x ^ n / (x ^ (n + 1)) ^ 2))
    (fun x hx => ((hd x (hz.trans_le hx.1)).sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((hd x (hz.trans_le hx.1)).sub_const _).hasDerivWithinAt)
    (by simp) (fun x hx => (hB x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => (hB x hx.1).hasDerivWithinAt) (fun x hx => ?_) (right_mem_Icc.2 hzt)
  · refine key.trans ?_
    have h1 : 0 ≤ (t ^ (n + 1))⁻¹ := by have := hz0.trans_le hzt; positivity
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  · have hx0 : 0 < x := hz0.trans_le hx.1
    refine (hb x (hz.trans_le hx.1)).trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (x ^ (n + 1)) ^ 2 = x ^ n * x ^ (n + 2) := by ring
    rw [this, one_mul, mul_assoc]
    refine le_mul_of_one_le_left (by positivity) ?_
    push_cast
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- Integration from infinity. -/
lemma rf_decay {f f' : ℝ → ℂ} {a C : ℝ} (n : ℕ) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hd : ∀ z, a < z → HasDerivAt f (f' z) z)
    (hb : ∀ z, a < z → ‖f' z‖ ≤ C / z ^ (n + 2)) (h0 : Tendsto f atTop (𝓝 0)) {z : ℝ}
    (hz : a < z) : ‖f z‖ ≤ C / z ^ (n + 1) := by
  have h1 : Tendsto (fun t => ‖f t - f z‖) atTop (𝓝 ‖0 - f z‖) := (h0.sub_const _).norm
  rw [zero_sub, norm_neg] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop z] with t ht
  exact rf_incr n ha hC hd hb hz ht

/-- If `T` converges and `T''` is bounded then `T' → 0`. -/
lemma rf_landau {T S S' : ℝ → ℂ} {a C : ℝ} {c : ℂ} (hC : 0 ≤ C)
    (hT : ∀ z, a < z → HasDerivAt T (S z) z) (hS : ∀ z, a < z → HasDerivAt S (S' z) z)
    (hb : ∀ z, a < z → ‖S' z‖ ≤ C) (hl : Tendsto T atTop (𝓝 c)) :
    Tendsto S atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set l : ℝ := ε / (4 * (C + 1)) with hldef
  have hl0 : 0 < l := by positivity
  have hCl : C * l ≤ ε / 4 := by
    rw [hldef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiff : Tendsto (fun z => T (z + l) - T z) atTop (𝓝 (c - c)) :=
    (hl.comp (tendsto_atTop_add_const_right _ l tendsto_id)).sub hl
  rw [sub_self, Metric.tendsto_atTop] at hdiff
  obtain ⟨N, hN⟩ := hdiff (l * (ε / 4)) (by positivity)
  refine ⟨max N (a + 1), fun z hz => ?_⟩
  have hzN := (le_max_left _ _).trans hz
  have hza : a < z := by have := (le_max_right _ _).trans hz; linarith
  have h1 := hN z hzN
  rw [dist_zero_right] at h1 ⊢
  have h2 : ∀ x ∈ Icc z (z + l), ‖S x - S z‖ ≤ C * l := by
    intro x hx
    have := (convex_Icc z (z + l)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := S)
      (fun x hx => (hS x (hza.trans_le hx.1)).hasDerivWithinAt)
      (fun x hx => hb x (hza.trans_le hx.1)) (left_mem_Icc.2 (by linarith)) hx
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Real.norm_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  have h3 := (convex_Icc z (z + l)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => T x - (x : ℂ) * S z) (f' := fun x => S x - S z)
    (fun x hx => by
      have := (hT x (hza.trans_le hx.1)).sub
        ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const (S z))
      exact (this.congr_deriv (by simp)).hasDerivWithinAt)
    h2 (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
  rw [show z + l - z = l by ring, Real.norm_of_nonneg hl0.le] at h3
  have h4 : (l : ℂ) * S z = (T (z + l) - T z) -
      ((T (z + l) - ((z + l : ℝ) : ℂ) * S z) - (T z - (z : ℂ) * S z)) := by push_cast; ring
  have h5 : l * ‖S z‖ ≤ ‖T (z + l) - T z‖ + C * l * l := by
    calc l * ‖S z‖ = ‖(l : ℂ) * S z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le]
      _ ≤ _ := by rw [h4]; exact (norm_sub_le _ _).trans (add_le_add le_rfl h3)
  have h6 : l * ‖S z‖ < l * (ε / 2) := by
    have := mul_le_mul_of_nonneg_right hCl hl0.le
    nlinarith
  have := lt_of_mul_lt_mul_left h6 hl0.le
  linarith

/-- The combination `X = (z-d) f' + (1 - d/z - 2iK/z) f`. -/
def rfX (d rm : ℝ) (ω κ : ℂ) (F : ℕ → ℝ → ℂ) (z : ℝ) : ℂ :=
  ((z : ℂ) - d) * F 1 z + (1 - (d : ℂ) / z - 2 * Complex.I * KK rm ω κ z / z) * F 0 z

variable {d rm : ℝ} {ω κ Lam : ℂ} {F : ℕ → ℝ → ℂ} {v : ℝ → ℂ}

lemma rf_ofReal (z : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt

lemma rf_ne {z : ℝ} (hd : 0 < d) (hz : d < z) : (z : ℂ) ≠ 0 ∧ (z : ℂ) - d ≠ 0 := by
  refine ⟨by exact_mod_cast (hd.trans hz).ne', ?_⟩
  rw [← Complex.ofReal_sub]; exact_mod_cast (sub_pos.2 hz).ne'

lemma rf_KK_deriv (z : ℝ) :
    HasDerivAt (fun x : ℝ => KK rm ω κ x) (ω * (2 * z + 2 * rm)) z := by
  unfold KK
  refine (((((rf_ofReal z).pow 2).add ((rf_ofReal z).const_mul (2 * (rm : ℂ)))).const_mul
    ω).add_const κ).congr_deriv ?_
  simp

/-- `X' = ((2 i ω r₋ + Λ)/z + (d + 2iκ)/z²) f`. -/
lemma rfX_deriv (hd : 0 < d) (hF : IsSol d rm ω κ Lam 0 F) {z : ℝ} (hz : d < z) :
    HasDerivAt (rfX d rm ω κ F)
      (((2 * Complex.I * ω * rm + Lam) * z + (d + 2 * Complex.I * κ)) / (z : ℂ) ^ 2 * F 0 z) z := by
  obtain ⟨h0, h1⟩ := rf_ne hd hz
  have hz' := rf_ofReal z
  have a1 := (hz'.sub_const (d : ℂ)).fun_mul (hF.deriv 1 z hz)
  have a2 := (((hasDerivAt_const z (d : ℂ)).fun_div hz' h0).const_sub 1).fun_sub
    (((rf_KK_deriv (rm := rm) (ω := ω) (κ := κ) z).const_mul (2 * Complex.I)).fun_div hz' h0)
  have a3 := a1.fun_add (a2.fun_mul (hF.deriv 0 z hz))
  refine a3.congr_deriv ?_
  have hode := hF.ode z hz
  simp only [Pz, Qz, Int.cast_zero] at hode
  have h2 : ((z : ℂ) - d) * F 2 z = -(((1 - 0) * (2 * (z : ℂ) - d) -
      2 * Complex.I * KK rm ω κ z) * F 1 z +
      (2 * Complex.I * (2 * 0 - 1) * ω * ((z : ℂ) + rm) - Lam - 0) * F 0 z) / z := by
    rw [eq_div_iff h0]; linear_combination hode
  simp only [Nat.reduceAdd, zero_add] at *
  rw [h2]
  unfold KK
  field_simp
  ring

/-- `(z v f)' = z v X / (z - d)`. -/
lemma rfT_deriv (hd : 0 < d) (hF : IsSol d rm ω κ Lam 0 F) (hv : ∀ z, d < z →
      HasDerivAt v (-(2 * Complex.I * KK rm ω κ z / ((z : ℂ) * ((z : ℂ) - d))) * v z) z)
    {z : ℝ} (hz : d < z) :
    HasDerivAt (fun z : ℝ => (z : ℂ) * (v z * F 0 z))
      ((z : ℂ) * v z / ((z : ℂ) - d) * rfX d rm ω κ F z) z := by
  obtain ⟨h0, h1⟩ := rf_ne hd hz
  refine ((rf_ofReal z).fun_mul ((hv z hz).fun_mul (hF.deriv 0 z hz))).congr_deriv ?_
  unfold rfX
  simp only [zero_add]
  field_simp
  ring

/-- `((z-d) v f)' = v (X + (d/z) f)`. -/
lemma rfU_deriv (hd : 0 < d) (hF : IsSol d rm ω κ Lam 0 F) (hv : ∀ z, d < z →
      HasDerivAt v (-(2 * Complex.I * KK rm ω κ z / ((z : ℂ) * ((z : ℂ) - d))) * v z) z)
    {z : ℝ} (hz : d < z) :
    HasDerivAt (fun z : ℝ => ((z : ℂ) - d) * (v z * F 0 z))
      (v z * (rfX d rm ω κ F z + d / z * F 0 z)) z := by
  obtain ⟨h0, h1⟩ := rf_ne hd hz
  refine (((rf_ofReal z).sub_const (d : ℂ)).fun_mul
    ((hv z hz).fun_mul (hF.deriv 0 z hz))).congr_deriv ?_
  unfold rfX
  simp only [zero_add]
  field_simp
  ring

lemma rf_KK_bound (hrm : 0 ≤ rm) {z : ℝ} (hz : 1 ≤ z) :
    ‖KK rm ω κ z‖ ≤ (‖ω‖ * (1 + 2 * rm) + ‖κ‖) * z ^ 2 := by
  have h0 : 0 ≤ z := by linarith
  have h1 : (z : ℂ) ^ 2 + 2 * (rm : ℂ) * z = ((z ^ 2 + 2 * rm * z : ℝ) : ℂ) := by push_cast; ring
  unfold KK
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), add_mul]
  refine add_le_add ?_ (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
  rw [mul_assoc ‖ω‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg hrm h0) (sub_nonneg.2 hz)]

/-- Norm of `p/z + q/z²` for `z ≥ 1`. -/
lemma rf_norm_quot (p q : ℂ) {z : ℝ} (hz : 1 ≤ z) :
    ‖(p * z + q) / (z : ℂ) ^ 2‖ ≤ (‖p‖ + ‖q‖) / z := by
  have h0 : 0 < z := by linarith
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le,
    div_le_div_iff₀ (by positivity) h0]
  have : ‖p * z + q‖ ≤ (‖p‖ + ‖q‖) * z := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (norm_nonneg _) hz)
  nlinarith

/-- Decay near infinity. -/
theorem rf_decay_infinity (hd : 0 < d) (hrm : 0 ≤ rm) (hω : ω ≠ 0)
    (hF : IsSol d rm ω κ Lam 0 F) (hv : ∀ z, d < z →
      HasDerivAt v (-(2 * Complex.I * KK rm ω κ z / ((z : ℂ) * ((z : ℂ) - d))) * v z) z)
    (hv1 : ∀ z, d < z → ‖v z‖ = 1) {c : ℂ}
    (hT : Tendsto (fun z : ℝ => (z : ℂ) * (v z * F 0 z)) atTop (𝓝 c)) :
    ∃ C a : ℝ, 0 ≤ C ∧ d < a ∧ ∀ z, a < z →
      ‖F 0 z‖ ≤ C / z ∧ ‖rfX d rm ω κ F z‖ ≤ C / z ^ 2 := by
  -- bound for `f`
  obtain ⟨a1, ha1⟩ := eventually_atTop.1
    ((hT.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))))
  set C0 := ‖c‖ + 1 with hC0def
  have hC0 : 0 ≤ C0 := by positivity
  set a := max a1 (max 1 (2 * d)) with hadef
  have haa1 : a1 ≤ a := le_max_left _ _
  have ha1' : 1 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have ha2 : 2 * d ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have hda : d < a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hF0 : ∀ z, a < z → ‖F 0 z‖ ≤ C0 / z := by
    intro z hz
    have hz0 : 0 < z := by linarith
    have := (ha1 z (haa1.trans hz.le)).le
    rw [norm_mul, norm_mul, hv1 z (hda.trans hz), one_mul, Complex.norm_real,
      Real.norm_of_nonneg hz0.le] at this
    rw [le_div_iff₀ hz0]; linarith
  -- `X' = O(z⁻²)`
  set p := 2 * Complex.I * ω * rm + Lam with hp
  set q := (d : ℂ) + 2 * Complex.I * κ with hq
  set A := (‖p‖ + ‖q‖) * C0 with hA
  have hA0 : 0 ≤ A := by positivity
  have hXd : ∀ z, a < z → HasDerivAt (rfX d rm ω κ F) ((p * z + q) / (z : ℂ) ^ 2 * F 0 z) z :=
    fun z hz => rfX_deriv hd hF (hda.trans hz)
  have hXb : ∀ z, a < z → ‖(p * z + q) / (z : ℂ) ^ 2 * F 0 z‖ ≤ A / z ^ (0 + 2) := by
    intro z hz
    have hz0 : 0 < z := by linarith
    rw [norm_mul]
    refine (mul_le_mul (rf_norm_quot p q (by linarith)) (hF0 z hz) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    rw [hA]; field_simp; ring
  -- `X` is bounded
  set b := a + 1 with hb
  have hXbdd : ∀ z, b < z → ‖rfX d rm ω κ F z‖ ≤ ‖rfX d rm ω κ F b‖ + A := by
    intro z hz
    have h1 := rf_incr 0 ha0 hA0 hXd hXb (z := b) (t := z) (by linarith) hz.le
    have h2 : A / b ^ (0 + 1) ≤ A := by
      rw [zero_add, pow_one]; exact div_le_self hA0 (by linarith)
    have h3 := norm_sub_norm_le (rfX d rm ω κ F z) (rfX d rm ω κ F b)
    linarith
  set B := ‖rfX d rm ω κ F b‖ + A with hB
  have hB0 : 0 ≤ B := by positivity
  -- `(zvf)'' ` is bounded, hence `(zvf)' → 0`
  set k := ‖ω‖ * (1 + 2 * rm) + ‖κ‖ with hk
  have hk0 : 0 ≤ k := by positivity
  have hSlim : Tendsto (fun z : ℝ => (z : ℂ) * v z / ((z : ℂ) - d) * rfX d rm ω κ F z) atTop
      (𝓝 0) := by
    refine rf_landau (T := fun z : ℝ => (z : ℂ) * (v z * F 0 z)) (a := b)
      (C := (4 + 8 * k + 4) * B + 2 * A)
      (S' := fun z : ℝ => (v z / ((z : ℂ) - d)
          - 2 * Complex.I * KK rm ω κ z / ((z : ℂ) - d) ^ 2 * v z
          - (z : ℂ) * v z / ((z : ℂ) - d) ^ 2) * rfX d rm ω κ F z +
          (z : ℂ) * v z / ((z : ℂ) - d) * ((p * z + q) / (z : ℂ) ^ 2 * F 0 z))
      (by positivity) (fun z hz => rfT_deriv hd hF hv (by linarith)) (fun z hz => ?_)
      (fun z hz => ?_) hT
    · have hzd : d < z := by linarith
      obtain ⟨h0, h1⟩ := rf_ne hd hzd
      refine ((((rf_ofReal z).fun_mul (hv z hzd)).fun_div ((rf_ofReal z).sub_const (d : ℂ))
        h1).fun_mul (hXd z (by linarith))).congr_deriv ?_
      field_simp
      ring
    · have hzd : d < z := by linarith
      have hz0 : 0 < z := by linarith
      have hz1 : 1 ≤ z := by linarith
      have n1 : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]
      have n2 : ‖(z : ℂ) - d‖ = z - d := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have n3 : z / 2 ≤ z - d := by linarith
      have n4 : 0 < z - d := by linarith
      have n5 : 1 / (z - d) ≤ 2 / z := by
        rw [div_le_div_iff₀ n4 hz0]; linarith
      have n6 : 1 / (z - d) ≤ 2 := n5.trans (div_le_self (by norm_num) hz1)
      have n7 : z / (z - d) ≤ 2 := by rw [div_le_iff₀ n4]; linarith
      have e0 : 0 ≤ 1 / (z - d) := by positivity
      have e1 : 0 ≤ z / (z - d) := by positivity
      have b1 : ‖v z / ((z : ℂ) - d)‖ ≤ 4 := by
        rw [norm_div, hv1 z hzd, n2]; linarith
      have b2 : ‖2 * Complex.I * KK rm ω κ z / ((z : ℂ) - d) ^ 2 * v z‖ ≤ 8 * k := by
        rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, hv1 z hzd, n2, Complex.norm_I,
          Complex.norm_ofNat, mul_one, mul_one]
        have h := rf_KK_bound (ω := ω) (κ := κ) hrm hz1
        calc 2 * ‖KK rm ω κ z‖ / (z - d) ^ 2 ≤ 2 * (k * z ^ 2) / (z - d) ^ 2 := by gcongr
          _ = 2 * k * (z / (z - d)) ^ 2 := by rw [div_pow]; ring
          _ ≤ 2 * k * 2 ^ 2 := by gcongr
          _ = 8 * k := by ring
      have b3 : ‖(z : ℂ) * v z / ((z : ℂ) - d) ^ 2‖ ≤ 4 := by
        rw [norm_div, norm_mul, norm_pow, hv1 z hzd, n1, n2, mul_one]
        calc z / (z - d) ^ 2 = z / (z - d) * (1 / (z - d)) := by field_simp
          _ ≤ 2 * 2 := by gcongr
          _ = 4 := by norm_num
      have b4 : ‖(z : ℂ) * v z / ((z : ℂ) - d)‖ ≤ 2 := by
        rw [norm_div, norm_mul, hv1 z hzd, n1, n2, mul_one]; exact n7
      have b5 : ‖(p * z + q) / (z : ℂ) ^ 2 * F 0 z‖ ≤ A :=
        (hXb z (by linarith)).trans (div_le_self hA0 (one_le_pow₀ hz1))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        refine mul_le_mul ?_ (hXbdd z hz) (norm_nonneg _) (by positivity)
        exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)
      · rw [norm_mul]
        exact mul_le_mul b4 b5 (norm_nonneg _) (by norm_num)
  have hXlim : Tendsto (rfX d rm ω κ F) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 hSlim)
    filter_upwards [eventually_gt_atTop b] with z hz
    have hzd : d < z := by linarith
    have hz0 : 0 < z := by linarith
    have n4 : 0 < z - d := by linarith
    rw [norm_mul, norm_div, norm_mul, hv1 z hzd, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hz0.le, Real.norm_of_nonneg n4.le]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [one_le_div n4]; linarith
  have hX1 : ∀ z, a < z → ‖rfX d rm ω κ F z‖ ≤ A / z := by
    intro z hz
    have := rf_decay 0 ha0 hA0 hXd hXb hXlim hz
    simpa using this
  -- second step
  set γ := p / (2 * Complex.I * ω) with hγ
  have hγω : γ * (2 * Complex.I * ω) = p := by
    rw [hγ]; field_simp
  set e1 := q + 2 * γ - 2 * rm * p with he1
  set e2 := -(3 * d * γ + 2 * Complex.I * γ * κ) with he2
  set E := (‖e1‖ + ‖e2‖) * C0 + ‖γ‖ * A with hE
  have hE0 : 0 ≤ E := by positivity
  have hYd : ∀ z, a < z → HasDerivAt
      (fun z : ℝ => rfX d rm ω κ F z - γ * (((z : ℂ) - d) / (z : ℂ) ^ 2 * F 0 z))
      ((e1 * z + e2) / (z : ℂ) ^ 2 * (F 0 z / z) - γ * rfX d rm ω κ F z / (z : ℂ) ^ 2) z := by
    intro z hz
    have hzd : d < z := by linarith
    obtain ⟨h0, h1⟩ := rf_ne hd hzd
    refine ((hXd z hz).fun_sub (((((rf_ofReal z).sub_const (d : ℂ)).fun_div
      ((rf_ofReal z).fun_pow 2) (pow_ne_zero 2 h0)).fun_mul
      (hF.deriv 0 z hzd)).const_mul γ)).congr_deriv ?_
    rw [he1, he2, ← hγω]
    unfold rfX KK
    simp only [zero_add]
    field_simp
    push_cast
    ring
  have hYb : ∀ z, a < z → ‖(e1 * z + e2) / (z : ℂ) ^ 2 * (F 0 z / z) -
      γ * rfX d rm ω κ F z / (z : ℂ) ^ 2‖ ≤ E / z ^ (1 + 2) := by
    intro z hz
    have hz0 : 0 < z := by linarith
    have n1 : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_div (F 0 z), norm_div (γ * _), norm_mul, norm_pow, n1]
    calc _ ≤ (‖e1‖ + ‖e2‖) / z * (C0 / z / z) + ‖γ‖ * (A / z) / z ^ 2 := by
          gcongr
          · exact rf_norm_quot e1 e2 (by linarith)
          · exact hF0 z hz
          · exact hX1 z hz
      _ = _ := by rw [hE]; field_simp; ring
  have hGb : ∀ z, a < z → ‖γ * (((z : ℂ) - d) / (z : ℂ) ^ 2 * F 0 z)‖ ≤ ‖γ‖ * C0 / z ^ 2 := by
    intro z hz
    have hz0 : 0 < z := by linarith
    have n1 : ‖(z : ℂ)‖ = z := by rw [Complex.norm_real, Real.norm_of_nonneg hz0.le]
    have n2 : ‖(z : ℂ) - d‖ ≤ z := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    rw [norm_mul, norm_mul, norm_div ((z : ℂ) - d), norm_pow, n1]
    calc _ ≤ ‖γ‖ * (z / z ^ 2 * (C0 / z)) := by
          gcongr
          exact hF0 z hz
      _ = _ := by field_simp
  have hYlim : Tendsto (fun z : ℝ => rfX d rm ω κ F z - γ * (((z : ℂ) - d) / (z : ℂ) ^ 2 * F 0 z))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ => γ * (((z : ℂ) - d) / (z : ℂ) ^ 2 * F 0 z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z : ℝ => ‖γ‖ * C0 / z ^ 2) ?_
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
      filter_upwards [eventually_gt_atTop a] with z hz using hGb z hz
    simpa using hXlim.sub h1
  refine ⟨C0 + (E + ‖γ‖ * C0), a, by positivity, hda, fun z hz => ⟨?_, ?_⟩⟩
  · have hz0 : 0 < z := by linarith
    refine (hF0 z hz).trans ?_
    gcongr
    linarith [mul_nonneg (norm_nonneg γ) hC0]
  · have hz0 : 0 < z := by linarith
    have h1 := rf_decay 1 ha0 hE0 hYd hYb hYlim hz
    have h2 := hGb z hz
    have h3 := norm_add_le (rfX d rm ω κ F z - γ * (((z : ℂ) - d) / (z : ℂ) ^ 2 * F 0 z))
      (γ * (((z : ℂ) - d) / (z : ℂ) ^ 2 * F 0 z))
    rw [sub_add_cancel] at h3
    refine h3.trans ((add_le_add h1 h2).trans ?_)
    rw [show 1 + 1 = 2 from rfl, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Decay on the whole exterior. -/
theorem rf_decay_all (hd : 0 < d) (hrm : 0 ≤ rm) (hω : ω ≠ 0)
    (hF : IsSol d rm ω κ Lam 0 F) (hv : ∀ z, d < z →
      HasDerivAt v (-(2 * Complex.I * KK rm ω κ z / ((z : ℂ) * ((z : ℂ) - d))) * v z) z)
    (hv1 : ∀ z, d < z → ‖v z‖ = 1) {c : ℂ}
    (hT : Tendsto (fun z : ℝ => (z : ℂ) * (v z * F 0 z)) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, d < z →
      ‖F 0 z‖ ≤ C / z ∧ ‖rfX d rm ω κ F z‖ ≤ C / z ^ 2 := by
  obtain ⟨C, a, hC, hda, h⟩ := rf_decay_infinity hd hrm hω hF hv hv1 hT
  have c0 : ContinuousOn (F 0) (Icc d a) := (hF.cont 0).mono Icc_subset_Ici_self
  have c1 : ContinuousOn (rfX d rm ω κ F) (Icc d a) := by
    have h1 := (hF.cont 1).mono (Icc_subset_Ici_self (a := a) (b := d))
    have hz : ∀ z ∈ Icc d a, (z : ℂ) ≠ 0 := fun z hz => by
      exact_mod_cast (hd.trans_le hz.1).ne'
    have hK : Continuous (fun z : ℝ => KK rm ω κ z) := by unfold KK; fun_prop
    have hi : ContinuousOn (fun z : ℝ => (z : ℂ)) (Icc d a) :=
      Complex.continuous_ofReal.continuousOn
    unfold rfX
    exact ((hi.sub continuousOn_const).mul h1).add
      (((continuousOn_const.sub (continuousOn_const.div hi hz)).sub
        ((continuousOn_const.mul hK.continuousOn).div hi hz)).mul c0)
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn c0
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  have ha0 : 0 < a := hd.trans hda
  refine ⟨C + |B0| * a + |B1| * a ^ 2, by positivity, fun z hz => ?_⟩
  have hz0 : 0 < z := hd.trans hz
  have p0 : 0 ≤ |B0| * a := by positivity
  have p1 : 0 ≤ |B1| * a ^ 2 := by positivity
  rcases le_or_gt z a with hza | hza
  · have m : z ∈ Icc d a := ⟨hz.le, hza⟩
    constructor
    · rw [le_div_iff₀ hz0]
      have : ‖F 0 z‖ * z ≤ |B0| * a :=
        mul_le_mul ((hB0 z m).trans (le_abs_self _)) hza hz0.le (abs_nonneg _)
      linarith
    · rw [le_div_iff₀ (by positivity)]
      have : ‖rfX d rm ω κ F z‖ * z ^ 2 ≤ |B1| * a ^ 2 :=
        mul_le_mul ((hB1 z m).trans (le_abs_self _)) (by gcongr) (by positivity) (abs_nonneg _)
      linarith
  · obtain ⟨h1, h2⟩ := h z hza
    refine ⟨h1.trans ?_, h2.trans ?_⟩ <;> gcongr <;> linarith

end KerrModeStability
