import LP.Invariants
/-!
# Far-field asymptotics as `q → ∞`
-/
open Set Filter Topology
namespace LarsonPenston

private theorem ra_anti {f f' : ℝ → ℝ} {a : ℝ} (h : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (h' : ∀ x, a ≤ x → f' x ≤ 0) {x y : ℝ} (hx : a ≤ x) (hy : x ≤ y) : f y ≤ f x := by
  have : AntitoneOn f (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a)
    · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (h x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(h x (le_of_lt hx)).deriv]
      exact h' x (le_of_lt hx)
  exact this hx (hx.trans hy) hy

private theorem ra_fM_eq {lam q μ π : ℝ} :
    fM lam q μ π = (μ * (1 - lam * μ) + 2 * μ ^ 3 * (π - 1) / (q - μ ^ 2)) / (2 * q) := by
  unfold fM
  rw [show μ ^ 2 - q = -(q - μ ^ 2) by ring, div_neg, ← neg_div]
  ring_nf

/-- monotone bounded functions on a half-line converge -/
private theorem ra_lim {f f' : ℝ → ℝ} {a B : ℝ} (h : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (h' : ∀ x, a ≤ x → 0 ≤ f' x) (hB : ∀ x, a ≤ x → f x ≤ B) :
    ∃ b, f a ≤ b ∧ Tendsto f atTop (𝓝 b) := by
  have hm : ∀ x y, a ≤ x → x ≤ y → f x ≤ f y := by
    intro x y hx hy
    have := ra_anti (f := fun x => - f x) (f' := fun x => - f' x) (a := a)
      (fun x hx => (h x hx).neg) (fun x hx => by have := h' x hx; linarith) hx hy
    linarith
  have hmon : Monotone (fun x => f (max a x)) := by
    intro x y hxy
    exact hm _ _ (le_max_left _ _) (max_le_max le_rfl hxy)
  have hbd : BddAbove (range fun x => f (max a x)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hB _ (le_max_left _ _)
  refine ⟨_, ?_, (tendsto_atTop_ciSup hmon hbd).congr' ?_⟩
  · have := le_ciSup hbd a
    simpa using this
  · filter_upwards [eventually_ge_atTop a] with x hx
    rw [max_eq_right hx]

/-- `p = O(q^{1-e})`. -/
private theorem ra_p_growth {e lam a : ℝ} (ha : 1 < a) {m p : ℝ → ℝ}
    (h : ∀ q, a ≤ q → HasDerivAt p (fP lam q (m q) (p q)) q ∧ 0 < p q ∧ lam * m q - 1 ≤ 2 * e) :
    ∀ q, a ≤ q → p q ≤ (p a * a ^ (-e)) * q ^ e := by
  intro q hq
  have key := ra_anti (f := fun x => p x * x ^ (-e))
    (f' := fun x => fP lam x (m x) (p x) * x ^ (-e) + p x * ((-e) * x ^ (-e - 1))) (a := a)
    (fun x hx => (h x hx).1.fun_mul (Real.hasDerivAt_rpow_const (Or.inl (by linarith))))
    (fun x hx => by
      obtain ⟨-, h2, h3⟩ := h x hx
      have hx0 : 0 < x := by linarith
      have hr : 0 < x ^ (-e) := Real.rpow_pos_of_pos hx0 _
      rw [Real.rpow_sub_one hx0.ne']
      have : fP lam x (m x) (p x) * x ^ (-e) + p x * ((-e) * (x ^ (-e) / x))
        = p x * x ^ (-e) / (2 * x) * ((lam * m x - 1) - 2 * e) := by
        unfold fP; field_simp; ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) le_rfl hq
  have hq0 : 0 < q := by linarith
  have hr : 0 < q ^ e := Real.rpow_pos_of_pos hq0 _
  calc p q = (p q * q ^ (-e)) * q ^ e := by
        rw [mul_assoc, ← Real.rpow_add hq0]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right key hr.le

private theorem ra_term_bound {q μ π : ℝ} (hq : 2 ≤ q) (h0 : 0 < μ) (h1 : μ < 1) (hp : 1 < π) :
    2 * μ ^ 3 * (π - 1) / (q - μ ^ 2) ≤ 4 * π / q := by
  have h2 : μ ^ 2 < 1 := by nlinarith
  have h3 : μ ^ 3 ≤ 1 := pow_le_one₀ h0.le h1.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h4 : 2 * μ ^ 3 * (π - 1) ≤ 2 * π := by
    have := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ π - 1)
    linarith
  calc 2 * μ ^ 3 * (π - 1) * q ≤ 2 * π * q := mul_le_mul_of_nonneg_right h4 (by linarith)
    _ ≤ 2 * π * (2 * (q - μ ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = _ := by ring

private theorem ra_m_lim {lam : ℝ} (hl : lam ∈ Ioo (2:ℝ) 3) {m p : ℝ → ℝ}
    (h : ∀ q, 1 < q → SolAt lam m p q ∧ 1 / lam < m q ∧ m q < 1 ∧ 1 < p q ∧
        fM lam q (m q) (p q) < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, 2 ≤ a ∧ ∀ q, a ≤ q → lam * m q - 1 ≤ ε := by
  obtain ⟨hl2, hl3⟩ := hl
  have hl0 : 0 < lam := by linarith
  have hanti : ∀ x y, 2 ≤ x → x ≤ y → m y ≤ m x := fun x y hx hy =>
    ra_anti (f := m) (f' := fun q => fM lam q (m q) (p q)) (a := 2)
      (fun x hx => (h x (by linarith)).1.hM)
      (fun x hx => (h x (by linarith)).2.2.2.2.le) hx hy
  suffices hs : ∃ a, 2 ≤ a ∧ lam * m a - 1 ≤ ε by
    obtain ⟨a, ha, ha'⟩ := hs
    refine ⟨a, ha, fun q hq => ?_⟩
    have := mul_le_mul_of_nonneg_left (hanti a q ha hq) hl0.le
    linarith
  by_contra hcon
  push Not at hcon
  -- growth of p
  have hgr := ra_p_growth (e := (lam - 1) / 2) (lam := lam) (a := 2) (by norm_num) (m := m) (p := p)
    (fun q hq => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h q (by linarith)
      refine ⟨h1.hP, by linarith, ?_⟩
      have := mul_le_mul_of_nonneg_left h3.le hl0.le
      linarith)
  set C := p 2 * 2 ^ (-((lam - 1) / 2)) with hC
  have hCpos : 0 < C := by
    have := (h 2 (by norm_num)).2.2.2.1
    have h2 : (0:ℝ) < 2 ^ (-((lam - 1) / 2)) := Real.rpow_pos_of_pos (by norm_num) _
    exact mul_pos (by linarith) h2
  have ht : Tendsto (fun q : ℝ => 4 * C * q ^ (-((3 - lam) / 2))) atTop (𝓝 (4 * C * 0)) :=
    (tendsto_rpow_neg_atTop (by linarith)).const_mul _
  rw [mul_zero] at ht
  have hev : ∀ᶠ q in atTop, 4 * C * q ^ (-((3 - lam) / 2)) < ε / (2 * lam) :=
    ht.eventually_lt_const (by positivity)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 2))
  have hb2 : 2 ≤ b := (hb b le_rfl).2
  have key : ∀ x, b ≤ x → m x + ε / (4 * lam) * Real.log x ≤ m b + ε / (4 * lam) * Real.log b := by
    intro x hx
    refine ra_anti (f := fun x => m x + ε / (4 * lam) * Real.log x)
      (f' := fun x => fM lam x (m x) (p x) + ε / (4 * lam) * x⁻¹) (a := b) ?_ ?_ le_rfl hx
    · intro y hy
      exact (h y (by linarith)).1.hM.fun_add
        ((Real.hasDerivAt_log (by linarith)).const_mul _)
    · intro y hy
      obtain ⟨h1, h2, h3, h4, h5⟩ := h y (by linarith)
      have hy2 : 2 ≤ y := by linarith
      have hy0 : 0 < y := by linarith
      have hm0 : 0 < m y := lt_trans (by positivity) h2
      have e1 := ra_term_bound hy2 hm0 h3 h4
      have e2 : 4 * p y / y ≤ ε / (2 * lam) := by
        refine le_trans ?_ (hb y hy).1.le
        rw [div_le_iff₀ hy0]
        have : y ^ (-((3 - lam) / 2)) * y = y ^ ((lam - 1) / 2) := by
          rw [← Real.rpow_add_one hy0.ne']; congr 1; ring
        rw [mul_assoc, this]
        have := hgr y hy2
        linarith
      have e3 : m y * (1 - lam * m y) ≤ - (ε / lam) := by
        have a1 := hcon y hy2
        have a2 : 1 / lam * ε ≤ m y * (lam * m y - 1) :=
          mul_le_mul h2.le a1.le hε.le hm0.le
        have : 1 / lam * ε = ε / lam := by ring
        linarith
      show fM lam y (m y) (p y) + ε / (4 * lam) * y⁻¹ ≤ 0
      rw [ra_fM_eq]
      have : (m y * (1 - lam * m y) + 2 * m y ^ 3 * (p y - 1) / (y - m y ^ 2)) / (2 * y)
          ≤ (- (ε / lam) + ε / (2 * lam)) / (2 * y) :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      have e4 : (- (ε / lam) + ε / (2 * lam)) / (2 * y) + ε / (4 * lam) * y⁻¹ = 0 := by
        field_simp; ring
      linarith
  have hlog : Tendsto (fun x => ε / (4 * lam) * Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  obtain ⟨x, hx1, hx2⟩ := ((hlog.eventually_gt_atTop (m b + ε / (4 * lam) * Real.log b)).and
    (eventually_ge_atTop b)).exists
  have h1 := key x hx2
  have h2 := (h x (by linarith)).2.1
  have : 0 < 1 / lam := by positivity
  linarith

private theorem ra_Y_deriv {lam q : ℝ} {m p : ℝ → ℝ} (hq : 1 < q) (h : SolAt lam m p q)
    (h0 : 0 < m q) (h1 : m q < 1) :
    HasDerivAt (fun q => Real.sqrt q * (lam - 1 / m q))
      (m q * (p q - 1) / (Real.sqrt q * (q - m q ^ 2))) q := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hD : 0 < q - m q ^ 2 := by nlinarith
  have e1 := (Real.hasDerivAt_sqrt hq0.ne').fun_mul
    ((hasDerivAt_const q lam).fun_sub ((hasDerivAt_const q (1:ℝ)).fun_div h.hM h0.ne'))
  convert e1 using 1
  rw [ra_fM_eq]
  generalize Real.sqrt q = t at *
  generalize m q = μ at *
  generalize p q = π at *
  generalize hd : q - μ ^ 2 = D at *
  subst hs2
  field_simp
  ring

private theorem ra_inv_sqrt_deriv {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun q => (Real.sqrt q)⁻¹) (-(1 / (2 * (q * Real.sqrt q)))) q := by
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  convert (Real.hasDerivAt_sqrt hq.ne').fun_inv hs.ne' using 1
  rw [hs2]
  field_simp

private theorem ra_Y_bound {lam C a : ℝ} (ha : 2 ≤ a) (hC : 0 < C) {m p : ℝ → ℝ}
    (h : ∀ q, a ≤ q → SolAt lam m p q ∧ 0 < m q ∧ m q < 1 ∧ 1 < p q ∧
        p q ≤ C * q ^ (1 / 4 : ℝ)) :
    ∃ B, 0 ≤ B ∧ ∀ q, a ≤ q → Real.sqrt q * (lam - 1 / m q) ≤ B := by
  refine ⟨max 0 (Real.sqrt a * (lam - 1 / m a) + 8 * C * a ^ (-(1 / 4) : ℝ)), le_max_left _ _,
    fun q hq => le_trans ?_ (le_max_right _ _)⟩
  have key := ra_anti (f := fun q => Real.sqrt q * (lam - 1 / m q) + 8 * C * q ^ (-(1 / 4) : ℝ))
    (f' := fun q => m q * (p q - 1) / (Real.sqrt q * (q - m q ^ 2))
      + 8 * C * (-(1 / 4) * q ^ (-(1 / 4) - 1 : ℝ))) (a := a)
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
      exact (ra_Y_deriv (by linarith) h1 h2 h3).fun_add
        ((Real.hasDerivAt_rpow_const (Or.inl (by linarith))).const_mul _))
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
      have hx0 : 0 < x := by linarith
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
      have h6 : m x ^ 2 < 1 := by nlinarith
      have h7 : m x * (p x - 1) / (Real.sqrt x * (x - m x ^ 2)) ≤ 2 * p x / (Real.sqrt x * x) := by
        rw [div_le_div_iff₀ (mul_pos hs (by linarith)) (by positivity)]
        have b1 : m x * (p x - 1) ≤ p x := by nlinarith
        have b2 : Real.sqrt x * x ≤ Real.sqrt x * (2 * (x - m x ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hs.le
        calc m x * (p x - 1) * (Real.sqrt x * x) ≤ p x * (Real.sqrt x * x) :=
              mul_le_mul_of_nonneg_right b1 (by positivity)
          _ ≤ p x * (Real.sqrt x * (2 * (x - m x ^ 2))) :=
              mul_le_mul_of_nonneg_left b2 (by linarith)
          _ = _ := by ring
      have h8 : 2 * p x / (Real.sqrt x * x) ≤ 2 * C * x ^ (-(1 / 4) - 1 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : x ^ (-(1 / 4) - 1 : ℝ) * (Real.sqrt x * x) = x ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]
          norm_num
        rw [mul_assoc, this]
        linarith
      show m x * (p x - 1) / (Real.sqrt x * (x - m x ^ 2))
        + 8 * C * (-(1 / 4) * x ^ (-(1 / 4) - 1 : ℝ)) ≤ 0
      linarith) le_rfl hq
  have hr : 0 < q ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have : 0 < 8 * C * q ^ (-(1 / 4) : ℝ) := by positivity
  linarith

private theorem ra_p_bound {lam B a : ℝ} (ha : 2 ≤ a) (hB : 0 ≤ B) {m p : ℝ → ℝ}
    (h : ∀ q, a ≤ q → SolAt lam m p q ∧ 0 < m q ∧ m q < 1 ∧ 1 < p q ∧ 
        Real.sqrt q * (lam - 1 / m q) ≤ B) :
    ∃ L, ∀ q, a ≤ q → p q ≤ L := by
  refine ⟨Real.exp (Real.log (p a) + B * (Real.sqrt a)⁻¹), fun q hq => ?_⟩
  have key := ra_anti (f := fun q => Real.log (p q) + B * (Real.sqrt q)⁻¹)
    (f' := fun q => fP lam q (m q) (p q) / p q + B * (-(1 / (2 * (q * Real.sqrt q))))) (a := a)
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
      exact (h1.hP.log (by linarith)).fun_add ((ra_inv_sqrt_deriv (by linarith)).const_mul _))
    (fun x hx => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
      have hx0 : 0 < x := by linarith
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
      have hp : 0 < p x := by linarith
      have e : fP lam x (m x) (p x) / p x + B * (-(1 / (2 * (x * Real.sqrt x))))
        = (m x * (Real.sqrt x * (lam - 1 / m x)) - B) / (2 * (x * Real.sqrt x)) := by
        unfold fP; field_simp; ring
      show fP lam x (m x) (p x) / p x + B * (-(1 / (2 * (x * Real.sqrt x)))) ≤ 0
      rw [e]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have : m x * (Real.sqrt x * (lam - 1 / m x)) ≤ m x * B :=
        mul_le_mul_of_nonneg_left h5 h2.le
      nlinarith) le_rfl hq
  obtain ⟨h1, h2, h3, h4, h5⟩ := h q hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  rw [← Real.log_le_iff_le_exp (by linarith)]
  have : 0 ≤ B * (Real.sqrt q)⁻¹ := by positivity
  linarith

theorem right_asymptotics {lam : ℝ} (hl : lam ∈ Ioo (2:ℝ) 3) {m p : ℝ → ℝ}
    (h : ∀ q, 1 < q → SolAt lam m p q ∧ 1 / lam < m q ∧ m q < 1 ∧ 1 < p q ∧
        fM lam q (m q) (p q) < 0) :
    (∃ a > (0:ℝ), Tendsto p atTop (𝓝 a)) ∧
    ∃ b > (0:ℝ), Tendsto (fun q => Real.sqrt q * (lam - 1 / m q)) atTop (𝓝 b) := by
  obtain ⟨a, ha, hZ⟩ := ra_m_lim hl h (ε := 1 / 2) (by norm_num)
  have hl0 : 0 < lam := by linarith [hl.1]
  have hm0 : ∀ q, 1 < q → 0 < m q := fun q hq => lt_trans (by positivity) (h q hq).2.1
  have hgr := ra_p_growth (e := 1 / 4) (lam := lam) (a := a) (by linarith) (m := m) (p := p)
    (fun q hq => ⟨(h q (by linarith)).1.hP, by linarith [(h q (by linarith)).2.2.2.1],
      by linarith [hZ q hq]⟩)
  have hC : 0 < p a * a ^ (-(1 / 4) : ℝ) :=
    mul_pos (by linarith [(h a (by linarith)).2.2.2.1]) (Real.rpow_pos_of_pos (by linarith) _)
  obtain ⟨B, hB, hY⟩ := ra_Y_bound (lam := lam) ha hC (m := m) (p := p) (fun q hq => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h q (by linarith)
    exact ⟨h1, hm0 q (by linarith), h3, h4, hgr q hq⟩)
  obtain ⟨L, hL⟩ := ra_p_bound (lam := lam) ha hB (m := m) (p := p) (fun q hq => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h q (by linarith)
    exact ⟨h1, hm0 q (by linarith), h3, h4, hY q hq⟩)
  have hlm : ∀ q, 1 < q → 1 < lam * m q := fun q hq => by
    have := (h q hq).2.1
    rw [div_lt_iff₀ hl0] at this
    linarith
  constructor
  · obtain ⟨b, hb, hb'⟩ := ra_lim (f := p) (f' := fun q => fP lam q (m q) (p q)) (a := a) (B := L)
      (fun q hq => (h q (by linarith)).1.hP) (fun q hq => by
        have h1 := hlm q (by linarith)
        have h2 := (h q (by linarith)).2.2.2.1
        show 0 ≤ p q * (lam * m q - 1) / (2 * q)
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hL
    exact ⟨b, by linarith [(h a (by linarith)).2.2.2.1], hb'⟩
  · obtain ⟨b, hb, hb'⟩ := ra_lim (a := a) (B := B)
      (fun q hq => ra_Y_deriv (lam := lam) (m := m) (p := p) (by linarith) (h q (by linarith)).1
        (hm0 q (by linarith)) (h q (by linarith)).2.2.1) (fun q hq => by
        have h1 := hm0 q (by linarith)
        have h2 := (h q (by linarith)).2.2.2.1
        have h3 := (h q (by linarith)).2.2.1
        have h4 : 0 < q - m q ^ 2 := by nlinarith
        exact div_nonneg (mul_nonneg h1.le (by linarith))
          (mul_nonneg (Real.sqrt_nonneg _) h4.le)) hY
    refine ⟨b, lt_of_lt_of_le ?_ hb, hb'⟩
    apply mul_pos (Real.sqrt_pos.2 (by linarith))
    have h1 := hm0 a (by linarith)
    have h2 := hlm a (by linarith)
    have : 1 / m a < lam := by rw [div_lt_iff₀ h1]; exact h2
    linarith

end LarsonPenston
