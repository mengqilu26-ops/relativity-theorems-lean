import EulerShock.EOSLemmas

/-! # The pointwise inequality for all states, when `F` is nonincreasing -/

open MeasureTheory Set

namespace RelEuler

/-- If the derivative of `f` has the sign of `x - n` between `n` and `m`, then `f n ≤ f m`. -/
theorem pwgAux_min {f f' : ℝ → ℝ} {n m : ℝ}
    (hd : ∀ x ∈ uIcc n m, HasDerivAt f (f' x) x)
    (hs : ∀ x ∈ uIcc n m, 0 ≤ f' x * (x - n)) : f n ≤ f m := by
  rcases lt_trichotomy n m with h | h | h
  · rw [uIcc_of_le h.le] at hd hs
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
    have h1 := hs c (Ioo_subset_Icc_self hc)
    have h2 : 0 ≤ f' c := nonneg_of_mul_nonneg_left h1 (by linarith [hc.1])
    rw [hc'] at h2
    have h3 : 0 < m - n := by linarith
    rw [le_div_iff₀ h3] at h2
    linarith
  · rw [h]
  · rw [uIcc_of_ge h.le] at hd hs
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f' h
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => hd x (Ioo_subset_Icc_self hx))
    have h1 := hs c (Ioo_subset_Icc_self hc)
    have h2 : f' c ≤ 0 := by
      by_contra hcon
      push Not at hcon
      nlinarith [hc.2]
    rw [hc'] at h2
    have h3 : 0 < n - m := by linarith
    rw [div_le_iff₀ h3] at h2
    linarith

/-- The remainder of `prodS` after completing the square, for `K = 2σ`. -/
noncomputable def pwgQ (eos : EOS) (nb n : ℝ) : ℝ :=
  (1 - eos.cs2 nb) * (eos.p n - eos.p nb)
    + eos.cs2 nb * eos.h nb * (nb - n * eos.h nb / eos.h n)

noncomputable def pwgQd (eos : EOS) (nb n : ℝ) : ℝ :=
  (1 - eos.cs2 n) * (1 - eos.cs2 nb) / eos.h n
    * ((eos.acousticalF n)⁻¹ - (eos.acousticalF nb)⁻¹)

theorem pwg_F_pos (eos : EOS) {n : ℝ} (hn : 0 < n) : 0 < eos.acousticalF n := by
  have h1 := eos.h_pos hn
  have h2 := eos.cs2_pos hn
  have h3 := eos.cs2_lt_one hn
  exact div_pos (by linarith) (by positivity)

theorem pwgQ_self (eos : EOS) {nb : ℝ} (hnb : 0 < nb) : pwgQ eos nb nb = 0 := by
  have := (eos.h_pos hnb).ne'
  unfold pwgQ
  field_simp
  ring

theorem pwgQ_hasDerivAt (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    HasDerivAt (pwgQ eos nb) (pwgQd eos nb n) n := by
  have hh := eos.h_pos hn
  have hb := eos.h_pos hnb
  have h1 := eos.cs2_pos hn
  have h2 := eos.cs2_lt_one hn
  have h1b := eos.cs2_pos hnb
  have h2b := eos.cs2_lt_one hnb
  have hd := (((eos.hasDerivAt_p hn).sub_const (eos.p nb)).const_mul (1 - eos.cs2 nb)).add
    (((((hasDerivAt_id n).mul_const (eos.h nb)).div (eos.hasDerivAt_h hn) hh.ne').const_sub
      nb).const_mul (eos.cs2 nb * eos.h nb))
  refine HasDerivAt.congr_deriv hd ?_
  have e : n * deriv eos.h n = eos.cs2 n * eos.h n := by
    unfold EOS.cs2; field_simp
  have e3 : id n * eos.h nb * deriv eos.h n = eos.cs2 n * eos.h n * eos.h nb := by
    rw [← e]; simp only [id]; ring
  rw [e, e3]
  have h3 : (1 - eos.cs2 n) ≠ 0 := by linarith
  have h3b : (1 - eos.cs2 nb) ≠ 0 := by linarith
  unfold pwgQd EOS.acousticalF
  field_simp
  ring

theorem pwgQd_sign (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n)
    (hF : AntitoneOn eos.acousticalF (Ioi 0)) :
    (nb ≤ n → 0 ≤ pwgQd eos nb n) ∧ (n ≤ nb → pwgQd eos nb n ≤ 0) := by
  have hh := eos.h_pos hn
  have h2 := eos.cs2_lt_one hn
  have h2b := eos.cs2_lt_one hnb
  have hA : 0 ≤ (1 - eos.cs2 n) * (1 - eos.cs2 nb) / eos.h n :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hh.le
  constructor
  · intro h
    have := inv_anti₀ (pwg_F_pos eos hn) (hF hnb hn h)
    exact mul_nonneg hA (by linarith)
  · intro h
    have := inv_anti₀ (pwg_F_pos eos hnb) (hF hn hnb h)
    exact mul_nonpos_of_nonneg_of_nonpos hA (by linarith)

/-- `q` increases away from `nb`. -/
theorem pwgQ_mono (eos : EOS) {nb n m : ℝ} (hnb : 0 < nb) (hm : 0 < m)
    (hF : AntitoneOn eos.acousticalF (Ioi 0))
    (h : (nb ≤ n ∧ n ≤ m) ∨ (m ≤ n ∧ n ≤ nb)) : pwgQ eos nb n ≤ pwgQ eos nb m := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply pwgAux_min (f' := pwgQd eos nb)
    · intro x hx
      rw [uIcc_of_le h2] at hx
      exact pwgQ_hasDerivAt eos hnb (by linarith [hx.1])
    · intro x hx
      rw [uIcc_of_le h2] at hx
      exact mul_nonneg ((pwgQd_sign eos hnb (by linarith [hx.1]) hF).1 (by linarith [hx.1]))
        (by linarith [hx.1])
  · apply pwgAux_min (f' := pwgQd eos nb)
    · intro x hx
      rw [uIcc_of_ge h1] at hx
      exact pwgQ_hasDerivAt eos hnb (by linarith [hx.1])
    · intro x hx
      rw [uIcc_of_ge h1] at hx
      exact mul_nonneg_of_nonpos_of_nonpos
        ((pwgQd_sign eos hnb (by linarith [hx.1]) hF).2 (by linarith [hx.2]))
        (by linarith [hx.2])

theorem pwgQ_nonneg (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n)
    (hF : AntitoneOn eos.acousticalF (Ioi 0)) : 0 ≤ pwgQ eos nb n := by
  rw [← pwgQ_self eos hnb]
  apply pwgQ_mono eos hnb hn hF
  rcases le_total nb n with h | h
  · exact Or.inl ⟨le_rfl, h⟩
  · exact Or.inr ⟨h, le_rfl⟩

theorem pwgQd_deriv (eos : EOS) {nb : ℝ} (hnb : 0 < nb)
    (hF' : deriv eos.acousticalF nb < 0) :
    ∃ L : ℝ, 0 < L ∧ HasDerivAt (pwgQd eos nb) L nb := by
  have hh := eos.h_pos hnb
  have h2 := eos.cs2_lt_one hnb
  have hc : HasDerivAt eos.cs2 (deriv eos.cs2 nb) nb :=
    ((eos.contDiffOn_cs2.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hnb)).hasDerivAt
  have hFd : HasDerivAt eos.acousticalF (deriv eos.acousticalF nb) nb :=
    (differentiableAt_of_deriv_ne_zero hF'.ne).hasDerivAt
  have hA := ((hc.const_sub 1).mul_const (1 - eos.cs2 nb)).div (eos.hasDerivAt_h hnb) hh.ne'
  have hB := (hFd.inv (pwg_F_pos eos hnb).ne').sub_const (eos.acousticalF nb)⁻¹
  refine ⟨_, ?_, hA.mul hB⟩
  simp only [sub_self, mul_zero, zero_add]
  apply mul_pos
  · exact div_pos (mul_pos (by linarith) (by linarith)) hh
  · exact div_pos (by linarith) (pow_pos (pwg_F_pos eos hnb) 2)

theorem pwgQ_quadratic (eos : EOS) {nb : ℝ} (hnb : 0 < nb)
    (hF : AntitoneOn eos.acousticalF (Ioi 0)) (hF' : deriv eos.acousticalF nb < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 0 < n → n ≤ 2 * nb → c * (n - nb) ^ 2 ≤ pwgQ eos nb n := by
  obtain ⟨L, hL, hd⟩ := pwgQd_deriv eos hnb hF'
  have h0 : pwgQd eos nb nb = 0 := by unfold pwgQd; ring
  have ht := hasDerivAt_iff_tendsto_slope.1 hd
  have hev := ht.eventually (lt_mem_nhds (show L / 2 < L by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hev⟩ := hev
  obtain ⟨δ, hδ, hδε, hδn⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ < nb :=
    ⟨min ε nb / 2, by positivity, by linarith [min_le_left ε nb, lt_min hε hnb],
      by linarith [min_le_right ε nb, lt_min hε hnb]⟩
  have hloc : ∀ m, |m - nb| ≤ δ → L / 4 * (m - nb) ^ 2 ≤ pwgQ eos nb m := by
    intro m hm
    have hx : ∀ x ∈ uIcc nb m, |x - nb| ≤ δ := fun x hx =>
      (abs_sub_left_of_mem_uIcc hx).trans hm
    have hpos : ∀ x ∈ uIcc nb m, 0 < x := fun x hx' => by
      have := (abs_le.1 (hx x hx')).1
      linarith
    have := pwgAux_min (f := fun x => pwgQ eos nb x - L / 4 * (x - nb) ^ 2)
      (f' := fun x => pwgQd eos nb x - L / 2 * (x - nb)) (n := nb) (m := m)
      (fun x hx' => by
        have h := (pwgQ_hasDerivAt eos hnb (hpos x hx')).sub
          ((((hasDerivAt_id x).sub_const nb).pow 2).const_mul (L / 4))
        refine HasDerivAt.congr_deriv h ?_
        simp
        ring)
      (fun x hx' => by
        by_cases hxn : x = nb
        · rw [hxn, sub_self, mul_zero]
        · have h1 := hev (y := x) (by rw [Real.dist_eq]; exact (hx x hx').trans_lt hδε) hxn
          rw [slope_def_field, h0, sub_zero] at h1
          have h2 : 0 < (x - nb) ^ 2 := by
            have := sub_ne_zero.2 hxn
            positivity
          have h3 : pwgQd eos nb x * (x - nb) = pwgQd eos nb x / (x - nb) * (x - nb) ^ 2 := by
            have := sub_ne_zero.2 hxn
            field_simp
          have h4 := mul_lt_mul_of_pos_right h1 h2
          nlinarith)
    have h5 := pwgQ_self eos hnb
    simp only [h5, sub_self] at this
    linarith
  have hδ1 : (δ / nb) ^ 2 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one hnb]; exact hδn.le
  refine ⟨L / 4 * (δ / nb) ^ 2, by positivity, ?_⟩
  intro n hn hn2
  rcases le_total |n - nb| δ with h | h
  · refine le_trans ?_ (hloc n h)
    have : 0 ≤ L / 4 * (n - nb) ^ 2 := by positivity
    nlinarith
  · have hq : L / 4 * δ ^ 2 ≤ pwgQ eos nb n := by
      rcases le_total nb n with h' | h'
      · rw [abs_of_nonneg (by linarith)] at h
        have h1 := hloc (nb + δ) (by rw [add_sub_cancel_left, abs_of_pos hδ])
        rw [add_sub_cancel_left] at h1
        exact h1.trans (pwgQ_mono eos hnb hn hF (Or.inl ⟨by linarith, by linarith⟩))
      · rw [abs_of_nonpos (by linarith)] at h
        have h1 := hloc (nb - δ) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ])
        rw [sub_sub_cancel_left, neg_sq] at h1
        exact h1.trans (pwgQ_mono eos hnb hn hF (Or.inr ⟨by linarith, by linarith⟩))
    refine le_trans ?_ hq
    have h1 : (n - nb) ^ 2 ≤ nb ^ 2 := by nlinarith
    have h2 : L / 4 * (δ / nb) ^ 2 * (n - nb) ^ 2 ≤ L / 4 * (δ / nb) ^ 2 * nb ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : L / 4 * (δ / nb) ^ 2 * nb ^ 2 = L / 4 * δ ^ 2 := by field_simp
    linarith

/-- Completing the square in `prodS`. -/
theorem pwg_prodS (eos : EOS) {nb n a g : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    prodS eos nb 1 (2 * eos.cs nb) n a g
      = n * eos.h n * (a - eos.cs nb * g + eos.cs nb * eos.h nb / eos.h n) ^ 2
        + pwgQ eos nb n := by
  have hh := (eos.h_pos hn).ne'
  have hr : eos.rho nb = nb * eos.h nb - eos.p nb := by unfold EOS.p; ring
  unfold prodS relEnergyS pwgQ
  rw [hr, ← eos.cs_sq hnb]
  field_simp
  ring

theorem pwg_densS (eos : EOS) {nb n a g l : ℝ} (hn : 0 < n) :
    densS eos nb 1 (2 * eos.cs nb + l) n a g
      = n * eos.h n * g * (a - eos.cs nb * g + eos.cs nb * eos.h nb / eos.h n)
        + eos.cs nb * (eos.h nb * (n * g - nb) + (eos.p n - eos.p nb))
        - l * relEnergyS eos nb n g := by
  have hh := (eos.h_pos hn).ne'
  have hr : eos.rho nb = nb * eos.h nb - eos.p nb := by unfold EOS.p; ring
  unfold densS relEnergyS
  rw [hr]
  field_simp
  ring

/-- Region of large densities. -/
theorem pwg_region1 {n h B nb s a g dp t : ℝ} (hn : 0 < n) (hh : 0 < h) (hB : 0 < B)
    (hnb : 0 < nb) (hs : 0 < s) (hs1 : s < 1) (hg : 1 ≤ g) (ha : a ≤ g) (ht : t < 1)
    (hBt : B ≤ t * h) (hp : dp ≤ n * (h ^ 2 - B ^ 2) / (2 * h)) :
    n * h * g * (a - s * g + s * B / h) + s * (B * (n * g - nb) + dp)
      - 6 / (1 - t) ^ 2 * (n * h * g ^ 2 - B * n * g - dp) ≤ 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, B = r * h := ⟨B / h, by field_simp⟩
  have hr0 : 0 < r := (mul_pos_iff_of_pos_right hh).1 hB
  have hrt : r ≤ t := le_of_mul_le_mul_right hBt hh
  have hN : 0 < n * h := mul_pos hn hh
  have e1 : n * (h ^ 2 - (r * h) ^ 2) / (2 * h) = n * h * ((1 - r ^ 2) / 2) := by
    field_simp
  have e2 : s * (r * h) / h = s * r := by field_simp
  rw [e1] at hp
  rw [e2]
  have h1t : 0 < 1 - t := by linarith
  have hr1 : r < 1 := by linarith
  -- lower bound for the relative energy
  have k1 : (1 - t) ^ 2 / 2 * g ^ 2 ≤ g ^ 2 - r * g - (1 - r ^ 2) / 2 := by
    have a1 : (1 - t) ^ 2 / 2 * g ^ 2 ≤ g ^ 2 - t * g - (1 - t ^ 2) / 2 := by
      have a2 : 0 ≤ (g - 1) * ((1 - (1 - t) ^ 2 / 2) * g + (1 - t ^ 2) / 2) := by
        have t0 : 0 < t := by linarith
        apply mul_nonneg (by linarith)
        have a3 : 0 ≤ 1 - (1 - t) ^ 2 / 2 := by nlinarith
        have a4 : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith
        have := mul_nonneg a3 (by linarith : (0:ℝ) ≤ g)
        linarith
      nlinarith
    have a5 : 0 ≤ (t - r) * (g - (t + r) / 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have k2 : n * h * ((1 - t) ^ 2 / 2 * g ^ 2) ≤ n * h * g ^ 2 - r * h * n * g - dp := by
    have := mul_le_mul_of_nonneg_left k1 hN.le
    nlinarith
  have k3 : 3 * (n * h * g ^ 2)
      ≤ 6 / (1 - t) ^ 2 * (n * h * g ^ 2 - r * h * n * g - dp) := by
    have := mul_le_mul_of_nonneg_left k2 (by positivity : (0:ℝ) ≤ 6 / (1 - t) ^ 2)
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  -- upper bound for the density
  have hNg : 0 < n * h * g := by positivity
  have hg2 : n * h * g ≤ n * h * g ^ 2 := by nlinarith
  have hg1 : n * h ≤ n * h * g := by nlinarith
  have k4 : n * h * g * (a - s * g + s * r) ≤ n * h * g ^ 2 := by
    have b1 : a - s * g + s * r ≤ g := by
      have : 0 ≤ s * (g - r) := mul_nonneg hs.le (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left b1 hNg.le
    nlinarith
  have k5 : s * (r * h * (n * g - nb) + dp) ≤ 2 * (n * h * g ^ 2) := by
    have b1 : r * h * (n * g - nb) + dp ≤ 2 * (n * h * g ^ 2) := by
      have b2 : r * (n * h * g) ≤ 1 * (n * h * g) := mul_le_mul_of_nonneg_right hr1.le hNg.le
      have b3 : 0 < r * h * nb := by positivity
      have b4 : n * h * ((1 - r ^ 2) / 2) ≤ n * h * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hN.le
      nlinarith
    have b5 : 0 ≤ 2 * (n * h * g ^ 2) := by positivity
    calc s * (r * h * (n * g - nb) + dp) ≤ s * (2 * (n * h * g ^ 2)) :=
          mul_le_mul_of_nonneg_left b1 hs.le
      _ ≤ 1 * (2 * (n * h * g ^ 2)) := mul_le_mul_of_nonneg_right hs1.le b5
      _ = _ := one_mul _
  linarith

/-- Region of small densities. -/
theorem pwg_region3 {n h B nb s a g dp : ℝ} (hn : 0 < n) (hh : 0 < h) (hB : 0 < B)
    (hnb : 0 < nb) (hs : 0 < s) (hs1 : s < 1) (hg : 1 ≤ g) (ha : a ≤ g)
    (hBn : n * B ≤ nb * h) (hp : dp ≤ 0) :
    n * h * g * (a - s * g + s * B / h) + s * (B * (n * g - nb) + dp)
      - 4 * (n * h * g ^ 2 - B * n * g - dp) ≤ 3 * nb * B := by
  have hN : 0 < n * h := mul_pos hn hh
  have hNg : 0 < n * h * g := by positivity
  have e1 : n * h * g * (a - s * g + s * B / h) + s * (B * (n * g - nb) + dp)
      = n * h * g * a - s * (n * h * g ^ 2) + 2 * s * (B * n * g) - s * (B * nb) + s * dp := by
    field_simp
    ring
  rw [e1]
  have a1 : n * h * g * a ≤ n * h * g * g := mul_le_mul_of_nonneg_left ha hNg.le
  have a2 : 0 < s * (n * h * g ^ 2) := by positivity
  have a3 : s * (B * n * g) ≤ 1 * (B * n * g) :=
    mul_le_mul_of_nonneg_right hs1.le (by positivity)
  have a4 : 0 < s * (B * nb) := by positivity
  have a5 : s * dp ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le hp
  have a6 : 0 ≤ 3 * n / h * (h * g - B) ^ 2 := by positivity
  have a7 : 3 * n / h * (h * g - B) ^ 2
      = 3 * (n * h * g ^ 2) - 6 * (B * n * g) + 3 * (n * B * B / h) := by
    field_simp
    ring
  have a8 : n * B * B / h ≤ nb * B := by
    rw [div_le_iff₀ hh]
    nlinarith
  nlinarith

/-- Region of densities comparable to the background. -/
theorem pwg_region2 {n h B nb s a g dp t d : ℝ} (hn : 0 < n) (hh : 0 < h) (hB : 0 < B)
    (hs : 0 < s) (hs1 : s < 1) (hg : 1 ≤ g) (ha : a ≤ g) (ht0 : 0 ≤ t) (ht : t < 1)
    (hBt : B ≤ 2 * t * h) (hj : 0 ≤ n * h - B * n - dp) (hd : n - nb ≤ d) (hd0 : 0 ≤ d)
    (hp : dp ≤ 2 * B * d) :
    n * h * g * (a - s * g + s * B / h) + s * (B * (n * g - nb) + dp)
      - 5 / (1 - t) * (n * h * g ^ 2 - B * n * g - dp)
      ≤ n * h * (a - s * g + s * B / h) + 3 * B * d := by
  have h1t : 0 < 1 - t := by linarith
  set l := 5 / (1 - t) with hl
  have hl1 : l * (1 - t) = 5 := by rw [hl]; field_simp
  have hl5 : 5 ≤ l := by
    have : 0 < l := by positivity
    nlinarith
  set w := a - s * g + s * B / h with hw
  have hhw : h * w = h * a - s * (h * g) + s * B := by rw [hw]; field_simp
  have hB2 : B ≤ 2 * h := by nlinarith
  have br : h * w + s * B - l * (h * (g + 1) - B) ≤ 0 := by
    have b1 : h * a ≤ h * g := mul_le_mul_of_nonneg_left ha hh.le
    have b2 : 0 < s * (h * g) := by positivity
    have b3 : s * B ≤ 1 * B := mul_le_mul_of_nonneg_right hs1.le hB.le
    have b4 : h * (g - 1) + 2 * (h * (1 - t)) ≤ h * (g + 1) - B := by linarith
    have b5 := mul_le_mul_of_nonneg_left b4 (by linarith : (0:ℝ) ≤ l)
    have b6 : l * (h * (g - 1) + 2 * (h * (1 - t))) = l * (h * (g - 1)) + 2 * h * (l * (1 - t)) := by
      ring
    rw [b6, hl1] at b5
    have b7 : 1 * (h * (g - 1)) ≤ l * (h * (g - 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hh.le (by linarith))
    nlinarith
  have e : n * h * g * w + s * (B * (n * g - nb) + dp) - l * (n * h * g ^ 2 - B * n * g - dp)
      = n * h * w + (g - 1) * n * (h * w + s * B - l * (h * (g + 1) - B))
        + s * (B * (n - nb) + dp) - l * (n * h - B * n - dp) := by ring
  rw [e]
  have c1 : (g - 1) * n * (h * w + s * B - l * (h * (g + 1) - B)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hn.le) br
  have c2 : 0 ≤ l * (n * h - B * n - dp) := mul_nonneg (by linarith) hj
  have c3 : B * (n - nb) + dp ≤ 3 * B * d := by
    have := mul_le_mul_of_nonneg_left hd hB.le
    linarith
  have c4 : s * (B * (n - nb) + dp) ≤ 1 * (3 * B * d) :=
    (mul_le_mul_of_nonneg_left c3 hs.le).trans
      (mul_le_mul_of_nonneg_right hs1.le (by positivity))
  linarith

theorem pwg_div_h_strictMono (eos : EOS) :
    StrictMonoOn (fun n => n / eos.h n) (Ioi 0) := by
  have hd : ∀ x, 0 < x → HasDerivAt (fun n => n / eos.h n)
      ((1 * eos.h x - x * deriv eos.h x) / eos.h x ^ 2) x := fun x hx =>
    (hasDerivAt_id x).div (eos.hasDerivAt_h hx) (eos.h_pos hx).ne'
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    have : x * deriv eos.h x < eos.h x := eos.sound_lt_one x hx
    exact div_pos (by linarith) (pow_pos (eos.h_pos hx) 2)

theorem pwg_dp_nonpos (eos : EOS) {nb n : ℝ} (hn : 0 < n) (hnb : 0 < nb) (h : n ≤ nb) :
    eos.p n - eos.p nb ≤ 0 := by
  have hh := eos.h_pos hn
  have h1 := eos.h_strictMonoOn.monotoneOn hn hnb h
  refine (eos.p_sub_le hn hnb).trans ?_
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos hn.le (by nlinarith)

theorem pwg_dp_le (eos : EOS) {nb n : ℝ} (hn : 0 < n) (hnb : 0 < nb) (h2 : n ≤ 2 * nb) :
    eos.p n - eos.p nb ≤ 2 * eos.h nb * |n - nb| := by
  have hb := eos.h_pos hnb
  have hh := eos.h_pos hn
  rcases le_total n nb with h | h
  · exact (pwg_dp_nonpos eos hn hnb h).trans (by positivity)
  · rw [abs_of_nonneg (by linarith)]
    have h1 := eos.rho_tangent hn hnb
    have h3 : nb / eos.h nb ≤ n / eos.h n := eos.div_h_monotoneOn hnb hn h
    rw [div_le_div_iff₀ hb hh] at h3
    have h4 : eos.p n - eos.p nb ≤ n * (eos.h n - eos.h nb) := by
      unfold EOS.p
      linarith
    refine h4.trans ?_
    have h5 : nb * (eos.h n - eos.h nb) ≤ eos.h nb * (n - nb) := by linarith
    have h6 : 0 ≤ eos.h n - eos.h nb := by
      have := eos.h_strictMonoOn.monotoneOn hnb hn h
      linarith
    nlinarith

/-- The bound proved in each region of densities. -/
def pwgBd (eos : EOS) (nb : ℝ) (S : Set ℝ) : Prop :=
  ∃ l R : ℝ, 0 ≤ l ∧ 0 ≤ R ∧ ∀ n a g : ℝ, 0 < n → n ∈ S → 1 ≤ g → a ≤ g →
    densS eos nb 1 (2 * eos.cs nb + l) n a g ≤ R * √(prodS eos nb 1 (2 * eos.cs nb) n a g)

theorem pwgBd_union {eos : EOS} {nb : ℝ} (hnb : 0 < nb) {S T : Set ℝ}
    (h1 : pwgBd eos nb S) (h2 : pwgBd eos nb T) : pwgBd eos nb (S ∪ T) := by
  obtain ⟨l1, R1, hl1, hR1, H1⟩ := h1
  obtain ⟨l2, R2, hl2, hR2, H2⟩ := h2
  refine ⟨l1 + l2, R1 + R2, by positivity, by positivity, ?_⟩
  intro n a g hn hS hg ha
  have hJ := eos.relEnergyS_nonneg hn hnb hg
  have hQ := Real.sqrt_nonneg (prodS eos nb 1 (2 * eos.cs nb) n a g)
  rcases hS with hS | hS
  · have h := H1 n a g hn hS hg ha
    rw [pwg_densS eos hn] at h ⊢
    have := mul_nonneg hl2 hJ
    have := mul_nonneg hR2 hQ
    linarith
  · have h := H2 n a g hn hS hg ha
    rw [pwg_densS eos hn] at h ⊢
    have := mul_nonneg hl1 hJ
    have := mul_nonneg hR1 hQ
    linarith

theorem pwg_relEnergyS (eos : EOS) (nb n g : ℝ) : relEnergyS eos nb n g
    = n * eos.h n * g ^ 2 - eos.h nb * n * g - (eos.p n - eos.p nb) := by
  unfold relEnergyS; ring

theorem pwgBd_large (eos : EOS) {nb : ℝ} (hnb : 0 < nb) : pwgBd eos nb (Ici (2 * nb)) := by
  have hb := eos.h_pos hnb
  have h2nb : 0 < 2 * nb := by linarith
  have hh2 := eos.h_pos h2nb
  have hlt : eos.h nb < eos.h (2 * nb) := eos.h_strictMonoOn hnb h2nb (by linarith)
  refine ⟨6 / (1 - eos.h nb / eos.h (2 * nb)) ^ 2, 0, by positivity, le_rfl, ?_⟩
  intro n a g hn hS hg ha
  rw [zero_mul, pwg_densS eos hn, pwg_relEnergyS]
  refine pwg_region1 hn (eos.h_pos hn) hb hnb (eos.cs_pos hnb) (eos.cs_lt_one hnb) hg ha
    ((div_lt_one hh2).2 hlt) ?_ (eos.p_sub_le hn hnb)
  have h1 : eos.h (2 * nb) ≤ eos.h n := eos.h_strictMonoOn.monotoneOn h2nb hn hS
  calc eos.h nb = eos.h nb / eos.h (2 * nb) * eos.h (2 * nb) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem pwg_sqrt_ge (eos : EOS) {nb n a g c : ℝ} (hnb : 0 < nb) (hn : 0 < n) (hc : 0 < c)
    (h : c * (n - nb) ^ 2 ≤ pwgQ eos nb n) :
    √c * |n - nb| ≤ √(prodS eos nb 1 (2 * eos.cs nb) n a g) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hc.le]
  apply Real.sqrt_le_sqrt
  rw [pwg_prodS eos hnb hn]
  have hh := eos.h_pos hn
  have : 0 ≤ n * eos.h n * (a - eos.cs nb * g + eos.cs nb * eos.h nb / eos.h n) ^ 2 := by
    positivity
  linarith

theorem pwgBd_small (eos : EOS) {nb c : ℝ} (hnb : 0 < nb) (hc : 0 < c)
    (H : ∀ n, 0 < n → n ≤ 2 * nb → c * (n - nb) ^ 2 ≤ pwgQ eos nb n) :
    pwgBd eos nb (Iic (nb / 2)) := by
  have hb := eos.h_pos hnb
  have hsc := Real.sqrt_pos.2 hc
  refine ⟨4, 6 * eos.h nb / √c, by norm_num, by positivity, ?_⟩
  intro n a g hn hS hg ha
  have hS' : n ≤ nb / 2 := hS
  have hh := eos.h_pos hn
  rw [pwg_densS eos hn, pwg_relEnergyS]
  have h1 : n / eos.h n ≤ nb / eos.h nb := eos.div_h_monotoneOn hn hnb (by linarith)
  rw [div_le_div_iff₀ hh hb] at h1
  refine (pwg_region3 hn hh hb hnb (eos.cs_pos hnb) (eos.cs_lt_one hnb) hg ha h1
    (pwg_dp_nonpos eos hn hnb (by linarith))).trans ?_
  have h2 := pwg_sqrt_ge eos (a := a) (g := g) hnb hn hc (H n hn (by linarith))
  have h3 : nb / 2 ≤ |n - nb| := by
    rw [abs_of_nonpos (by linarith)]; linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 6 * eos.h nb / √c)
  refine le_trans ?_ h4
  have h5 : 6 * eos.h nb / √c * (√c * |n - nb|) = 6 * eos.h nb * |n - nb| := by
    field_simp
  rw [h5]
  nlinarith

theorem pwgBd_middle (eos : EOS) {nb c : ℝ} (hnb : 0 < nb) (hc : 0 < c)
    (H : ∀ n, 0 < n → n ≤ 2 * nb → c * (n - nb) ^ 2 ≤ pwgQ eos nb n) :
    pwgBd eos nb (Icc (nb / 2) (2 * nb)) := by
  have hb := eos.h_pos hnb
  have hsc := Real.sqrt_pos.2 hc
  have h2nb : 0 < 2 * nb := by linarith
  have hnb2 : 0 < nb / 2 := by linarith
  have hh1 := eos.h_pos hnb2
  have hh2 := eos.h_pos h2nb
  have hlt : nb / 2 / eos.h (nb / 2) < nb / eos.h nb :=
    pwg_div_h_strictMono eos hnb2 hnb (by linarith)
  rw [div_lt_div_iff₀ hh1 hb] at hlt
  have hlt' : eos.h nb < 2 * eos.h (nb / 2) := by nlinarith
  set t := eos.h nb / (2 * eos.h (nb / 2)) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := (div_lt_one (by positivity)).2 hlt'
  have h1t : 0 < 1 - t := by linarith
  set M := 2 * nb * eos.h (2 * nb) with hM
  have hMpos : 0 < M := by positivity
  refine ⟨5 / (1 - t), √M + 3 * eos.h nb / √c, by positivity, by positivity, ?_⟩
  intro n a g hn hS hg ha
  have hh := eos.h_pos hn
  rw [pwg_densS eos hn, pwg_relEnergyS]
  have hBt : eos.h nb ≤ 2 * t * eos.h n := by
    have h1 : eos.h (nb / 2) ≤ eos.h n := eos.h_strictMonoOn.monotoneOn hnb2 hn hS.1
    calc eos.h nb = 2 * t * eos.h (nb / 2) := by rw [ht]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hj : 0 ≤ n * eos.h n - eos.h nb * n - (eos.p n - eos.p nb) := by
    have := eos.relEnergyS_nonneg hn hnb le_rfl
    rw [pwg_relEnergyS] at this
    linarith
  refine (pwg_region2 hn hh hb (eos.cs_pos hnb) (eos.cs_lt_one hnb) hg ha ht0 ht1 hBt hj
    (le_abs_self (n - nb)) (abs_nonneg _) (pwg_dp_le eos hn hnb hS.2)).trans ?_
  have h2 := pwg_sqrt_ge eos (a := a) (g := g) hnb hn hc (H n hn hS.2)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * eos.h nb / √c)
  have h5 : 3 * eos.h nb / √c * (√c * |n - nb|) = 3 * eos.h nb * |n - nb| := by
    field_simp
  rw [h5] at h4
  have h6 : n * eos.h n * (a - eos.cs nb * g + eos.cs nb * eos.h nb / eos.h n)
      ≤ √M * √(prodS eos nb 1 (2 * eos.cs nb) n a g) := by
    rw [← Real.sqrt_mul hMpos.le]
    apply Real.le_sqrt_of_sq_le
    rw [pwg_prodS eos hnb hn]
    have hq : 0 ≤ pwgQ eos nb n :=
      le_trans (by positivity) (H n hn hS.2)
    have hNM : n * eos.h n ≤ M :=
      mul_le_mul hS.2 (eos.h_strictMonoOn.monotoneOn hn h2nb hS.2) hh.le h2nb.le
    set w := a - eos.cs nb * g + eos.cs nb * eos.h nb / eos.h n
    have hN : 0 < n * eos.h n := by positivity
    have h7 : n * eos.h n * (n * eos.h n * w ^ 2) ≤ M * (n * eos.h n * w ^ 2) :=
      mul_le_mul_of_nonneg_right hNM (by positivity)
    have h8 : 0 ≤ M * pwgQ eos nb n := mul_nonneg hMpos.le hq
    calc (n * eos.h n * w) ^ 2 = n * eos.h n * (n * eos.h n * w ^ 2) := by ring
      _ ≤ M * (n * eos.h n * w ^ 2) + M * pwgQ eos nb n := by linarith
      _ = _ := by ring
  rw [add_mul]
  exact add_le_add h6 h4

/-- If `F = (1-c²)/(h²c²)` is nonincreasing on `(0,∞)` with negative derivative at the background
density, the pointwise inequality holds for all fluid states, without any smallness. -/
theorem keyIneq_global (eos : EOS) {nb : ℝ} (hnb : 0 < nb)
    (hF : AntitoneOn eos.acousticalF (Ioi 0)) (hF' : deriv eos.acousticalF nb < 0) :
    ∃ K' C : ℝ, 2 * eos.cs nb ≤ K' ∧ 0 < C ∧
      KeyIneq eos nb 1 (2 * eos.cs nb) K' C (fun _ _ => True) := by
  obtain ⟨c, hc, H⟩ := pwgQ_quadratic eos hnb hF hF'
  obtain ⟨l, R, hl, hR, hb⟩ := pwgBd_union hnb
    (pwgBd_union hnb (pwgBd_small eos hnb hc H) (pwgBd_middle eos hnb hc H))
    (pwgBd_large eos hnb)
  refine ⟨2 * eos.cs nb + l, R ^ 2 / 4 + 1, by linarith, by positivity, ?_⟩
  intro n a g hn hg0 hag _ m hm
  have hg : 1 ≤ g := by nlinarith [sq_nonneg a]
  have ha : a ≤ g := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hS : n ∈ Iic (nb / 2) ∪ Icc (nb / 2) (2 * nb) ∪ Ici (2 * nb) := by
    rcases le_total n (nb / 2) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total n (2 * nb) with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  have hD := hb n a g hn hS hg ha
  have hQ : 0 ≤ prodS eos nb 1 (2 * eos.cs nb) n a g := by
    rw [pwg_prodS eos hnb hn]
    have := pwgQ_nonneg eos hnb hn hF
    have hh := eos.h_pos hn
    positivity
  have hsq := Real.sq_sqrt hQ
  set S := √(prodS eos nb 1 (2 * eos.cs nb) n a g)
  have h1 := mul_le_mul_of_nonneg_left hD hm
  rw [← hsq]
  nlinarith [sq_nonneg (S - R * m / 2), sq_nonneg m]

end RelEuler
