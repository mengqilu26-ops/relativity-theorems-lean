import LP.LeftFlow
import LP.Invariants
/-!
# The shooting argument: a sonic point whose solution reaches the centre regularly
-/
open Set Filter Topology
namespace LarsonPenston

theorem shoot_fried1 {lam q m p : ℝ} (hq : 0 < q) (hD : m ^ 2 - q ≠ 0) :
    -(lam * fM lam q m p) = -(lam * m / (2 * q)) * (3 - lam * m) +
      lam * m / (q * (m ^ 2 - q)) * (p * m ^ 2 - q) := by
  unfold fM
  field_simp
  ring

theorem shoot_fried2 {lam q m p : ℝ} (hq : 0 < q) (hD : m ^ 2 - q ≠ 0) :
    fP lam q m p * m ^ 2 + p * (2 * m * fM lam q m p) - 1 =
      (p * m ^ 2 / (2 * q)) * (3 - lam * m) +
      ((1 - 2 * p * m ^ 2 / (m ^ 2 - q)) / q) * (p * m ^ 2 - q) := by
  unfold fM fP
  field_simp
  ring

/-- Uniqueness for the Friedman solution. -/
theorem shoot_friedman {lam x0 b : ℝ} {m p : ℝ → ℝ} (h0 : 0 < x0)
    (hcm : ContinuousOn m (Icc x0 b)) (hcp : ContinuousOn p (Icc x0 b))
    (hD : ∀ x ∈ Icc x0 b, x < m x ^ 2) (hsol : ∀ x ∈ Ico x0 b, SolAt lam m p x)
    (h1 : lam * m x0 = 3) (h2 : p x0 * m x0 ^ 2 = x0) :
    ∀ x ∈ Icc x0 b, lam * m x = 3 := by
  have hD' : ∀ x ∈ Icc x0 b, m x ^ 2 - x ≠ 0 := fun x hx => (sub_pos.2 (hD x hx)).ne'
  have hp : ∀ x ∈ Icc x0 b, 0 < x := fun x hx => h0.trans_le hx.1
  have c1 : ContinuousOn (fun x => -(lam * m x / (2 * x))) (Icc x0 b) := by
    apply ContinuousOn.neg
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; have := hp x hx; positivity
  have c2 : ContinuousOn (fun x => lam * m x / (x * (m x ^ 2 - x))) (Icc x0 b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; exact mul_ne_zero (hp x hx).ne' (hD' x hx)
  have c3 : ContinuousOn (fun x => p x * m x ^ 2 / (2 * x)) (Icc x0 b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; have := hp x hx; positivity
  have c4 : ContinuousOn (fun x => (1 - 2 * p x * m x ^ 2 / (m x ^ 2 - x)) / x) (Icc x0 b) := by
    apply ContinuousOn.div _ (by fun_prop) (fun x hx => (hp x hx).ne')
    apply ContinuousOn.sub (by fun_prop)
    apply ContinuousOn.div (by fun_prop) (by fun_prop) hD'
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn c2
  obtain ⟨C3, hC3⟩ := isCompact_Icc.exists_bound_of_continuousOn c3
  obtain ⟨C4, hC4⟩ := isCompact_Icc.exists_bound_of_continuousOn c4
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun x => ((3 - lam * m x, p x * m x ^ 2 - x) : ℝ × ℝ))
    (f' := fun x => ((-(lam * fM lam x (m x) (p x)),
      fP lam x (m x) (p x) * m x ^ 2 + p x * (2 * m x * fM lam x (m x) (p x)) - 1) : ℝ × ℝ))
    (K := (C1 + C2) + (C3 + C4)) (a := x0) (b := b) (by fun_prop) ?_ (by simp [h1, h2]) ?_
  · intro x hx
    have := congrArg Prod.fst (key x hx)
    simp only [Prod.fst_zero] at this
    linarith
  · intro x hx
    obtain ⟨hM, hP⟩ := hsol x hx
    apply HasDerivAt.hasDerivWithinAt
    apply HasDerivAt.prodMk
    · have := (hasDerivAt_const x (3:ℝ)).fun_sub (hM.const_mul lam)
      convert this using 1; ring
    · have := (hP.fun_mul (hM.fun_pow 2)).fun_sub (hasDerivAt_id' x)
      convert this using 1; simp
  · intro x hx
    have hxI : x ∈ Icc x0 b := ⟨hx.1, hx.2.le⟩
    have b1 := hC1 x hxI
    have b2 := hC2 x hxI
    have b3 := hC3 x hxI
    have b4 := hC4 x hxI

    rw [shoot_fried1 (hp x hxI) (hD' x hxI), shoot_fried2 (hp x hxI) (hD' x hxI)]
    set f : ℝ × ℝ := (3 - lam * m x, p x * m x ^ 2 - x) with hf
    have n1 : ‖3 - lam * m x‖ ≤ ‖f‖ := norm_fst_le f
    have n2 : ‖p x * m x ^ 2 - x‖ ≤ ‖f‖ := norm_snd_le f
    have p1 := (norm_nonneg _).trans b1
    have p2 := (norm_nonneg _).trans b2
    have p3 := (norm_nonneg _).trans b3
    have p4 := (norm_nonneg _).trans b4
    have hN := norm_nonneg f
    have two : ∀ A B u v C D : ℝ, ‖A‖ ≤ C → ‖B‖ ≤ D → ‖u‖ ≤ ‖f‖ → ‖v‖ ≤ ‖f‖ →
        ‖A * u + B * v‖ ≤ (C + D) * ‖f‖ := by
      intro A B u v C D hA hB hu hv
      calc ‖A * u + B * v‖ ≤ ‖A * u‖ + ‖B * v‖ := norm_add_le _ _
        _ = ‖A‖ * ‖u‖ + ‖B‖ * ‖v‖ := by rw [norm_mul, norm_mul]
        _ ≤ C * ‖f‖ + D * ‖f‖ := add_le_add
            (mul_le_mul hA hu (norm_nonneg _) ((norm_nonneg _).trans hA))
            (mul_le_mul hB hv (norm_nonneg _) ((norm_nonneg _).trans hB))
        _ = _ := by ring
    rw [norm_prod_le_iff]
    constructor
    · refine (two _ _ _ _ _ _ b1 b2 n1 n2).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hN
    · refine (two _ _ _ _ _ _ b3 b4 n1 n2).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hN

/-- the properties of a single trajectory of the left flow used in the shooting argument -/
structure ShootFlow (lam c : ℝ) (m p : ℝ → ℝ) : Prop where
  hl : lam ∈ Icc (2:ℝ) 3
  hc : c ∈ Ioo (1/2:ℝ) 1
  cm : ContinuousOn m (Ioc 0 1)
  cp : ContinuousOn p (Ioc 0 1)
  m1 : m 1 = 1
  p1 : p 1 = 1
  pnear : ∀ᶠ x in 𝓝[<] (1:ℝ), p x < 1
  pos : ∀ q ∈ Ioc (0:ℝ) 1, 0 < p q
  sub : ∀ q ∈ Ioo (0:ℝ) 1, c < m q → q < m q ^ 2
  sol : ∀ q ∈ Ioo (0:ℝ) 1, c < m q → lam * m q ≤ 3 → p q ≤ 1 → SolAt lam m p q

variable {lam c : ℝ} {m p : ℝ → ℝ}

theorem ShootFlow.p_lt_one (F : ShootFlow lam c m p) {a : ℝ} (ha : 0 < a)
    (hb : ∀ x ∈ Icc a 1, c < m x ∧ lam * m x ≤ 3) : ∀ x ∈ Ico a 1, p x < 1 := by
  obtain ⟨hl1, hl2⟩ := F.hl
  obtain ⟨hc1, hc2⟩ := F.hc
  intro x0 hx0
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 F.pnear
  have hl : l < 1 := hl
  -- the last bad point
  have hsub : Icc x0 (max x0 l) ⊆ Ioc (0:ℝ) 1 := fun y hy =>
    ⟨ha.trans_le (hx0.1.trans hy.1), hy.2.trans (max_le hx0.2.le hl.le)⟩
  have hK : IsCompact (Icc x0 (max x0 l) ∩ p ⁻¹' Ici 1) := by
    apply isCompact_Icc.of_isClosed_subset _ inter_subset_left
    exact (F.cp.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨x1, ⟨hx1, hx1p⟩, hmax⟩ := hK.exists_isGreatest ⟨x0, ⟨le_rfl, le_max_left _ _⟩, hcon⟩
  have hx11 : x1 < 1 := hx1.2.trans_lt (max_lt hx0.2 hl)
  have hx1a : a ≤ x1 := hx0.1.trans hx1.1
  have hx10 : 0 < x1 := ha.trans_le hx1a
  have hlt : ∀ y ∈ Ioo x1 1, p y < 1 := by
    intro y hy
    by_contra hy1
    push Not at hy1
    rcases le_or_gt y (max x0 l) with h | h
    · exact absurd (hmax ⟨⟨hx1.1.trans hy.1.le, h⟩, hy1⟩) (not_le.2 hy.1)
    · exact absurd (hl' ⟨(le_max_right _ _).trans_lt h, hy.2⟩) (not_lt.2 hy1)
  have hmono : StrictMonoOn p (Icc x1 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (F.cp.mono fun y hy => ⟨hx10.trans_le hy.1, hy.2⟩)
    intro y hy
    rw [interior_Icc] at hy
    have hy0 : 0 < y := hx10.trans hy.1
    have hby := hb y ⟨hx1a.trans hy.1.le, hy.2.le⟩
    rw [(F.sol y ⟨hy0, hy.2⟩ hby.1 hby.2 (hlt y hy).le).hP.deriv]
    have := F.pos y ⟨hy0, hy.2.le⟩
    have h2 : 0 < lam * m y - 1 := by nlinarith [hby.1]
    unfold fP
    positivity
  have := hmono ⟨le_rfl, hx11.le⟩ ⟨hx11.le, le_rfl⟩ hx11
  rw [F.p1] at this
  exact absurd hx1p (not_le.2 this)

theorem ShootFlow.solAt (F : ShootFlow lam c m p) {a : ℝ} (ha : 0 < a)
    (hb : ∀ x ∈ Icc a 1, c < m x ∧ lam * m x ≤ 3) : ∀ x ∈ Ico a 1, SolAt lam m p x :=
  fun x hx => F.sol x ⟨ha.trans_le hx.1, hx.2⟩ (hb x ⟨hx.1, hx.2.le⟩).1 (hb x ⟨hx.1, hx.2.le⟩).2
    (F.p_lt_one ha hb x hx).le

theorem ShootFlow.cont_fM (F : ShootFlow lam c m p) {a b : ℝ} (ha : 0 < a) (hb1 : b < 1)
    (hb : ∀ x ∈ Icc a b, c < m x) : ContinuousOn (fun x => fM lam x (m x) (p x)) (Icc a b) := by
  have hs : Icc a b ⊆ Ioc (0:ℝ) 1 := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans hb1.le⟩
  have hm := F.cm.mono hs
  have hp := F.cp.mono hs
  unfold fM
  apply ContinuousOn.div
  · apply ContinuousOn.add
    · fun_prop
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx
      exact (sub_pos.2 (F.sub x ⟨ha.trans_le hx.1, hx.2.trans_lt hb1⟩ (hb x hx))).ne'
  · fun_prop
  · intro x hx
    have := ha.trans_le hx.1
    positivity

/-- If `M' > 0` at some point, it stays positive on the left of this point. -/
theorem ShootFlow.persist (F : ShootFlow lam c m p) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb1 : b < 1) (hc : ∀ x ∈ Icc a 1, c < m x) (h3 : ∀ x ∈ Icc b 1, lam * m x ≤ 3)
    (h3b : lam * m b < 3) (hd : 0 < fM lam b (m b) (p b)) :
    ∀ x ∈ Icc a b, lam * m x < 3 := by
  obtain ⟨hl1, hl2⟩ := F.hl
  obtain ⟨hc1, hc2⟩ := F.hc
  have hs : Icc a b ⊆ Ioc (0:ℝ) 1 := fun y hy => ⟨ha.trans_le hy.1, hy.2.trans hb1.le⟩
  have hcf := F.cont_fM ha hb1 (fun x hx => hc x ⟨hx.1, hx.2.trans hb1.le⟩)
  have hcm : ContinuousOn (fun x => lam * m x) (Icc a b) := by
    have := F.cm.mono hs
    fun_prop
  -- set of bad points
  have hK : IsCompact ((Icc a b ∩ (fun x => lam * m x) ⁻¹' Ici 3) ∪
      (Icc a b ∩ (fun x => fM lam x (m x) (p x)) ⁻¹' Iic 0)) := by
    apply isCompact_Icc.of_isClosed_subset _ (union_subset inter_subset_left inter_subset_left)
    exact (hcm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
      (hcf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0, hx03⟩ := hcon
  obtain ⟨x1, hx1, hmax⟩ := hK.exists_isGreatest ⟨x0, Or.inl ⟨hx0, hx03⟩⟩
  have hx1I : x1 ∈ Icc a b := by rcases hx1 with h | h <;> exact h.1
  have hx10 : 0 < x1 := ha.trans_le hx1I.1
  have hx1b : x1 < b := by
    refine lt_of_le_of_ne hx1I.2 ?_
    rintro rfl
    rcases hx1 with h | h
    · exact absurd h.2 (not_le.2 h3b)
    · exact absurd h.2 (not_le.2 hd)
  have hgood : ∀ y ∈ Ioc x1 b, lam * m y < 3 ∧ 0 < fM lam y (m y) (p y) := by
    intro y hy
    have hyI : y ∈ Icc a b := ⟨hx1I.1.trans hy.1.le, hy.2⟩
    constructor
    · by_contra h
      exact absurd (hmax (Or.inl ⟨hyI, not_lt.1 h⟩)) (not_le.2 hy.1)
    · by_contra h
      exact absurd (hmax (Or.inr ⟨hyI, not_lt.1 h⟩)) (not_le.2 hy.1)
  have hgood' : ∀ y ∈ Ioc x1 1, lam * m y ≤ 3 := by
    intro y hy
    rcases le_or_gt y b with h | h
    · exact (hgood y ⟨hy.1, h⟩).1.le
    · exact h3 y ⟨h.le, hy.2⟩
  have hmono : StrictMonoOn m (Icc x1 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (F.cm.mono ((Icc_subset_Icc_left hx1I.1).trans hs))
    intro y hy
    rw [interior_Icc] at hy
    have hs := F.solAt (hx10.trans hy.1) (fun x hx => ⟨hc x ⟨hx1I.1.trans (hy.1.le.trans hx.1), hx.2⟩,
      hgood' x ⟨hy.1.trans_le hx.1, hx.2⟩⟩) y ⟨le_rfl, hy.2.trans hb1⟩
    rw [hs.hM.deriv]
    exact (hgood y ⟨hy.1, hy.2.le⟩).2
  have hm1 : m x1 < m b := hmono ⟨le_rfl, hx1b.le⟩ ⟨hx1b.le, le_rfl⟩ hx1b
  have h31 : lam * m x1 < 3 := by nlinarith
  have hall : ∀ x ∈ Icc x1 1, c < m x ∧ lam * m x ≤ 3 := by
    intro x hx
    refine ⟨hc x ⟨hx1I.1.trans hx.1, hx.2⟩, ?_⟩
    rcases hx.1.eq_or_lt with h | h
    · rw [← h]; exact h31.le
    · exact hgood' x ⟨h, hx.2⟩
  have hx11 : x1 < 1 := hx1b.trans hb1
  have hsol := F.solAt hx10 hall x1 ⟨le_rfl, hx11⟩
  have hp1 := F.p_lt_one hx10 hall x1 ⟨le_rfl, hx11⟩
  have hcx := (hall x1 ⟨le_rfl, hx11.le⟩).1
  have hD := F.sub x1 ⟨hx10, hx11⟩ hcx
  have hle : fM lam x1 (m x1) (p x1) ≤ 0 := by
    rcases hx1 with h | h
    · exact absurd h.2 (not_le.2 h31)
    · exact h.2
  -- nonnegativity by continuity
  have hNe : (𝓝[Ioc x1 b] x1).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hx1b]; infer_instance
  have hge : 0 ≤ fM lam x1 (m x1) (p x1) := by
    have ht : Tendsto (fun x => fM lam x (m x) (p x)) (𝓝[Ioc x1 b] x1)
        (𝓝 (fM lam x1 (m x1) (p x1))) :=
      (hcf x1 hx1I).mono_left (nhdsWithin_mono _ fun y hy => ⟨hx1I.1.trans hy.1.le, hy.2⟩)
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun y hy => (hgood y hy).2.le)
  have h0 := le_antisymm hle hge
  have hder := hasDerivAt_fM_of_crit hsol hx10 hD.ne' h0
  have hneg := crit_neg_left hx10 (by linarith) hD hp1 h31 h0
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
    (nhdsWithin_mono x1 (fun y (hy : y ∈ Ioc x1 b) => (ne_of_gt hy.1 : y ≠ x1)))
  obtain ⟨y, hy1, hy2⟩ := ((hslope.eventually (eventually_lt_nhds hneg)).and
    eventually_mem_nhdsWithin).exists
  have h5 := (hgood y hy2).2
  rw [slope_def_field, h0, sub_zero] at hy1
  exact absurd (div_pos h5 (sub_pos.2 hy2.1)) (not_lt.2 hy1.le)

/-- first shooting set -/
def ShootA (lam c : ℝ) (m : ℝ → ℝ) : Prop :=
  ∃ q ∈ Ioo (0:ℝ) 1, 3 < lam * m q ∧ ∀ x ∈ Icc q 1, c < m x

/-- second shooting set -/
def ShootB (lam c : ℝ) (m : ℝ → ℝ) : Prop :=
  ∃ d q1 : ℝ, 0 < d ∧ d < q1 ∧ q1 ≤ 1 ∧ m d < m q1 ∧ ∀ x ∈ Icc d 1, c < m x ∧ lam * m x < 3

theorem ShootFlow.disjoint (F : ShootFlow lam c m p) (hA : ShootA lam c m)
    (hB : ShootB lam c m) : False := by
  obtain ⟨q, ⟨hq0, hq1⟩, hq3, hqc⟩ := hA
  obtain ⟨d, q1, hd0, hdq, hq11, hlt, hbox⟩ := hB
  have hsol := F.solAt hd0 (fun x hx => ⟨(hbox x hx).1, (hbox x hx).2.le⟩)
  obtain ⟨q2, hq2, hq2'⟩ := exists_hasDerivAt_eq_slope m (fun x => fM lam x (m x) (p x)) hdq
    (F.cm.mono fun y hy => ⟨hd0.trans_le hy.1, hy.2.trans hq11⟩)
    (fun x hx => (hsol x ⟨hx.1.le, hx.2.trans_le hq11⟩).hM)
  have hpos : 0 < fM lam q2 (m q2) (p q2) := by
    rw [hq2']; exact div_pos (sub_pos.2 hlt) (sub_pos.2 hdq)
  rcases le_or_gt d q with h | h
  · exact absurd (hbox q ⟨h, hq1.le⟩).2 (not_lt.2 hq3.le)
  · have := F.persist hq0 (h.le.trans hq2.1.le) (hq2.2.trans_le hq11) hqc
      (fun x hx => (hbox x ⟨hq2.1.le.trans hx.1, hx.2⟩).2.le)
      (hbox q2 ⟨hq2.1.le, (hq2.2.trans_le hq11).le⟩).2 hpos q ⟨le_rfl, h.le.trans hq2.1.le⟩
    exact absurd this (not_lt.2 hq3.le)

/-- extending the region where `c < m` a little to the left -/
theorem ShootFlow.extend (F : ShootFlow lam c m p) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1)
    (hc : ∀ x ∈ Icc q 1, c < m x) : ∃ a ∈ Ioo 0 q, ∀ x ∈ Icc a 1, c < m x := by
  have hca : ContinuousAt m q := F.cm.continuousAt (Ioc_mem_nhds hq.1 hq.2)
  have h1 : ∀ᶠ x in 𝓝 q, c < m x := hca.eventually (eventually_gt_nhds (hc q ⟨le_rfl, hq.2.le⟩))
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  have hmax : max 0 l < q := max_lt hq.1 hl
  obtain ⟨a, ha1, ha2⟩ := exists_between hmax
  refine ⟨a, ⟨(le_max_left _ _).trans_lt ha1, ha2⟩, fun x hx => ?_⟩
  rcases le_or_gt q x with h | h
  · exact hc x ⟨h, hx.2⟩
  · exact hlu ⟨((le_max_right _ _).trans_lt ha1).trans_le hx.1, h.trans hu⟩

theorem ShootFlow.lt_three (F : ShootFlow lam c m p) (hl : lam < 3) (hA : ¬ ShootA lam c m)
    {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (hc : ∀ x ∈ Icc q 1, c < m x) : lam * m q < 3 := by
  have hle : ∀ a ∈ Ioo (0:ℝ) 1, (∀ x ∈ Icc a 1, c < m x) → ∀ x ∈ Icc a 1, lam * m x ≤ 3 := by
    intro a ha hca x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h, F.m1]; linarith
    · by_contra h3
      exact hA ⟨x, ⟨ha.1.trans_le hx.1, h⟩, not_le.1 h3, fun y hy => hca y ⟨hx.1.trans hy.1, hy.2⟩⟩
  obtain ⟨a, ha, hac⟩ := F.extend hq hc
  have ha1 : a ∈ Ioo (0:ℝ) 1 := ⟨ha.1, ha.2.trans hq.2⟩
  have h3 := hle a ha1 hac
  refine lt_of_le_of_ne (h3 q ⟨ha.2.le, hq.2.le⟩) fun heq => ?_
  have hsol := F.solAt ha.1 (fun x hx => ⟨hac x hx, h3 x hx⟩)
  have hl0 : 0 < lam := by linarith [F.hl.1]
  have hmax : IsLocalMax m q := by
    filter_upwards [Ioo_mem_nhds ha.2 hq.2] with x hx
    have := h3 x ⟨hx.1.le, hx.2.le⟩
    rw [← heq] at this
    exact le_of_mul_le_mul_left this hl0
  have hsq := hsol q ⟨ha.2.le, hq.2⟩
  have hzero := hmax.hasDerivAt_eq_zero hsq.hM
  have hD := F.sub q hq (hc q ⟨le_rfl, hq.2.le⟩)
  have hm0 : 0 < m q := by linarith [hc q ⟨le_rfl, hq.2.le⟩, F.hc.1]
  have hrel := crit_relation hq.1 hm0 hD.ne' hzero
  rw [heq] at hrel
  have hrel' : p q * m q ^ 2 = q := by linarith
  have hconst : ∀ x ∈ Ico q 1, lam * m x = 3 := by
    intro x hx
    have hs : Icc q x ⊆ Ioc (0:ℝ) 1 := fun y hy => ⟨hq.1.trans_le hy.1, hy.2.trans hx.2.le⟩
    exact shoot_friedman hq.1 (F.cm.mono hs) (F.cp.mono hs)
      (fun y hy => F.sub y ⟨hq.1.trans_le hy.1, hy.2.trans_lt hx.2⟩ (hc y ⟨hy.1, (hs hy).2⟩))
      (fun y hy => hsol y ⟨ha.2.le.trans hy.1, hy.2.trans hx.2⟩) heq hrel' x ⟨hx.1, le_rfl⟩
  have hNe : (𝓝[Ico q 1] (1:ℝ)).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hq.2]; infer_instance
  have ht : Tendsto (fun x => lam * m x) (𝓝[Ico q 1] 1) (𝓝 (lam * m 1)) :=
    ((F.cm 1 ⟨one_pos, le_rfl⟩).mono_left
      (nhdsWithin_mono _ fun y hy => ⟨hq.1.trans_le hy.1, hy.2.le⟩)).const_mul lam
  have ht' : Tendsto (fun x => lam * m x) (𝓝[Ico q 1] 1) (𝓝 3) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy => (hconst y hy).symm)
  have := tendsto_nhds_unique ht ht'
  rw [F.m1] at this
  linarith

theorem ShootFlow.final (F : ShootFlow lam c m p) (hl : lam < 3) (hA : ¬ ShootA lam c m)
    (hB : ¬ ShootB lam c m) :
    (∀ q ∈ Ioo (0:ℝ) 1, SolAt lam m p q ∧ 1 ≤ m q ∧ lam * m q ≤ 3 ∧ 0 < p q ∧ p q < 1) ∧
      AntitoneOn m (Ioo 0 1) := by
  have hlt : ∀ q, 0 < q → q ≤ 1 → (∀ x ∈ Icc q 1, c < m x) → ∀ x ∈ Icc q 1, lam * m x < 3 := by
    intro q hq hq1 hc x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h, F.m1]; linarith
    · exact F.lt_three hl hA ⟨hq.trans_le hx.1, h⟩ fun y hy => hc y ⟨hx.1.trans hy.1, hy.2⟩
  have hanti : ∀ d q1, 0 < d → d ≤ q1 → q1 ≤ 1 → (∀ x ∈ Icc d 1, c < m x) → m q1 ≤ m d := by
    intro d q1 hd hdq hq1 hc
    rcases hdq.eq_or_lt with h | h
    · rw [h]
    · by_contra hcon
      exact hB ⟨d, q1, hd, h, hq1, not_le.1 hcon,
        fun x hx => ⟨hc x hx, hlt d hd (hdq.trans hq1) hc x hx⟩⟩
  have hcall : ∀ x ∈ Ioc (0:ℝ) 1, c < m x := by
    intro x hx
    by_contra hcon
    have hs : Icc x 1 ⊆ Ioc (0:ℝ) 1 := fun y hy => ⟨hx.1.trans_le hy.1, hy.2⟩
    have hK : IsCompact (Icc x 1 ∩ m ⁻¹' Iic c) :=
      isCompact_Icc.of_isClosed_subset
        ((F.cm.mono hs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨x1, ⟨hx1, hx1c⟩, hmax⟩ := hK.exists_isGreatest ⟨x, ⟨le_rfl, hx.2⟩, not_lt.1 hcon⟩
    have hx1c : m x1 ≤ c := hx1c
    have hx11 : x1 < 1 := by
      refine lt_of_le_of_ne hx1.2 ?_
      rintro rfl
      rw [F.m1] at hx1c
      linarith [F.hc.2]
    have hge : ∀ y ∈ Ioc x1 1, 1 ≤ m y := by
      intro y hy
      rw [← F.m1]
      apply hanti y 1 (hx.1.trans_le (hx1.1.trans hy.1.le)) hy.2 le_rfl
      intro z hz
      by_contra h
      exact absurd (hmax ⟨⟨hx1.1.trans (hy.1.le.trans hz.1), hz.2⟩, not_lt.1 h⟩)
        (not_le.2 (hy.1.trans_le hz.1))
    have hNe : (𝓝[Ioc x1 1] x1).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hx11]; infer_instance
    have ht : Tendsto m (𝓝[Ioc x1 1] x1) (𝓝 (m x1)) :=
      (F.cm x1 (hs hx1)).mono_left
        (nhdsWithin_mono _ fun y hy => ⟨hx.1.trans_le (hx1.1.trans hy.1.le), hy.2⟩)
    have := ge_of_tendsto ht (eventually_mem_nhdsWithin.mono hge)
    linarith [F.hc.2]
  have hcI : ∀ q, 0 < q → ∀ x ∈ Icc q 1, c < m x := fun q hq x hx =>
    hcall x ⟨hq.trans_le hx.1, hx.2⟩
  refine ⟨fun q hq => ?_, fun x hx y hy hxy => hanti x y hx.1 hxy hy.2.le (hcI x hx.1)⟩
  have hbox : ∀ x ∈ Icc q 1, c < m x ∧ lam * m x ≤ 3 := fun x hx =>
    ⟨hcI q hq.1 x hx, (hlt q hq.1 hq.2.le (hcI q hq.1) x hx).le⟩
  refine ⟨F.solAt hq.1 hbox q ⟨le_rfl, hq.2⟩, ?_, (hbox q ⟨le_rfl, hq.2.le⟩).2,
    F.pos q ⟨hq.1, hq.2.le⟩, F.p_lt_one hq.1 hbox q ⟨le_rfl, hq.2⟩⟩
  rw [← F.m1]
  exact hanti q 1 hq.1 hq.2.le le_rfl (hcI q hq.1)

theorem shoot_open_forall {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 2 3 ×ˢ Ioc 0 1)) {d : ℝ} (hd : 0 < d) (c : ℝ) :
    IsOpen {l : Icc (2:ℝ) 3 | ∀ x ∈ Icc d 1, c < g l x} := by
  have hcont : Continuous (fun z : Icc (2:ℝ) 3 × Icc d 1 => g z.1 z.2) :=
    hg.comp_continuous (f := fun z : Icc (2:ℝ) 3 × Icc d 1 => ((z.1 : ℝ), (z.2 : ℝ))) (by fun_prop)
      fun z => ⟨z.1.2, hd.trans_le z.2.2.1, z.2.2.2⟩
  rw [isOpen_iff_mem_nhds]
  intro l hl
  have := (isCompact_univ (X := Icc d (1:ℝ))).eventually_forall_of_forall_eventually (x₀ := l)
    (P := fun l x => c < g l x)
    (fun y _ => hcont.continuousAt.eventually (eventually_gt_nhds (hl y y.2)))
  filter_upwards [this] with l' hl' x hx
  exact hl' ⟨x, hx⟩ (mem_univ _)

theorem shoot_open_at {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Icc 2 3 ×ˢ Ioc 0 1)) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    Continuous (fun l : Icc (2:ℝ) 3 => g l x) :=
  hg.comp_continuous (f := fun l : Icc (2:ℝ) 3 => ((l : ℝ), x)) (by fun_prop) fun l => ⟨l.2, hx⟩

theorem shoot_open_A {m : ℝ → ℝ → ℝ} {c : ℝ}
    (hm : ContinuousOn (Function.uncurry m) (Icc 2 3 ×ˢ Ioc 0 1)) :
    IsOpen {l : Icc (2:ℝ) 3 | ShootA l c (m l)} := by
  rw [isOpen_iff_mem_nhds]
  rintro l ⟨q, hq, h3, hc⟩
  have h1 := (shoot_open_forall hm hq.1 c).mem_nhds hc
  have hcont : Continuous (fun l : Icc (2:ℝ) 3 => (l:ℝ) * m l q) :=
    continuous_subtype_val.mul (shoot_open_at hm ⟨hq.1, hq.2.le⟩)
  filter_upwards [h1, hcont.continuousAt.eventually (eventually_gt_nhds h3)] with l' h1' h2'
  exact ⟨q, hq, h2', h1'⟩

theorem shoot_open_B {m : ℝ → ℝ → ℝ} {c : ℝ}
    (hm : ContinuousOn (Function.uncurry m) (Icc 2 3 ×ˢ Ioc 0 1)) :
    IsOpen {l : Icc (2:ℝ) 3 | ShootB l c (m l)} := by
  rw [isOpen_iff_mem_nhds]
  rintro l ⟨d, q1, hd, hdq, hq1, hlt, hbox⟩
  have hm' : ContinuousOn (Function.uncurry fun l x => -(l * m l x)) (Icc 2 3 ×ˢ Ioc 0 1) :=
    (continuousOn_fst.mul hm).neg
  have h1 := (shoot_open_forall hm hd c).mem_nhds fun x hx => (hbox x hx).1
  have h2 := (shoot_open_forall hm' hd (-3)).mem_nhds fun x hx => neg_lt_neg (hbox x hx).2
  have c1 := shoot_open_at hm (x := d) ⟨hd, hdq.le.trans hq1⟩
  have c2 := shoot_open_at hm (x := q1) ⟨hd.trans hdq, hq1⟩
  filter_upwards [h1, h2, (isOpen_lt c1 c2).mem_nhds hlt] with l' h1' h2' h3'
  exact ⟨d, q1, hd, hdq, hq1, h3', fun x hx => ⟨h1' x hx, neg_lt_neg_iff.1 (h2' x hx)⟩⟩

theorem shoot_lt_left {f : ℝ → ℝ} {f' a : ℝ} (hf : HasDerivAt f f' a) (h : 0 < f') :
    ∀ᶠ x in 𝓝[<] a, f x < f a := by
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono a (fun y (hy : y ∈ Iio a) => (ne_of_lt hy : y ≠ a)))
  filter_upwards [hslope.eventually (eventually_gt_nhds h), self_mem_nhdsWithin] with y hy hya
  rw [slope_def_field] at hy
  have hya : y - a < 0 := sub_neg.2 hya
  by_contra hcon
  exact absurd hy (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith) hya.le))

theorem exists_critical {r : ℝ} {M P : ℝ → ℝ → ℝ} (h : SonicFamily r M P) :
    ∃ lam ∈ Ioo (2:ℝ) 3, ∃ s ∈ Ioo 0 r, ∃ m p : ℝ → ℝ,
      (∀ q ∈ Icc (1 - s) 1, m q = M lam q ∧ p q = P lam q) ∧
      (∀ q ∈ Ioo (0:ℝ) 1, SolAt lam m p q ∧ 1 ≤ m q ∧ lam * m q ≤ 3 ∧ 0 < p q ∧ p q < 1) ∧
      AntitoneOn m (Ioo 0 1) := by
  obtain ⟨s, hs, c, hc, hsc, m, p, hm, hp, hnear, hpos, hsol⟩ := exists_leftFlow h
  have hr := h.r_le
  have h1s : (1:ℝ) ∈ Icc (1 - s) 1 := ⟨by linarith [hs.1], le_rfl⟩
  have hnb : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Ioo (1 - s) 1 :=
    Ioo_mem_nhdsLT (by linarith [hs.1])
  have F : ∀ lam ∈ Icc (2:ℝ) 3, ShootFlow lam c (m lam) (p lam) := by
    intro lam hl
    refine ⟨hl, hc, ?_, ?_, ?_, ?_, ?_, hpos lam hl, ?_, ?_⟩
    · exact hm.comp (f := fun x => (lam, x)) (by fun_prop) fun x hx => ⟨hl, hx⟩
    · exact hp.comp (f := fun x => (lam, x)) (by fun_prop) fun x hx => ⟨hl, hx⟩
    · rw [(hnear lam hl 1 h1s).1, h.M_one lam hl]
    · rw [(hnear lam hl 1 h1s).2.1, h.P_one lam hl]
    · have h2 := shoot_lt_left (h.dP_one lam hl) (by linarith [hl.1])
      rw [h.P_one lam hl] at h2
      filter_upwards [h2, hnb] with x hx hx2
      rwa [(hnear lam hl x ⟨hx2.1.le, hx2.2.le⟩).2.1]
    · intro q hq hcq
      rcases lt_or_ge q (1 - s) with h2 | h2
      · nlinarith [hc.1]
      · rw [(hnear lam hl q ⟨h2, hq.2.le⟩).1]
        exact h.left lam hl q ⟨by linarith [hs.2], hq.2⟩
    · intro q hq h2 h3 h4
      exact hsol lam hl q hq h2.le (by nlinarith [hl.1, hc.1]) h4
  have hA3 : ShootA 3 c (m 3) := by
    have h3 : (3:ℝ) ∈ Icc (2:ℝ) 3 := ⟨by norm_num, le_rfl⟩
    have h2 := shoot_lt_left (h.dM_one 3 h3).fun_neg (by norm_num)
    obtain ⟨x, hx, hx2⟩ := (h2.and hnb).exists
    rw [h.M_one 3 h3] at hx
    refine ⟨x, ⟨by linarith [hx2.1, hs.2], hx2.2⟩, ?_, fun y hy => ?_⟩
    · rw [(hnear 3 h3 x ⟨hx2.1.le, hx2.2.le⟩).1]; linarith
    · exact (hnear 3 h3 y ⟨hx2.1.le.trans hy.1, hy.2⟩).2.2.1
  have hB2 : ShootB 2 c (m 2) := by
    have h2 : (2:ℝ) ∈ Icc (2:ℝ) 3 := ⟨le_rfl, by norm_num⟩
    obtain ⟨d, hd, hd1⟩ := h.crit
    obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hd.2 (by linarith [hs.1] : 1 - s < 1))
    have hdx := (le_max_left _ _).trans_lt hx1
    have hsx := (le_max_right _ _).trans_lt hx1
    refine ⟨x, 1, by linarith [hs.2], hx2, le_rfl, ?_, fun y hy => ?_⟩
    · rw [(F 2 h2).m1, (hnear 2 h2 x ⟨hsx.le, hx2.le⟩).1]
      exact hd1 x ⟨hdx, hx2⟩
    · obtain ⟨e1, -, e3, -⟩ := hnear 2 h2 y ⟨hsx.le.trans hy.1, hy.2⟩
      refine ⟨e3, ?_⟩
      rcases hy.2.eq_or_lt with hy1 | hy1
      · rw [hy1, (F 2 h2).m1]; norm_num
      · rw [e1]; linarith [hd1 y ⟨hdx.trans_le hy.1, hy1⟩]
  have : PreconnectedSpace (Icc (2:ℝ) 3) := Subtype.preconnectedSpace isPreconnected_Icc
  have hex : ∃ lam ∈ Icc (2:ℝ) 3, ¬ ShootA lam c (m lam) ∧ ¬ ShootB lam c (m lam) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨l, hlA, hlB⟩ := nonempty_inter (shoot_open_A (c := c) hm) (shoot_open_B (c := c) hm)
      (eq_univ_of_forall fun l => by
        by_cases hA : ShootA l c (m l)
        · exact Or.inl hA
        · exact Or.inr (hcon l l.2 hA))
      ⟨⟨3, ⟨by norm_num, le_rfl⟩⟩, hA3⟩ ⟨⟨2, ⟨le_rfl, by norm_num⟩⟩, hB2⟩
    exact (F l l.2).disjoint hlA hlB
  obtain ⟨lam, hl, hA, hB⟩ := hex
  have hl3 : lam < 3 := lt_of_le_of_ne hl.2 (by rintro rfl; exact hA hA3)
  have hl2 : 2 < lam := lt_of_le_of_ne hl.1 (by rintro rfl; exact hB hB2)
  obtain ⟨r1, r2⟩ := (F lam hl).final hl3 hA hB
  exact ⟨lam, ⟨hl2, hl3⟩, s, hs, m lam, p lam,
    fun q hq => ⟨(hnear lam hl q hq).1, (hnear lam hl q hq).2.1⟩, r1, r2⟩

end LarsonPenston
