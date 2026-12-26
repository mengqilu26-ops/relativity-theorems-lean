import BDNK.Shock.E1.Algebra
import BDNK.Shock.E1.Flow

/-! # Uniqueness of the connecting orbit for `e = 1` -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace BDNK.Shock.E1

/-- A function with negative derivative at its zeros that is positive at `x₁` is positive before. -/
private theorem pos_back {g g' : ℝ → ℝ} (hg : Continuous g) {x₁ : ℝ}
    (hd : ∀ x ≤ x₁, HasDerivAt g (g' x) x)
    (hz : ∀ T < x₁, (∀ s, T < s → s ≤ x₁ → 0 < g s) → g T = 0 → g' T < 0) (h1 : 0 < g x₁) :
    ∀ x ≤ x₁, 0 < g x := by
  intro x hx
  by_contra hc
  obtain ⟨T, hT1, hT2, hT3, hT4⟩ := first_exit (y := fun t => ((0 : ℝ), g (-t))) (by fun_prop)
    (O := {z | 0 < z.2}) (isOpen_lt continuous_const continuous_snd) (t₀ := -x₁) (t₁ := -x)
    (by linarith) (by simpa using h1) (by simpa using hc)
  simp only [mem_ofPred_eq, not_lt] at hT3 hT4
  have hpos : ∀ s, -T < s → s ≤ x₁ → 0 < g s := fun s hs hs1 => by
    have := hT4 (-s) (by linarith) (by linarith)
    simpa using this
  have h0 : 0 ≤ g (-T) := by
    refine ge_of_tendsto (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (-T)))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show -T < x₁ by linarith)] with s hs
    exact (hpos s hs.1 hs.2.le).le
  have h2 : g (-T) = 0 := le_antisymm hT3 h0
  have h3 := hz (-T) (by linarith) hpos h2
  have h4 : HasDerivAt (fun t => g (-t)) (-(g' (-T))) T := by
    have := (hd (-T) (by linarith)).comp T (hasDerivAt_neg T)
    simpa [Function.comp_def] using this
  have := deriv_nonpos_of_left hT1 h4 h2 (fun s hs hs' => (hT4 s hs hs').le)
  linarith

/-- Just before a zero with negative derivative a function is positive. -/
private theorem pos_before {g : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt g d x) (h0 : 0 ≤ g x) (hn : d < 0) :
    ∀ᶠ s in 𝓝[<] x, 0 < g s := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono x (show Iio x ⊆ {x}ᶜ from fun s hs => ne_of_lt hs))
  filter_upwards [h.eventually_lt_const hn, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hs')] at hs
  linarith

/-- The behaviour near `-∞` of `V' = kM`, `V → m`, if `M' < 0` where `M = 0`, `V < m`. -/
private theorem back {V M k M' : ℝ → ℝ} {m X : ℝ} (hVc : Continuous V) (hMc : Continuous M)
    (hV : ∀ x ≤ X, HasDerivAt V (k x * M x) x) (hk : ∀ x ≤ X, 0 < k x)
    (hM : ∀ x ≤ X, HasDerivAt M (M' x) x)
    (hz : ∀ x ≤ X, V x < m → M x = 0 → M' x < 0) (hl : Tendsto V atBot (𝓝 m)) :
    ∀ x ≤ X, (V x < m → M x < 0) ∧ (V x = m → M x ≤ 0) := by
  have mono : ∀ x₁ ≤ X, ∀ T ≤ x₁, (∀ s, T < s → s ≤ x₁ → 0 < M s) → V T ≤ V x₁ := by
    intro x₁ hx₁ T hT hp
    refine monotoneOn_of_deriv_nonneg (convex_Icc T x₁) hVc.continuousOn ?_ ?_
      (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    · rw [interior_Icc]
      exact fun s hs => (hV s (by linarith [hs.2])).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hV s (by linarith [hs.2])).deriv]
      exact (mul_pos (hk s (by linarith [hs.2])) (hp s hs.1 hs.2.le)).le
  have core : ∀ x ≤ X, V x < m → ¬ 0 < M x := by
    intro x hx h1 h2
    have h3 := pos_back hMc (fun s hs => hM s (hs.trans hx)) (fun T hT hp h0 =>
      hz T (by linarith) ((mono x hx T hT.le hp).trans_lt h1) h0) h2
    have : m ≤ V x := by
      refine le_of_tendsto hl ?_
      filter_upwards [Iic_mem_atBot x] with s hs
      exact mono x hx s hs (fun t _ ht => h3 t ht)
    linarith
  intro x hx
  constructor
  · intro h1
    refine lt_of_le_of_ne (not_lt.1 (core x hx h1)) fun h0 => ?_
    have e1 := pos_before (hM x hx) h0.ge (hz x hx h1 h0)
    have e2 : ∀ᶠ s in 𝓝[<] x, V s < m :=
      nhdsWithin_le_nhds (hVc.continuousAt.eventually_lt_const h1)
    obtain ⟨s, h2, h3, h4⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
    exact core s ((le_of_lt h4).trans hx) h3 h2
  · intro h1
    refine not_lt.1 fun h0 => ?_
    have e1 := pos_before (g := fun s => m - V s) ((hV x hx).const_sub m) (by simp [h1])
      (neg_lt_zero.2 (mul_pos (hk x hx) h0))
    have e2 : ∀ᶠ s in 𝓝[<] x, 0 < M s :=
      nhdsWithin_le_nhds (hMc.continuousAt.eventually_const_lt h0)
    obtain ⟨s, h2, h3, h4⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
    exact core s ((le_of_lt h4).trans hx) (by linarith) h3

private theorem hasDerivAt_MM {q x k : ℝ} {y : ℝ → ℝ × ℝ} {w : ℝ × ℝ}
    (h : HasDerivAt y (k • w) x) :
    HasDerivAt (fun x => MM q (y x).1 (y x).2) (k * ((1 - 3 * (y x).1 ^ 2) * w.2
      + (-(6 * (y x).1 * (y x).2) + 9 * q * (1 + 3 * (y x).1 ^ 2) - 30 * (y x).1) * w.1)) x := by
  have h1 : HasDerivAt (fun x => (y x).1) (k * w.1) x := h.fst
  have h2 : HasDerivAt (fun x => (y x).2) (k * w.2) x := h.snd
  unfold MM
  have := ((h2.mul (((h1.pow 2).const_mul 3).sub_const 1)).neg.add
    ((h1.const_mul (9 * q)).mul ((h1.pow 2).const_add 1))).sub
    ((((h1.pow 2).const_mul 5).const_add 1).const_mul 3)
  convert this using 1
  simp; ring

/-- The equation for `c = a/(1-V²)`. -/
private theorem Pth.cder {q k x : ℝ} {y : ℝ → ℝ × ℝ} (h : HasDerivAt y (k • dir q (y x)) x)
    (hs : 0 < 1 - (y x).1 ^ 2) :
    HasDerivAt (fun x => (y x).2 / (1 - (y x).1 ^ 2)) (k * (6 * (y x).1 *
      ((y x).2 / (1 - (y x).1 ^ 2)) * (3 - 3 * q * (y x).1 - (y x).2))) x := by
  have h1 : HasDerivAt (fun x => (y x).1) (k * (dir q (y x)).1) x := h.fst
  have h2 : HasDerivAt (fun x => (y x).2) (k * (dir q (y x)).2) x := h.snd
  rw [← cdot (by linarith)]
  refine (h2.div ((h1.pow 2).const_sub 1) hs.ne').congr_deriv ?_
  have hne := hs.ne'
  simp only [Prod.mk.eta, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  field_simp
  ring

private theorem contDiffOn_field {q : ℝ} {κ : ℝ × ℝ → ℝ} (hκ : ContDiffOn ℝ ∞ κ Om) :
    ContDiffOn ℝ 1 (fun z => κ z • dir q z) Om := by
  refine (hκ.of_le (by exact_mod_cast le_top)).smul ?_
  unfold dir MM NN
  refine ContDiffOn.prodMk (by fun_prop) (ContDiffOn.div (by fun_prop) (by fun_prop) ?_)
  intro z hz
  have h1 := hz.1; have h2 := hz.2.1
  nlinarith

/-- The hypotheses on a connecting path. -/
private structure Pth (p m q : ℝ) (κ : ℝ × ℝ → ℝ) (y : ℝ → ℝ × ℝ) : Prop where
  c : Continuous y
  b : ∀ x, (y x).1 < 1 ∧ 0 < (y x).2
  d : ∀ x, y x ∈ Om → HasDerivAt y (κ (y x) • dir q (y x)) x
  l : Tendsto y atBot (𝓝 (m, rst m))
  r : Tendsto y atTop (𝓝 (p, rst p))

variable {p m q : ℝ} {κ : ℝ × ℝ → ℝ} {y : ℝ → ℝ × ℝ}

private theorem rst_pos (h : Par p m q) : 0 < rst m := by
  have h1 := h.m_lt; have h2 := h.m_pos
  have : 0 < 1 - m ^ 2 := by nlinarith
  unfold rst; positivity

private theorem Pth.ne_rest (h : Par p m q) (hκ : ContDiffOn ℝ ∞ κ Om) (H : Pth p m q κ y) (x : ℝ) :
    y x ≠ (m, rst m) := by
  intro h0
  have hr := MM_rest_m h
  have hd : dir q (m, rst m) = 0 := by unfold dir; simp [hr.1, hr.2]
  have h1 := ode_translate isOpen_Om (contDiffOn_field (q := q) hκ) (P := fun _ => (m, rst m))
    (fun t => by simpa [hd] using hasDerivAt_const t (m, rst m))
    (fun _ => ⟨h.m_pos, h.m_lt, rst_pos h⟩) H.c H.d (s₀ := 0) h0
  have h2 : y = fun _ => (m, rst m) := funext h1
  have h3 := H.r
  rw [h2] at h3
  have := congrArg Prod.fst (tendsto_nhds_unique h3 tendsto_const_nhds)
  exact h.p_lt_m.ne this

/-- `V > m`, `M > 0` can not hold at any point of a connecting path. -/
private theorem Pth.no_right (h : Par p m q) (hpos : ∀ z ∈ Om, 0 < κ z) (H : Pth p m q κ y) (x : ℝ)
    (h1 : m < (y x).1) (h2 : 0 < MM q (y x).1 (y x).2) : False := by
  have hOm : ∀ s, m < (y s).1 → y s ∈ Om := fun s hs => ⟨h.m_pos.trans hs, H.b s⟩
  have hy := H.c
  have hVc : Continuous fun s => (y s).1 := by fun_prop
  have hO : IsOpen {z : ℝ × ℝ | m < z.1 ∧ 0 < MM q z.1 z.2} := by
    have hc : Continuous fun z : ℝ × ℝ => MM q z.1 z.2 := by unfold MM; fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const hc)
  have hV : ∀ s, m < (y s).1 →
      HasDerivAt (fun x => (y x).1) (κ (y s) * MM q (y s).1 (y s).2) s :=
    fun s hs => (H.d s (hOm s hs)).fst
  have mono : ∀ T, x ≤ T → (∀ s, x ≤ s → s < T → y s ∈ {z : ℝ × ℝ | m < z.1 ∧ 0 < MM q z.1 z.2}) →
      (y x).1 ≤ (y T).1 := by
    intro T hT hp
    refine monotoneOn_of_deriv_nonneg (convex_Icc x T) hVc.continuousOn ?_ ?_
      (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    · rw [interior_Icc]
      exact fun s hs => (hV s (hp s hs.1.le hs.2).1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have h3 := hp s hs.1.le hs.2
      rw [(hV s h3.1).deriv]
      exact (mul_pos (hpos _ (hOm s h3.1)) h3.2).le
  have all : ∀ t, x ≤ t → y t ∈ {z : ℝ × ℝ | m < z.1 ∧ 0 < MM q z.1 z.2} := by
    intro t ht
    by_contra hc
    obtain ⟨T, hT1, -, hT3, hT4⟩ := first_exit hy hO ht ⟨h1, h2⟩ hc
    have h3 : m < (y T).1 := h1.trans_le (mono T hT1.le hT4)
    have hMc : Continuous fun s => MM q (y s).1 (y s).2 := by unfold MM; fun_prop
    have h4 : 0 ≤ MM q (y T).1 (y T).2 := by
      refine ge_of_tendsto (hMc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio T))) ?_
      filter_upwards [Ioo_mem_nhdsLT hT1] with s hs
      exact (hT4 s hs.1.le hs.2).2.le
    have h5 : MM q (y T).1 (y T).2 = 0 := le_antisymm (not_lt.1 fun h' => hT3 ⟨h3, h'⟩) h4
    have h6 := deriv_nonpos_of_left hT1 (hasDerivAt_MM (H.d T (hOm T h3))) h5
      (fun s hs hs' => (hT4 s hs hs').2.le)
    have h7 := Mdot_pos h h3 (H.b T).1 (H.b T).2 h5
    have h8 : (dir q (y T)).1 = 0 := h5
    rw [h8, mul_zero, add_zero] at h6
    exact absurd h6 (not_le.2 (mul_pos (hpos _ (hOm T h3)) h7))
  have : m ≤ p := by
    refine ge_of_tendsto ((continuous_fst.tendsto _).comp H.r) ?_
    filter_upwards [Ici_mem_atTop x] with s hs
    exact (all s hs).1.le
  exact absurd h.p_lt_m (not_lt.2 this)

/-- Near `-∞` the path is in the funnel. -/
private theorem Pth.funnel (h : Par p m q) (hκ : ContDiffOn ℝ ∞ κ Om) (hpos : ∀ z ∈ Om, 0 < κ z)
    (H : Pth p m q κ y) : ∃ X, ∀ x ≤ X, y x ∈ Om ∧ (y x).1 < m ∧ MM q (y x).1 (y x).2 < 0 ∧
      (y x).2 ≤ 3 - 3 * q * (y x).1 := by
  have hy := H.c
  have hl1 : Tendsto (fun x => (y x).1) atBot (𝓝 m) := (continuous_fst.tendsto _).comp H.l
  have hl2 : Tendsto (fun x => (y x).2) atBot (𝓝 (rst m)) := (continuous_snd.tendsto _).comp H.l
  have hp0 := h.p_gt; have hpl := h.p_lt; have hm1 := h.m_lt; have hm0 := h.m_pos
  obtain ⟨X, hX⟩ := eventually_atBot.1 ((hl1.eventually_const_lt h.p_lt_m).and
    (((hl1.pow 2).const_mul 3).eventually_const_lt h.m_gt))
  have hOm : ∀ x ≤ X, y x ∈ Om := fun x hx => ⟨by linarith [(hX x hx).1], H.b x⟩
  have hV : ∀ x ≤ X, HasDerivAt (fun x => (y x).1) (κ (y x) * MM q (y x).1 (y x).2) x :=
    fun x hx => (H.d x (hOm x hx)).fst
  have hVc : Continuous fun s => (y s).1 := by fun_prop
  have hac : Continuous fun s => (y s).2 := by fun_prop
  have hMc : Continuous fun s => MM q (y s).1 (y s).2 := by unfold MM; fun_prop
  have hM := fun x hx => hasDerivAt_MM (q := q) (H.d x (hOm x hx))
  have b1 := back hVc hMc hV (fun x hx => hpos _ (hOm x hx)) hM (fun x hx h1 h0 => by
    have h7 := Mdot_neg h (hX x hx).1 h1 (H.b x).2 h0
    have h8 : (dir q (y x)).1 = 0 := h0
    rw [h8, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (hpos _ (hOm x hx)) h7) hl1
  have b2 := back (V := fun x => -(y x).1) (M := fun x => -MM q (y x).1 (y x).2) (m := -m)
    hVc.neg hMc.neg (fun x hx => (hV x hx).neg.congr_deriv (by ring)) (fun x hx => hpos _ (hOm x hx))
    (fun x hx => (hM x hx).neg) (fun x hx h1 h0 => by
    have h0' : MM q (y x).1 (y x).2 = 0 := by linarith
    have h7 := Mdot_pos h (by linarith) (H.b x).1 (H.b x).2 h0'
    have h8 : (dir q (y x)).1 = 0 := h0'
    rw [h8, mul_zero, add_zero]
    exact neg_lt_zero.2 (mul_pos (hpos _ (hOm x hx)) h7)) hl1.neg
  have hlt : ∀ x ≤ X, (y x).1 < m := by
    intro x hx
    rcases lt_trichotomy (y x).1 m with h1 | h1 | h1
    · exact h1
    · exfalso
      have h2 := (b1 x hx).2 h1
      have h3 := (b2 x hx).2 (by simp [h1])
      have h4 : MM q (y x).1 (y x).2 = 0 := by linarith
      have h5 := (MM_rest_m h).1
      rw [h1] at h4
      unfold MM at h4 h5
      have h6 := h.m_gt
      apply H.ne_rest h hκ x
      ext
      · exact h1
      · apply mul_right_cancel₀ (show 3 * m ^ 2 - 1 ≠ 0 by linarith)
        simp only
        linarith
    · exact (H.no_right h hpos x h1 (by linarith [(b2 x hx).1 (by linarith)])).elim
  have hMn : ∀ x ≤ X, MM q (y x).1 (y x).2 < 0 := fun x hx => (b1 x hx).1 (hlt x hx)
  refine ⟨X, fun x hx => ⟨hOm x hx, hlt x hx, hMn x hx, ?_⟩⟩
  have hg : ∀ x ≤ X, HasDerivAt (fun x => (y x).2 - (3 - 3 * q * (y x).1))
      (κ (y x) * ((dir q (y x)).2 + 3 * q * (dir q (y x)).1)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x => (y x).2) (κ (y x) * (dir q (y x)).2) x := (H.d x (hOm x hx)).snd
    refine (h1.sub (((hV x hx).const_mul (3 * q)).const_sub 3)).congr_deriv ?_
    simp only [dir]; ring
  by_contra hc
  have hg1 := pos_back (by fun_prop) (fun s hs => hg s (hs.trans hx)) (fun T hT _ h0 => by
    have hT' : T ≤ X := by linarith
    exact mul_neg_of_pos_of_neg (hpos _ (hOm T hT'))
      (upper_barrier h (hOm T hT').1 (H.b T).1 (by linarith) (hMn T hT'))) (by linarith)
  have hs : ∀ x ≤ X, 0 < 1 - (y x).1 ^ 2 := fun x hx => by
    have := (hOm x hx).1; have := (H.b x).1; nlinarith
  have hcd := fun x hx => Pth.cder (H.d x (hOm x hx)) (hs x hx)
  have hms : 0 < 1 - m ^ 2 := by nlinarith
  have h3 : (y x).2 / (1 - (y x).1 ^ 2) ≤ rst m / (1 - m ^ 2) := by
    refine ge_of_tendsto (hl2.div ((hl1.pow 2).const_sub 1) hms.ne') ?_
    filter_upwards [Iic_mem_atBot x] with s hs'
    refine antitoneOn_of_deriv_nonpos (convex_Iic x) (f := fun x => (y x).2 / (1 - (y x).1 ^ 2))
      (fun t ht => (hcd t (le_trans ht hx)).continuousAt.continuousWithinAt) ?_ ?_ hs' self_mem_Iic hs'
    · rw [interior_Iic]
      exact fun t ht => (hcd t (le_trans (le_of_lt ht) hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Iic]
      intro t ht
      have htX : t ≤ X := le_trans (le_of_lt ht) hx
      rw [(hcd t htX).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (hpos _ (hOm t htX)).le
        (mul_nonpos_of_nonneg_of_nonpos ?_ (by linarith [hg1 t (le_of_lt ht)]))
      have := (hOm t htX).1; have := (H.b t).2; have := hs t htX
      positivity
  have h4 : rst m / (1 - m ^ 2) = 3 / (1 + 3 * m ^ 2) := by unfold rst; field_simp
  rw [h4, div_le_iff₀ (hs x hx)] at h3
  linarith [upstream_line h (hOm x hx).1 (hlt x hx)]

/-- Near the upstream state the path is a graph over `V`. -/
private theorem Pth.graph (h : Par p m q) (hκ : ContDiffOn ℝ ∞ κ Om) (hpos : ∀ z ∈ Om, 0 < κ z)
    (H : Pth p m q κ y) : ∃ r₀ < m, ∃ A : ℝ → ℝ, Tendsto A (𝓝[<] m) (𝓝 (rst m)) ∧
      ∀ r ∈ Ioo r₀ m, (∃ x, y x = (r, A r)) ∧ 0 < r ∧ MM q r (A r) < 0 ∧ A r ≤ 3 - 3 * q * r ∧
        HasDerivAt (fun r => A r / (1 - r ^ 2))
          (6 * r / (1 - r ^ 2) * (A r * (3 - 3 * q * r - A r) / MM q r (A r))) r := by
  obtain ⟨X, hX⟩ := H.funnel h hκ hpos
  have hy := H.c
  have hl1 : Tendsto (fun x => (y x).1) atBot (𝓝 m) := (continuous_fst.tendsto _).comp H.l
  have hl2 : Tendsto (fun x => (y x).2) atBot (𝓝 (rst m)) := (continuous_snd.tendsto _).comp H.l
  have hV : ∀ x ≤ X, HasDerivAt (fun x => (y x).1) (κ (y x) * MM q (y x).1 (y x).2) x :=
    fun x hx => (H.d x (hX x hx).1).fst
  have hVc : Continuous fun s => (y s).1 := by fun_prop
  have hneg : ∀ x ≤ X, κ (y x) * MM q (y x).1 (y x).2 < 0 := fun x hx =>
    mul_neg_of_pos_of_neg (hpos _ (hX x hx).1) (hX x hx).2.2.1
  have hanti : StrictAntiOn (fun x => (y x).1) (Iic X) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic X) hVc.continuousOn ?_
    rw [interior_Iic]
    intro s hs
    rw [(hV s (le_of_lt hs)).deriv]; exact hneg s (le_of_lt hs)
  have hex : ∀ r ∈ Ioo (y X).1 m, ∃ x, x < X ∧ (y x).1 = r := by
    intro r hr
    obtain ⟨s, hs1, hs2⟩ := ((hl1.eventually_const_lt hr.2).and (Iic_mem_atBot X)).exists
    obtain ⟨x, hx1, hx2⟩ := intermediate_value_Icc' hs2 hVc.continuousOn ⟨hr.1.le, hs1.le⟩
    refine ⟨x, lt_of_le_of_ne hx1.2 ?_, hx2⟩
    rintro rfl
    exact hr.1.ne hx2
  choose! g hg1 hg2 using hex
  have hgi : ∀ t < X, g (y t).1 = t := by
    intro t ht
    have h1 : (y t).1 ∈ Ioo (y X).1 m := ⟨hanti ht.le self_mem_Iic ht, (hX t ht.le).2.1⟩
    exact hanti.injOn (hg1 _ h1).le ht.le (hg2 _ h1)
  have hganti : StrictMonoOn (fun r => -g r) (Ioo (y X).1 m) := by
    intro r hr s hs hrs
    by_contra hc
    have h1 : g r ≤ g s := by simpa using hc
    have h2 := hanti.antitoneOn (hg1 r hr).le (hg1 s hs).le h1
    simp only [hg2 r hr, hg2 s hs] at h2
    linarith
  have hgc : ∀ r ∈ Ioo (y X).1 m, ContinuousAt g r := by
    intro r hr
    have h1 : ContinuousAt (fun r => -g r) r := by
      refine hganti.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hr.1 hr.2) ?_
      refine mem_of_superset (Ioi_mem_nhds (show -X < -g r by linarith [hg1 r hr])) ?_
      intro t ht
      have ht' : -t < X := by simp only [mem_Ioi] at ht; linarith
      exact ⟨(y (-t)).1, ⟨hanti ht'.le self_mem_Iic ht', (hX _ ht'.le).2.1⟩, by simp [hgi _ ht']⟩
    exact h1.neg.congr (Eventually.of_forall fun s => neg_neg _)
  have hgd : ∀ r ∈ Ioo (y X).1 m,
      HasDerivAt g (κ (y (g r)) * MM q (y (g r)).1 (y (g r)).2)⁻¹ r := by
    intro r hr
    refine HasDerivAt.of_local_left_inverse (hgc r hr) (hV _ (hg1 r hr).le)
      (hneg _ (hg1 r hr).le).ne ?_
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs using hg2 s hs
  have hgl : Tendsto g (𝓝[<] m) atBot := by
    refine tendsto_atBot.2 fun N => ?_
    have hN : min N X ≤ X := min_le_right _ _
    filter_upwards [Ioo_mem_nhdsLT (hX _ hN).2.1] with r hr
    have hr' : r ∈ Ioo (y X).1 m := ⟨(hanti.antitoneOn hN self_mem_Iic hN).trans_lt hr.1, hr.2⟩
    by_contra hc
    have h1 := hanti.antitoneOn hN (hg1 r hr').le ((min_le_left N X).trans (not_le.1 hc).le)
    simp only [hg2 r hr'] at h1
    linarith [hr.1]
  refine ⟨(y X).1, (hX X le_rfl).2.1, fun r => (y (g r)).2, hl2.comp hgl, ?_⟩
  intro r hr
  have hgX := (hg1 r hr).le
  have e := hg2 r hr
  obtain ⟨a1, a2, a3, a4⟩ := hX _ hgX
  have hs : 0 < 1 - (y (g r)).1 ^ 2 := by
    have := a1.1; have := a1.2.1; nlinarith
  have hk := hpos _ a1
  refine ⟨⟨g r, Prod.ext e rfl⟩, e ▸ a1.1, by rw [e] at a3; exact a3, by rw [e] at a4; exact a4, ?_⟩
  have h1 := (Pth.cder (H.d _ a1) hs).comp r (hgd r hr)
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    simp only [Function.comp, hg2 s hs]
  · rw [e] at a3 hs ⊢
    have := a3.ne
    have := hs.ne'
    field_simp

/-- Two connecting paths have a common point. -/
private theorem Pth.meet (h : Par p m q) (hκ : ContDiffOn ℝ ∞ κ Om) (hpos : ∀ z ∈ Om, 0 < κ z)
    {z : ℝ → ℝ × ℝ} (H : Pth p m q κ y) (Hz : Pth p m q κ z) : ∃ t s, y t = z s := by
  obtain ⟨r₁, hr₁, A, hA, hA'⟩ := H.graph h hκ hpos
  obtain ⟨r₂, hr₂, B, hB, hB'⟩ := Hz.graph h hκ hpos
  have hm0 := h.m_pos; have hm1 := h.m_lt
  have hms : 0 < 1 - m ^ 2 := by nlinarith
  have e1 : ∀ᶠ r in 𝓝 m, 1 < 3 * r ^ 2 :=
    (show ContinuousAt (fun r : ℝ => 3 * r ^ 2) m by fun_prop).eventually_const_lt h.m_gt
  have e2 : ∀ᶠ r in 𝓝 m, 0 < 9 * q * r * (1 + r ^ 2) - 3 * (1 + 5 * r ^ 2) :=
    (show ContinuousAt (fun r : ℝ => 9 * q * r * (1 + r ^ 2) - 3 * (1 + 5 * r ^ 2)) m by
      fun_prop).eventually_const_lt (B_pos_m h)
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (e1.and e2) ⟨m - 1, by linarith⟩
  set r₀ := max l (max r₁ r₂) with hr0
  have hr₀ : r₀ < m := max_lt hl (max_lt hr₁ hr₂)
  have hsub : ∀ r ∈ Ioo r₀ m, r ∈ Ioo r₁ m ∧ r ∈ Ioo r₂ m ∧ r ∈ Ioc l m := fun r hr =>
    ⟨⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr.1, hr.2⟩,
      ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr.1, hr.2⟩,
      ⟨(le_max_left _ _).trans_lt hr.1, hr.2.le⟩⟩
  have hD : ∀ r ∈ Ioo r₀ m, HasDerivAt
      (fun r => (A r / (1 - r ^ 2) - B r / (1 - r ^ 2)) ^ 2)
      (2 * (A r / (1 - r ^ 2) - B r / (1 - r ^ 2)) * (6 * r / (1 - r ^ 2) *
        (A r * (3 - 3 * q * r - A r) / MM q r (A r)
          - B r * (3 - 3 * q * r - B r) / MM q r (B r)))) r := by
    intro r hr
    obtain ⟨i1, i2, -⟩ := hsub r hr
    refine (((hA' r i1).2.2.2.2.sub (hB' r i2).2.2.2.2).pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.sub_apply]
    ring
  have hmono : MonotoneOn (fun r => (A r / (1 - r ^ 2) - B r / (1 - r ^ 2)) ^ 2) (Ioo r₀ m) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo r₀ m)
      (fun r hr => (hD r hr).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioo]
      exact fun r hr => (hD r hr).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro r hr
      rw [(hD r hr).deriv]
      obtain ⟨i1, i2, i3⟩ := hsub r hr
      obtain ⟨-, k1, k2, k3, -⟩ := hA' r i1
      obtain ⟨-, -, l2, l3, -⟩ := hB' r i2
      obtain ⟨j1, j2⟩ := hl' i3
      have hs : 0 < 1 - r ^ 2 := by have := hr.2; nlinarith
      rw [← sub_div, show ∀ a b c d e : ℝ, 2 * (a / b) * (c / d * e) = 2 * c / (b * d) * (a * e) by
        intros; ring]
      · refine mul_nonneg (by positivity) ?_
        rcases le_total (A r) (B r) with h5 | h5
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
            (by linarith [slope_mono j1 j2.le k2 h5 l3])
        · exact mul_nonneg (by linarith) (by linarith [slope_mono j1 j2.le l2 h5 k3])
  have hlim : Tendsto (fun r => (A r / (1 - r ^ 2) - B r / (1 - r ^ 2)) ^ 2) (𝓝[<] m) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 1 - r ^ 2) (𝓝[<] m) (𝓝 (1 - m ^ 2)) :=
      (show ContinuousAt (fun r : ℝ => 1 - r ^ 2) m by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
    simpa using ((hA.div h1 hms.ne').sub (hB.div h1 hms.ne')).pow 2
  obtain ⟨r, hr⟩ := exists_between hr₀
  have h0 : (A r / (1 - r ^ 2) - B r / (1 - r ^ 2)) ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hr.2] with s hs
    exact hmono hr ⟨hr.1.trans hs.1, hs.2⟩ hs.1.le
  obtain ⟨i1, i2, -⟩ := hsub r hr
  obtain ⟨⟨t, ht⟩, k1, -⟩ := hA' r i1
  obtain ⟨⟨s, hs⟩, -⟩ := hB' r i2
  have hs' : 0 < 1 - r ^ 2 := by have := hr.2; nlinarith
  have h1 : A r / (1 - r ^ 2) - B r / (1 - r ^ 2) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1
    (le_antisymm h0 (sq_nonneg _))
  rw [← sub_div, div_eq_zero_iff] at h1
  have h2 : A r = B r := by
    rcases h1 with h1 | h1 <;> linarith
  exact ⟨t, s, by rw [ht, hs, h2]⟩

/-- A path from the upstream to the downstream state that solves the equation wherever `V > 0` is a
translate of any solution with the same limits that stays in the physical region. -/
theorem orbit_unique {p m q : ℝ} (h : Par p m q) {κ : ℝ × ℝ → ℝ} (hκ : ContDiffOn ℝ ∞ κ Om)
    (hpos : ∀ z ∈ Om, 0 < κ z) {z y : ℝ → ℝ × ℝ}
    (hz : ∀ x, HasDerivAt z (κ (z x) • dir q (z x)) x) (hzO : ∀ x, z x ∈ Om)
    (hzb : Tendsto z atBot (𝓝 (m, rst m))) (hzt : Tendsto z atTop (𝓝 (p, rst p)))
    (hy : Continuous y) (hy1 : ∀ x, (y x).1 < 1 ∧ 0 < (y x).2)
    (hyF : ∀ x, y x ∈ Om → HasDerivAt y (κ (y x) • dir q (y x)) x)
    (hyb : Tendsto y atBot (𝓝 (m, rst m))) (hyt : Tendsto y atTop (𝓝 (p, rst p))) :
    ∃ d, ∀ x, y x = z (x + d) := by
  have H : Pth p m q κ y := ⟨hy, hy1, hyF, hyb, hyt⟩
  have Hz : Pth p m q κ z := ⟨continuous_iff_continuousAt.2 fun x => (hz x).continuousAt,
    fun x => (hzO x).2, fun x _ => hz x, hzb, hzt⟩
  obtain ⟨t, s, hts⟩ := H.meet h hκ hpos Hz
  refine ⟨s - t, fun x => ?_⟩
  rw [ode_translate isOpen_Om (contDiffOn_field (q := q) hκ) hz hzO hy hyF hts x]
  congr 1; ring

end BDNK.Shock.E1
