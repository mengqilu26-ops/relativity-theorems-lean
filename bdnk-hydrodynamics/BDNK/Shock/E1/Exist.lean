import BDNK.Shock.E1.Algebra
import BDNK.Shock.E1.Flow

/-! # Existence of the connecting orbit for `e = 1` -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace BDNK.Shock.E1

/-- The funnel between the curve `M = 0` and the upper and lower barriers. -/
private def WW (p m q : ℝ) : Set (ℝ × ℝ) := {z | p ≤ z.1 ∧ z.1 ≤ m ∧ MM q z.1 z.2 ≤ 0 ∧
  z.2 ≤ 3 - 3 * q * z.1 ∧ (1 - z.1 ^ 2) * (z.1 + 2) ≤ 4 * z.1 * z.2}
private def WO (p m q : ℝ) : Set (ℝ × ℝ) := {z | p < z.1 ∧ z.1 < m ∧ MM q z.1 z.2 < 0 ∧
  z.2 < 3 - 3 * q * z.1 ∧ (1 - z.1 ^ 2) * (z.1 + 2) < 4 * z.1 * z.2}

private theorem WO_sub {p m q : ℝ} : WO p m q ⊆ WW p m q :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩

private theorem isOpen_WO (p m q : ℝ) : IsOpen (WO p m q) := by
  simp only [WO, MM, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_))) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem isClosed_WW (p m q : ℝ) : IsClosed (WW p m q) := by
  simp only [WW, MM, ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))) <;>
    exact isClosed_le (by fun_prop) (by fun_prop)

private theorem WW_Om {p m q : ℝ} (h : Par p m q) : WW p m q ⊆ Om := by
  rintro z ⟨h1, h2, -, -, h5⟩
  have hp := h.p_gt; have hm := h.m_lt
  have h0 : 0 < z.1 := by linarith
  refine ⟨h0, by linarith, ?_⟩
  have h3 : 0 < (1 - z.1 ^ 2) * (z.1 + 2) := mul_pos (by nlinarith) (by linarith)
  exact pos_of_mul_pos_right (a := 4 * z.1) (by linarith) (by linarith)

private theorem isCompact_WW {p m q : ℝ} (h : Par p m q) : IsCompact (WW p m q) := by
  refine (isCompact_Icc (a := ((p, 0) : ℝ × ℝ)) (b := (m, 3))).of_isClosed_subset
    (isClosed_WW p m q) ?_
  intro z hz
  have h1 := WW_Om h hz; have hq := h.one_lt_q
  refine ⟨⟨hz.1, h1.2.2.le⟩, ⟨hz.2.1, ?_⟩⟩
  have := hz.2.2.2.1
  have : 0 < q * z.1 := mul_pos (by linarith) h1.1
  show z.2 ≤ 3
  linarith

private theorem mem_of_left {u : ℝ → ℝ × ℝ} (hc : Continuous u) {C : Set (ℝ × ℝ)} (hC : IsClosed C)
    {t₀ T : ℝ} (h0 : t₀ < T) (hs : ∀ s, t₀ ≤ s → s < T → u s ∈ C) : u T ∈ C := by
  refine hC.mem_of_tendsto (f := u) (b := 𝓝[<] T) (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with s h using hs s h.1.le h.2

section orbit
variable {p m q : ℝ} {k : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ}

private theorem dV (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) (t : ℝ) :
    HasDerivAt (fun t => (u t).1) (k (u t) * MM q (u t).1 (u t).2) t := (hu t).fst
private theorem da (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) (t : ℝ) :
    HasDerivAt (fun t => (u t).2) (k (u t) * (dir q (u t)).2) t := (hu t).snd

private theorem dM (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) (t : ℝ) :
    HasDerivAt (fun t => MM q (u t).1 (u t).2) (k (u t) * ((1 - 3 * (u t).1 ^ 2) * (dir q (u t)).2
      + MM q (u t).1 (u t).2 * (-(6 * (u t).1 * (u t).2) + 9 * q * (1 + 3 * (u t).1 ^ 2)
        - 30 * (u t).1))) t := by
  have h1 := dV hu t; have h2 := da hu t
  have := (((h2.mul (((h1.pow 2).const_mul 3).sub_const 1)).neg).add
    ((h1.const_mul (9 * q)).mul ((h1.pow 2).const_add 1))).sub
      ((((h1.pow 2).const_mul 5).const_add 1).const_mul 3)
  refine this.congr_deriv ?_
  simp; ring

private theorem mem_WO_of_left (h : Par p m q) (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t)
    (hk : ∀ z ∈ WW p m q, 0 < k z) {t₀ T : ℝ} (h0 : t₀ < T)
    (hs : ∀ s, t₀ ≤ s → s < T → u s ∈ WW p m q) (hT : u T ∈ WW p m q) (h1 : p < (u T).1)
    (h2 : (u T).1 < m) : u T ∈ WO p m q := by
  have hO := WW_Om h hT
  have hkT := hk _ hT
  have hM : MM q (u T).1 (u T).2 < 0 := by
    refine lt_of_le_of_ne hT.2.2.1 fun hM => ?_
    have h3 := Mdot_neg h h1 h2 hO.2.2 hM
    have h4 := deriv_nonpos_of_left h0 (dM hu T).neg (by simp [hM])
      (fun s a b => by have := (hs s a b).2.2.1; simp only [Pi.neg_apply]; linarith)
    rw [hM] at h4
    simp only [Prod.mk.eta] at h3
    nlinarith [mul_neg_of_pos_of_neg hkT h3]
  refine ⟨h1, h2, hM, lt_of_le_of_ne hT.2.2.2.1 fun ha => ?_, lt_of_le_of_ne hT.2.2.2.2 fun ha => ?_⟩
  · have h3 := upper_barrier h hO.1 hO.2.1 ha hM
    have h4 := deriv_nonpos_of_left (h := fun t => 3 - 3 * q * (u t).1 - (u t).2) h0
      ((((dV hu T).const_mul (3 * q)).const_sub 3).sub (da hu T)) (by linarith)
      (fun s a b => by have := (hs s a b).2.2.2.1; linarith)
    simp only [Prod.mk.eta] at h3
    have h5 := mul_neg_of_pos_of_neg hkT h3
    have : (dir q (u T)).1 = MM q (u T).1 (u T).2 := rfl
    rw [this] at h5
    linarith
  · have h3 := lower_barrier h h1.le h2 ha.symm
    have h1' := dV hu T
    have h6 := ((h1'.const_mul 4).mul (da hu T)).sub (((h1'.pow 2).const_sub 1).mul (h1'.add_const 2))
    have h4 := deriv_nonpos_of_left h0 h6 (by simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; linarith)
      (fun s a b => by
        have := (hs s a b).2.2.2.2; simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; linarith)
    simp only [Prod.mk.eta] at h3
    have h5 := mul_pos hkT h3
    have : (dir q (u T)).1 = MM q (u T).1 (u T).2 := rfl
    rw [this] at h5
    norm_num at h4
    linarith

private theorem anti_V (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) (hk0 : ∀ z, 0 ≤ k z)
    {S : Set ℝ} (hS : Convex ℝ S) (hs : ∀ s ∈ S, MM q (u s).1 (u s).2 ≤ 0) :
    AntitoneOn (fun t => (u t).1) S :=
  antitoneOn_of_deriv_nonpos hS (fun s _ => (dV hu s).continuousAt.continuousWithinAt)
    (fun s _ => (dV hu s).differentiableAt.differentiableWithinAt)
    (fun s h => by rw [(dV hu s).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (hk0 _) (hs s (interior_subset h)))

private theorem cont_u (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) : Continuous u :=
  continuous_iff_continuousAt.2 fun t => (hu t).continuousAt

/-- An orbit in the open funnel stays there as long as `V > p`. -/
private theorem WO_forward (h : Par p m q) (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t)
    (hk0 : ∀ z, 0 ≤ k z) (hk : ∀ z ∈ WW p m q, 0 < k z) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (h0 : u t₀ ∈ WO p m q) (hp : ∀ s, t₀ ≤ s → s ≤ t₁ → p < (u s).1) : u t₁ ∈ WO p m q := by
  by_contra hc
  obtain ⟨T, hT0, hT1, hTn, hs⟩ := first_exit (cont_u hu) (isOpen_WO p m q) h01 h0 hc
  have hTW := mem_of_left (cont_u hu) (isClosed_WW p m q) hT0 fun s a b => WO_sub (hs s a b)
  have ha := anti_V hu hk0 (convex_Icc t₀ T) (fun s hs' => by
    rcases eq_or_lt_of_le hs'.2 with e | e
    · rw [e]; exact hTW.2.2.1
    · exact (hs s hs'.1 e).2.2.1.le)
  have := ha (left_mem_Icc.2 hT0.le) (right_mem_Icc.2 hT0.le) hT0.le
  simp only at this
  exact hTn (mem_WO_of_left h hu hk hT0 (fun s a b => WO_sub (hs s a b)) hTW (hp T hT0.le hT1)
    (lt_of_le_of_lt this h0.2.1))

private theorem deriv_zero_of_const {S : Set ℝ} (hS : UniqueDiffOn ℝ S) {f : ℝ → ℝ} {d c t : ℝ}
    (hf : HasDerivAt f d t) (ht : t ∈ S) (hc : ∀ s ∈ S, f s = c) : d = 0 :=
  (hS t ht).eq_deriv _ hf.hasDerivWithinAt
    ((hasDerivWithinAt_const t S c).congr (fun s hs => hc s hs) (hc t ht))

/-- An orbit in the funnel along which `V` is constant is a rest point. -/
private theorem rest_of_const (h : Par p m q) (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t)
    (hk : ∀ z ∈ WW p m q, 0 < k z) {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (h0 : (0:ℝ) ∈ S)
    (hW : ∀ s ∈ S, u s ∈ WW p m q) {c : ℝ} (hc : ∀ s ∈ S, (u s).1 = c) :
    u 0 = (p, rst p) ∨ u 0 = (m, rst m) := by
  have hM : ∀ s ∈ S, MM q (u s).1 (u s).2 = 0 := fun s hs =>
    (mul_eq_zero.1 (deriv_zero_of_const hS (dV hu s) hs hc)).resolve_left (hk _ (hW s hs)).ne'
  have hd := deriv_zero_of_const hS (dM hu 0) h0 hM
  have hk0 := (hk _ (hW 0 h0)).ne'
  have hO := WW_Om h (hW 0 h0)
  have hM0 := hM 0 h0
  have h1 : 1 - 3 * (u 0).1 ^ 2 ≠ 0 := fun e => by
    have := h.MM_neg_mid (a := (u 0).2) hO.1 (by linarith); linarith
  rw [hM0, zero_mul, add_zero] at hd
  have h2 : (dir q (u 0)).2 = 0 := by simpa [hk0, h1] using hd
  have h3 : (1 - (u 0).1 ^ 2) ≠ 0 := by nlinarith [hO.1, hO.2.1]
  have h4 : NN q (u 0).1 (u 0).2 = 0 := by
    simpa [dir, h3, hO.1.ne', hO.2.2.ne'] using h2
  rcases rest_of_zero h hO.1 hO.2.1 hM0 h4 with h5 | h5
  · exact Or.inl (Prod.ext h5.1 h5.2)
  · exact Or.inr (Prod.ext h5.1 h5.2)

end orbit

private theorem sub_log_lt {K x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ K) :
    y - K * Real.log y < x - K * Real.log x := by
  have hy0 := hx.trans hxy
  have h1 := Real.log_lt_sub_one_of_pos (div_pos hx hy0) (by rw [Ne, div_eq_one_iff_eq hy0.ne']; exact hxy.ne)
  rw [Real.log_div hx.ne' hy0.ne'] at h1
  have h2 : (y - x) / y < Real.log y - Real.log x := by rw [sub_div, div_self hy0.ne']; linarith
  have h3 : y - x < y * (Real.log y - Real.log x) := by rwa [div_lt_iff₀' hy0] at h2
  nlinarith [mul_le_mul_of_nonneg_right hy (show 0 ≤ Real.log y - Real.log x from
    (div_pos (by linarith) hy0).le.trans h2.le)]

private theorem sub_log_bdd {K : ℝ} (hK : 0 < K) (c : ℝ) :
    ∃ z₁ z₂ : ℝ, 0 < z₁ ∧ 0 ≤ z₂ ∧ ∀ x, 0 < x → x - K * Real.log x ≤ c → z₁ ≤ x ∧ x ≤ z₂ := by
  refine ⟨Real.exp (-c / K), max 0 (2 * (c + K * Real.log (2 * K) - K)), Real.exp_pos _,
    le_max_left _ _, fun x hx h => ⟨?_, le_max_of_le_right ?_⟩⟩
  · rw [← Real.le_log_iff_exp_le hx, div_le_iff₀ hK]; linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hx (show 0 < 2 * K by linarith))
    rw [Real.log_div hx.ne' (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    have h3 : K * (x / (2 * K) - 1) = x / 2 - K := by field_simp
    rw [h3] at h2; linarith

private def DD : Set ℝ := {V | 0 < V ∧ 3 * V ^ 2 < 1}

private theorem uIcc_DD {x y : ℝ} (hx : x ∈ DD) (hy : y ∈ DD) : uIcc x y ⊆ DD := by
  have : OrdConnected DD := ⟨fun a ha b hb c hc => ⟨ha.1.trans_le hc.1, by
    have := pow_le_pow_left₀ (ha.1.le.trans hc.1) hc.2 2; have := hb.2; linarith⟩⟩
  exact this.uIcc_subset hx hy

private theorem isOpen_DD : IsOpen DD := by
  simp only [DD, ofPred_and]
  refine IsOpen.inter ?_ ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)

private theorem GG_cont (q : ℝ) : ContinuousOn (GG q) DD := by
  unfold GG QQ
  refine ContinuousOn.div (ContinuousOn.mul (by fun_prop) (ContinuousOn.sub (ContinuousOn.div (by fun_prop)
    (by fun_prop) fun x _ => by positivity) continuousOn_const)) (by fun_prop) fun x hx => ?_
  have h1 : 0 < 1 - 3 * x ^ 2 := by linarith [hx.2]
  have h2 : 0 < 1 - x ^ 2 := by nlinarith [hx.2]
  positivity

private def II (p q V : ℝ) : ℝ := ∫ s in p..V, GG q s

private theorem p_DD {p m q : ℝ} (h : Par p m q) : p ∈ DD := ⟨by linarith [h.p_gt], h.p_lt⟩

private theorem dII {p m q V : ℝ} (h : Par p m q) (hV : V ∈ DD) : HasDerivAt (II p q) (GG q V) V :=
  intervalIntegral.integral_hasDerivAt_right
    (((GG_cont q).mono (uIcc_DD (p_DD h) hV)).intervalIntegrable)
    ((GG_cont q).stronglyMeasurableAtFilter isOpen_DD V hV) ((GG_cont q).continuousAt (isOpen_DD.mem_nhds hV))

private theorem GG_nonpos {p m q V : ℝ} (h : Par p m q) (hV : 0 < V) (h1 : V ≤ p) : GG q V ≤ 0 := by
  rcases eq_or_lt_of_le h1 with e | e
  · rw [e, GG_p h]
  · exact ((QQ_sub_sign h).1 hV e).le

private theorem GG_nonneg {p m q V : ℝ} (h : Par p m q) (hV : 3 * V ^ 2 < 1) (h1 : p ≤ V) : 0 ≤ GG q V := by
  rcases eq_or_lt_of_le h1 with e | e
  · rw [← e, GG_p h]
  · exact ((QQ_sub_sign h).2 e hV).le

private theorem II_nonneg {p m q V : ℝ} (h : Par p m q) (hV : V ∈ DD) : 0 ≤ II p q V := by
  have hs := uIcc_DD (p_DD h) hV
  unfold II
  rcases le_total p V with h1 | h1
  · exact intervalIntegral.integral_nonneg h1 fun u hu =>
      GG_nonneg h (hs (Icc_subset_uIcc hu)).2 hu.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg h1 fun u hu =>
      neg_nonneg.2 (GG_nonpos h (hs (Icc_subset_uIcc' hu)).1 hu.2)

/-- The Lyapunov function of the downstream state. -/
private def EE (p q : ℝ) (z : ℝ × ℝ) : ℝ := ZZ z - FF q p * Real.log (ZZ z) + II p q z.1

private theorem den_pos {V : ℝ} (hV : V ∈ DD) : 0 < (1 - V ^ 2) * (1 - 3 * V ^ 2) :=
  mul_pos (by nlinarith [hV.2]) (by linarith [hV.2])

private theorem LL_pos {V : ℝ} (hV : V ∈ DD) : 0 < LL V := by
  have h1 : 0 < 1 - 3 * V ^ 2 := by linarith [hV.2]
  have h2 : 0 < 1 - V ^ 2 := by nlinarith [hV.2]
  unfold LL; positivity

private theorem ZZ_pos {z : ℝ × ℝ} (hV : z.1 ∈ DD) (ha : 0 < z.2) : 0 < ZZ z := div_pos ha (den_pos hV)

private theorem FF_p_pos {p m q : ℝ} (h : Par p m q) : 0 < FF q p := by
  rw [← ZZ_rest_p h]
  have := h.p_lt
  exact ZZ_pos (p_DD h) (div_pos (by nlinarith) (by positivity))

private theorem EE_cont {p m q : ℝ} (h : Par p m q) {z : ℝ × ℝ} (hV : z.1 ∈ DD) (ha : 0 < z.2) :
    ContinuousAt (EE p q) z := by
  have h1 : ContinuousAt ZZ z := by
    unfold ZZ
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (den_pos hV).ne'
  exact (h1.sub ((h1.log (ZZ_pos hV ha).ne').const_mul _)).add
    (ContinuousAt.comp (f := Prod.fst) (dII h hV).continuousAt continuousAt_fst)

section orbit
variable {p m q : ℝ} {k : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ}

private theorem dZ (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) {t : ℝ} (hV : (u t).1 ∈ DD) :
    HasDerivAt (fun t => ZZ (u t)) (-(k (u t) * (LL (u t).1 * GG q (u t).1 * ZZ (u t)))) t := by
  have h1 := dV hu t
  have := (da hu t).div (((h1.pow 2).const_sub 1).mul (((h1.pow 2).const_mul 3).const_sub 1)) (den_pos hV).ne'
  refine this.congr_deriv ?_
  have h3 := ZZ_dot (q := q) (a := (u t).2) hV.1 hV.2
  simp only [Prod.mk.eta] at h3
  have e : (dir q (u t)).1 = MM q (u t).1 (u t).2 := rfl
  rw [e] at h3
  have h4 : 0 < 1 - 3 * (u t).1 ^ 2 := by linarith [hV.2]
  have h5 : 0 < 1 - (u t).1 ^ 2 := by nlinarith [hV.2]
  have h6 : -(k (u t) * (LL (u t).1 * GG q (u t).1 * ZZ (u t)))
      = k (u t) * -(LL (u t).1 * GG q (u t).1 * ZZ (u t)) := by ring
  rw [h6, ← h3]
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

private theorem dE (h : Par p m q) (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) {t : ℝ}
    (hV : (u t).1 ∈ DD) (ha : 0 < (u t).2) :
    HasDerivAt (fun t => EE p q (u t))
      (-(k (u t) * (LL (u t).1 * (GG q (u t).1 * (FF q (u t).1 - FF q p))))) t := by
  have h1 := dZ hu hV
  have hZ := ZZ_pos hV ha
  have := (h1.sub ((h1.log hZ.ne').const_mul (FF q p))).add ((dII h hV).comp t (dV hu t))
  refine this.congr_deriv ?_
  have h2 := MM_eq_ZZ (q := q) (a := (u t).2) hV.1 hV.2
  simp only [Prod.mk.eta] at h2
  rw [h2]; field_simp; ring

private theorem GF_pos (h : Par p m q) {V : ℝ} (hV : V ∈ DD) (hp : V ≠ p) :
    0 < GG q V * (FF q V - FF q p) := by
  obtain ⟨H, hH, e⟩ := FF_sub h hV.1 hV.2
  rw [e]
  rcases lt_or_gt_of_ne hp with h1 | h1
  · exact mul_pos_of_neg_of_neg ((QQ_sub_sign h).1 hV.1 h1) (mul_neg_of_neg_of_pos (by linarith) hH)
  · exact mul_pos ((QQ_sub_sign h).2 h1 hV.2) (mul_pos (by linarith) hH)

private theorem anti_E (h : Par p m q) (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) (hk0 : ∀ z, 0 ≤ k z)
    {S : Set ℝ} (hS : Convex ℝ S) (hs : ∀ s ∈ S, (u s).1 ∈ DD ∧ 0 < (u s).2) :
    AntitoneOn (fun t => EE p q (u t)) S :=
  antitoneOn_of_deriv_nonpos hS
    (fun s a => (dE h hu (hs s a).1 (hs s a).2).continuousAt.continuousWithinAt)
    (fun s a => by
      have a := interior_subset a
      exact (dE h hu (hs s a).1 (hs s a).2).differentiableAt.differentiableWithinAt)
    (fun s a => by
      have a := interior_subset a
      rw [(dE h hu (hs s a).1 (hs s a).2).deriv]
      refine neg_nonpos.2 (mul_nonneg (hk0 _) (mul_nonneg (LL_pos (hs s a).1).le ?_))
      by_cases e : (u s).1 = p
      · rw [e]; simp
      · exact (GF_pos h (hs s a).1 e).le)

/-- An orbit along which the Lyapunov function is constant is the downstream state. -/
private theorem rest_of_const_E (h : Par p m q) (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t)
    {S : Set ℝ} (hS : UniqueDiffOn ℝ S) (h0 : (0:ℝ) ∈ S)
    (hs : ∀ s ∈ S, (u s).1 ∈ DD ∧ 0 < (u s).2 ∧ 0 < k (u s)) {c : ℝ}
    (hc : ∀ s ∈ S, EE p q (u s) = c) : u 0 = (p, rst p) := by
  have hV : ∀ s ∈ S, (u s).1 = p := fun s a => by
    by_contra e
    have h1 := deriv_zero_of_const hS (dE h hu (hs s a).1 (hs s a).2.1) a hc
    have := mul_pos (hs s a).2.2 (mul_pos (LL_pos (hs s a).1) (GF_pos h (hs s a).1 e))
    linarith
  have hM := (mul_eq_zero.1 (deriv_zero_of_const hS (dV hu 0) h0 hV)).resolve_left (hs 0 h0).2.2.ne'
  have h1 := (MM_rest_p h).1
  rw [hV 0 h0] at hM
  unfold MM at hM h1
  have h2 := h.p_lt
  have h3 : (1 - 3 * p ^ 2) * ((u 0).2 - rst p) = 0 := by linarith
  have := (mul_eq_zero.1 h3).resolve_left (by linarith)
  exact Prod.ext (hV 0 h0) (by simp only; linarith)

/-- The compact region that catches the orbit after it has crossed `V = p`. -/
private def KK (v z₁ z₂ : ℝ) : Set (ℝ × ℝ) := {z | 1 / 4 ≤ z.1 ∧ z.1 ≤ v ∧
  z₁ * ((1 - z.1 ^ 2) * (1 - 3 * z.1 ^ 2)) ≤ z.2 ∧ z.2 ≤ z₂ * ((1 - z.1 ^ 2) * (1 - 3 * z.1 ^ 2))}

private theorem KK_DD {v z₁ z₂ : ℝ} (hv : 3 * v ^ 2 < 1) {z : ℝ × ℝ} (hz : z ∈ KK v z₁ z₂) : z.1 ∈ DD :=
  ⟨by linarith [hz.1], by nlinarith [hz.1, hz.2.1]⟩

private theorem KK_Om {v z₁ z₂ : ℝ} (hv : 3 * v ^ 2 < 1) (h1 : 0 < z₁) : KK v z₁ z₂ ⊆ Om := fun z hz => by
  have h := KK_DD hv hz
  exact ⟨h.1, by nlinarith [h.1, h.2], lt_of_lt_of_le (mul_pos h1 (den_pos h)) hz.2.2.1⟩

private theorem isClosed_KK (v z₁ z₂ : ℝ) : IsClosed (KK v z₁ z₂) := by
  simp only [KK, ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)) <;>
    exact isClosed_le (by fun_prop) (by fun_prop)

private theorem den_le {V : ℝ} (hV : V ∈ DD) : (1 - V ^ 2) * (1 - 3 * V ^ 2) ≤ 1 := by
  nlinarith [hV.2, mul_nonneg (sq_nonneg V) (show 0 ≤ 1 - 3 * V ^ 2 by linarith [hV.2])]

private theorem isCompact_KK {v z₁ z₂ : ℝ} (hv : 3 * v ^ 2 < 1) (h1 : 0 < z₁) (h2 : 0 ≤ z₂) :
    IsCompact (KK v z₁ z₂) := by
  refine (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, z₂))).of_isClosed_subset
    (isClosed_KK _ _ _) ?_
  intro z hz
  have h := KK_Om hv h1 hz
  refine ⟨⟨h.1.le, h.2.2.le⟩, ⟨h.2.1.le, hz.2.2.2.trans ?_⟩⟩
  exact mul_le_of_le_one_right h2 (den_le (KK_DD hv hz))

/-- After crossing `V = p` from the funnel, the orbit stays in the region `KK`. -/
private theorem trap (h : Par p m q) (hu : ∀ t, HasDerivAt u (k (u t) • dir q (u t)) t) (hk0 : ∀ z, 0 ≤ k z)
    {v z₁ z₂ : ℝ} (hv : 3 * v ^ 2 < 1) (hpv : p < v) (h1 : 0 < z₁) (h2 : 0 ≤ z₂)
    (hvM : MM q v z₂ < 0)
    (hz : ∀ x, 0 < x → x - FF q p * Real.log x ≤ 21 / 8 - FF q p * Real.log (21 / 8) → z₁ ≤ x ∧ x ≤ z₂)
    (hk : ∀ z ∈ KK v z₁ z₂, 0 < k z) {t₁ : ℝ} (hp : (u t₁).1 = p) (hW : u t₁ ∈ WW p m q) :
    ∀ t, t₁ ≤ t → 1 / 4 < (u t).1 ∧ u t ∈ KK v z₁ z₂ := by
  have hpD := p_DD h
  have hp3 := h.p_gt
  have ha1 := (WW_Om h hW).2.2
  have hZ1 : 21 / 8 < ZZ (u t₁) := by
    have := ZZ_at_p h (a := (u t₁).2) (by have := hW.2.2.2.2; rwa [hp] at this)
    rwa [← hp, Prod.mk.eta] at this
  have hZ1' : ZZ (u t₁) ≤ FF q p := by
    have h3 := MM_eq_ZZ (q := q) (a := (u t₁).2) hpD.1 hpD.2
    have h4 := hW.2.2.1
    rw [hp, h3, ← hp, Prod.mk.eta, hp] at h4
    have := nonpos_of_mul_nonpos_right h4 (LL_pos hpD)
    linarith
  have hII : II p q p = 0 := by unfold II; simp
  have hE1 : EE p q (u t₁) ≤ 21 / 8 - FF q p * Real.log (21 / 8) := by
    unfold EE; rw [hp, hII, add_zero]; exact (sub_log_lt (by norm_num) hZ1 hZ1').le
  let O : Set (ℝ × ℝ) := {z | 1 / 4 < z.1 ∧ z.1 < v ∧ 0 < z.2}
  have hO : IsOpen O := by
    simp only [O, ofPred_and]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  have hOD : ∀ z ∈ O, z.1 ∈ DD ∧ 0 < z.2 := fun z a =>
    ⟨⟨by linarith [a.1], by nlinarith [a.1, a.2.1]⟩, a.2.2⟩
  have h0 : u t₁ ∈ O := ⟨by rw [hp]; linarith, by rw [hp]; exact hpv, ha1⟩
  -- as long as the orbit is in `O` it is in `KK`
  have key : ∀ T, (∀ s, t₁ ≤ s → s < T → u s ∈ O) → ∀ s, t₁ ≤ s → s < T → u s ∈ KK v z₁ z₂ := by
    intro T hs s a b
    have h3 := anti_E h hu hk0 (convex_Ico t₁ T) (fun s a => hOD _ (hs s a.1 a.2))
      (left_mem_Ico.2 (a.trans_lt b)) ⟨a, b⟩ a
    simp only at h3
    have hsO := hs s a b
    have hD := hOD _ hsO
    have h4 := II_nonneg h hD.1
    have h5 := hz _ (ZZ_pos hD.1 hD.2) (by unfold EE at h3 hE1; linarith)
    refine ⟨hsO.1.le, hsO.2.1.le, ?_, ?_⟩
    · exact (le_div_iff₀ (den_pos hD.1)).1 h5.1
    · exact (div_le_iff₀ (den_pos hD.1)).1 h5.2
  have hall : ∀ t, t₁ ≤ t → u t ∈ O := by
    intro t ht
    by_contra hc
    obtain ⟨T, hT0, hT1, hTn, hs⟩ := first_exit (cont_u hu) hO ht h0 hc
    have hTK := mem_of_left (cont_u hu) (isClosed_KK _ _ _) hT0 (key T hs)
    have hTO := KK_Om hv h1 hTK
    have hTD := KK_DD hv hTK
    have hkT := hk _ hTK
    rcases eq_or_lt_of_le hTK.1 with e1 | e1
    · -- exit through `V = 1/4`
      have h3 := deriv_nonpos_of_left hT0 ((dV hu T).sub_const (1 / 4)) (by rw [← e1]; simp)
        (fun s a b => by have := (hs s a b).1; linarith)
      have h4 : MM q (u T).1 (u T).2 ≤ 0 := nonpos_of_mul_nonpos_right h3 hkT
      rw [MM_eq_ZZ hTD.1 hTD.2, Prod.mk.eta] at h4
      have h5 := nonpos_of_mul_nonpos_right h4 (LL_pos hTD)
      have h6 := FF_quarter h
      rw [e1] at h6
      have hcV : Continuous fun t => (u t).1 := continuous_fst.comp (cont_u hu)
      obtain ⟨t₃, ht3, hmax⟩ := ((isCompact_Icc (a := t₁) (b := T)).inter_right
        (isClosed_eq hcV (continuous_const (y := p)))).exists_isGreatest
        ⟨t₁, left_mem_Icc.2 hT0.le, hp⟩
      have hV3 : (u t₃).1 = p := ht3.2
      have ht3T : t₃ < T := lt_of_le_of_ne ht3.1.2 fun e => by rw [e, ← e1] at hV3; linarith
      have hle : ∀ s ∈ Icc t₃ T, (u s).1 ≤ p := by
        intro s a
        by_contra hcs
        obtain ⟨r, hr, hr2⟩ := intermediate_value_Icc' a.2 hcV.continuousOn
          (show p ∈ Icc (u T).1 (u s).1 from ⟨by rw [← e1]; linarith, (not_le.1 hcs).le⟩)
        have h7 := hmax ⟨⟨ht3.1.1.trans (a.1.trans hr.1), hr.2⟩, hr2⟩
        have : s = t₃ := le_antisymm (hr.1.trans h7) a.1
        rw [this, hV3] at hcs; exact hcs le_rfl
      have hOT : ∀ s ∈ Icc t₃ T, (u s).1 ∈ DD ∧ 0 < (u s).2 := fun s a => by
        rcases eq_or_lt_of_le a.2 with e | e
        · rw [e]; exact ⟨hTD, hTO.2.2⟩
        · exact hOD _ (hs s (ht3.1.1.trans a.1) e)
      have hmono : MonotoneOn (fun t => ZZ (u t)) (Icc t₃ T) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun s a => (dZ hu (hOT s a).1).continuousAt.continuousWithinAt)
          (fun s a => (dZ hu (hOT s (interior_subset a)).1).differentiableAt.differentiableWithinAt)
          (fun s a => by
            have a := interior_subset a
            have h8 := hOT s a
            rw [(dZ hu h8.1).deriv, neg_nonneg]
            exact mul_nonpos_of_nonneg_of_nonpos (hk0 _) (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (LL_pos h8.1).le (GG_nonpos h h8.1.1 (hle s a)))
              (ZZ_pos h8.1 h8.2).le))
      have h7 := hmono (left_mem_Icc.2 ht3T.le) (right_mem_Icc.2 ht3T.le) ht3T.le
      have h8 := anti_E h hu hk0 (convex_Ico t₁ T) (fun s a => hOD _ (hs s a.1 a.2))
        (left_mem_Ico.2 hT0) ⟨ht3.1.1, ht3T⟩ ht3.1.1
      simp only at h7 h8
      have h9 : ZZ (u t₁) ≤ ZZ (u t₃) := by
        by_contra hcs
        have h10 := hOT t₃ (left_mem_Icc.2 ht3T.le)
        have := sub_log_lt (ZZ_pos h10.1 h10.2) (not_le.1 hcs) hZ1'
        unfold EE at h8; rw [hp, hV3] at h8; linarith
      linarith
    · rcases eq_or_lt_of_le hTK.2.1 with e2 | e2
      · -- exit through `V = v`
        have h3 := deriv_nonpos_of_left hT0 ((dV hu T).const_sub v) (by rw [e2]; simp)
          (fun s a b => by have := (hs s a b).2.1; linarith)
        have h4 : 0 ≤ MM q (u T).1 (u T).2 := nonneg_of_mul_nonneg_right (by linarith) hkT
        have h5 := hTK.2.2.2.trans (mul_le_of_le_one_right h2 (den_le hTD))
        rw [e2] at h4
        unfold MM at h4 hvM
        nlinarith
      · exact hTn ⟨e1, e2, hTO.2.2⟩
  exact fun t ht => ⟨(hall t ht).1, key (t + 1) (fun s a _ => hall s a) t ht (by linarith)⟩

end orbit

private theorem up_closure {p m q : ℝ} (h : Par p m q) : (m, rst m) ∈ closure (WO p m q) := by
  obtain ⟨hb1, hb2⟩ := rest_m_barrier h
  rw [← closure_closure]
  have ht : Tendsto (fun V : ℝ => (V, 3 - 3 * q * V)) (𝓝[<] m) (𝓝 (m, rst m)) := by
    rw [hb1]
    exact ((by fun_prop : Continuous fun V : ℝ => (V, 3 - 3 * q * V)).tendsto m).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have hc : ∀ᶠ V in 𝓝[<] m, (1 - V ^ 2) * (V + 2) < 4 * V * (3 - 3 * q * V) := by
    refine nhdsWithin_le_nhds ?_
    rw [hb1] at hb2
    exact (isOpen_lt (f := fun V : ℝ => (1 - V ^ 2) * (V + 2)) (g := fun V => 4 * V * (3 - 3 * q * V))
      (by fun_prop) (by fun_prop)).mem_nhds hb2
  filter_upwards [hc, Ioo_mem_nhdsLT h.p_lt_m] with V hV hV2
  have ht2 : Tendsto (fun a : ℝ => (V, a)) (𝓝[<] (3 - 3 * q * V)) (𝓝 (V, 3 - 3 * q * V)) :=
    ((by fun_prop : Continuous fun a : ℝ => (V, a)).tendsto _).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht2 ?_
  have h1 : ∀ᶠ a in 𝓝[<] (3 - 3 * q * V), (1 - V ^ 2) * (V + 2) < 4 * V * a :=
    nhdsWithin_le_nhds ((isOpen_lt (f := fun _ : ℝ => (1 - V ^ 2) * (V + 2)) (g := fun a => 4 * V * a)
      (by fun_prop) (by fun_prop)).mem_nhds hV)
  have h2 : ∀ᶠ a in 𝓝[<] (3 - 3 * q * V), MM q V a < 0 :=
    nhdsWithin_le_nhds ((isOpen_lt (f := fun a : ℝ => MM q V a) (g := fun _ => 0)
      (by unfold MM; fun_prop) (by fun_prop)).mem_nhds (MM_upper_neg h hV2.1 hV2.2))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with a h1 h2 h3
  exact ⟨hV2.1, hV2.2, h2, h3, h1⟩

section flow
variable {p m q : ℝ} {k : ℝ × ℝ → ℝ} {φ : ℝ → ℝ × ℝ → ℝ × ℝ}

private theorem rest_flow (hF : ContDiff ℝ 1 (fun z => k z • dir q z)) (h0 : ∀ x, φ 0 x = x)
    (hu : ∀ x t, HasDerivAt (fun t => φ t x) (k (φ t x) • dir q (φ t x)) t) {P : ℝ × ℝ}
    (hP : dir q P = 0) (t : ℝ) : φ t P = P :=
  ode_translate (Ω := univ) (F := fun z => k z • dir q z) (P := fun _ => P) (y := fun t => φ t P)
    (s₀ := 0) (t₀ := 0) isOpen_univ hF.contDiffOn
    (fun t => by simpa [hP] using hasDerivAt_const t P) (fun _ => mem_univ _)
    (cont_u (hu P)) (fun t _ => hu P t) (h0 P) t

private theorem upstream (h : Par p m q) {c : ℝ} (hpc : p < c) (hcm : c < m)
    (hF : ContDiff ℝ 1 (fun z => k z • dir q z))
    (hφ : Continuous (fun y : ℝ × (ℝ × ℝ) => φ y.1 y.2)) (h0 : ∀ x, φ 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hu : ∀ x t, HasDerivAt (fun t => φ t x) (k (φ t x) • dir q (φ t x)) t)
    (hk0 : ∀ z, 0 ≤ k z) (hk : ∀ z ∈ WW p m q, 0 < k z) :
    ∃ y ∈ WW p m q, y.1 = c ∧ ∀ t, 0 ≤ t → φ (-t) y ∈ WW p m q ∧ c ≤ (φ (-t) y).1 := by
  have hrest : ∀ t, φ t (m, rst m) = (m, rst m) := rest_flow hF h0 hu (by
    have := MM_rest_m h; simp [dir, this.1, this.2])
  have hφt : ∀ t, Continuous (φ t) := fun t => hφ.comp (by fun_prop : Continuous fun x => (t, x))
  let C : ℕ → Set (ℝ × ℝ) := fun N => {y | y ∈ WW p m q ∧ y.1 = c ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ N → φ (-t) y ∈ WW p m q ∧ c ≤ (φ (-t) y).1}
  have hcl : ∀ N, IsClosed (C N) := fun N => by
    simp only [C, ofPred_and, ofPred_forall]
    refine (isClosed_WW p m q).inter ((isClosed_eq continuous_fst continuous_const).inter ?_)
    refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    exact ((isClosed_WW p m q).preimage (hφt _)).inter
      (isClosed_le continuous_const (continuous_fst.comp (hφt _)))
  have hne : ∀ N, (C N).Nonempty := fun N => by
    have hnb : ∀ᶠ x in 𝓝 (m, rst m), ∀ t ∈ Icc (0:ℝ) N, c < (φ t x).1 := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun z : (ℝ × ℝ) × ℝ => (φ z.2 z.1).1 :=
        continuous_fst.comp (hφ.comp (by fun_prop : Continuous fun z : (ℝ × ℝ) × ℝ => (z.2, z.1)))
      exact (isOpen_lt continuous_const hc).mem_nhds (by simpa [hrest] using hcm)
    obtain ⟨x, hx, hxW⟩ := mem_closure_iff_nhds.1 (up_closure h) _ hnb
    have hc0 : c < (φ 0 x).1 := hx 0 ⟨le_rfl, Nat.cast_nonneg N⟩
    have hW0 : φ 0 x ∈ WO p m q := by rw [h0]; exact hxW
    have hex : ∃ t, 0 ≤ t ∧ (φ t x).1 ≤ c := by
      by_contra hc
      push Not at hc
      have hW : ∀ t, 0 ≤ t → φ t x ∈ WO p m q := fun t ht =>
        WO_forward h (hu x) hk0 hk ht hW0 fun s a _ => hpc.trans (hc s a)
      have hanti := anti_V (hu x) hk0 (convex_Ici 0) fun s a => (hW s a).2.2.1.le
      have hlim := lasalle hφ hadd (K := WW p m q ∩ {z | c ≤ z.1}) (W := Prod.fst) (x := x)
        (P := (m, rst m)) ((isCompact_WW h).inter_right (isClosed_le continuous_const continuous_fst))
        continuous_fst.continuousOn (fun t ht => ⟨WO_sub (hW t ht), (hc t ht).le⟩) hanti
        (fun z hz hzK hzc => by
          have := rest_of_const h (hu z) hk (uniqueDiffOn_Ici 0) (mem_Ici.2 le_rfl) (fun s a => (hzK s a).1) hzc
          rw [h0] at this
          rcases this with e | e
          · have := hz.2; rw [e] at this; exact absurd this (not_le.2 hpc)
          · exact e)
      have h1 := (continuous_fst.tendsto _).comp hlim
      have h2 : m ≤ x.1 := le_of_tendsto h1 (by
        filter_upwards [eventually_ge_atTop 0] with t ht
        have := hanti (mem_Ici.2 le_rfl) ht ht
        simpa [h0] using this)
      exact absurd hxW.2.1 (not_lt.2 h2)
    obtain ⟨t₁, ht1, ht1c⟩ := hex
    have hcu := cont_u (hu x)
    obtain ⟨T, hT0, -, hTn, hs⟩ := first_exit hcu (O := {z | c < z.1})
      (isOpen_lt continuous_const continuous_fst) ht1 hc0 (not_lt.2 ht1c)
    have hTc : c ≤ (φ T x).1 := mem_of_left hcu (C := {z | c ≤ z.1})
      (isClosed_le continuous_const continuous_fst) hT0 fun s a b => le_of_lt (show c < (φ s x).1 from hs s a b)
    have hall : ∀ s, 0 ≤ s → s ≤ T → c ≤ (φ s x).1 := fun s a b => by
      rcases eq_or_lt_of_le b with e | e
      · rw [e]; exact hTc
      · exact (hs s a e).le
    have hNT : (N:ℝ) < T := by
      by_contra hc
      exact hTn (hx T ⟨hT0.le, not_lt.1 hc⟩)
    have hW : ∀ s, 0 ≤ s → s ≤ T → φ s x ∈ WW p m q := fun s a b =>
      WO_sub (WO_forward h (hu x) hk0 hk a hW0 fun r a' b' => hpc.trans_le (hall r a' (b'.trans b)))
    refine ⟨φ T x, hW T hT0.le le_rfl, le_antisymm (not_lt.1 hTn) hTc, fun t a b => ?_⟩
    rw [← hadd]
    exact ⟨hW _ (by linarith) (by linarith), hall _ (by linarith) (by linarith)⟩
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun N y hy => ⟨hy.1, hy.2.1, fun t a b => hy.2.2 t a (by push_cast; linarith)⟩) hne
    ((isCompact_WW h).of_isClosed_subset (hcl 0) fun y hy => hy.1) hcl
  rw [mem_iInter] at hy
  exact ⟨y, (hy 0).1, (hy 0).2.1, fun t ht => (hy ⌈t⌉₊).2.2 t ht (Nat.le_ceil t)⟩

end flow

private theorem dir_smooth (q : ℝ) : ContDiffOn ℝ ∞ (dir q) Om := by
  unfold dir MM NN
  refine ContDiffOn.prodMk (by fun_prop) (ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz => ?_)
  have := hz.1; have := hz.2.1
  exact ne_of_gt (by nlinarith)

/-- The choice of the right end of the region `KK`. -/
private theorem exists_v {p m q : ℝ} (h : Par p m q) (z₂ : ℝ) :
    ∃ v, p < v ∧ v < m ∧ 3 * v ^ 2 < 1 ∧ MM q v z₂ < 0 := by
  have hc0 : 0 < √(1 / 3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hc2 : √(1 / 3 : ℝ) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  set c := √(1 / 3 : ℝ)
  have hp := h.p_gt; have hp2 := h.p_lt; have hm := h.m_gt; have hm0 := h.m_pos
  have h1 : p < c := by nlinarith
  have h2 : c < m := by nlinarith
  have h3 : ∀ᶠ V in 𝓝[<] c, MM q V z₂ < 0 :=
    nhdsWithin_le_nhds ((isOpen_lt (f := fun V : ℝ => MM q V z₂) (g := fun _ => 0)
      (by unfold MM; fun_prop) (by fun_prop)).mem_nhds (h.MM_neg_mid hc0 (by linarith)))
  obtain ⟨v, hv, hv2⟩ := (h3.and (Ioo_mem_nhdsLT h1)).exists
  exact ⟨v, hv2.1, hv2.2.trans h2, by nlinarith [hv2.1, hv2.2], hv⟩

/-- For every shock there is an orbit from the upstream to the downstream state. -/
theorem exists_orbit {p m q : ℝ} (h : Par p m q) {κ : ℝ × ℝ → ℝ} (hκ : ContDiffOn ℝ ∞ κ Om)
    (hpos : ∀ z ∈ Om, 0 < κ z) :
    ∃ z : ℝ → ℝ × ℝ, ContDiff ℝ ∞ z ∧ (∀ x, HasDerivAt z (κ (z x) • dir q (z x)) x) ∧
      (∀ x, 1 / 4 < (z x).1 ∧ (z x).1 ≤ m ∧ 0 < (z x).2) ∧
      Tendsto z atBot (𝓝 (m, rst m)) ∧ Tendsto z atTop (𝓝 (p, rst p)) := by
  obtain ⟨z₁, z₂, hz1, hz2, hz⟩ := sub_log_bdd (FF_p_pos h) (21 / 8 - FF q p * Real.log (21 / 8))
  obtain ⟨v, hpv, hvm, hv, hvM⟩ := exists_v h z₂
  have hKO : KK v z₁ z₂ ⊆ Om := KK_Om hv hz1
  obtain ⟨k, hk, hks, hkO, hk0, hke⟩ := exists_trunc isOpen_Om
    ((isCompact_WW h).union (isCompact_KK hv hz1 hz2)) (union_subset (WW_Om h) hKO) hκ hpos
  have hkW : ∀ z ∈ WW p m q, 0 < k z := fun z a => by
    rw [hke z (Or.inl a)]; exact hpos z (WW_Om h a)
  have hkK : ∀ z ∈ KK v z₁ z₂, 0 < k z := fun z a => by
    rw [hke z (Or.inr a)]; exact hpos z (hKO a)
  have hF := contDiff_smul_of_tsupport isOpen_Om hk hkO (dir_smooth q)
  have hF1 := hF.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by exact_mod_cast le_top)
  obtain ⟨φ, hφ, h0, hadd, hu⟩ := exists_flow hF1 hks.smul_right
  obtain ⟨y, hyW, hyc, hyb⟩ := upstream h hpv hvm hF1 hφ h0 hadd hu hk0 hkW
  have huy := hu y
  have hback : ∀ s, s ≤ 0 → φ s y ∈ WW p m q ∧ v ≤ (φ s y).1 := fun s a => by
    have := hyb (-s) (by linarith); rwa [neg_neg] at this
  have hyO : φ 0 y ∈ WO p m q := mem_WO_of_left h huy hkW (t₀ := -1) (by norm_num)
    (fun s _ b => (hback s b.le).1) (hback 0 le_rfl).1 (by rw [h0, hyc]; exact hpv)
    (by rw [h0, hyc]; exact hvm)
  -- the upstream limit
  have hlimB : Tendsto (fun t => φ t y) atBot (𝓝 (m, rst m)) := by
    have hanti := anti_V huy hk0 (convex_Iic 0) fun s a => (hback s a).1.2.2.1
    have h1 := lasalle (φ := fun t => φ (-t)) (K := WW p m q ∩ {z | v ≤ z.1}) (W := fun z => -z.1)
      (x := y) (P := (m, rst m))
      (hφ.comp (by fun_prop : Continuous fun y : ℝ × (ℝ × ℝ) => (-y.1, y.2)))
      (fun s t x => by rw [neg_add, hadd])
      ((isCompact_WW h).inter_right (isClosed_le continuous_const continuous_fst))
      (by fun_prop) (fun t ht => hyb t ht)
      (fun s a t b hst => neg_le_neg (hanti (show -t ≤ 0 by simpa using b) (show -s ≤ 0 by simpa using a)
        (neg_le_neg hst)))
      (fun z hzK hzs hzc => by
        have := rest_of_const h (hu z) hkW (uniqueDiffOn_Iic 0) (mem_Iic.2 le_rfl) (c := z.1)
          (fun s a => by have := (hzs (-s) (by simpa using a)).1; simpa using this)
          (fun s a => by have := hzc (-s) (by simpa using a); simpa using this)
        rw [h0] at this
        rcases this with e | e
        · have := hzK.2; rw [e] at this; exact absurd this (not_le.2 hpv)
        · exact e)
    have h2 := h1.comp tendsto_neg_atBot_atTop
    refine h2.congr fun t => ?_
    simp
  -- the downstream limit and the bounds
  have hfwd : Tendsto (fun t => φ t y) atTop (𝓝 (p, rst p)) ∧
      ∀ t, 0 ≤ t → 1 / 4 < (φ t y).1 ∧ φ t y ∈ WW p m q ∪ KK v z₁ z₂ := by
    have hp3 := h.p_gt
    by_cases hc : ∀ t, 0 ≤ t → p < (φ t y).1
    · have hW : ∀ t, 0 ≤ t → φ t y ∈ WO p m q := fun t ht =>
        WO_forward h huy hk0 hkW ht hyO fun s a _ => hc s a
      have hanti := anti_V huy hk0 (convex_Ici 0) fun s a => (hW s a).2.2.1.le
      refine ⟨?_, fun t ht => ⟨by linarith [hc t ht], Or.inl (WO_sub (hW t ht))⟩⟩
      refine lasalle hφ hadd (K := WW p m q ∩ {z | z.1 ≤ v}) (W := Prod.fst)
        ((isCompact_WW h).inter_right (isClosed_le continuous_fst continuous_const))
        continuous_fst.continuousOn (fun t ht => ⟨WO_sub (hW t ht), ?_⟩) hanti
        (fun z hz hzK hzc => ?_)
      · have := hanti (mem_Ici.2 le_rfl) ht ht
        simp only [h0, hyc] at this
        exact this
      · have := rest_of_const h (hu z) hkW (uniqueDiffOn_Ici 0) (mem_Ici.2 le_rfl) (fun s a => (hzK s a).1) hzc
        rw [h0] at this
        rcases this with e | e
        · exact e
        · have := hz.2; rw [e] at this; exact absurd this (not_le.2 hvm)
    · push Not at hc
      obtain ⟨t₀, ht0, ht0p⟩ := hc
      have hcu := cont_u huy
      obtain ⟨T, hT0, -, hTn, hs⟩ := first_exit hcu (O := {z | p < z.1})
        (isOpen_lt continuous_const continuous_fst) ht0 hyO.1 (not_lt.2 ht0p)
      have hW : ∀ s, 0 ≤ s → s < T → φ s y ∈ WW p m q := fun s a b =>
        WO_sub (WO_forward h huy hk0 hkW a hyO fun r a' b' => hs r a' (b'.trans_lt b))
      have hTW := mem_of_left hcu (isClosed_WW p m q) hT0 hW
      have hTp : (φ T y).1 = p := le_antisymm (not_lt.1 hTn) hTW.1
      have htr := trap h huy hk0 hv hpv hz1 hz2 hvM hz hkK hTp hTW
      refine ⟨?_, fun t ht => ?_⟩
      · have hK : ∀ t, 0 ≤ t → φ t (φ T y) ∈ KK v z₁ z₂ := fun t ht => by
          rw [← hadd]; exact (htr _ (by linarith)).2
        have hKg : ∀ z, z ∈ KK v z₁ z₂ → z.1 ∈ DD ∧ 0 < z.2 ∧ 0 < k z := fun z a =>
          ⟨KK_DD hv a, (hKO a).2.2, hkK z a⟩
        have h1 := lasalle hφ hadd (K := KK v z₁ z₂) (W := EE p q) (x := φ T y) (P := (p, rst p))
          (isCompact_KK hv hz1 hz2)
          (fun z a => (EE_cont h (hKg z a).1 (hKg z a).2.1).continuousWithinAt) hK
          (anti_E h (hu _) hk0 (convex_Ici 0) fun s a => ⟨(hKg _ (hK s a)).1, (hKg _ (hK s a)).2.1⟩)
          (fun z _ hzs hzc => by
            have := rest_of_const_E h (hu z) (uniqueDiffOn_Ici 0) (mem_Ici.2 le_rfl)
              (fun s a => hKg _ (hzs s a)) hzc
            rwa [h0] at this)
        have h2 := h1.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)
        refine h2.congr fun t => ?_
        simp [← hadd]
      · rcases lt_or_ge t T with e | e
        · exact ⟨by linarith [(hW t ht e).1], Or.inl (hW t ht e)⟩
        · exact ⟨(htr t e).1, Or.inr (htr t e).2⟩
  have hall : ∀ t, 1 / 4 < (φ t y).1 ∧ φ t y ∈ WW p m q ∪ KK v z₁ z₂ := fun t => by
    rcases le_total 0 t with a | a
    · exact hfwd.2 t a
    · exact ⟨by linarith [(hback t a).1.1, h.p_gt], Or.inl (hback t a).1⟩
  refine ⟨fun t => φ t y, contDiff_of_ode hF huy, fun t => ?_, fun t => ⟨(hall t).1, ?_, ?_⟩, hlimB,
    hfwd.1⟩
  · have := huy t
    rwa [hke _ (hall t).2] at this
  · rcases (hall t).2 with a | a
    · exact a.2.1
    · exact a.2.1.trans hvm.le
  · rcases (hall t).2 with a | a
    · exact (WW_Om h a).2.2
    · exact (hKO a).2.2

end BDNK.Shock.E1
