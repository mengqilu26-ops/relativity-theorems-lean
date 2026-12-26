import BDNK.Shock.Algebra

/-! # A profile leaves the upstream state with `Γ < 0` and `w` decreasing -/

open Filter Topology
noncomputable section
namespace BDNK.Shock

/-! ### Real-analysis lemmas on a pair of functions `w`, `G` -/

/-- Near a zero with negative derivative, `G` is positive on the left and negative on the right. -/
private lemma sign_near {G : ℝ → ℝ} {s d : ℝ} (h : HasDerivAt G d s) (hd : d < 0) (h0 : G s = 0) :
    (∀ᶠ z in 𝓝[<] s, 0 < G z) ∧ ∀ᶠ z in 𝓝[>] s, G z < 0 := by
  have h1 : ∀ᶠ z in 𝓝[≠] s, slope G s z < 0 :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (gt_mem_nhds hd)
  have key : ∀ z, G z = (z - s) * slope G s z := by
    intro z
    have := sub_smul_slope G s z
    simp only [smul_eq_mul, vsub_eq_sub, h0, sub_zero] at this
    exact this.symm
  constructor
  · have h2 : ∀ᶠ z in 𝓝[<] s, slope G s z < 0 :=
      h1.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_lt hz)
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hzs
    rw [key z]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hzs) hz
  · have h2 : ∀ᶠ z in 𝓝[>] s, slope G s z < 0 :=
      h1.filter_mono (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
    filter_upwards [h2, self_mem_nhdsWithin] with z hz hzs
    rw [key z]
    exact mul_neg_of_pos_of_neg (sub_pos.2 hzs) hz

/-- Leftward first-zero argument. -/
private lemma no_left {w G : ℝ → ℝ} {W c : ℝ} {J : Set ℝ} {l : Filter ℝ} [l.NeBot]
    (hw : Differentiable ℝ w) (hG : Continuous G)
    (hJ : ∀ x ∈ J, ∀ y, x ≤ y → y ∈ J) (hl : ∀ x ∈ J, ∀ᶠ z in l, z ∈ J ∧ z < x)
    (hlim : Tendsto w l (𝓝 W))
    (hpos : ∀ x ∈ J, x ≤ c → 0 < G x → 0 < deriv w x)
    (hzero : ∀ x ∈ J, x ≤ c → G x = 0 → w x < W → ∃ d < 0, HasDerivAt G d x) :
    ∀ y ∈ J, y ≤ c → w y < W → G y < 0 := by
  -- strict positivity is impossible
  have main : ∀ y ∈ J, y ≤ c → w y < W → ¬ 0 < G y := by
    intro y hyJ hyc hyW hGy
    have mono : ∀ s ∈ J, s ≤ y → (∀ t, s < t → t ≤ y → 0 < G t) → w s ≤ w y := by
      intro s hs hsy hst
      have : MonotoneOn w (Set.Icc s y) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hw.continuous.continuousOn
          hw.differentiableOn ?_
        intro t ht
        rw [interior_Icc] at ht
        exact (hpos t (hJ s hs t ht.1.le) (ht.2.le.trans hyc) (hst t ht.1 ht.2.le)).le
      exact this ⟨le_rfl, hsy⟩ ⟨hsy, le_rfl⟩ hsy
    have all : ∀ z ∈ J, z ≤ y → 0 < G z := by
      intro z hz hzy
      by_contra hcon
      have hcon : G z ≤ 0 := not_lt.1 hcon
      let A : Set ℝ := Set.Icc z y ∩ G ⁻¹' Set.Iic 0
      have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage hG)
      obtain ⟨s, ⟨hsI, hsG⟩, hsmax⟩ := hAc.exists_isGreatest ⟨z, ⟨le_rfl, hzy⟩, hcon⟩
      have hsG : G s ≤ 0 := hsG
      have hright : ∀ t, s < t → t ≤ y → 0 < G t := by
        intro t hst hty
        by_contra hc
        exact absurd (hsmax ⟨⟨hsI.1.trans hst.le, hty⟩, not_lt.1 hc⟩) (not_le.2 hst)
      have hsy : s < y := lt_of_le_of_ne hsI.2 (by rintro rfl; linarith)
      have hsJ := hJ z hz s hsI.1
      have hev : ∀ᶠ t in 𝓝[>] s, 0 < G t := by
        filter_upwards [Ioc_mem_nhdsGT hsy] with t ht
        exact hright t ht.1 ht.2
      have hs0 : G s = 0 := le_antisymm hsG
        (ge_of_tendsto (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (hev.mono fun _ h => h.le))
      obtain ⟨d, hd, hD⟩ := hzero s hsJ (hsI.2.trans hyc) hs0
        ((mono s hsJ hsI.2 hright).trans_lt hyW)
      obtain ⟨t, ht1, ht2⟩ := (hev.and (sign_near hD hd hs0).2).exists
      linarith
    have hle : W ≤ w y := by
      refine le_of_tendsto hlim ?_
      filter_upwards [hl y hyJ] with z hz
      exact mono z hz.1 hz.2.le fun t h1 h2 => all t (hJ z hz.1 t h1.le) h2
    linarith
  intro y hyJ hyc hyW
  refine lt_of_le_of_ne (not_lt.1 (main y hyJ hyc hyW)) fun h0 => ?_
  obtain ⟨d, hd, hD⟩ := hzero y hyJ hyc h0 hyW
  obtain ⟨z, hz, hzy⟩ := (hl y hyJ).exists
  have h1 : ∀ᶠ t in 𝓝[<] y, w t < W :=
    (hw.continuous.continuousAt.eventually (gt_mem_nhds hyW)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ :=
    (((sign_near hD hd h0).1.and h1).and (Ico_mem_nhdsLT hzy)).exists
  exact main t (hJ z hz t ht3.1) (ht3.2.le.trans hyc) ht2 ht1

/-- Rightward first-zero argument. -/
private lemma go_right {w G : ℝ → ℝ} {W c T : ℝ}
    (hw : Differentiable ℝ w) (hG : Continuous G)
    (hneg : ∀ x, c ≤ x → x < T → G x < 0 → deriv w x < 0)
    (hzero : ∀ x, c ≤ x → x < T → G x = 0 → w x < W → ∃ d < 0, HasDerivAt G d x)
    (hc : G c < 0) (hcW : w c < W) :
    (∀ x, c ≤ x → x < T → G x < 0) ∧ ∀ x, c ≤ x → x ≤ T → w x ≤ w c := by
  have mono : ∀ s, c ≤ s → s ≤ T → (∀ t, c ≤ t → t < s → G t < 0) → w s ≤ w c := by
    intro s hcs hsT hst
    have : AntitoneOn w (Set.Icc c s) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hw.continuous.continuousOn
        hw.differentiableOn ?_
      intro t ht
      rw [interior_Icc] at ht
      exact (hneg t ht.1.le (ht.2.trans_le hsT) (hst t ht.1.le ht.2)).le
    exact this ⟨le_rfl, hcs⟩ ⟨hcs, le_rfl⟩ hcs
  have all : ∀ x, c ≤ x → x < T → G x < 0 := by
    intro x hcx hxT
    by_contra hcon
    have hcon : 0 ≤ G x := not_lt.1 hcon
    let A : Set ℝ := Set.Icc c x ∩ G ⁻¹' Set.Ici 0
    have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_Ici.preimage hG)
    obtain ⟨s, ⟨hsI, hsG⟩, hsmin⟩ := hAc.exists_isLeast ⟨x, ⟨hcx, le_rfl⟩, hcon⟩
    have hsG : 0 ≤ G s := hsG
    have hleft : ∀ t, c ≤ t → t < s → G t < 0 := by
      intro t hct hts
      by_contra hc'
      exact absurd (hsmin ⟨⟨hct, hts.le.trans hsI.2⟩, not_lt.1 hc'⟩) (not_le.2 hts)
    have hcs : c < s := lt_of_le_of_ne hsI.1 (by rintro rfl; linarith)
    have hsT : s < T := hsI.2.trans_lt hxT
    have hev : ∀ᶠ t in 𝓝[<] s, G t < 0 := by
      filter_upwards [Ico_mem_nhdsLT hcs] with t ht
      exact hleft t ht.1 ht.2
    have hs0 : G s = 0 := le_antisymm
      (le_of_tendsto (hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hev.mono fun _ h => h.le)) hsG
    obtain ⟨d, hd, hD⟩ := hzero s hsI.1 hsT hs0 ((mono s hsI.1 hsT.le hleft).trans_lt hcW)
    obtain ⟨t, ht1, ht2⟩ := (hev.and (sign_near hD hd hs0).1).exists
    linarith
  exact ⟨all, fun x h1 h2 => mono x h1 h2 fun t h3 h4 => all t h3 (h4.trans_le h2)⟩

/-- The first point after `c` at which a continuous function comes down to the level `r`. -/
private lemma first_hit {w : ℝ → ℝ} (hw : Continuous w) {c r x : ℝ} (hc : r < w c) (hcx : c ≤ x)
    (hx : w x ≤ r) : ∃ T, c < T ∧ w T = r ∧ ∀ y, c ≤ y → y < T → r < w y := by
  let A : Set ℝ := Set.Icc c x ∩ w ⁻¹' Set.Iic r
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_Iic.preimage hw)
  obtain ⟨T, ⟨hTI, hTr⟩, hTmin⟩ := hAc.exists_isLeast ⟨x, ⟨hcx, le_rfl⟩, hx⟩
  have hTr : w T ≤ r := hTr
  have hleft : ∀ y, c ≤ y → y < T → r < w y := by
    intro y h1 h2
    by_contra h
    exact absurd (hTmin ⟨⟨h1, h2.le.trans hTI.2⟩, not_lt.1 h⟩) (not_le.2 h2)
  have hcT : c < T := lt_of_le_of_ne hTI.1 (by rintro rfl; linarith)
  refine ⟨T, hcT, le_antisymm hTr ?_, hleft⟩
  refine ge_of_tendsto (hw.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio T))) ?_
  filter_upwards [Ico_mem_nhdsLT hcT] with t ht
  exact (hleft t ht.1 ht.2).le

/-! ### The profile equations in terms of signs -/

private lemma continuous_Gam {e q : ℝ} {a w : ℝ → ℝ} (ha : Continuous a) (hw : Continuous w) :
    Continuous fun x => Gam e q (a x) (w x) := by
  unfold Gam hh S5 S3
  fun_prop

private lemma hasDerivAt_Gam {e q a' x : ℝ} {a w : ℝ → ℝ} (ha : HasDerivAt a a' x)
    (hw : HasDerivAt w 0 x) (h0 : 0 < w x) :
    HasDerivAt (fun x => Gam e q (a x) (w x)) (-(e * (1 + w x) * (2 * w x - 1)) * a') x := by
  have h1 : HasDerivAt (fun x => hh (w x)) 0 x := by
    have h2 := (hw.mul (hw.const_add 1)).sqrt (by
      have : 0 < w x * (1 + w x) := by positivity
      simpa using this.ne')
    simpa [hh] using h2
  have h5 : HasDerivAt (fun x => S5 e (w x)) 0 x := by
    have := ((hw.const_mul (2 * (e + 8))).add_const (5 * e)).add_const 4
    simpa [S5] using this
  have h3 : HasDerivAt (fun x => S3 e (w x)) 0 x := by
    have := (hw.const_mul (2 * (e + 8))).add_const (3 * e)
    simpa [S3] using this
  have h := ((((ha.const_mul e).mul (hw.const_add 1)).mul
    ((hw.const_mul 2).sub_const 1)).neg.add ((h1.const_mul q).mul h5)).sub
      ((hw.const_add 1).mul h3)
  refine (h.congr_deriv ?_)
  simp only [Pi.mul_apply]
  ring

private lemma prof_signs {e wm wp : ℝ} {a w : ℝ → ℝ} (he : 0 < e) (he1 : e < 1) (hm : 1 / 2 < wm)
    (P : Prof e wm wp a w) {x : ℝ} (hR : ∀ y ≤ x, ws e < w y) (hx : 1 / 2 < w x) :
    (Gam e (qOf wm) (a x) (w x) < 0 → deriv w x < 0) ∧
    (0 < Gam e (qOf wm) (a x) (w x) → 0 < deriv w x) ∧
    (Gam e (qOf wm) (a x) (w x) = 0 → w x < wm →
      ∃ d < 0, HasDerivAt (fun x => Gam e (qOf wm) (a x) (w x)) d x) ∧
    (Gam e (qOf wm) (a x) (w x) = 0 → wm < w x →
      ∃ d > 0, HasDerivAt (fun x => Gam e (qOf wm) (a x) (w x)) d x) := by
  obtain ⟨g, hg, h1, h2⟩ := P.ode x (fun y hy => (hR y hy).le) (hR x le_rfl)
  have hw0 : 0 < w x := by linarith
  have ha0 := P.a_pos x
  have hgw : 0 < 3 * g * w x := by positivity
  have hga : 0 < 2 * g * a x := by positivity
  have hk : 0 < e * (1 + w x) * (2 * w x - 1) :=
    mul_pos (mul_pos he (by linarith)) (by linarith)
  have hD : Gam e (qOf wm) (a x) (w x) = 0 → HasDerivAt (fun x => Gam e (qOf wm) (a x) (w x))
      (-(e * (1 + w x) * (2 * w x - 1)) * (2 * g * a x * Phi e (qOf wm) (a x) (w x))) x := by
    intro h0
    have hw' := (P.w_diff x).hasDerivAt
    rw [h2, h0, mul_zero] at hw'
    have ha' := (P.a_diff x).hasDerivAt
    rw [h1] at ha'
    exact hasDerivAt_Gam ha' hw' hw0
  refine ⟨fun h => ?_, fun h => ?_, fun h0 hlt => ⟨_, ?_, hD h0⟩, fun h0 hlt => ⟨_, ?_, hD h0⟩⟩
  · rw [h2]; exact mul_neg_of_pos_of_neg hgw h
  · rw [h2]; exact mul_pos hgw h
  · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hk)
      (mul_pos hga (Phi_pos_of_Gam_eq_zero he he1 hx hlt h0))
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hk)
      (mul_neg_of_pos_of_neg hga (Phi_neg_of_Gam_eq_zero he he1 hm hlt h0))

/-- The argument from a starting end `l` (either `-∞` or a point at which the profile is at rest),
after which (on `J`) the profile is never at the upstream rest point. -/
private lemma start_core {e wm wp : ℝ} {a w : ℝ → ℝ} (he : 0 < e) (he1 : e < 1) (hm : 1 / 2 < wm)
    (hp2 : wp < 1 / 2) (P : Prof e wm wp a w)
    {J : Set ℝ} {l : Filter ℝ} [l.NeBot]
    (hJ : ∀ x ∈ J, ∀ y, x ≤ y → y ∈ J) (hl : ∀ x ∈ J, ∀ᶠ z in l, z ∈ J ∧ z < x)
    (hlw : Tendsto w l (𝓝 wm)) (hla : Tendsto a l (𝓝 (restA wm)))
    (hJc : ∀ x, x ∉ J → ws e < w x)
    (hc : ∃ c ∈ J, ∀ x ∈ J, x ≤ c → 1 / 2 < w x)
    (hrest : ∀ x ∈ J, (∀ y ≤ x, ws e < w y) → w x = wm → Gam e (qOf wm) (a x) (w x) ≠ 0) :
    ∃ (I : Set ℝ) (xh : ℝ), I.OrdConnected ∧ xh ∈ I ∧ (∀ x ∈ I, x ≤ xh) ∧ w xh = 1 / 2 ∧
      (∀ y ≤ xh, ws e < w y) ∧
      (∀ x ∈ I, 1 / 2 ≤ w x ∧ w x < wm ∧ (x < xh → Gam e (qOf wm) (a x) (w x) < 0)) ∧
      ∀ ρ > 0, ∃ x ∈ I, |w x - wm| < ρ ∧ |a x - restA wm| < ρ := by
  obtain ⟨c, hcJ, hc2⟩ := hc
  have hws : ws e < 1 / 2 := (ws_lt he he1).trans (by norm_num)
  set G : ℝ → ℝ := fun x => Gam e (qOf wm) (a x) (w x) with hGdef
  have hGc : Continuous G := continuous_Gam P.a_diff.continuous P.w_diff.continuous
  have hwc := P.w_diff.continuous
  have hRc : ∀ x ≤ c, ∀ y ≤ x, ws e < w y := by
    intro x hx y hy
    by_cases h : y ∈ J
    · exact hws.trans (hc2 y h (hy.trans hx))
    · exact hJc y h
  have sg := fun x (hx : x ∈ J) (hxc : x ≤ c) =>
    prof_signs he he1 hm P (hRc x hxc) (hc2 x hx hxc)
  -- (i) and (ii)
  have L1 : ∀ y ∈ J, y ≤ c → w y < wm → G y < 0 :=
    no_left P.w_diff hGc hJ hl hlw (fun x h1 h2 => (sg x h1 h2).2.1)
      (fun x h1 h2 => (sg x h1 h2).2.2.1)
  have L2 : ∀ y ∈ J, y ≤ c → wm < w y → 0 < G y := by
    intro y h1 h2 h3
    have := no_left (w := fun x => -w x) (G := fun x => -G x) (W := -wm) (c := c)
      P.w_diff.neg hGc.neg hJ hl hlw.neg
      (fun x h1 h2 h3 => by
        have h4 := (sg x h1 h2).1 (neg_pos.1 h3)
        rw [deriv.fun_neg]; linarith)
      (fun x h1 h2 h3 h4 => by
        obtain ⟨d, hd, hD⟩ := (sg x h1 h2).2.2.2 (neg_eq_zero.1 h3) (neg_lt_neg_iff.1 h4)
        exact ⟨-d, neg_neg_of_pos hd, hD.neg⟩)
      y h1 h2 (neg_lt_neg h3)
    exact neg_neg_iff_pos.1 this
  -- (iii)
  have L3 : ∀ y ∈ J, y ≤ c → w y ≠ wm := by
    intro y hy hyc hyw
    have hne : G y ≠ 0 := hrest y hy (hRc y hyc) hyw
    obtain ⟨z, hz, hzy⟩ := (hl y hy).exists
    have hd := (P.w_diff y).hasDerivAt.sub_const wm
    have hI := Ico_mem_nhdsLT hzy
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := (sg y hy hyc).1 h
      have h2 := (sign_near hd h1 (by simp [hyw])).1
      have h3 : ∀ᶠ t in 𝓝[<] y, G t < 0 :=
        (hGc.continuousAt.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h2.and h3).and hI).exists
      have := L2 t (hJ z hz t ht3.1) (ht3.2.le.trans hyc) (by linarith)
      linarith
    · have h1 := (sg y hy hyc).2.1 h
      have h2 := (sign_near hd.neg (neg_neg_of_pos h1) (by simp [hyw])).1
      have h3 : ∀ᶠ t in 𝓝[<] y, 0 < G t :=
        (hGc.continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
      obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h2.and h3).and hI).exists
      have ht1 : 0 < -(w t - wm) := ht1
      have := L1 t (hJ z hz t ht3.1) (ht3.2.le.trans hyc) (by linarith)
      linarith
  obtain ⟨X, hXc, hX⟩ : ∃ X, c ≤ X ∧ w X < 1 / 2 :=
    ((eventually_ge_atTop c).and (P.w_top.eventually (gt_mem_nhds hp2))).exists
  -- while `w` stays above `1/2` the equations hold
  have ext : ∀ T, (∀ y, c ≤ y → y < T → 1 / 2 < w y) → ∀ x, c ≤ x → x < T →
      ∀ y ≤ x, ws e < w y := by
    intro T hT x hcx hxT y hyx
    rcases le_total y c with h | h
    · exact hRc c le_rfl y h
    · exact hws.trans (hT y h (hyx.trans_lt hxT))
  rcases lt_or_gt_of_ne (L3 c hcJ le_rfl) with hlt | hgt
  · -- the second case
    obtain ⟨T, hcT, hTw, hT⟩ := first_hit hwc (hc2 c hcJ le_rfl) hXc hX.le
    have sg' := fun x (h1 : c ≤ x) (h2 : x < T) =>
      prof_signs he he1 hm P (ext T hT x h1 h2) (hT x h1 h2)
    obtain ⟨R1, R2⟩ := go_right (T := T) P.w_diff hGc (fun x h1 h2 => (sg' x h1 h2).1)
      (fun x h1 h2 => (sg' x h1 h2).2.2.1) (L1 c hcJ le_rfl hlt) hlt
    have left : ∀ x ∈ J, x ≤ c → w x < wm := by
      intro x hx hxc
      by_contra h
      obtain ⟨t, ht, htw⟩ := intermediate_value_Icc' hxc hwc.continuousOn
        (show wm ∈ Set.Icc (w c) (w x) from ⟨hlt.le, not_lt.1 h⟩)
      exact L3 t (hJ x hx t ht.1) ht.2 htw
    refine ⟨J ∩ Set.Iic T, T, ?_, ⟨hJ c hcJ T hcT.le, le_refl T⟩, fun x hx => hx.2, hTw, ?_, ?_, ?_⟩
    · exact ⟨fun x hx y hy z hz => ⟨hJ x hx.1 z hz.1, hz.2.trans hy.2⟩⟩
    · intro y hy
      rcases hy.lt_or_eq with h | rfl
      · rcases le_total y c with h' | h'
        · exact hRc c le_rfl y h'
        · exact hws.trans (hT y h' h)
      · rw [hTw]; exact hws
    · rintro x ⟨hxJ, hxT⟩
      have hxT : x ≤ T := hxT
      rcases le_total x c with h | h
      · exact ⟨(hc2 x hxJ h).le, left x hxJ h, fun _ => L1 x hxJ h (left x hxJ h)⟩
      · refine ⟨?_, (R2 x h hxT).trans_lt hlt, fun h' => R1 x h h'⟩
        rcases hxT.lt_or_eq with h' | rfl
        · exact (hT x h h').le
        · exact hTw.ge
    · intro ρ hρ
      have e1 := hlw.eventually (Metric.ball_mem_nhds _ hρ)
      have e2 := hla.eventually (Metric.ball_mem_nhds _ hρ)
      obtain ⟨x, ⟨h1, h2⟩, h3, h4⟩ := ((e1.and e2).and (hl c hcJ)).exists
      exact ⟨x, ⟨h3, h4.le.trans hcT.le⟩, by simpa [Real.dist_eq] using h1,
        by simpa [Real.dist_eq] using h2⟩
  · -- the first case is impossible
    exfalso
    obtain ⟨T, hcT, hTw, hT⟩ := first_hit hwc hgt hXc (hX.le.trans hm.le)
    have hT' : ∀ y, c ≤ y → y < T → 1 / 2 < w y := fun y h1 h2 => hm.trans (hT y h1 h2)
    have sg' := fun x (h1 : c ≤ x) (h2 : x < T) =>
      prof_signs he he1 hm P (ext T hT' x h1 h2) (hT' x h1 h2)
    have R := (go_right (w := fun x => -w x) (G := fun x => -G x) (W := -wm) (c := c) (T := T)
      P.w_diff.neg hGc.neg
      (fun x h1 h2 h3 => by
        have h4 := (sg' x h1 h2).2.1 (neg_neg_iff_pos.1 h3)
        rw [deriv.fun_neg]; linarith)
      (fun x h1 h2 h3 h4 => by
        obtain ⟨d, hd, hD⟩ := (sg' x h1 h2).2.2.2 (neg_eq_zero.1 h3) (neg_lt_neg_iff.1 h4)
        exact ⟨-d, neg_neg_of_pos hd, hD.neg⟩)
      (neg_neg_of_pos (L2 c hcJ le_rfl hgt)) (neg_lt_neg hgt)).2 T hcT.le le_rfl
    have R : -w T ≤ -w c := R
    linarith

/-- There is a point `xh` with `w = 1/2`, and an interval `I` ending there on which `Γ < 0` and
`1/2 ≤ w < w₋`, and which starts at the upstream state (at `-∞` or at a finite point). -/
theorem start {e wm wp : ℝ} {a w : ℝ → ℝ} (he : 0 < e) (he1 : e < 1) (hm : 1 / 2 < wm)
    (hp : 0 < wp) (hp2 : wp < 1 / 2) (hq : qOf wp = qOf wm) (P : Prof e wm wp a w) :
    ∃ (I : Set ℝ) (xh : ℝ), I.OrdConnected ∧ xh ∈ I ∧ (∀ x ∈ I, x ≤ xh) ∧ w xh = 1 / 2 ∧
      (∀ y ≤ xh, ws e < w y) ∧
      (∀ x ∈ I, 1 / 2 ≤ w x ∧ w x < wm ∧ (x < xh → Gam e (qOf wm) (a x) (w x) < 0)) ∧
      ∀ ρ > 0, ∃ x ∈ I, |w x - wm| < ρ ∧ |a x - restA wm| < ρ := by
  have hws : ws e < 1 / 2 := (ws_lt he he1).trans (by norm_num)
  have hwc := P.w_diff.continuous
  have hac := P.a_diff.continuous
  let S : Set ℝ := {x | (∀ y ≤ x, ws e < w y) ∧ w x = wm ∧ Gam e (qOf wm) (a x) (w x) = 0}
  by_cases hS : S.Nonempty
  · -- start from the last rest point
    obtain ⟨X, hX⟩ := eventually_atTop.1 (P.w_top.eventually (gt_mem_nhds hp2))
    have hbdd : BddAbove S := by
      refine ⟨X, fun x hx => ?_⟩
      by_contra h
      have h1 := hX x (not_le.1 h).le
      have h2 := hx.2.1
      linarith
    let F : Set ℝ := {x | w x = wm ∧ Gam e (qOf wm) (a x) (w x) = 0}
    have hF : IsClosed F := (isClosed_eq hwc continuous_const).inter
      (isClosed_eq (continuous_Gam hac hwc) continuous_const)
    have hs : sSup S ∈ F :=
      closure_minimal (fun x hx => hx.2) hF (csSup_mem_closure hS hbdd)
    set s := sSup S with hsdef
    have hsR : ∀ y ≤ s, ws e < w y := by
      intro y hy
      rcases hy.lt_or_eq with h | rfl
      · obtain ⟨t, ht, hyt⟩ := exists_lt_of_lt_csSup hS h
        exact ht.1 y hyt.le
      · rw [hs.1]; exact hws.trans hm
    have has : a s = restA wm := by
      have h := hs.2
      rw [hs.1] at h
      exact eq_restA_of_Gam_eq_zero he hm h
    refine start_core (J := Set.Ioi s) (l := 𝓝[>] s) he he1 hm hp2 P
      (fun x hx y hxy => lt_of_lt_of_le hx hxy) (fun x hx => Ioo_mem_nhdsGT hx) ?_ ?_
      (fun x hx => hsR x (not_lt.1 hx)) ?_ ?_
    · have := hwc.continuousAt (x := s)
      rw [ContinuousAt, hs.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have := hac.continuousAt (x := s)
      rw [ContinuousAt, has] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h1 : ∀ᶠ x in 𝓝[>] s, 1 / 2 < w x :=
        (hwc.continuousAt.eventually (lt_mem_nhds (by rw [hs.1]; exact hm))).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨u, hu, hu2⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h1
      exact ⟨u, hu, fun x hx hxu => hu2 ⟨hx, hxu⟩⟩
    · intro x hx hR hxw h0
      exact absurd (le_csSup hbdd (show x ∈ S from ⟨hR, hxw, h0⟩)) (not_le.2 hx)
  · -- start from `-∞`
    obtain ⟨c, hc⟩ := eventually_atBot.1 (P.w_bot.eventually (lt_mem_nhds hm))
    exact start_core (J := Set.univ) (l := atBot) he he1 hm hp2 P
      (fun _ _ _ _ => trivial) (fun x _ => (eventually_lt_atBot x).mono fun z hz => ⟨trivial, hz⟩)
      P.w_bot P.a_bot (fun x hx => absurd trivial hx) ⟨c, trivial, fun x _ hx => hc x hx⟩
      (fun x _ hR hxw h0 => hS ⟨x, hR, hxw, h0⟩)

end BDNK.Shock
