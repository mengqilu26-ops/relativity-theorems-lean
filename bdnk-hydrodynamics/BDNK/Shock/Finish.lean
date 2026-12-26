import BDNK.Shock.Start
import BDNK.Shock.Estimates

/-! # For large `w₋` the profile is forced into the singular value: contradiction -/

open Filter Topology
noncomputable section
namespace BDNK.Shock

/-- Steps 1 and 2: under the conditions on `w₋`, there is a point left of the singular value where
`w = w₁` and `a` is small. -/
private theorem finish_reach {e w₁ wm wp : ℝ} {a w : ℝ → ℝ} (he : 0 < e) (he1 : e < 1) (h1 : 1 < w₁)
    (hbar : ∀ wm w a, w₁ ≤ w → w ≤ wm → a * (1 + w) = 1 →
      2 * Phi e (qOf wm) a w * (1 + w) + 3 * w * Gam e (qOf wm) a w < 0)
    (hmid : ∀ wm w a, w₁ ≤ w → w ≤ wm / 2 → 0 ≤ a → a * (1 + w) ≤ 1 →
      Gam e (qOf wm) a w ≤ -(w / 2) ∧
      Phi e (qOf wm) a w + (e + 2) / 2 * Gam e (qOf wm) a w ≤ 11 * e)
    (hm : 2 * w₁ < wm) (hp : 0 < wp) (hp2 : wp < 1 / 2) (hq : qOf wp = qOf wm)
    (P : Prof e wm wp a w) :
    ∃ x₁, (∀ y ≤ x₁, ws e < w y) ∧ w x₁ = w₁ ∧
      Real.log (a x₁) ≤ 15 * e - (1 - e) / 3 * Real.log (wm / 2) := by
  obtain ⟨I, xh, hI, hxh, hle, hwh, hws, hII, hst⟩ :=
    start he he1 (by linarith) hp hp2 hq P
  have hode : ∀ x ∈ I, ∃ g > 0,
      deriv a x = 2 * g * a x * Phi e (qOf wm) (a x) (w x) ∧
      deriv w x = 3 * g * w x * Gam e (qOf wm) (a x) (w x) := fun x hx =>
    P.ode x (fun y hy => (hws y (hy.trans (hle x hx))).le) (hws x (hle x hx))
  have hda : ∀ x, HasDerivAt a (deriv a x) x := fun x => (P.a_diff x).hasDerivAt
  have hdw : ∀ x, HasDerivAt w (deriv w x) x := fun x => (P.w_diff x).hasDerivAt
  have hanti : ∀ s ∈ I, ∀ t ∈ I, s < t → w t < w s := by
    intro s hs t ht hst'
    have hsub : Set.Icc s t ⊆ I := hI.out hs ht
    refine strictAntiOn_of_deriv_neg (convex_Icc s t) P.w_diff.continuous.continuousOn ?_
      (Set.left_mem_Icc.2 hst'.le) (Set.right_mem_Icc.2 hst'.le) hst'
    intro r hr
    rw [interior_Icc] at hr
    have hrI := hsub ⟨hr.1.le, hr.2.le⟩
    obtain ⟨g, hg, -, h⟩ := hode r hrI
    obtain ⟨h2, -, h3⟩ := hII r hrI
    rw [h]
    have h4 := h3 (hr.2.trans_le (hle t ht))
    have : 0 < 3 * g * w r := by positivity
    exact mul_neg_of_pos_of_neg this h4
  -- Step 1
  have step1 : ∀ y ∈ I, w₁ ≤ w y → a y * (1 + w y) ≤ 1 := by
    intro y hy hwy
    have hA : restA wm * (1 + wm) < 1 := by
      unfold restA
      rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
    have hwm := (hII y hy).2.1
    obtain ⟨s, hs, hs1, hs2⟩ := hst (min (wm - w y) ((1 - restA wm * (1 + wm)) / (1 + wm)))
      (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
    have hs1' := (abs_lt.1 (hs1.trans_le (min_le_left _ _))).1
    have hs2' := (abs_lt.1 (hs2.trans_le (min_le_right _ _))).2
    have hsy : s < y := by
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h | h
      · rw [h] at hs1'; linarith
      · have := hanti y hy s hs h; linarith
    have hs3 : a s * (1 + w s) ≤ 1 := by
      have h5 : a s * (1 + wm) < 1 := by
        rw [lt_div_iff₀ (by linarith)] at hs2'; linarith
      have := (hII s hs).2.1
      nlinarith [P.a_pos s]
    have hsub : Set.Icc s y ⊆ I := hI.out hs hy
    have key := image_le_of_deriv_right_lt_deriv_boundary (a := s) (b := y)
      (f := fun x => a x * (1 + w x))
      (f' := fun x => deriv a x * (1 + w x) + a x * deriv w x)
      (B := fun _ => 1) (B' := fun _ => 0)
      ((P.a_diff.continuous.mul (continuous_const.add P.w_diff.continuous)).continuousOn)
      (fun x _ => ((hda x).mul ((hdw x).const_add 1)).hasDerivWithinAt)
      hs3 (fun x => hasDerivAt_const x _) ?_
    · exact key (Set.right_mem_Icc.2 hsy.le)
    · intro x hx hx1
      have hxI := hsub ⟨hx.1, hx.2.le⟩
      obtain ⟨g, hg, h6, h7⟩ := hode x hxI
      have h8 := hbar wm (w x) (a x) (hwy.trans (hanti x hxI y hy hx.2).le) (hII x hxI).2.1.le hx1
      have h9 : 0 < g * a x := mul_pos hg (P.a_pos x)
      have := mul_neg_of_pos_of_neg h9 h8
      show deriv a x * (1 + w x) + a x * deriv w x < 0
      rw [h6, h7]; linarith
  -- the points where `w = w₋/2` and `w = w₁`
  obtain ⟨s, hs, hs1, -⟩ := hst (wm / 2) (by linarith)
  have hs1' := (abs_lt.1 hs1).1
  have hsub : Set.Icc s xh ⊆ I := hI.out hs hxh
  have hivt := intermediate_value_Icc' (hle s hs) (P.w_diff.continuous.continuousOn)
  obtain ⟨x₂, hx₂, hw₂⟩ := hivt (show wm / 2 ∈ Set.Icc (w xh) (w s) from
    ⟨by rw [hwh]; linarith, by linarith⟩)
  obtain ⟨x₁, hx₁, hw₁⟩ := hivt (show w₁ ∈ Set.Icc (w xh) (w s) from
    ⟨by rw [hwh]; linarith, by linarith⟩)
  have hI₂ := hsub hx₂
  have hI₁ := hsub hx₁
  have h21 : x₂ ≤ x₁ := by
    by_contra hcon
    have := hanti x₁ hI₁ x₂ hI₂ (not_le.1 hcon); linarith
  refine ⟨x₁, fun y hy => hws y (hy.trans (hle _ hI₁)), hw₁, ?_⟩
  have hsub2 : Set.Icc x₂ x₁ ⊆ I := hI.out hI₂ hI₁
  have hwpos : ∀ x ∈ I, 0 < w x := fun x hx => by linarith [(hII x hx).1]
  have hd : ∀ x ∈ I, HasDerivAt
      (fun x => Real.log (a x) + (e + 2) / 3 * Real.log (w x) - 15 * e * (w x)⁻¹)
      (deriv a x / a x + (e + 2) / 3 * (deriv w x / w x) - 15 * e * (-deriv w x / w x ^ 2)) x :=
    fun x hx => (((hda x).log (P.a_pos x).ne').add
      (((hdw x).log (hwpos x hx).ne').const_mul _)).sub
      (((hdw x).inv (hwpos x hx).ne').const_mul _)
  have hmono := antitoneOn_of_deriv_nonpos (convex_Icc x₂ x₁)
    (fun x hx => (hd x (hsub2 hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (hsub2 (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      rw [interior_Icc] at hx
      have hxI := hsub2 ⟨hx.1.le, hx.2.le⟩
      rw [(hd x hxI).deriv]
      obtain ⟨g, hg, h6, h7⟩ := hode x hxI
      have hl := hanti x hxI x₁ hI₁ hx.2
      have hu := hanti x₂ hI₂ x hxI hx.1
      rw [hw₁] at hl
      rw [hw₂] at hu
      obtain ⟨h8, h9⟩ := hmid wm (w x) (a x) hl.le hu.le (P.a_pos x).le (step1 x hxI hl.le)
      have ha := P.a_pos x
      have hw := hwpos x hxI
      rw [h6, h7]
      have e1 : 2 * g * a x * Phi e (qOf wm) (a x) (w x) / a x
          + (e + 2) / 3 * (3 * g * w x * Gam e (qOf wm) (a x) (w x) / w x)
          - 15 * e * (-(3 * g * w x * Gam e (qOf wm) (a x) (w x)) / w x ^ 2)
          = g * (2 * (Phi e (qOf wm) (a x) (w x) + (e + 2) / 2 * Gam e (qOf wm) (a x) (w x))
            + 45 * e * (Gam e (qOf wm) (a x) (w x) / w x)) := by
        field_simp; ring
      rw [e1]
      have h10 : Gam e (qOf wm) (a x) (w x) / w x ≤ -(1 / 2) := by
        rw [div_le_iff₀ hw]; linarith
      refine mul_nonpos_of_nonneg_of_nonpos hg.le ?_
      nlinarith [mul_le_mul_of_nonneg_left h10 he.le])
    (Set.left_mem_Icc.2 h21) (Set.right_mem_Icc.2 h21) h21
  simp only [hw₁, hw₂] at hmono
  have h11 := step1 x₂ hI₂ (by linarith)
  rw [hw₂] at h11
  have hwm2 : 0 < wm / 2 := by linarith
  have h12 : Real.log (a x₂) + Real.log (wm / 2) ≤ 0 := by
    rw [← Real.log_mul (P.a_pos x₂).ne' hwm2.ne']
    refine Real.log_nonpos (mul_pos (P.a_pos _) hwm2).le ?_
    nlinarith [P.a_pos x₂]
  have h13 : 0 ≤ Real.log w₁ := Real.log_nonneg h1.le
  have h14 : w₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1.le
  have h15 : 0 < (wm / 2)⁻¹ := inv_pos.2 hwm2
  have h16 : 0 ≤ (e + 2) / 3 * Real.log w₁ := by positivity
  have h17 := mul_le_mul_of_nonneg_left h14 he.le
  have h18 := mul_pos he h15
  linarith

/-- Step 3: `a` stays small and `w ≤ w₁` as long as the singular value is not passed. -/
private theorem finish_persist {e w₁ wm wp m M δ x₁ T : ℝ} {n : ℕ} {a w : ℝ → ℝ}
    (hws0 : 0 < ws e)
    (hcp : ∀ w a, ws e ≤ w → w ≤ w₁ → 0 ≤ a → a ≤ δ →
      Gam e (qOf wm) a w ≤ -m ∧ |Phi e (qOf wm) a w| ≤ M)
    (hm : 0 < m) (hn : 2 * M < 3 * n * m) (P : Prof e wm wp a w)
    (hw₁ : w x₁ = w₁) (hsmall : a x₁ * w₁ ^ n ≤ δ * ws e ^ n)
    (hT : ∀ y < T, ws e < w y) :
    ∀ t ∈ Set.Icc x₁ T, a t ≤ δ ∧ w t ≤ w₁ := by
  have hda : ∀ x, HasDerivAt a (deriv a x) x := fun x => (P.a_diff x).hasDerivAt
  have hdw : ∀ x, HasDerivAt w (deriv w x) x := fun x => (P.w_diff x).hasDerivAt
  have hca := P.a_diff.continuous
  have hcw := P.w_diff.continuous
  have hsmallA : ∀ t, ws e ≤ w t → a t * w t ^ n ≤ a x₁ * w₁ ^ n → a t ≤ δ := by
    intro t h1 h2
    have h3 : a t * ws e ^ n ≤ δ * ws e ^ n :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hws0.le h1 n) (P.a_pos t).le).trans
        (h2.trans hsmall)
    exact le_of_mul_le_mul_right h3 (pow_pos hws0 n)
  have hsub : Set.Icc x₁ T ⊆ {t | a t * w t ^ n ≤ a x₁ * w₁ ^ n ∧ w t ≤ w₁} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ⟨by rw [hw₁], hw₁.le⟩ ?_
    · exact ((isClosed_le (hca.mul (hcw.pow n)) continuous_const).inter
        (isClosed_le hcw continuous_const)).inter isClosed_Icc
    · rintro t ⟨⟨h1, h2⟩, h3, h4⟩ y hy
      have h5 := hT t h4
      obtain ⟨g, hg, h6, h7⟩ := P.ode t (fun z hz => (hT z (hz.trans_lt h4)).le) h5
      obtain ⟨h8, h9⟩ := hcp (w t) (a t) h5.le h2 (P.a_pos t).le (hsmallA t h5.le h1)
      have hwt : 0 < w t := hws0.trans h5
      have hat := P.a_pos t
      have hd1 : deriv w t < 0 := by
        rw [h7]
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
      have hdF : HasDerivAt (fun x => a x * w x ^ n)
          (deriv a t * w t ^ n + a t * (n * w t ^ (n - 1) * deriv w t)) t :=
        (hda t).mul ((hdw t).pow n)
      have hpw : (n : ℝ) * w t ^ (n - 1) * w t = n * w t ^ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · rw [mul_assoc, pow_sub_one_mul h.ne']
      have hd2 : deriv a t * w t ^ n + a t * (n * w t ^ (n - 1) * deriv w t) < 0 := by
        have e1 : deriv a t * w t ^ n + a t * (n * w t ^ (n - 1) * deriv w t)
            = g * a t * w t ^ n * (2 * Phi e (qOf wm) (a t) (w t)
              + 3 * n * Gam e (qOf wm) (a t) (w t)) := by
          rw [h6, h7]
          linear_combination (3 * g * a t * Gam e (qOf wm) (a t) (w t)) * hpw
        rw [e1]
        refine mul_neg_of_pos_of_neg (by positivity) ?_
        have h10 := (abs_le.1 h9).2
        have h11 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) n)
        linarith
      have ev : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' t → f' < 0 →
          ∀ᶠ z in 𝓝[>] t, f z < f t := by
        intro f f' hf hf'
        have h := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi)).1
          (hf.hasDerivWithinAt (s := Set.Ioi t))
        filter_upwards [h.eventually (gt_mem_nhds hf'), self_mem_nhdsWithin] with z hz hz1
        have hz1 : t < z := hz1
        rw [slope_def_field, div_lt_iff₀ (by linarith)] at hz
        linarith
      have hev := ((ev hdF hd2).and (ev (hdw t) hd1)).and (Ioc_mem_nhdsGT hy)
      obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hev.exists
      exact ⟨z, ⟨hz1.le.trans h1, hz2.le.trans h2⟩, hz3⟩
  have hge : ∀ t ∈ Set.Icc x₁ T, ws e ≤ w t := by
    intro t ht
    have h : Set.Iio t ⊆ {y | ws e ≤ w y} := fun y hy => (hT y (lt_of_lt_of_le hy ht.2)).le
    have h2 := (isClosed_le continuous_const hcw).closure_subset_iff.2 h
    rw [closure_Iio] at h2
    exact h2 (Set.mem_Iic.2 le_rfl)
  exact fun t ht => ⟨hsmallA t (hge t ht) (hsub ht).1, (hsub ht).2⟩

theorem no_prof {e : ℝ} (he : 0 < e) (he1 : e < 1) : ∃ W > 1 / 2, ∀ wm > W, ∀ wp a w, 0 < wp →
    wp < 1 / 2 → qOf wp = qOf wm → ¬ Prof e wm wp a w := by
  obtain ⟨b₁, hb₁, hbar⟩ := barrier he he1
  obtain ⟨b₂, hb₂, hmid⟩ := middle he he1
  set w₁ := max b₁ b₂ with hw₁def
  have h1 : 1 < w₁ := hb₁.trans_le (le_max_left _ _)
  obtain ⟨m, hm, M, hM, δ, hδ, hcp⟩ := compact_part he he1 w₁
  have hws0 := ws_pos he he1
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M / (3 * m))
  have hn' : 2 * M < 3 * n * m := by
    rw [div_lt_iff₀ (by positivity)] at hn; linarith
  have h1n : 0 < w₁ ^ n := pow_pos (by linarith) n
  set D := δ * ws e ^ n / w₁ ^ n with hD
  have hDpos : 0 < D := by positivity
  set E := 3 * (15 * e - Real.log D) / (1 - e) with hE
  refine ⟨2 * w₁ + 1 / δ + 2 * Real.exp E, ?_, ?_⟩
  · have : 0 < 1 / δ := by positivity
    have := Real.exp_pos E
    linarith
  intro wm hwm wp a w hp hp2 hq P
  have hδ' : 0 < 1 / δ := by positivity
  have hexp := Real.exp_pos E
  have hwm1 : 2 * w₁ < wm := by linarith
  have hwmpos : 0 < wm := by linarith
  obtain ⟨x₁, hx₁, hwx, hlog⟩ := finish_reach he he1 h1
    (fun wm w a h => hbar wm w a ((le_max_left _ _).trans h))
    (fun wm w a h => hmid wm w a ((le_max_right _ _).trans h)) hwm1 hp hp2 hq P
  have hax : a x₁ ≤ D := by
    rw [← Real.log_le_log_iff (P.a_pos _) hDpos]
    have h2 : E ≤ Real.log (wm / 2) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith
    rw [hE, div_le_iff₀ (by linarith)] at h2
    linarith
  have hsmall : a x₁ * w₁ ^ n ≤ δ * ws e ^ n := by
    rwa [hD, le_div_iff₀ h1n] at hax
  have hq1 : 1 ≤ qOf wm := (one_lt_qOf (by linarith)).le
  have hq2 : qOf wm ≤ 1 + δ := by
    refine (qOf_le (by linarith)).trans ?_
    have : 1 / (4 * wm) ≤ δ := by
      rw [div_le_iff₀ (by linarith)]
      have h3 : 1 / δ < wm := by linarith
      rw [div_lt_iff₀ hδ] at h3
      nlinarith
    linarith
  have hcp' : ∀ w a, ws e ≤ w → w ≤ w₁ → 0 ≤ a → a ≤ δ →
      Gam e (qOf wm) a w ≤ -m ∧ |Phi e (qOf wm) a w| ≤ M :=
    fun w a h2 h3 h4 h5 => hcp _ w a h2 h3 h4 h5 hq1 hq2
  have hcw := P.w_diff.continuous
  by_cases hall : ∀ y, ws e < w y
  · -- the downstream state would not be a rest point
    have hG : ∀ᶠ x in atTop, Gam e (qOf wm) (a x) (w x) ≤ -m := by
      filter_upwards [eventually_ge_atTop x₁] with x hx
      obtain ⟨h2, h3⟩ := finish_persist hws0 hcp' hm hn' P hwx hsmall (T := x)
        (fun y _ => hall y) x ⟨hx, le_rfl⟩
      exact (hcp' _ _ (hall x).le h3 (P.a_pos x).le h2).1
    have hcont : Continuous fun p : ℝ × ℝ => Gam e (qOf wm) p.1 p.2 := by
      unfold Gam hh S5 S3; fun_prop
    have hlim := (hcont.tendsto (restA wp, wp)).comp (P.a_top.prodMk_nhds P.w_top)
    have h4 := le_of_tendsto hlim hG
    have h5 : Gam e (qOf wm) (restA wp) wp = 0 := by rw [← hq]; exact Gam_rest hp
    simp only [h5] at h4
    linarith
  · -- the singular value is reached
    push Not at hall
    obtain ⟨y₀, hy₀⟩ := hall
    set S := {y | w y ≤ ws e} with hS
    have hbdd : ∀ y ∈ S, x₁ ≤ y := by
      intro y hy
      by_contra hcon
      exact absurd (hx₁ y (not_le.1 hcon).le) (not_lt.2 hy)
    have hz : sInf S ∈ S :=
      (isClosed_le hcw continuous_const).csInf_mem ⟨y₀, hy₀⟩ ⟨x₁, hbdd⟩
    have hlt : ∀ y < sInf S, ws e < w y := fun y hy =>
      not_le.1 fun h => absurd (csInf_le ⟨x₁, hbdd⟩ (show y ∈ S from h)) (not_le.2 hy)
    generalize sInf S = z at hz hlt
    have hxz := hbdd z hz
    obtain ⟨y, hy, hwy⟩ := intermediate_value_Icc' hxz hcw.continuousOn
      (show ws e ∈ Set.Icc (w z) (w x₁) from ⟨hz, (hx₁ x₁ le_rfl).le⟩)
    have hyz : y = z := by
      rcases hy.2.eq_or_lt with h | h
      · exact h
      · exact absurd hwy (hlt y h).ne'
    rw [hyz] at hwy
    obtain ⟨h2, h3⟩ := finish_persist hws0 hcp' hm hn' P hwx hsmall hlt z ⟨hxz, le_rfl⟩
    have h4 := (hcp' _ _ hwy.ge h3 (P.a_pos z).le h2).1
    have h5 := P.sing z (fun y hy => by
      rcases hy.eq_or_lt with h | h
      · rw [h, hwy]
      · exact (hlt y h).le) hwy
    linarith

end BDNK.Shock
