import BDNK.Shock.Algebra

/-! # The barrier and the estimates for large `w₋` -/

noncomputable section
namespace BDNK.Shock

private theorem hh_nonneg' (w : ℝ) : 0 ≤ hh w := Real.sqrt_nonneg _

private theorem hh_le' {w : ℝ} (hw : 0 ≤ w) : hh w ≤ w + 1 / 2 :=
  Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

/-- `q h ≤ w + 1/2 + r + r/(2w)` when `q ≤ 1 + r/w`, in polynomial form. -/
private theorem qh_le {q w r : ℝ} (hw : 1 ≤ w) (hr : 0 ≤ r) (hq : q ≤ 1 + r / w) :
    q * hh w ≤ w + 1 / 2 + r + r / (2 * w) := by
  have hw0 : 0 < w := by linarith
  calc q * hh w ≤ (1 + r / w) * hh w := mul_le_mul_of_nonneg_right hq (hh_nonneg' w)
    _ ≤ (1 + r / w) * (w + 1 / 2) := mul_le_mul_of_nonneg_left (hh_le' hw0.le) (by positivity)
    _ = _ := by field_simp; ring

private theorem Gam_large {e q a w r : ℝ} (he : 0 < e) (he1 : e < 1) (hw : 1 ≤ w) (hr : 0 ≤ r)
    (hq : q ≤ 1 + r / w) :
    Gam e q a w ≤ -(e * a * (1 + w) * (2 * w - 1))
      + (w + 1 / 2 + r) * S5 e w + r * ((e + 8) + 9 / 2) - (1 + w) * S3 e w := by
  have hw0 : 0 < w := by linarith
  have hS : 0 < S5 e w := by unfold S5; positivity
  have h1 := mul_le_mul_of_nonneg_right (qh_le hw hr hq) hS.le
  have h2 : r / (2 * w) * S5 e w ≤ r * ((e + 8) + 9 / 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : S5 e w ≤ ((e + 8) + 9 / 2) * (2 * w) := by unfold S5; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hr]
  unfold Gam
  nlinarith

private theorem Psi_large {e q a w : ℝ} (he : 0 < e) (he1 : e < 1) (hw : 1 ≤ w)
    (hq : q ≤ 1 + 1 / 4 / w) (ha : 0 ≤ a) (ha1 : a * (1 + w) ≤ 1) :
    Phi e q a w + (e + 2) / 2 * Gam e q a w ≤ 11 * e := by
  have hw0 : 0 < w := by linarith
  rw [Phi_add_Gam hw0.le]
  have h1 := qh_le hw (by norm_num) hq
  have h2 : (1 / 4 : ℝ) / (2 * w) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h3 : q * hh w - w ≤ 1 := by linarith
  have h4 : (e + 8) * (q * hh w - w) ≤ e + 8 := by nlinarith
  have ha2 : a ≤ 1 / 2 := by nlinarith
  have h5 : a * ((e / 2 - 8) * w + (e + 2) / 2) ≤ 1 := by
    have : 0 ≤ a * w := by positivity
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h4 he.le, mul_le_mul_of_nonneg_left h5 he.le]

private theorem qOf_le_div {w wm k : ℝ} (hw : 1 ≤ w) (hk : 1 ≤ k) (h : k * w ≤ wm) :
    qOf wm ≤ 1 + 1 / (4 * k) / w := by
  have hkw : 1 ≤ k * w := by nlinarith
  refine (qOf_le (by linarith)).trans ?_
  rw [div_div]
  have : 1 / (4 * wm) ≤ 1 / (4 * k * w) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

/-- Step 1: the curve `a (1+w) = 1` is crossed downwards. (The left side is the derivative of
`a (1+w)`, divided by a positive factor.) -/
theorem barrier {e : ℝ} (he : 0 < e) (he1 : e < 1) : ∃ w₁ > 1, ∀ wm w a, w₁ ≤ w → w ≤ wm →
    a * (1 + w) = 1 →
    2 * Phi e (qOf wm) a w * (1 + w) + 3 * w * Gam e (qOf wm) a w < 0 := by
  have h1e : 0 < 1 - e := by linarith
  refine ⟨1 + 40 / e + 353 / (1 - e), ?_, fun wm w a hw hwm ha => ?_⟩
  · have : 0 < 40 / e := by positivity
    have : 0 < 353 / (1 - e) := by positivity
    linarith
  have p1 : 0 < 40 / e := by positivity
  have p2 : 0 < 353 / (1 - e) := by positivity
  have hw1 : 1 < w := by linarith
  have k1 : 40 ≤ e * w := by
    have : 40 / e ≤ w := by linarith
    rw [div_le_iff₀ he] at this; linarith
  have k2 : 353 ≤ (1 - e) * w := by
    have : 353 / (1 - e) ≤ w := by linarith
    rw [div_le_iff₀ h1e] at this; linarith
  have hq : qOf wm ≤ 1 + 1 / 4 / w := by
    simpa using qOf_le_div (k := 1) hw1.le le_rfl (by linarith)
  have ha0 : 0 ≤ a := by
    by_contra hn; push Not at hn; nlinarith
  have hP := Psi_large he he1 hw1.le hq ha0 ha.le
  have hG := Gam_large (a := a) he he1 hw1.le (by norm_num) hq
  have e1 : e * a * (1 + w) * (2 * w - 1) = e * (2 * w - 1) := by
    linear_combination e * (2 * w - 1) * ha
  rw [e1] at hG
  have hG' : Gam e (qOf wm) a w ≤ -(e * w / 4) := by
    unfold S5 S3 at hG; nlinarith
  generalize Gam e (qOf wm) a w = G at *
  generalize Phi e (qOf wm) a w = F at *
  have hF : 2 * F * (1 + w) + 3 * w * G
      = 2 * (F + (e + 2) / 2 * G) * (1 + w) + ((1 - e) * w - (e + 2)) * G := by ring
  rw [hF]
  have t1 : (F + (e + 2) / 2 * G) * (1 + w) ≤ 11 * e * (1 + w) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  have t2 : ((1 - e) * w - (e + 2)) * G ≤ 350 * -(e * w / 4) := by
    have hc : 350 ≤ (1 - e) * w - (e + 2) := by linarith
    have hew : 0 < e * w := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hG' (by linarith : 0 ≤ (1 - e) * w - (e + 2))]
  nlinarith

/-- Step 2: between `w₁` and `w₋/2`, under the barrier. -/
theorem middle {e : ℝ} (he : 0 < e) (he1 : e < 1) : ∃ w₁ > 1, ∀ wm w a, w₁ ≤ w → w ≤ wm / 2 →
    0 ≤ a → a * (1 + w) ≤ 1 →
    Gam e (qOf wm) a w ≤ -(w / 2) ∧
    Phi e (qOf wm) a w + (e + 2) / 2 * Gam e (qOf wm) a w ≤ 11 * e := by
  refine ⟨30, by norm_num, fun wm w a hw hwm ha ha1 => ⟨?_, ?_⟩⟩
  · have hq : qOf wm ≤ 1 + 1 / 8 / w := by
      have := qOf_le_div (k := 2) (w := w) (wm := wm) (by linarith) (by norm_num) (by linarith)
      norm_num at this ⊢; exact this
    have hG := Gam_large (a := a) he he1 (by linarith) (by norm_num) hq
    have : 0 ≤ e * a * (1 + w) * (2 * w - 1) :=
      mul_nonneg (by positivity) (by linarith)
    unfold S5 S3 at hG
    nlinarith
  · refine Psi_large he he1 (by linarith) ?_ ha ha1
    simpa using qOf_le_div (k := 1) (w := w) (wm := wm) (by linarith) le_rfl (by linarith)

private theorem Gam_zero_neg {e w : ℝ} (he : 0 < e) (he1 : e < 1) (hw : ws e ≤ w) :
    Gam e 1 0 w < 0 := by
  have hw0 : 0 < w := (ws_pos he he1).trans_le hw
  have hs : 0 ≤ (e + 8) * w - (1 - e) := by
    have : (1 - e) / (8 + e) ≤ w := hw
    rw [div_le_iff₀ (by linarith)] at this; linarith
  have hS3 : 0 < S3 e w := by unfold S3; positivity
  have hQ : (e + 8) * (w * S5 e w ^ 2 - (1 + w) * S3 e w ^ 2) < 0 := by
    have : (e + 8) * (w * S5 e w ^ 2 - (1 + w) * S3 e w ^ 2)
        = -(4 * (4 - e) * ((e + 8) * w - (1 - e)) ^ 2)
          - 4 * (e + 2) ^ 2 * ((e + 8) * w - (1 - e)) - 9 * e * (e + 2) ^ 2 := by
      unfold S5 S3; ring
    rw [this]
    have a1 : 0 ≤ 4 * (4 - e) * ((e + 8) * w - (1 - e)) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have a2 : 0 ≤ 4 * (e + 2) ^ 2 * ((e + 8) * w - (1 - e)) := mul_nonneg (by positivity) hs
    have a3 : 0 < 9 * e * (e + 2) ^ 2 := by positivity
    linarith
  have hQ' : w * S5 e w ^ 2 - (1 + w) * S3 e w ^ 2 < 0 := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg (by linarith : 0 ≤ e + 8) hn]
  have : hh w * S5 e w < (1 + w) * S3 e w := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, hh_sq hw0.le]
    nlinarith [mul_pos (by linarith : 0 < 1 + w) (neg_pos.2 hQ')]
  unfold Gam; linarith

private theorem Gam_cont (e : ℝ) : Continuous fun w => Gam e 1 0 w := by
  unfold Gam hh S5 S3; fun_prop

private theorem Phi_cont (e : ℝ) : Continuous fun p : ℝ × ℝ × ℝ => Phi e p.1 p.2.1 p.2.2 := by
  unfold Phi hh P0 P1; fun_prop

/-- Step 3: from `w₁` down to the singular value. -/
theorem compact_part {e : ℝ} (he : 0 < e) (he1 : e < 1) (w₁ : ℝ) :
    ∃ m > 0, ∃ M > 0, ∃ δ > 0, ∀ q w a, ws e ≤ w → w ≤ w₁ → 0 ≤ a → a ≤ δ → 1 ≤ q → q ≤ 1 + δ →
    Gam e q a w ≤ -m ∧ |Phi e q a w| ≤ M := by
  obtain ⟨W, hW1, hWw⟩ : ∃ W, 1 ≤ W ∧ w₁ ≤ W := ⟨max w₁ 1, le_max_right _ _, le_max_left _ _⟩
  have hws0 := ws_pos he he1
  have hwsW : ws e ≤ W := by linarith [ws_lt he he1]
  obtain ⟨z, hz, hmax⟩ := (isCompact_Icc (a := ws e) (b := W)).exists_isMaxOn
    ⟨_, Set.left_mem_Icc.2 hwsW⟩ (Gam_cont e).continuousOn
  have hzneg := Gam_zero_neg he he1 hz.1
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (1 : ℝ)) (b := 2)).prod
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := ws e) (b := W)))).exists_bound_of_continuousOn
    (Phi_cont e).continuousOn
  obtain ⟨m, hm⟩ : ∃ m, m = -Gam e 1 0 z / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  have hS5W : 0 < S5 e W := by unfold S5; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = e * (1 + W) + (W + 1 / 2) * S5 e W := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨m, hm0, max M 1, by positivity, min 1 (m / B), lt_min one_pos (by positivity), ?_⟩
  intro q w a hw hw1 ha had hq hqd
  have hwW : w ≤ W := hw1.trans hWw
  have hw0 : 0 < w := by linarith
  have d1 : min 1 (m / B) ≤ 1 := min_le_left _ _
  have d2 : min 1 (m / B) * B ≤ m := (le_div_iff₀ hB0).1 (min_le_right _ _)
  generalize min 1 (m / B) = δ at *
  constructor
  · have h0 : Gam e 1 0 w ≤ Gam e 1 0 z := hmax ⟨hw, hwW⟩
    have hd : Gam e q a w = Gam e 1 0 w + e * a * (1 + w) * (1 - 2 * w)
        + (q - 1) * (hh w * S5 e w) := by unfold Gam; ring
    have hδ : 0 ≤ δ := ha.trans had
    have b1 : e * a * (1 + w) * (1 - 2 * w) ≤ δ * (e * (1 + W)) := by
      calc e * a * (1 + w) * (1 - 2 * w) ≤ e * a * (1 + w) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = a * (e * (1 + w)) := by ring
        _ ≤ δ * (e * (1 + W)) := by gcongr
    have hS5 : 0 ≤ S5 e w := by unfold S5; positivity
    have hS5' : S5 e w ≤ S5 e W := by unfold S5; gcongr
    have b2 : (q - 1) * (hh w * S5 e w) ≤ δ * ((W + 1 / 2) * S5 e W) := by
      have := hh_le' hw0.le
      have hn := hh_nonneg' w
      have i1 : hh w * S5 e w ≤ (W + 1 / 2) * S5 e W :=
        mul_le_mul (by linarith) hS5' hS5 (by linarith)
      exact mul_le_mul (by linarith) i1 (by positivity) hδ
    rw [hB] at d2
    linarith
  · have := hM (q, a, w) ⟨⟨hq, by linarith⟩, ⟨ha, by linarith⟩, ⟨hw, hwW⟩⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)

end BDNK.Shock
