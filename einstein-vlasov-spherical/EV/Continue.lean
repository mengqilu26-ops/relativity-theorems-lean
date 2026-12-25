/- A priori bounds and the continuation criterion for the reduced system. -/
import EV.RedLocal
import EV.Trick
import EV.GoodCont

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-! ### Auxiliary lemmas -/

/-- backward Gronwall inequality with a derivative on the open interval only -/
theorem ct_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ → E} {L t : ℝ}
    (ht : 0 < t) (hc : ContinuousOn q (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ q', HasDerivAt q q' s ∧ ‖q'‖ ≤ L * ‖q s‖) :
    ‖q 0‖ ≤ ‖q t‖ * exp (L * t) := by
  have key : ∀ b ∈ Ioo 0 t, ‖q 0‖ ≤ ‖q b‖ * exp (L * b) := by
    intro b hb
    have hd' : ∀ σ ∈ Ico 0 b, HasDerivAt (fun σ => q (b - σ)) (-(deriv q (b - σ))) σ ∧
        ‖-(deriv q (b - σ))‖ ≤ L * ‖q (b - σ)‖ + 0 := by
      intro σ hσ
      obtain ⟨q', h1, h2⟩ := hd (b - σ) ⟨by linarith [hσ.2], by linarith [hσ.1, hb.2]⟩
      rw [h1.deriv, norm_neg, add_zero]
      exact ⟨h1.comp_const_sub b σ, h2⟩
    have hcc : ContinuousOn (fun σ => q (b - σ)) (Icc 0 b) :=
      hc.comp (by fun_prop) (fun σ hσ => ⟨by linarith [hσ.2], by linarith [hσ.1, hb.2]⟩)
    have k := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun σ => q (b - σ))
      (f' := fun σ => -(deriv q (b - σ))) (δ := ‖q b‖) (K := L) (ε := 0) (a := 0) (b := b)
      hcc (fun σ hσ => (hd' σ hσ).1.hasDerivWithinAt) (by simp) (fun σ hσ => (hd' σ hσ).2)
      b ⟨hb.1.le, le_rfl⟩
    simpa [gronwallBound_ε0] using k
  have hmem : t ∈ closure (Ioo 0 t) := by rw [closure_Ioo ht.ne]; exact ⟨ht.le, le_rfl⟩
  refine ContinuousWithinAt.closure_le (f := fun _ => ‖q 0‖)
    (g := fun b => ‖q b‖ * exp (L * b)) hmem continuousWithinAt_const ?_ key
  exact ((hc t ⟨ht.le, le_rfl⟩).mono Ioo_subset_Icc_self).norm.mul
    (by fun_prop : Continuous fun b => exp (L * b)).continuousWithinAt

theorem ct_norm_JJ {F R P Θ : ℝ} {g : E3 → E3 → ℝ} (h : Slice F R P g) (hR : 0 ≤ R) (hΘ0 : 0 ≤ Θ)
    (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) : ‖x‖ * ‖JJ g x‖ ≤ Θ * R := by
  rcases le_or_gt ‖x‖ R with hx | hx
  · rw [mul_comm]
    exact mul_le_mul ((h.norm_JJ_le x).trans (hΘ x)) hx (norm_nonneg _) hΘ0
  · rw [h.JJ_supp x hx, norm_zero, mul_zero]; positivity

theorem ct_time_nhds {I : Set ℝ} (hI : TimeInt I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ Ioo 0 t) :
    I ∈ 𝓝 s :=
  mem_of_superset (Icc_mem_nhds hs.1 hs.2) (hI.icc t ht)

/-- lower bound for `DD` from the mass balance -/
theorem ct_DD_lower {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f)
    {t F R P Θ : ℝ} (ht : t ∈ I) (hR : 0 ≤ R) (hΘ0 : 0 ≤ Θ)
    (hS : ∀ s ∈ Icc 0 t, Slice F R P (f s)) (hΘ : ∀ s ∈ Icc 0 t, ∀ x, rho (f s) x ≤ Θ) (x : E3) :
    DD (f 0) x * exp (-(8 * π * (Θ * R) * t)) ≤ DD (f t) x := by
  have ht0 : 0 ≤ t := hI.nonneg t ht
  set K : ℝ := 8 * π * (Θ * R) with hK
  have hcD : ContinuousOn (fun s => DD (f s) x) (Icc 0 t) :=
    (Fam.DD_c1 hI h.toFam).continuousOn.comp (f := fun s : ℝ => (s, x)) (by fun_prop)
      (fun s hs => ⟨hI.icc t ht hs, mem_univ _⟩)
  have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => DD (f s) x * exp (K * s))
      ((8 * π * (AA (f s) x * DD (f s) x) * ⟪x, JJ (f s) x⟫) * exp (K * s)
        + DD (f s) x * (exp (K * s) * (K * 1))) s := by
    intro s hs
    exact (h.hasDerivAt_DD hI (hI.icc t ht ⟨hs.1.le, hs.2.le⟩) hs.1 x).mul
      (((hasDerivAt_id s).const_mul K).exp)
  have hmono : MonotoneOn (fun s => DD (f s) x * exp (K * s)) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (hcD.mul (by fun_prop : Continuous fun s => exp (K * s)).continuousOn) ?_ ?_
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [(hd s hs).deriv]
      have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
      have hsI := hI.icc t ht hs'
      have hDpos := h.dpos s hsI x
      have hA1 := (hS s hs').AA_le_one (h.dpos s hsI) x
      have hA0 : 0 < AA (f s) x := Slice.AA_pos x
      have hJ : |⟪x, JJ (f s) x⟫| ≤ Θ * R :=
        (abs_real_inner_le_norm _ _).trans (ct_norm_JJ (hS s hs') hR hΘ0 (hΘ s hs') x)
      have hJ' : -(Θ * R) ≤ AA (f s) x * ⟪x, JJ (f s) x⟫ := by
        have : |AA (f s) x * ⟪x, JJ (f s) x⟫| ≤ 1 * (Θ * R) := by
          rw [abs_mul, abs_of_pos hA0]
          exact mul_le_mul hA1 hJ (abs_nonneg _) zero_le_one
        linarith [neg_abs_le (AA (f s) x * ⟪x, JJ (f s) x⟫)]
      have e1 : (8 * π * (AA (f s) x * DD (f s) x) * ⟪x, JJ (f s) x⟫) * exp (K * s)
          + DD (f s) x * (exp (K * s) * (K * 1))
          = 8 * π * DD (f s) x * exp (K * s) * (Θ * R + AA (f s) x * ⟪x, JJ (f s) x⟫) := by
        rw [hK]; ring
      rw [e1]
      have := pi_pos
      have := exp_pos (K * s)
      exact mul_nonneg (by positivity) (by linarith)
  have h1 := hmono (left_mem_Icc.2 ht0) (right_mem_Icc.2 ht0) ht0
  simp only [mul_zero, exp_zero, mul_one] at h1
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact h1

/-- `good` and `u` differ by a multiple of `y` -/
theorem ct_good_sub {F R P Θ δ V : ℝ} {g : E3 → E3 → ℝ} (h : Slice F R P g) (hR : 0 ≤ R)
    (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (hδ : 0 < δ) (hD : ∀ x, δ ≤ DD g x) (x v y u : E3)
    (hv : en v ≤ V) :
    ‖good g x v y u - u‖ ≤ 4 * π * V / δ * (Θ * R) * ‖y‖ := by
  have hE := en_pos v
  have hDx := hδ.trans_le (hD x)
  have hπ := pi_pos
  have e1 : good g x v y u - u = -((4 * π * en v / DD g x * ⟪x, y⟫) • JJ g x) := by
    unfold good; abel
  rw [e1, norm_neg, norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 4 * π * en v / DD g x)]
  have h1 : 4 * π * en v / DD g x ≤ 4 * π * V / δ :=
    div_le_div₀ (by have := hE.le.trans hv; positivity) (by gcongr) hδ (hD x)
  have h2 : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm _ _
  have h3 := ct_norm_JJ h hR hΘ0 hΘ x
  have h0 : 0 ≤ 4 * π * V / δ := le_trans (by positivity) h1
  calc 4 * π * en v / DD g x * |⟪x, y⟫| * ‖JJ g x‖
      ≤ 4 * π * V / δ * (‖x‖ * ‖y‖) * ‖JJ g x‖ := by gcongr
    _ = 4 * π * V / δ * (‖x‖ * ‖JJ g x‖) * ‖y‖ := by ring
    _ ≤ _ := by gcongr

/-- bound for solutions of the variational equation along a characteristic with bounded momentum -/
theorem ct_var_bound : ∃ C, 1 ≤ C ∧ ∀ (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ), TimeInt I → IsRed I f →
    ∀ t ∈ I, ∀ F R P Θ δ : ℝ, 0 ≤ R → 0 ≤ P → 0 ≤ Θ → 0 < δ → δ ≤ 1 →
    (∀ s ∈ Icc 0 t, Slice F R P (f s)) → (∀ s ∈ Icc 0 t, ∀ x, rho (f s) x ≤ Θ) →
    (∀ s ∈ Icc 0 t, ∀ x, δ ≤ DD (f s) x) →
    ∀ c w : ℝ → E3 × E3, ContinuousOn c (Icc 0 t) → ContinuousOn w (Icc 0 t) →
    (∀ s ∈ Ioo 0 t, HasDerivAt c (Kt (f s) (c s)) s) →
    (∀ s ∈ Ioo 0 t, HasDerivAt w (fderiv ℝ (Kt (f s)) (c s) (w s)) s) →
    (∀ s ∈ Icc 0 t, ‖(c s).2‖ ≤ P) →
    ‖w 0‖ ≤ (1 + 4 * π * (1 + P) / δ * (Θ * R)) ^ 2 *
      exp ((1 + C * (1 / δ) * (1 + P) * (Θ * R)
        + C * (1 / δ) ^ 2 * (1 + P) ^ 2 * (Θ + Θ ^ 2 * R ^ 2)) * t) * ‖w t‖ := by
  obtain ⟨C, hC, htr⟩ := trick
  refine ⟨C, hC, ?_⟩
  intro I f hI h t ht F R P Θ δ hR hP hΘ0 hδ hδ1 hS hΘ hD c w hc hw hdc hdw hcP
  have ht0 : 0 ≤ t := hI.nonneg t ht
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * π * (1 + P) / δ * (Θ * R) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C * (1 / δ) * (1 + P) * (Θ * R) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = C * (1 / δ) ^ 2 * (1 + P) ^ 2 * (Θ + Θ ^ 2 * R ^ 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hπ := pi_pos
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK'0 : 0 ≤ K' := by rw [hK']; positivity
  rw [← hM, ← hK, ← hK']
  have hen : ∀ s ∈ Icc 0 t, en (c s).2 ≤ 1 + P := fun s hs =>
    (en_le _).trans (by linarith [hcP s hs])
  -- comparison of `w` and `q`
  set η : ℝ → E3 := fun s => good (f s) (c s).1 (c s).2 (w s).1 (w s).2 with hη
  have hcmp : ∀ s ∈ Icc 0 t, ‖η s - (w s).2‖ ≤ M * ‖(w s).1‖ := by
    intro s hs
    rw [hM]
    exact ct_good_sub (hS s hs) hR hΘ0 (hΘ s hs) hδ (hD s hs) _ _ _ _ (hen s hs)
  set q : ℝ → E3 × E3 := fun s => ((w s).1, η s) with hq
  have hq1 : ‖q t‖ ≤ (1 + M) * ‖w t‖ := by
    have h1 := hcmp t ⟨ht0, le_rfl⟩
    have h2 := norm_fst_le (w t)
    have h3 := norm_snd_le (w t)
    have h4 : ‖η t‖ ≤ ‖η t - (w t).2‖ + ‖(w t).2‖ := by
      simpa using norm_add_le (η t - (w t).2) (w t).2
    have h5 : M * ‖(w t).1‖ ≤ M * ‖w t‖ := by gcongr
    have h6 : 0 ≤ M * ‖w t‖ := by positivity
    rw [Prod.norm_def]
    exact max_le (by simp only [hq]; linarith) (by simp only [hq]; linarith)
  have hq2 : ‖w 0‖ ≤ (1 + M) * ‖q 0‖ := by
    have h1 := hcmp 0 ⟨le_rfl, ht0⟩
    have h2 : ‖(w 0).1‖ ≤ ‖q 0‖ := norm_fst_le (q 0)
    have h3 : ‖η 0‖ ≤ ‖q 0‖ := norm_snd_le (q 0)
    have h4 : ‖(w 0).2‖ ≤ ‖η 0 - (w 0).2‖ + ‖η 0‖ := by
      have := norm_sub_le (η 0) (η 0 - (w 0).2)
      rw [sub_sub_cancel] at this
      linarith
    have h5 : M * ‖(w 0).1‖ ≤ M * ‖q 0‖ := by gcongr
    have h6 : 0 ≤ M * ‖q 0‖ := by positivity
    rw [Prod.norm_def (x := w 0)]
    exact max_le (by linarith) (by linarith)
  have hgr : ‖q 0‖ ≤ ‖q t‖ * exp ((1 + K + K') * t) := by
    rcases eq_or_lt_of_le ht0 with ht0' | ht0'
    · rw [← ht0']; simp
    refine ct_gronwall ht0' ((continuous_fst.comp_continuousOn hw).prodMk
      (good_cont hI h ht hc hw)) ?_
    intro s hs
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
    have hsI := hI.icc t ht hs'
    obtain ⟨ηd, e, h1, h2, h3, h4⟩ := htr I f hI h s hsI hs.1 Θ R (1 / δ) hΘ0 hR
      (by rw [le_div_iff₀ hδ]; linarith) (hΘ s hs')
      (fun x v hx => ((hS s hs').supp x v hx).1) (fun x => by simpa using hD s hs' x)
      c w (hdc s hs) (hdw s hs)
    refine ⟨((fderiv ℝ (Kt (f s)) (c s) (w s)).1, ηd),
      ((ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt s (hdw s hs)).prodMk h1, ?_⟩
    have a1 : ‖(w s).1‖ ≤ ‖q s‖ := norm_fst_le (q s)
    have a2 : ‖η s‖ ≤ ‖q s‖ := norm_snd_le (q s)
    have hE := hen s hs'
    have hE0 := (en_pos (c s).2).le
    have b1 : ‖e‖ ≤ K * ‖q s‖ := by
      refine h3.trans ?_
      rw [hK]; gcongr
    have b2 : ‖ηd‖ ≤ K' * ‖q s‖ + K * ‖q s‖ := by
      refine h4.trans ?_
      rw [hK, hK']; gcongr
    have hA1 := (hS s hs').AA_le_one (h.dpos s hsI) (c s).1
    have hA0 : 0 < AA (f s) (c s).1 := Slice.AA_pos _
    have hD1 := (hS s hs').DD_le_one (c s).1
    have hD0 := h.dpos s hsI (c s).1
    have b3 : ‖(AA (f s) (c s).1 * DD (f s) (c s).1) • velD (c s).2 (η s)‖ ≤ ‖q s‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hA0 hD0)]
      have h5 : ‖velD (c s).2 (η s)‖ ≤ 1 * ‖η s‖ :=
        ((velD (c s).2).le_opNorm _).trans (by gcongr; exact velD_norm_le _)
      have h6 : AA (f s) (c s).1 * DD (f s) (c s).1 ≤ 1 := 
        (mul_le_mul hA1 hD1 hD0.le zero_le_one).trans (by norm_num)
      calc _ ≤ 1 * (1 * ‖η s‖) := mul_le_mul h6 h5 (norm_nonneg _) zero_le_one
        _ ≤ _ := by linarith
    have b4 : ‖(fderiv ℝ (Kt (f s)) (c s) (w s)).1‖ ≤ ‖q s‖ + K * ‖q s‖ := by
      rw [h2]
      exact (norm_add_le _ _).trans (add_le_add b3 b1)
    have p1 : 0 ≤ K * ‖q s‖ := by positivity
    have p2 : 0 ≤ K' * ‖q s‖ := by positivity
    have p3 := norm_nonneg (q s)
    have e1 : (1 + K + K') * ‖q s‖ = ‖q s‖ + K * ‖q s‖ + K' * ‖q s‖ := by ring
    rw [Prod.norm_def, e1]
    exact max_le (by simp only; linarith) (by simp only; linarith)
  calc ‖w 0‖ ≤ (1 + M) * ‖q 0‖ := hq2
    _ ≤ (1 + M) * (((1 + M) * ‖w t‖) * exp ((1 + K + K') * t)) := by
        gcongr
        exact hgr.trans (by gcongr)
    _ = _ := by ring

/-- the derivative of a `C¹` slice is bounded -/
theorem ct_fderiv_bound {F R P : ℝ} {g : E3 → E3 → ℝ} (h : Slice F R P g)
    (hc : ContDiff ℝ 1 (unc g)) : ∃ G, 0 ≤ G ∧ ∀ z, ‖fderiv ℝ (unc g) z‖ ≤ G := by
  have hcs : HasCompactSupport (unc g) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3 × E3) (max R P)) ?_
    intro z hz
    obtain ⟨h1, h2⟩ := h.supp z.1 z.2 hz
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le_max h1 h2
  obtain ⟨G, hG⟩ := (hcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hc.continuous_fderiv one_ne_zero)
  exact ⟨max G 0, le_max_right _ _, fun z => (hG z).trans (le_max_left _ _)⟩

/-- if the momentum support stays bounded, everything stays bounded on a bounded time interval -/
theorem red_bounds {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f) (T P : ℝ)
    (hT : ∀ t ∈ I, t ≤ T) (hP : ∀ t ∈ I, ∀ x v, f t x v ≠ 0 → ‖v‖ ≤ P) :
    ∃ F R P' δ G : ℝ, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P' ∧ 0 < δ ∧ 0 ≤ G ∧ ∀ t ∈ I, Slice F R P' (f t) ∧
      (∀ x, δ ≤ DD (f t) x) ∧ ∀ z, ‖fderiv ℝ (unc (f t)) z‖ ≤ G := by
  have hT0 : 0 ≤ T := hT 0 hI.zero_mem
  obtain ⟨hc0, F, R0, P0, hF, hR0, hP0, hS0⟩ := Fam.slice hI h.toFam hI.zero_mem
  obtain ⟨R, hR⟩ : ∃ R, R = R0 + T := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = max P 0 := ⟨_, rfl⟩
  have hR' : 0 ≤ R := by rw [hR]; positivity
  have hP'0 : 0 ≤ P' := by rw [hP']; exact le_max_right _ _
  -- the class of slices
  have hS : ∀ t ∈ I, Slice F R P' (f t) := by
    intro t ht
    obtain ⟨hc, _, _, _, _, _, _, hSt⟩ := Fam.slice hI h.toFam ht
    obtain ⟨h1, h2⟩ := red_supp hI h hS0.le_F (fun x v hx => (hS0.supp x v hx).1) ht
    refine ⟨hSt.cont, h.nonneg t ht, h1, h.symm t ht, fun x v hx => ⟨?_, ?_⟩⟩
    · rw [hR]; linarith [h2 x v hx, hT t ht]
    · rw [hP']; exact (hP t ht x v hx).trans (le_max_left _ _)
  obtain ⟨CΘ, hCΘ0, hCΘ⟩ := exists_rho_le P'
  obtain ⟨Θ, hΘd⟩ : ∃ Θ, Θ = CΘ * F := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘd]; positivity
  have hΘ : ∀ t ∈ I, ∀ x, rho (f t) x ≤ Θ := fun t ht x => by
    rw [hΘd]; exact hCΘ F R _ (hS t ht) x
  -- lower bound for `DD`
  obtain ⟨δ0, hδ0, hD0⟩ := hS0.exists_le_DD (h.dpos 0 hI.zero_mem)
  obtain ⟨δ, hδd⟩ : ∃ δ, δ = δ0 * exp (-(8 * π * (Θ * R) * T)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδd]; positivity
  have hπ := pi_pos
  have hD : ∀ t ∈ I, ∀ x, δ ≤ DD (f t) x := by
    intro t ht x
    have h1 := ct_DD_lower hI h ht hR' hΘ0 (fun s hs => hS s (hI.icc t ht hs))
      (fun s hs => hΘ s (hI.icc t ht hs)) x
    refine le_trans ?_ h1
    rw [hδd]
    refine mul_le_mul (hD0 x) ?_ (exp_pos _).le (h.dpos 0 hI.zero_mem x).le
    refine exp_le_exp.2 (neg_le_neg ?_)
    have := hT t ht
    gcongr
  have hδ1 : δ ≤ 1 := (hD 0 hI.zero_mem 0).trans (hS0.DD_le_one 0)
  -- bound for the derivative
  obtain ⟨G0, hG0, hG0b⟩ := ct_fderiv_bound hS0 hc0
  obtain ⟨C, hC, hvar⟩ := ct_var_bound
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + C * (1 / δ) * (1 + P') * (Θ * R)
        + C * (1 / δ) ^ 2 * (1 + P') ^ 2 * (Θ + Θ ^ 2 * R ^ 2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (1 + 4 * π * (1 + P') / δ * (Θ * R)) ^ 2 := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨F, R, P', δ, G0 * (M * exp (L * T)), hF, hR', hP'0, hδ, by positivity, fun t ht =>
    ⟨hS t ht, hD t ht, fun z => ?_⟩⟩
  have hsub : ∀ s ∈ Icc 0 t, s ∈ I := hI.icc t ht
  have ht0 := hI.nonneg t ht
  by_cases hz : z ∈ tsupport (unc (f t))
  swap
  · rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hz, norm_zero]; positivity
  have hzB : ‖z‖ < max R P' + 1 := by
    have h1 : tsupport (unc (f t)) ⊆ Metric.closedBall 0 (max R P') := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro y hy
      obtain ⟨h1, h2⟩ := (hS t ht).supp y.1 y.2 hy
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le_max h1 h2
    have := mem_closedBall_zero_iff.1 (h1 hz)
    linarith
  obtain ⟨Φ, W, hrep⟩ := red_rep hI h ht (max R P' + 1)
  have hnhds : ∀ᶠ y in 𝓝 z, ‖y‖ < max R P' + 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hzB
  obtain ⟨hΦt, hWt, hΦc, hWc, hd, hrest⟩ := hrep z hzB
  -- momentum stays bounded along the characteristic
  have hcP : ∀ s ∈ Icc 0 t, ‖(Φ s z).2‖ ≤ P' := by
    intro s hs
    by_contra hcon
    push Not at hcon
    refine absurd hz (notMem_tsupport_iff_eventuallyEq.2 ?_)
    have hcont : ContinuousAt (fun y => ‖(Φ s y).2‖) z :=
      (hrest s hs).1.continuousAt.snd.norm
    filter_upwards [hnhds, hcont.eventually (lt_mem_nhds hcon)] with y hy1 hy2
    have h1 := ((hrep y hy1).2.2.2.2.2 s hs).2
    simp only [unc, Pi.zero_apply]
    rw [h1]
    by_contra hne
    have := ((hS s (hsub s hs)).supp _ _ hne).2
    exact absurd hy2 (not_lt.2 this)
  -- bound of `W`
  have h0mem : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl, ht0⟩
  have hW : ‖W 0 z‖ ≤ M * exp (L * T) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    have h1 := hvar I f hI h t ht F R P' Θ δ hR' hP'0 hΘ0 hδ hδ1 (fun s hs => hS s (hsub s hs))
      (fun s hs => hΘ s (hsub s hs)) (fun s hs => hD s (hsub s hs)) (fun s => Φ s z)
      (fun s => W s z y) hΦc (hWc.clm_apply continuousOn_const) (fun s hs => (hd s hs).1)
      (fun s hs => by
        have := (hd s hs).2.clm_apply (hasDerivAt_const s y)
        simpa using this) hcP
    rw [← hL, ← hM, hWt] at h1
    refine h1.trans ?_
    simp only [ContinuousLinearMap.coe_id', id_eq]
    have := hT t ht
    gcongr
  have hder : HasFDerivAt (unc (f t)) ((fderiv ℝ (unc (f 0)) (Φ 0 z)).comp (W 0 z)) z := by
    have h1 : HasFDerivAt (unc (f 0)) (fderiv ℝ (unc (f 0)) (Φ 0 z)) (Φ 0 z) :=
      (hc0.differentiable one_ne_zero _).hasFDerivAt
    refine (h1.comp z (hrest 0 h0mem).1).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy
    exact ((hrep y hy).2.2.2.2.2 0 h0mem).2
  rw [hder.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hG0b _) hW (norm_nonneg _) hG0)

theorem red_extend {T : ℝ} (hT : 0 < T) {f : ℝ → E3 → E3 → ℝ} (h : IsRed (Ico 0 T) f) (P : ℝ)
    (hP : ∀ t ∈ Ico 0 T, ∀ x v, f t x v ≠ 0 → ‖v‖ ≤ P) :
    ∃ T' > T, ∃ f', IsRed (Ico 0 T') f' ∧ ∀ t ∈ Ico 0 T, f' t = f t := by
  have hI := timeInt_Ico hT
  obtain ⟨F, R, P', δ, G, hF, hR, hP', hδ, hG, hb⟩ := red_bounds hI h T P (fun t ht => ht.2.le) hP
  obtain ⟨T0, hT0, hloc⟩ := red_local F R P' δ G hF hR hP' hδ hG
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = max 0 (T - T0 / 2) := ⟨_, rfl⟩
  have h0 : 0 ≤ t0 := by rw [ht0]; exact le_max_left _ _
  have h1 : t0 < T := by rw [ht0]; exact max_lt hT (by linarith)
  have h2 : T - T0 / 2 ≤ t0 := by rw [ht0]; exact le_max_right _ _
  have ht0I : t0 ∈ Ico 0 T := ⟨h0, h1⟩
  obtain ⟨hS, hD, hGb⟩ := hb t0 ht0I
  obtain ⟨f1, hf1, hf10⟩ := hloc (f t0) hS (Fam.slice hI h.toFam ht0I).1 hD hGb
  have h3 : T < t0 + T0 := by linarith
  obtain ⟨g, hg, hgf⟩ := h.glue h0 h1 hf1 h3 hf10
  exact ⟨t0 + T0, h3, g, hg, hgf⟩

end EV
