/- Helper lemmas for EV.RedLocal. -/
import EV.QL
import EV.Estimates

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-! ### Slices -/
section slice
variable {F R P F' R' P' Q : ℝ} {g : E3 → E3 → ℝ}

theorem rl_slice_mono (h : Slice F R P g) (hF : F ≤ F') (hR : R ≤ R') (hP : P ≤ P') :
    Slice F' R' P' g :=
  ⟨h.cont, h.nonneg, fun x v => (h.le_F x v).trans hF, h.symm,
    fun x v hx => ⟨(h.supp x v hx).1.trans hR, (h.supp x v hx).2.trans hP⟩⟩

theorem rl_slice_zero (h : Slice F R P g) (hR : R ≤ Q) (hP : P ≤ Q) {z : E3 × E3}
    (hz : Q < ‖z‖) : g z.1 z.2 = 0 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := h.supp _ _ hne
  have : ‖z‖ ≤ Q := by rw [Prod.norm_def]; exact max_le (h1.trans hR) (h2.trans hP)
  linarith

theorem rl_slice_fderiv_zero (h : Slice F R P g) (hR : R ≤ Q) (hP : P ≤ Q) {z : E3 × E3}
    (hz : Q < ‖z‖) : fderiv ℝ (unc g) z = 0 := by
  have : unc g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
    exact rl_slice_zero h hR hP hy
  rw [this.fderiv_eq]; simp

theorem rl_fderiv_Kc (h : Slice F R P g) (hR : R ≤ Q) (hP : P ≤ Q) (z : E3 × E3) :
    fderiv ℝ (unc g) z (Kc Q g z) = fderiv ℝ (unc g) z (Kt g z) := by
  rcases le_or_gt ‖z‖ Q with hz | hz
  · rw [Kc, chi_eq_one hz, one_smul]
  · rw [rl_slice_fderiv_zero h hR hP hz]; simp

theorem rl_Kc_eventuallyEq (g : E3 → E3 → ℝ) {z : E3 × E3} (hz : ‖z‖ < Q) :
    Kc Q g =ᶠ[𝓝 z] Kt g := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
  rw [Kc, chi_eq_one (le_of_lt hy), one_smul]

end slice

theorem rl_cls_mono {F R P δ G F' R' P' δ' G' : ℝ} {h : E3 × E3 → ℝ} (H : Cls F R P δ G h)
    (hF : F ≤ F') (hR : R ≤ R') (hP : P ≤ P') (hδ : δ' ≤ δ) (hG : G ≤ G') :
    Cls F' R' P' δ' G' h :=
  ⟨⟨rl_slice_mono H.slice hF hR hP, fun x => hδ.trans (H.dd x)⟩, H.c1, fun z => (H.bd z).trans hG⟩

/-! ### Uniform data of a solution on a compact time interval -/

variable {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ}

theorem rl_data (hI : TimeInt I) (h : IsRed I f) {T : ℝ} (hT : T ∈ I) :
    ∃ F R P δ G, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P ∧ 0 < δ ∧ 0 ≤ G ∧
      SliceFam F R P (fun t => f (clamp T t)) ∧
      ∀ t, Cls F R P δ G (unc (f (clamp T t))) := by
  obtain ⟨F, R, P, hF, hR, hP, hS⟩ := Fam.sliceFam hI h.toFam hT
  have hT0 : 0 ≤ T := hI.nonneg T hT
  have hcl : ∀ t, clamp T (clamp T t) = clamp T t := fun t => clamp_of_mem (clamp_mem hT0 t)
  -- lower bound for DD
  obtain ⟨CΘ, hC0, hCΘ⟩ := exists_rho_le P
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * π / 3 * (CΘ * F) * R ^ 3 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; have := pi_pos; positivity
  have hfar : ∀ t x, 4 * M + 1 ≤ ‖x‖ → 1 / 2 ≤ DD (f (clamp T t)) x := by
    intro t x hx
    have h1 := (hS.slice t).mm_le hR (CΘ * F) (hCΘ F R _ (hS.slice t)) 3 le_rfl x
    rw [← hM] at h1
    have h2 : ‖x‖ * (‖x‖ ^ 2 * mm (f (clamp T t)) x) ≤ M := by
      calc _ = ‖x‖ ^ 3 * mm (f (clamp T t)) x := by ring
        _ ≤ M := h1
    have h3 : 0 ≤ ‖x‖ ^ 2 * mm (f (clamp T t)) x := mul_nonneg (sq_nonneg _) ((hS.slice t).mm_nonneg x)
    have h4 : ‖x‖ ^ 2 * mm (f (clamp T t)) x ≤ 1 / 4 := by
      by_contra hc
      push Not at hc
      have : (4 * M + 1) * (1 / 4) ≤ ‖x‖ * (‖x‖ ^ 2 * mm (f (clamp T t)) x) :=
        mul_le_mul hx hc.le (by norm_num) (norm_nonneg _)
      linarith
    unfold DD
    linarith
  have hcD : ContinuousOn (fun q : ℝ × E3 => DD (f q.1) q.2)
      (Icc 0 T ×ˢ Metric.closedBall 0 (4 * M + 1)) :=
    (Fam.DD_c1 hI h.toFam).continuousOn.mono (prod_mono (hI.icc T hT) (subset_univ _))
  obtain ⟨q0, hq0, hmin⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E3) (4 * M + 1))).exists_isMinOn
    ⟨((0 : ℝ), (0 : E3)), ⟨left_mem_Icc.2 hT0, by simp; positivity⟩⟩ hcD
  have hq0pos : 0 < DD (f q0.1) q0.2 := h.dpos _ (hI.icc T hT hq0.1) _
  -- bound for the derivative
  have hcG : ContinuousOn (fun q : ℝ × E3 × E3 => fderiv ℝ (unc (f (clamp T q.1))) q.2)
      (Icc 0 T ×ˢ Metric.closedBall 0 (max R P)) := hS.dcont.continuousOn
  obtain ⟨G, hG⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E3 × E3) (max R P))).exists_bound_of_continuousOn hcG
  refine ⟨F, R, P, min (1 / 2) (DD (f q0.1) q0.2), max G 0, hF, hR, hP,
    lt_min (by norm_num) hq0pos, le_max_right _ _, hS, fun t => ⟨⟨hS.slice t, fun x => ?_⟩, hS.c1 t, fun z => ?_⟩⟩
  · rcases le_or_gt (4 * M + 1) ‖x‖ with hx | hx
    · exact (min_le_left _ _).trans (hfar t x hx)
    · refine (min_le_right _ _).trans ?_
      exact hmin (a := (clamp T t, x)) ⟨clamp_mem hT0 t, by simpa using hx.le⟩
  · rcases le_or_gt ‖z‖ (max R P) with hz | hz
    · have := hG (clamp T t, z) ⟨clamp_mem hT0 t, by simpa using hz⟩
      simp only [hcl] at this
      exact this.trans (le_max_left _ _)
    · rw [rl_slice_fderiv_zero (hS.slice t) (le_max_left _ _) (le_max_right _ _) hz]
      simp

/-! ### Solutions are constant along characteristics -/

theorem rl_time_nhds (hI : TimeInt I) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ Ioo 0 t) : I ∈ 𝓝 s :=
  mem_of_superset (Icc_mem_nhds hs.1 hs.2) (hI.icc t ht)

theorem rl_deriv_along (hI : TimeInt I) (h : IsRed I f) {t : ℝ} (ht : t ∈ I) {s : ℝ}
    (hs : s ∈ Ioo 0 t) {c : ℝ → E3 × E3} (hd : HasDerivAt c (Kt (f s) (c s)) s) :
    HasDerivAt (fun s => f s (c s).1 (c s).2) 0 s := by
  have hsI : s ∈ I := hI.icc t ht ⟨hs.1.le, hs.2.le⟩
  have hn : I ×ˢ (univ : Set (E3 × E3)) ∈ 𝓝 (s, c s) :=
    prod_mem_nhds (rl_time_nhds hI ht hs) univ_mem
  have hF := ((h.c1.contDiffAt hn).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨L, hL⟩ : ∃ L, HasFDerivAt (fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) L (s, c s) := ⟨_, hF⟩
  have h1 := hL.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hd)
  have h2 := hL.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (c s)))
  have h3 : HasFDerivAt (unc (f s)) (L.comp (ContinuousLinearMap.inr ℝ ℝ (E3 × E3))) (c s) :=
    HasFDerivAt.comp (g := fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) (c s) hL
      (hasFDerivAt_prodMk_right s (c s))
  have h4 := h.vlasov s hsI hs.1 (c s)
  have h5 := h2.unique h4
  rw [h3.fderiv] at h5
  have h6 : L (1, Kt (f s) (c s)) = 0 := by
    have : ((1 : ℝ), Kt (f s) (c s)) = (1, 0) + (0, Kt (f s) (c s)) := by simp
    rw [this, map_add, h5]
    simp
  rw [h6] at h1
  exact h1

theorem rl_const (hI : TimeInt I) (h : IsRed I f) {t : ℝ} (ht : t ∈ I) {c : ℝ → E3 × E3}
    (hc : ContinuousOn c (Icc 0 t)) (hd : ∀ s ∈ Ioo 0 t, HasDerivAt c (Kt (f s) (c s)) s) :
    ∀ s ∈ Icc 0 t, f t (c t).1 (c t).2 = f s (c s).1 (c s).2 := by
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · rfl
  have hcu : ContinuousOn (fun s => f s (c s).1 (c s).2) (Icc s t) := by
    have h1 : ContinuousOn (fun s => (s, c s)) (Icc 0 t) := continuousOn_id.prodMk hc
    exact (h.c1.continuousOn.comp h1 (fun σ hσ => ⟨hI.icc t ht hσ, mem_univ _⟩)).mono
      (Icc_subset_Icc_left hs.1)
  obtain ⟨σ, hσ, h0⟩ := exists_hasDerivAt_eq_slope (fun s => f s (c s).1 (c s).2) (fun _ => 0) hst hcu
    (fun σ hσ => rl_deriv_along hI h ht ⟨hs.1.trans_lt hσ.1, hσ.2⟩ (hd σ ⟨hs.1.trans_lt hσ.1, hσ.2⟩))
  have h1 : t - s ≠ 0 := by linarith
  field_simp at h0
  linarith

/-- mean value inequality with a derivative on the open interval only -/
theorem rl_mvt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c c' : ℝ → E} {a b C : ℝ}
    (hc : ContinuousOn c (Icc a b)) (hd : ∀ s ∈ Ioo a b, HasDerivAt c (c' s) s)
    (hb : ∀ s ∈ Ioo a b, ‖c' s‖ ≤ C) : ∀ s ∈ Icc a b, ‖c s - c b‖ ≤ C * (b - s) := by
  have key : ∀ s ∈ Ioo a b, ‖c s - c b‖ ≤ C * (b - s) := by
    intro s hs
    rw [norm_sub_rev]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment (hc.mono (Icc_subset_Icc_left hs.1.le))
      (fun σ hσ => (hd σ ⟨hs.1.trans_le hσ.1, hσ.2⟩).hasDerivWithinAt)
      (fun σ hσ => hb σ ⟨hs.1.trans_le hσ.1, hσ.2⟩) b ⟨hs.2.le, le_rfl⟩
  intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hst
  · simp
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · have hab := hst
    have hmem : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩
    refine ContinuousWithinAt.closure_le (f := fun s => ‖c s - c b‖) (g := fun s => C * (b - s)) hmem ?_ ?_ key
    · exact (((hc a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self).sub continuousWithinAt_const).norm
    · exact (by fun_prop : Continuous fun s => C * (b - s)).continuousWithinAt
  · exact key s ⟨has, hst⟩

/-- a priori bound of trajectories, backwards in time -/
theorem rl_traj_bound {c c' : ℝ → E3 × E3} {B L t : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hc : ∀ s, HasDerivAt c (c' s) s) (h1 : ∀ s, ‖(c' s).1‖ ≤ 1)
    (h2 : ∀ s, ‖(c' s).2‖ ≤ L * ‖(c s).2‖ + L) (ht : ‖c t‖ ≤ B) :
    ∀ s ∈ Icc 0 t, ‖(c s).1‖ ≤ B + t ∧ ‖(c s).2‖ ≤ gronwallBound B L L t := by
  have hccont : Continuous c := continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  have d1 : ∀ s, HasDerivAt (fun s => (c s).1) (c' s).1 s := fun s =>
    (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt s (hc s)
  have d2 : ∀ s, HasDerivAt (fun s => (c s).2) (c' s).2 s := fun s =>
    (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt s (hc s)
  intro s hs
  constructor
  · have k1 := rl_mvt (c := fun s => (c s).1) (c' := fun s => (c' s).1) (a := 0) (b := t) (C := 1)
      (continuous_fst.comp hccont).continuousOn (fun s _ => d1 s) (fun s _ => h1 s) s hs
    simp only [one_mul] at k1
    have k2 := norm_sub_norm_le (c s).1 (c t).1
    have k3 := (norm_fst_le (c t)).trans ht
    linarith [hs.1]
  · have hd : ∀ σ, HasDerivAt (fun σ => (c (t - σ)).2) (-(c' (t - σ)).2) σ := fun σ =>
      (d2 (t - σ)).comp_const_sub t σ
    have k1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun σ => (c (t - σ)).2)
      (f' := fun σ => -(c' (t - σ)).2) (δ := B) (K := L) (ε := L) (a := 0) (b := t)
      (fun σ _ => (hd σ).continuousAt.continuousWithinAt)
      (fun σ _ => (hd σ).hasDerivWithinAt)
      (by simp only [sub_zero]; exact (norm_snd_le (c t)).trans ht)
      (fun σ _ => by rw [norm_neg]; exact h2 _)
      (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [sub_sub_cancel, sub_zero] at k1
    exact k1.trans (gronwallBound_mono hB hL hL (by linarith [hs.1]))

/-! ### Continuity of the cut off field for a family -/

theorem rl_Kc_cont {F R P : ℝ} (h : SliceFam F R P f) (hD : ∀ t x, 0 < DD (f t) x) (Q : ℝ) :
    Continuous (fun q : ℝ × E3 × E3 => Kc Q (f q.1) q.2) := by
  have h1 : Continuous (chi Q) := (chi_contDiff Q (n := 0)).continuous
  exact (h1.comp continuous_snd).smul (h.Kt_cont hD)

theorem rl_fderiv_Kc_eq {F R P : ℝ} {g : E3 → E3 → ℝ} (h : Slice F R P g)
    (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x) (Q : ℝ) (z : E3 × E3) :
    fderiv ℝ (Kc Q g) z = chi Q z • fderiv ℝ (Kt g) z + (fderiv ℝ (chi Q) z).smulRight (Kt g z) := by
  have h1 : DifferentiableAt ℝ (chi Q) z :=
    (chi_contDiff Q (n := 1)).differentiable (by simp) z
  have h2 : DifferentiableAt ℝ (Kt g) z := (h.Kt_c1 hc hD).differentiable (by simp) z
  exact fderiv_fun_smul h1 h2

theorem rl_Kc_dcont {F R P : ℝ} (h : SliceFam F R P f) (hD : ∀ t x, 0 < DD (f t) x) (Q : ℝ) :
    Continuous (fun q : ℝ × E3 × E3 => fderiv ℝ (Kc Q (f q.1)) q.2) := by
  have h1 : Continuous (chi Q) := (chi_contDiff Q (n := 0)).continuous
  have h2 : Continuous (fderiv ℝ (chi Q)) := (chi_contDiff Q (n := 1)).continuous_fderiv (by simp)
  have h3 : (fun q : ℝ × E3 × E3 => fderiv ℝ (Kc Q (f q.1)) q.2) = fun q : ℝ × E3 × E3 =>
      chi Q q.2 • fderiv ℝ (Kt (f q.1)) q.2 + (fderiv ℝ (chi Q) q.2).smulRight (Kt (f q.1) q.2) := by
    funext q
    exact rl_fderiv_Kc_eq (h.slice q.1) (h.c1 q.1) (hD q.1) Q q.2
  rw [h3]
  refine ((h1.comp continuous_snd).smul (h.Kt_dcont hD)).add ?_
  exact isBoundedBilinearMap_smulRight.continuous.comp ((h2.comp continuous_snd).prodMk (h.Kt_cont hD))

end EV
