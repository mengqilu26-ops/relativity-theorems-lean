/- Future geodesic completeness of the spacetime of a dispersing solution. -/
import EV.Flow
import EV.Equiv
import EV.GeodesicAux4

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Geo

theorem timeInt_Ici : TimeInt (Ici (0:ℝ)) :=
  ⟨self_mem_Ici, fun _ h => h, fun _ _ => Icc_subset_Ici_self,
    fun t ht => ⟨t + 1, by simp only [mem_Ici] at *; linarith, by linarith⟩⟩

/-- velocity integrals of a bounded Lipschitz family with bounded support -/
theorem BL.vint {X : Type*} [PseudoMetricSpace X] {s : Set X} (H : X → E3 → E3) (r : ℝ)
    (hH : BL (s ×ˢ Metric.closedBall (0 : E3) r) (fun q : X × E3 => H q.1 q.2))
    (hz : ∀ x ∈ s, ∀ v, r < ‖v‖ → H x v = 0) : BL s (fun x => ∫ v, H x v) := by
  obtain ⟨C, h0, h1, h2⟩ := hH
  set K := Metric.closedBall (0 : E3) r with hK
  have hKc : IsCompact K := isCompact_closedBall 0 r
  have hset : ∀ x ∈ s, ∫ v, H x v = ∫ v in K, H x v := fun x hx =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => hz x hx v (by
      simpa [hK] using hv)).symm
  have hint : ∀ x ∈ s, IntegrableOn (H x) K := by
    intro x hx
    refine ContinuousOn.integrableOn_compact hKc ?_
    have : LipschitzOnWith ⟨C, h0⟩ (H x) K := LipschitzOnWith.of_dist_le_mul fun v hv v' hv' => by
      rw [dist_eq_norm]
      refine (h2 (x, v) ⟨hx, hv⟩ (x, v') ⟨hx, hv'⟩).trans ?_
      rw [Prod.dist_eq]
      simp only [dist_self]
      rw [max_eq_right dist_nonneg]
      exact le_rfl
    exact this.continuousOn
  have hV : volume K < ⊤ := hKc.measure_lt_top
  refine ⟨C * volume.real K, by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · simp only [hset x hx]
    exact norm_setIntegral_le_of_norm_le_const hV fun v hv => h1 (x, v) ⟨hx, hv⟩
  · simp only [hset x hx, hset y hy]
    rw [← integral_sub (hint x hx) (hint y hy)]
    refine (norm_setIntegral_le_of_norm_le_const (C := C * dist x y) hV fun v hv => ?_).trans
      (le_of_eq (by ring))
    refine (h2 (x, v) ⟨hx, hv⟩ (y, v) ⟨hy, hv⟩).trans ?_
    rw [Prod.dist_eq]
    simp

theorem bl_PP {f : ℝ → E3 → E3 → ℝ} (h : Fam (Ici 0) f) (R : ℝ) :
    BL (SR R) (fun p : ℝ × E3 => PP (f p.1) p.2) := by
  obtain ⟨r, hr⟩ := h.supp |R| (abs_nonneg R)
  refine BL.vint (fun (p : ℝ × E3) v => (f p.1 p.2 v * ⟪p.2, v⟫ / en v) • v) r ?_ ?_
  · refine BL.of_contDiffOn ?_ ((convex_SR R).prod (convex_closedBall 0 r))
      ((isCompact_SR R).prod (isCompact_closedBall 0 r))
    have c1 : ContDiffOn ℝ 1 (fun q : (ℝ × E3) × E3 => f q.1.1 q.1.2 q.2)
        (SR R ×ˢ Metric.closedBall (0:E3) r) :=
      h.c1.comp (g := fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2)
        (f := fun q : (ℝ × E3) × E3 => (q.1.1, q.1.2, q.2))
        (by fun_prop) (fun q hq => ⟨hq.1.1, mem_univ _⟩)
    have c2 : ContDiff ℝ 1 (fun q : (ℝ × E3) × E3 => ⟪q.1.2, q.2⟫) :=
      (contDiff_snd.comp contDiff_fst).inner ℝ contDiff_snd
    have c3 : ContDiff ℝ 1 (fun q : (ℝ × E3) × E3 => en q.2) := contDiff_en.comp contDiff_snd
    exact ((c1.mul c2.contDiffOn).div c3.contDiffOn fun q _ => (en_pos _).ne').smul contDiff_snd.contDiffOn
  · intro p hp v hv
    have : f p.1 p.2 v = 0 := by
      by_contra hne
      have ht : p.1 ≤ |R| := (le_abs_self _).trans ((norm_fst_le p).trans (hp.2.trans (le_abs_self _)))
      exact absurd (hr p.1 hp.1 ht p.2 v hne).2 (not_le.2 hv)
    simp [this]

/-- spatial derivative of a function on spacetime -/
theorem fderivWithin_space {G : ℝ × E3 → ℝ} (hG : ContDiffOn ℝ 1 G region) {p : ℝ × E3} (hp : p ∈ region)
    {L : E3 →L[ℝ] ℝ} (hL : HasFDerivAt (fun x => G (p.1, x)) L p.2) (y : E3) :
    fderivWithin ℝ G region p (0, y) = L y := by
  have h1 := (hG.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun x : E3 => (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ E3) univ p.2 :=
    (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt
  have h3 := (HasFDerivWithinAt.comp (g := G) (f := fun x : E3 => (p.1, x)) (t := region) p.2 h1 h2
    (fun x _ => ⟨hp.1, mem_univ _⟩)).hasFDerivAt univ_mem
  have := hL.unique h3
  rw [this]; rfl

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

theorem metric_formula {F R P : ℝ} {f : ℝ → E3 → E3 → ℝ} {p : ℝ × E3} (hs : Slice F R P (f p.1))
    (hD : ∀ x, 0 < DD (f p.1) x) (u w : ℝ × E3) :
    metric (fun t => lamOf (f t)) (fun t => muOf (f t)) p u w
      = -(AA (f p.1) p.2 ^ 2 * DD (f p.1) p.2) * u.1 * w.1 + ⟪u.2, w.2⟫
        + (2 * mm (f p.1) p.2 / DD (f p.1) p.2) * ⟪p.2, u.2⟫ * ⟪p.2, w.2⟫ := by
  have e1 : DD (f p.1) (‖p.2‖ • e0) = DD (f p.1) p.2 :=
    (radial_eq (DD (f p.1)) (fun A x => by rw [DD, DD, hs.mm_symm, A.norm_map]) p.2).symm
  have e2 : AA (f p.1) (‖p.2‖ • e0) = AA (f p.1) p.2 := by
    have : ‖‖p.2‖ • e0‖ = ‖p.2‖ := by rw [norm_smul, norm_norm, norm_e0, mul_one]
    rw [AA, AA, this]
  have hd := hD p.2
  have ha := Slice.AA_pos (g := f p.1) p.2
  have l1 : exp (2 * lamOf (f p.1) ‖p.2‖) = (DD (f p.1) p.2)⁻¹ := by
    rw [lamOf, e1, ← Real.exp_log hd, ← Real.exp_neg, Real.log_exp]; congr 1; ring
  have l2 : exp (2 * muOf (f p.1) ‖p.2‖) = AA (f p.1) p.2 ^ 2 * DD (f p.1) p.2 := by
    have : 2 * muOf (f p.1) ‖p.2‖ = log (AA (f p.1) p.2) + log (AA (f p.1) p.2) + log (DD (f p.1) p.2) := by
      rw [muOf, lamOf, e1, e2]; ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_log ha, Real.exp_log hd]; ring
  have hDe : DD (f p.1) p.2 = 1 - 2 * ‖p.2‖ ^ 2 * mm (f p.1) p.2 := rfl
  rw [metric, l1, l2]
  rcases eq_or_ne p.2 0 with hx | hx
  · simp [hx]
  · have hx' : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hd' := hd.ne'
    generalize DD (f p.1) p.2 = d at *
    generalize mm (f p.1) p.2 = m at *
    generalize AA (f p.1) p.2 = a at *
    generalize ⟪p.2, u.2⟫ = b at *
    generalize ⟪p.2, w.2⟫ = c at *
    generalize ‖p.2‖ = r at *
    field_simp
    rw [hDe]; ring

theorem decay_aux {C R t : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (ht : 0 ≤ t) :
    C / (1 + t) ^ 3 * (R + t) ≤ C * (1 + R) / (1 + t) ^ 2 := by
  have h1 : 0 < 1 + t := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (R + t) ≤ (1 + R) * (1 + t) := by nlinarith
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ C * (1 + t) ^ 2 by positivity)
  linarith [this]

theorem decay_aux2 {C R t : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (ht : 0 ≤ t) :
    C / (1 + t) ^ 3 * (R + t) ^ 2 ≤ C * (1 + R) ^ 2 := by
  have h1 : 0 < 1 + t := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 : (R + t) ≤ (1 + R) * (1 + t) := by nlinarith
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (1 + t) ^ 2 ≤ (1 + t) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ C * (1 + R) ^ 2 by positivity)
  have h6 := mul_le_mul_of_nonneg_left h3 hC
  calc C * (R + t) ^ 2 ≤ C * ((1 + R) * (1 + t)) ^ 2 := h6
    _ = C * (1 + R) ^ 2 * (1 + t) ^ 2 := by ring
    _ ≤ _ := h5

end Geo

open Geo in
theorem geodesic_complete {f : ℝ → E3 → E3 → ℝ} (h : IsRed (Ici 0) f) (R C : ℝ)
    (hsupp : ∀ t, 0 ≤ t → ∀ x v, f t x v ≠ 0 → ‖x‖ ≤ R + t)
    (hrho : ∀ t, 0 ≤ t → ∀ x, rho (f t) x ≤ C / (1 + t) ^ 3)
    (hD : ∀ t, 0 ≤ t → ∀ x, 1 / 2 ≤ DD (f t) x) :
    FutureGeodesicallyComplete (fun t => lamOf (f t)) (fun t => muOf (f t)) := by
  have hF := h.toFam
  have hI := timeInt_Ici
  have hDp : ∀ t ∈ Ici (0:ℝ), ∀ x, 0 < DD (f t) x := fun t ht x => by linarith [hD t ht x]
  have hsl : ∀ t, 0 ≤ t → ContDiff ℝ 1 (unc (f t)) ∧ ∃ F P, Slice F (|R| + t) P (f t) := by
    intro t ht
    obtain ⟨hc, F, R0, P, -, -, -, hs⟩ := hF.slice hI (t := t) ht
    exact ⟨hc, F, P, { hs with
      supp := fun x v hv => ⟨(hsupp t ht x v hv).trans (by linarith [le_abs_self R]), (hs.supp x v hv).2⟩ }⟩
  have hC : 0 ≤ C := by
    obtain ⟨-, F, P, hs⟩ := hsl 0 le_rfl
    have := (hs.rho_nonneg 0).trans (hrho 0 le_rfl 0)
    simpa using this
  have hR := abs_nonneg R
  have hπ := Real.pi_gt_three
  have hrx : ∀ p ∈ region, ‖p.2‖ * rho (f p.1) p.2 ≤ C * (1 + |R|) / (1 + p.1) ^ 2 := by
    intro p hp
    obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    have ht : 0 ≤ p.1 := hp.1
    refine le_trans ?_ (decay_aux hC hR ht)
    rcases le_or_gt ‖p.2‖ (|R| + p.1) with hle | hgt
    · rw [mul_comm]
      exact mul_le_mul (hrho p.1 ht p.2) hle (norm_nonneg _) (by positivity)
    · rw [hs.rho_supp _ hgt, mul_zero]; positivity
  have hcc : ∀ p ∈ region, C * (1 + |R|) / (1 + p.1) ^ 2 ≤ 4 * π * C * (1 + |R|) / (1 + p.1) ^ 2 := by
    intro p hp
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ C * (1 + |R|) := by positivity
    nlinarith
  refine Bg.complete (lam := fun t => lamOf (f t)) (mu := fun t => muOf (f t))
    { M := fun p => mm (f p.1) p.2
      D := fun p => DD (f p.1) p.2
      A := fun p => AA (f p.1) p.2
      ρ := fun p => rho (f p.1) p.2
      Pv := fun p => PP (f p.1) p.2
      c := 4 * π * C * (1 + |R|)
      cA := exp (-(4 * π * (C * (1 + |R|) ^ 2) / (1 / 2)))
      M_c1 := hF.mm_c1 hI
      D_c1 := hF.DD_c1 hI
      A_c1 := hF.AA_c1 hI hDp
      D_eq := fun p _ => rfl
      M_nonneg := fun p hp => ?_
      D_ge := fun p hp => hD p.1 hp.1 p.2
      cA_pos := exp_pos _
      A_ge := fun p hp => ?_
      A_le := fun p hp => ?_
      dM_x := fun p hp hx y => ?_
      dD_x := fun p hp y => ?_
      dA_x := fun p hp y => ?_
      bl_ρ := fun r => BL.of_contDiffOn ((hF.rho_c1 hI).mono (SR_subset r)) (convex_SR r) (isCompact_SR r)
      bl_Pv := bl_PP hF
      c_nonneg := by positivity
      decM := fun p hp => ?_
      decρ := fun p hp => ?_
      decPv := fun p hp => ?_
      metric_eq := fun p hp u w => ?_ }
  · obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    exact hs.mm_nonneg p.2
  · obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    have ht : 0 ≤ p.1 := hp.1
    refine le_trans ?_ (hs.AA_ge (by positivity) (1 / 2) (by norm_num) (hD p.1 ht) _ (hrho p.1 ht) p.2)
    refine exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
    rw [mul_assoc (4 * π)]
    exact mul_le_mul_of_nonneg_left (decay_aux2 hC hR ht) (by positivity)
  · obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    exact hs.AA_le_one (hDp p.1 hp.1) p.2
  · obtain ⟨hc, F, P, hs⟩ := hsl p.1 hp.1
    rw [fderivWithin_space (hF.mm_c1 hI) hp
      ((hs.mm_c1 hc).differentiable one_ne_zero p.2).hasFDerivAt y]
    exact hs.fderiv_mm_radial hc p.2 y hx
  · obtain ⟨hc, F, P, hs⟩ := hsl p.1 hp.1
    rw [fderivWithin_space (hF.DD_c1 hI) hp (hs.hasFDerivAt_DD hc p.2) y]
    simp
  · obtain ⟨hc, F, P, hs⟩ := hsl p.1 hp.1
    rw [fderivWithin_space (hF.AA_c1 hI hDp) hp (hs.hasFDerivAt_AA (hDp p.1 hp.1) p.2) y]
    simp
    ring
  · obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    have ht : 0 ≤ p.1 := hp.1
    have h1 := hs.mm_le (by positivity) _ (hrho p.1 ht) 1 (by norm_num) p.2
    rw [pow_one, pow_one, mul_assoc] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (decay_aux hC hR ht) (by positivity)).trans ?_)
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ π * (C * (1 + |R|)) := by positivity
    nlinarith
  · obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    rw [abs_of_nonneg (hs.rho_nonneg _)]
    exact (hrx p hp).trans (hcc p hp)
  · obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    exact (hs.norm_PP_le _).trans ((hrx p hp).trans (hcc p hp))
  · obtain ⟨-, F, P, hs⟩ := hsl p.1 hp.1
    exact metric_formula hs (hDp p.1 hp.1) u w

end EV
