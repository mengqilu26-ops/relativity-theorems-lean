/- Equivalence of the original system with the reduced system; mass balance. -/
import EV.Fields
import EV.EquivAux3

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-! ### helper lemmas: radial eqv_flux for the reduced system, continuity up to `t = 0` -/

theorem IsRed.eqv_flux_eq_zero {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) {r : ℝ} (hr : 0 ≤ r) : eqv_flux f t r = 0 := by
  obtain ⟨hc, F, R, P, -, -, -, hS⟩ := h.toFam.slice hI ht
  refine h.toFam.eqv_flux_eq_zero_of_red hI h.dpos ht h0 (fun s hs v => ?_) hr
  rw [(h.vlasov t ht h0 (s • e0, v)).deriv, hS.eqv_fderiv_Kt_radial (eqv_smul_e0_ne hs), hS.eqv_xJ_radial,
    eqv_norm_smul_e0 hs.le, inner_smul_left, smul_smul, one_div_mul_cancel hs.ne', one_smul]
  simp only [conj_trivial]
  rw [mul_div_cancel_left₀ _ hs.ne']
  ring

/-- mass balance: `∂ₜ(1-2m/r) = 8π e^{μ-λ} x·J` -/
theorem IsRed.hasDerivAt_DD {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => DD (f s) x)
      (8 * π * (AA (f t) x * DD (f t) x) * ⟪x, JJ (f t) x⟫) t := by
  refine (h.toFam.eqv_hasDerivAt_DD' hI ht h0 x).congr_deriv ?_
  have := h.toFam.eqv_mdot_eq hI ht h0 (fun r hr => h.eqv_flux_eq_zero hI ht h0 hr) x
  linear_combination (-2) * this

section general
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem eqv_hasFDerivAt_space {I : Set ℝ} {S : Set E} {u : ℝ × E → G}
    (hu : ContDiffOn ℝ 1 u (I ×ˢ S)) {t : ℝ} (ht : t ∈ I) {y : E} (hy : S ∈ 𝓝 y) :
    HasFDerivAt (fun y => u (t, y))
      ((fderivWithin ℝ u (I ×ˢ S) (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y := by
  have h1 := ((hu.differentiableOn one_ne_zero) (t, y) ⟨ht, mem_of_mem_nhds hy⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) S y :=
    (hasFDerivAt_prodMk_right t y).hasFDerivWithinAt
  exact (h1.comp y h2 fun z hz => ⟨ht, hz⟩).hasFDerivAt hy

theorem eqv_continuousOn_fderiv_space {I : Set ℝ} (hI : TimeInt I) {S : Set E} (hS : UniqueDiffOn ℝ S)
    {u : ℝ × E → G} (hu : ContDiffOn ℝ 1 u (I ×ˢ S)) {y : E} (hy : S ∈ 𝓝 y) (w : E) :
    ContinuousOn (fun t => fderiv ℝ (fun y => u (t, y)) y w) I := by
  have h1 : ContinuousOn (fun t => fderivWithin ℝ u (I ×ˢ S) (t, y) (0, w)) I :=
    ((hu.continuousOn_fderivWithin (hI.eqv_uniqueDiffOn.prod hS) le_rfl).comp
      (Continuous.prodMk_left y).continuousOn fun t ht => ⟨ht, mem_of_mem_nhds hy⟩).clm_apply
      continuousOn_const
  refine h1.congr fun t ht => ?_
  simp only
  rw [(eqv_hasFDerivAt_space hu ht hy).fderiv]; simp

end general

theorem eqv_eq_zero_at_zero {I : Set ℝ} (hI : TimeInt I) {V : ℝ → ℝ} (hc : ContinuousOn V I)
    (h : ∀ t ∈ I, 0 < t → V t = 0) : ∀ t ∈ I, V t = 0 := by
  intro t ht
  rcases (hI.nonneg t ht).eq_or_lt with rfl | h0
  swap
  · exact h t ht h0
  obtain ⟨t', ht', hlt⟩ := hI.right 0 ht
  have h1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 t' := Ioo_mem_nhdsGT hlt
  have h2 : Tendsto V (𝓝[>] 0) (𝓝 (V 0)) := by
    refine (hc 0 ht).mono_left ?_
    rw [nhdsWithin, nhdsWithin]
    refine le_inf inf_le_left (le_principal_iff.2 ?_)
    filter_upwards [h1] with s hs using hI.icc t' ht' ⟨hs.1.le, hs.2.le⟩
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [h1] with s hs
  exact (h s (hI.icc t' ht' ⟨hs.1.le, hs.2.le⟩) hs.1).symm

theorem eqv_contDiffOn_ray {I : Set ℝ} {u : ℝ × E3 → ℝ} (hu : ContDiffOn ℝ 1 u (I ×ˢ univ)) (S : Set ℝ) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ => u (q.1, q.2 • e0)) (I ×ˢ S) :=
  hu.comp (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)).contDiffOn
    fun _ hq => ⟨hq.1, mem_univ _⟩

/-- the left hand side of the Vlasov equation is continuous in time, up to `t = 0` -/
theorem eqv_continuousOn_vlasov {I : Set ℝ} (hI : TimeInt I) {f : ℝ → E3 → E3 → ℝ} {lam mu : ℝ → ℝ → ℝ}
    (fC : ContDiffOn ℝ 1 (fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) (I ×ˢ univ))
    (lC : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => lam q.1 q.2) (I ×ˢ Ici 0))
    (mC : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => mu q.1 q.2) (I ×ˢ Ici 0)) {x : E3} (hx : x ≠ 0) (v : E3) :
    ContinuousOn (fun t => derivWithin (fun s => f s x v) I t
      + exp (mu t ‖x‖ - lam t ‖x‖) * fderiv ℝ (fun y => f t y v) x ((1 / √(1 + ‖v‖ ^ 2)) • v)
      - (derivWithin (fun s => lam s ‖x‖) I t * (⟪x, v⟫ / ‖x‖)
          + exp (mu t ‖x‖ - lam t ‖x‖) * deriv (mu t) ‖x‖ * √(1 + ‖v‖ ^ 2))
        * fderiv ℝ (fun w => f t x w) v ((1 / ‖x‖) • x)) I := by
  have hn : (0:ℝ) < ‖x‖ := norm_pos_iff.2 hx
  have c1 : ContinuousOn (fun t => derivWithin (fun s => f s x v) I t) I :=
    eqv_continuousOn_derivWithin_time hI
      (u := fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) fC (y := (x, v)) (mem_univ _)
  have c2 : ContinuousOn (fun t => derivWithin (fun s => lam s ‖x‖) I t) I :=
    eqv_continuousOn_derivWithin_time hI (u := fun q : ℝ × ℝ => lam q.1 q.2) lC (y := ‖x‖) hn.le
  have c3 : ContinuousOn (fun t => lam t ‖x‖) I :=
    lC.continuousOn.comp (f := fun t : ℝ => (t, ‖x‖)) (Continuous.prodMk_left ‖x‖).continuousOn
      fun s hs => ⟨hs, hn.le⟩
  have c4 : ContinuousOn (fun t => mu t ‖x‖) I :=
    mC.continuousOn.comp (f := fun t : ℝ => (t, ‖x‖)) (Continuous.prodMk_left ‖x‖).continuousOn
      fun s hs => ⟨hs, hn.le⟩
  have c5 : ContinuousOn (fun t => deriv (mu t) ‖x‖) I :=
    eqv_continuousOn_fderiv_space hI (uniqueDiffOn_Ici 0) (u := fun q : ℝ × ℝ => mu q.1 q.2) mC
      (Ici_mem_nhds hn) 1
  have d6 : ContDiffOn ℝ 1 (fun q : ℝ × E3 => f q.1 q.2 v) (I ×ˢ univ) :=
    fC.comp (f := fun q : ℝ × E3 => (q.1, q.2, v))
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  have d7 : ContDiffOn ℝ 1 (fun q : ℝ × E3 => f q.1 x q.2) (I ×ˢ univ) :=
    fC.comp (f := fun q : ℝ × E3 => (q.1, x, q.2))
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩
  have c6 : ∀ w, ContinuousOn (fun t => fderiv ℝ (fun y => f t y v) x w) I :=
    eqv_continuousOn_fderiv_space hI uniqueDiffOn_univ d6 univ_mem
  have c7 : ∀ w, ContinuousOn (fun t => fderiv ℝ (fun y => f t x y) v w) I :=
    eqv_continuousOn_fderiv_space hI uniqueDiffOn_univ d7 univ_mem
  have c8 : ContinuousOn (fun t => exp (mu t ‖x‖ - lam t ‖x‖)) I :=
    Real.continuous_exp.comp_continuousOn (c4.sub c3)
  exact (c1.add (c8.mul (c6 _))).sub
    (((c2.mul continuousOn_const).add ((c8.mul c5).mul continuousOn_const)).mul (c7 _))

theorem IsRed.isSolution {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f) :
    IsSolution I f (fun t => lamOf (f t)) (fun t => muOf (f t)) := by
  have hF := h.toFam
  have lC : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => lamOf (f q.1) q.2) (I ×ˢ Ici 0) :=
    contDiffOn_const.mul ((eqv_contDiffOn_ray (hF.DD_c1 hI) (Ici 0)).log
      fun q hq => (h.dpos q.1 hq.1 _).ne')
  have mC : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => muOf (f q.1) q.2) (I ×ˢ Ici 0) :=
    ((eqv_contDiffOn_ray (hF.AA_c1 hI h.dpos) (Ici 0)).log
      fun _ _ => (Slice.AA_pos _).ne').sub lC
  have ll : ∀ t ∈ I, Tendsto (lamOf (f t)) atTop (𝓝 0) := by
    intro t ht
    obtain ⟨hc, F, R, P, -, hR, -, hS⟩ := hF.slice hI ht
    obtain ⟨Θ, hΘ⟩ : ∃ Θ, ∀ x, rho (f t) x ≤ Θ := by
      obtain ⟨C, -, hC⟩ := exists_rho_le P
      exact ⟨_, hC F R _ hS⟩
    have h1 : Tendsto (fun r : ℝ => DD (f t) (r • e0)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun r : ℝ => 1 - 2 * (4 * π / 3 * Θ * R ^ 3 / r)) atTop (𝓝 (1 - 2 * 0)) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).const_mul 2).const_sub 1
      rw [mul_zero, sub_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 tendsto_const_nhds ?_
        (Eventually.of_forall fun r => hS.DD_le_one _)
      filter_upwards [eventually_gt_atTop 0] with r hr
      have h3 := hS.mm_le hR Θ hΘ 3 le_rfl (r • e0)
      rw [eqv_norm_smul_e0 hr.le] at h3
      rw [DD, eqv_norm_smul_e0 hr.le]
      have h4 : r ^ 2 * mm (f t) (r • e0) ≤ 4 * π / 3 * Θ * R ^ 3 / r := by
        rw [le_div_iff₀ hr]; linarith
      linarith
    have := (h1.log one_ne_zero).const_mul (-(1 / 2 : ℝ))
    rw [log_one, mul_zero] at this
    exact this
  refine ⟨hF.c1, hF.nonneg, hF.symm, hF.supp, lC, mC, ?_, ll, ?_, ?_, ?_, ?_⟩
  · intro t _; simp [lamOf, DD]
  · intro t ht
    obtain ⟨hc, F, R, P, -, hR, -, hS⟩ := hF.slice hI ht
    have : Tendsto (fun r => -lamOf (f t) r) atTop (𝓝 0) := by simpa using (ll t ht).neg
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (max R 0)] with r hr
    have h0 : 0 ≤ r := (le_max_right _ _).trans hr
    rw [muOf, hS.AA_eq_one _ (by rw [eqv_norm_smul_e0 h0]; exact (le_max_left _ _).trans hr)]
    simp
  · intro t ht x v hx
    have hn : (0:ℝ) < ‖x‖ := norm_pos_iff.2 hx
    refine eqv_eq_zero_at_zero hI (eqv_continuousOn_vlasov hI
      (lam := fun t => lamOf (f t)) (mu := fun t => muOf (f t)) hF.c1 lC mC hx v) ?_ t ht
    · intro s hs h0
      obtain ⟨hc, F, R, P, -, -, -, hS⟩ := hF.slice hI hs
      rw [hF.eqv_vlasov_lhs hI h.dpos hs h0, (h.vlasov s hs h0 (x, v)).deriv, hS.eqv_fderiv_Kt_radial hx,
        hF.eqv_mdot_eq hI hs h0 (fun r hr => h.eqv_flux_eq_zero hI hs h0 hr) x]
      have := (h.dpos s hs x).ne'
      field_simp
      ring
  · intro t ht x hx
    obtain ⟨hc, F, R, P, -, hR, -, hS⟩ := hF.slice hI ht
    rw [eqv_exp_lamOf (h.dpos t ht), ← radial_eq _ hS.eqv_DD_symm, hS.eqv_deriv_lamOf hc (h.dpos t ht)]
    have h1 := (h.dpos t ht x).ne'
    field_simp
    rw [DD]; ring
  · intro t ht x hx
    obtain ⟨hc, F, R, P, -, hR, -, hS⟩ := hF.slice hI ht
    rw [eqv_exp_lamOf (h.dpos t ht), ← radial_eq _ hS.eqv_DD_symm, hS.eqv_deriv_muOf hc (h.dpos t ht)]
    have h1 := (h.dpos t ht x).ne'
    field_simp
    rw [DD]; ring

theorem IsSolution.isRed {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} {lam mu : ℝ → ℝ → ℝ} (hI : TimeInt I)
    (h : IsSolution I f lam mu) :
    IsRed I f ∧ ∀ t ∈ I, ∀ r, 0 ≤ r → lam t r = lamOf (f t) r ∧ mu t r = muOf (f t) r := by
  have hF : Fam I f := ⟨h.f_C1, h.f_nonneg, h.f_symm, h.f_supp⟩
  have key : ∀ t ∈ I, (∀ x, 0 < DD (f t) x) ∧
      ∀ r, 0 ≤ r → lam t r = lamOf (f t) r ∧ mu t r = muOf (f t) r := by
    intro t ht
    obtain ⟨hc, F, R, P, -, -, -, hS⟩ := hF.slice hI ht
    refine hS.eqv_metric_unique hc
      (h.lam_C1.continuousOn.comp (Continuous.prodMk_right t).continuousOn fun s hs => ⟨ht, hs⟩)
      (h.mu_C1.continuousOn.comp (Continuous.prodMk_right t).continuousOn fun s hs => ⟨ht, hs⟩)
      (fun r hr => (eqv_hasFDerivAt_space h.lam_C1 ht (Ici_mem_nhds hr)).differentiableAt)
      (fun r hr => (eqv_hasFDerivAt_space h.mu_C1 ht (Ici_mem_nhds hr)).differentiableAt)
      (h.lam_zero t ht) (h.lam_lim t ht) (h.mu_lim t ht) (fun r hr => ?_) (fun r hr => ?_)
    · simpa only [eqv_norm_smul_e0 hr.le] using h.field_lam t ht (r • e0) (eqv_smul_e0_ne hr)
    · simpa only [eqv_norm_smul_e0 hr.le] using h.field_mu t ht (r • e0) (eqv_smul_e0_ne hr)
  have hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x := fun t ht => (key t ht).1
  refine ⟨⟨hF, hD, ?_⟩, fun t ht => (key t ht).2⟩
  intro t ht h0
  obtain ⟨hc, F, R, P, -, -, -, hS⟩ := hF.slice hI ht
  -- the Vlasov equation in terms of the reconstructed metric
  have hV : ∀ x v : E3, x ≠ 0 → deriv (fun s => f s x v) t
      + AA (f t) x * DD (f t) x * fderiv ℝ (unc (f t)) (x, v) ((1 / en v) • v, 0)
      - (‖x‖ ^ 2 * eqv_mdot f t x / DD (f t) x * (⟪x, v⟫ / ‖x‖)
          + (AA (f t) x * (mm (f t) x + 4 * π * prs (f t) x) * ‖x‖) * en v)
        * fderiv ℝ (unc (f t)) (x, v) (0, (1 / ‖x‖) • x) = 0 := by
    intro x v hx
    have hn : (0:ℝ) < ‖x‖ := norm_pos_iff.2 hx
    rw [← hF.eqv_vlasov_lhs hI hD ht h0, ← h.vlasov t ht x v hx]
    have e1 : derivWithin (fun s => lamOf (f s) ‖x‖) I t = derivWithin (fun s => lam s ‖x‖) I t :=
      derivWithin_congr (fun s hs => ((key s hs).2 _ hn.le).1.symm) ((key t ht).2 _ hn.le).1.symm
    have e2 : deriv (muOf (f t)) ‖x‖ = deriv (mu t) ‖x‖ := by
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [Ici_mem_nhds hn] with r hr using ((key t ht).2 r hr).2.symm
    rw [e1, e2, ((key t ht).2 _ hn.le).1, ((key t ht).2 _ hn.le).2]
  have hflux : ∀ r, 0 ≤ r → eqv_flux f t r = 0 := fun r hr => by
    refine hF.eqv_flux_eq_zero_of_sol hI hD ht h0 (fun s hs v => ?_) hr
    have := hV (s • e0) v (eqv_smul_e0_ne hs)
    rw [eqv_norm_smul_e0 hs.le, inner_smul_left, smul_smul, one_div_mul_cancel hs.ne', one_smul] at this
    simp only [conj_trivial] at this
    rw [mul_div_cancel_left₀ _ hs.ne'] at this
    linear_combination this
  have hne : ∀ x v : E3, x ≠ 0 →
      deriv (fun s => f s x v) t + fderiv ℝ (unc (f t)) (x, v) (Kt (f t) (x, v)) = 0 := by
    intro x v hx
    rw [← hV x v hx, hS.eqv_fderiv_Kt_radial hx, hF.eqv_mdot_eq hI ht h0 hflux x]
    have := (hD t ht x).ne'
    field_simp
    ring
  have hall : ∀ x v : E3,
      deriv (fun s => f s x v) t + fderiv ℝ (unc (f t)) (x, v) (Kt (f t) (x, v)) = 0 := by
    intro x v
    have c1 : Continuous (fun x : E3 => deriv (fun s => f s x v) t) :=
      (eqv_continuous_deriv_time hI hF.c1 ht h0).comp (Continuous.prodMk_left v)
    have c2 : Continuous (fun x : E3 => fderiv ℝ (unc (f t)) (x, v) (Kt (f t) (x, v))) :=
      ((hc.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_left v)).clm_apply
        ((hS.Kt_c1 hc (hD t ht)).continuous.comp (Continuous.prodMk_left v))
    have := (c1.add c2).ext_on (dense_compl_singleton (0 : E3)) continuous_const
      (fun x hx => hne x v hx)
    exact congrFun this x
  intro z
  have h1 : DifferentiableAt ℝ (fun s => f s z.1 z.2) t :=
    eqv_differentiableAt_time hI (u := fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) hF.c1 (y := z)
      (mem_univ _) ht h0
  refine h1.hasDerivAt.congr_deriv ?_
  have := hall z.1 z.2
  linarith

end EV
