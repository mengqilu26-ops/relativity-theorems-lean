/- Auxiliary lemmas for EV.Fields: `C¹` families on `[0,T)`. -/
import EV.FieldsAux4

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Fld

variable {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ}

theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clamp_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp T t = t := by
  rw [clamp, min_eq_left ht.2, max_eq_right ht.1]

theorem clamp_cont (T : ℝ) : Continuous (clamp T) := by unfold clamp; fun_prop

/-- extension of a `C¹` family to negative times -/
structure Ext (T R : ℝ) (f k : ℝ → E3 → E3 → ℝ) : Prop where
  eq : ∀ t ∈ Ico 0 T, k t = f t
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × E3 × E3 => k q.1 q.2.1 q.2.2) (Ioo (-T) T ×ˢ univ)
  supp : ∀ t ∈ Ioo (-T) T, ∀ x v, k t x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R

theorem exists_ext (hI : TimeInt I) (h : Fam I f) {T : ℝ} (hT : T ∈ I) (hT0 : 0 < T) :
    ∃ R k, 0 ≤ R ∧ Ext T R f k := by
  obtain ⟨R, hR⟩ := h.supp T hT
  have hsub : Ico 0 T ⊆ I := fun t ht => hI.icc T hT ⟨ht.1, ht.2.le⟩
  have hR' : ∀ t ∈ Ico 0 T, ∀ x v, f t x v ≠ 0 → ‖x‖ ≤ max R 0 ∧ ‖v‖ ≤ max R 0 := fun t ht x v hx =>
    ⟨(hR t (hsub ht) ht.2.le x v hx).1.trans (le_max_left _ _),
      (hR t (hsub ht) ht.2.le x v hx).2.trans (le_max_left _ _)⟩
  set K : ℝ × E3 × E3 → ℝ := refl (fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) with hK
  refine ⟨max R 0, fun t x v => K (t, x, v), le_max_right _ _, ?_, ?_, ?_⟩
  · intro t ht
    funext x v
    simp [hK, refl, ht.1]
  · exact refl_contDiffOn hT0 (h.c1.mono (prod_mono hsub (subset_refl _)))
  · intro t ht x v hx
    by_cases h0 : 0 ≤ t
    · refine hR' t ⟨h0, ht.2⟩ x v ?_
      simpa [hK, refl, h0] using hx
    · push Not at h0
      by_cases h1 : f 0 x v = 0
      · refine hR' (-t) ⟨by linarith, by linarith [ht.1]⟩ x v ?_
        intro h2
        exact hx (by simp [hK, refl, not_le.2 h0, h1, h2])
      · exact hR' 0 ⟨le_rfl, hT0⟩ x v h1

section ext
variable {T R : ℝ} {k : ℝ → E3 → E3 → ℝ}

theorem Ext.zero (h : Ext T R f k) {t : ℝ} (ht : t ∈ Ioo (-T) T) (x v : E3) (hv : R < ‖v‖) : k t x v = 0 := by
  by_contra hc
  exact absurd (h.supp t ht x v hc).2 (not_le.2 hv)

theorem isOpen_U (T : ℝ) : IsOpen (Ioo (-T) T ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ

theorem Ext.c1' (h : Ext T R f k) : ContDiffOn ℝ 1 (fun q : (ℝ × E3) × E3 => k q.1.1 q.1.2 q.2)
    ((Ioo (-T) T ×ˢ univ) ×ˢ univ) :=
  h.c1.comp (g := fun q : ℝ × E3 × E3 => k q.1 q.2.1 q.2.2)
    (f := fun q : (ℝ × E3) × E3 => (q.1.1, q.1.2, q.2)) (ContDiff.contDiffOn (by fun_prop))
    (fun q hq => ⟨hq.1.1, mem_univ _⟩)

theorem en_c1 : ContDiffOn ℝ 1 (fun q : (ℝ × E3) × E3 => en q.2) ((Ioo (-T) T ×ˢ univ) ×ˢ univ) :=
  (contDiff_en.comp contDiff_snd).contDiffOn

theorem Ext.rho_c1 (h : Ext T R f k) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => rho (k q.1) q.2) (Ioo (-T) T ×ˢ univ) :=
  contDiffOn_vint (fun (q : ℝ × E3) v => en v * k q.1 q.2 v) _ (isOpen_U T) (en_c1.mul h.c1') R
    fun q hq v hv => by rw [h.zero hq.1 _ _ hv, mul_zero]

theorem Ext.JJ_c1 (h : Ext T R f k) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => JJ (k q.1) q.2) (Ioo (-T) T ×ˢ univ) :=
  contDiffOn_vint (fun (q : ℝ × E3) v => k q.1 q.2 v • v) _ (isOpen_U T)
    (h.c1'.smul contDiff_snd.contDiffOn) R
    fun q hq v hv => by rw [h.zero hq.1 _ _ hv, zero_smul]

theorem Ext.PP_c1 (h : Ext T R f k) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => PP (k q.1) q.2) (Ioo (-T) T ×ˢ univ) := by
  have hi : ContDiffOn ℝ 1 (fun q : (ℝ × E3) × E3 => ⟪q.1.2, q.2⟫) ((Ioo (-T) T ×ˢ univ) ×ˢ univ) :=
    (ContDiff.inner ℝ (by fun_prop) (by fun_prop)).contDiffOn
  exact contDiffOn_vint (fun (q : ℝ × E3) v => (k q.1 q.2 v * ⟪q.2, v⟫ / en v) • v) _ (isOpen_U T)
    (((h.c1'.mul hi).div en_c1 (fun q _ => (en_pos _).ne')).smul contDiff_snd.contDiffOn) R
    fun q hq v hv => by rw [h.zero hq.1 _ _ hv]; simp

theorem Ext.mm_c1 (h : Ext T R f k) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => mm (k q.1) q.2) (Ioo (-T) T ×ˢ univ) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  refine contDiffAt_const.mul (fld_contDiffAt_iint (O := (Ioo (-T) T ×ˢ (univ : Set E3)) ×ˢ univ)
    (G := fun p : (ℝ × E3) × ℝ => p.2 ^ 2 * rho (k p.1.1) (p.2 • p.1.2)) ((isOpen_U T).prod isOpen_univ) ?_
    (fun s _ => ⟨hq, mem_univ _⟩))
  refine ContDiffOn.mul (ContDiff.contDiffOn (by fun_prop)) ?_
  exact h.rho_c1.comp (g := fun q : ℝ × E3 => rho (k q.1) q.2)
    (f := fun p : (ℝ × E3) × ℝ => (p.1.1, p.2 • p.1.2)) (ContDiff.contDiffOn (by fun_prop))
    (fun q hq => ⟨hq.1.1, mem_univ _⟩)

theorem DD_c1_of {S : Set (ℝ × E3)} (h : ContDiffOn ℝ 1 (fun q : ℝ × E3 => mm (k q.1) q.2) S) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => DD (k q.1) q.2) S := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × E3 => 2 * ‖q.2‖ ^ 2) S :=
    (contDiff_const.mul (contDiff_snd.norm_sq ℝ)).contDiffOn
  exact contDiffOn_const.sub (h1.mul h)

theorem Ext.Gam_c1 (h : Ext T R f k) {t : ℝ} (ht : t ∈ Ioo (-T) T) (x : E3)
    (hD : ∀ s ∈ Icc (0:ℝ) 1, DD (k t) (s • x) ≠ 0) :
    ContDiffAt ℝ 1 (fun q : ℝ × E3 => Gam (k q.1) q.2) (t, x) := by
  have hU : IsOpen ((Ioo (-T) T ×ˢ (univ : Set E3)) ×ˢ (univ : Set ℝ)) := (isOpen_U T).prod isOpen_univ
  have hφ : ContDiffOn ℝ 1 (fun p : (ℝ × E3) × ℝ => (p.1.1, p.2 • p.1.2))
      ((Ioo (-T) T ×ˢ (univ : Set E3)) ×ˢ (univ : Set ℝ)) := ContDiff.contDiffOn (by fun_prop)
  have hm : MapsTo (fun p : (ℝ × E3) × ℝ => (p.1.1, p.2 • p.1.2))
      ((Ioo (-T) T ×ˢ (univ : Set E3)) ×ˢ (univ : Set ℝ)) (Ioo (-T) T ×ˢ (univ : Set E3)) :=
    fun q hq => ⟨hq.1.1, mem_univ _⟩
  have h1 := h.rho_c1.comp hφ hm
  have h2 := h.PP_c1.comp hφ hm
  have h3 := (DD_c1_of h.mm_c1).comp hφ hm
  simp only [Function.comp_def] at h1 h2 h3
  have hO := h3.continuousOn.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0:ℝ)))
  refine fld_contDiffAt_iint (G := fun p : (ℝ × E3) × ℝ =>
    (p.2 * ‖p.1.2‖ ^ 2 * rho (k p.1.1) (p.2 • p.1.2) + ⟪PP (k p.1.1) (p.2 • p.1.2), p.1.2⟫)
      / DD (k p.1.1) (p.2 • p.1.2)) hO ?_ (fun s hs => ⟨⟨⟨ht, mem_univ _⟩, mem_univ _⟩, hD s hs⟩)
  refine ContDiffOn.div (ContDiffOn.add (ContDiffOn.mul ?_ (h1.mono inter_subset_left)) ?_)
    (h3.mono inter_subset_left) (fun p hp => hp.2)
  · exact (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).norm_sq ℝ)).contDiffOn
  · exact (h2.mono inter_subset_left).inner ℝ (contDiff_snd.comp contDiff_fst).contDiffOn

end ext

/-! ### Slices of a family -/

theorem sliceFam (hI : TimeInt I) (h : Fam I f) {T : ℝ} (hT : T ∈ I) :
    ∃ F R P, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P ∧ SliceFam F R P (fun t => f (clamp T t)) := by
  obtain ⟨T', hT', hTT'⟩ := hI.right T hT
  have hT0 := hI.nonneg T hT
  obtain ⟨R, k, hR, hk⟩ := exists_ext hI h hT' (hT0.trans_lt hTT')
  have hc : ∀ t, clamp T t ∈ Icc 0 T := clamp_mem hT0
  have hc1 : ∀ t, clamp T t ∈ Ico 0 T' := fun t => ⟨(hc t).1, (hc t).2.trans_lt hTT'⟩
  have hc2 : ∀ t, clamp T t ∈ Ioo (-T') T' := fun t => ⟨by linarith [(hc t).1], (hc1 t).2⟩
  have hcI : ∀ t, clamp T t ∈ I := fun t => hI.icc T hT (hc t)
  have he : ∀ t, f (clamp T t) = k (clamp T t) := fun t => (hk.eq _ (hc1 t)).symm
  have hV : IsOpen (Ioo (-T') T' ×ˢ (univ : Set (E3 × E3))) := isOpen_Ioo.prod isOpen_univ
  have hcc := clamp_cont T
  have hmap : Continuous fun q : ℝ × E3 × E3 => (clamp T q.1, q.2) := by fun_prop
  have hcont : Continuous (fun q : ℝ × E3 × E3 => f (clamp T q.1) q.2.1 q.2.2) := by
    simp_rw [he]
    exact hk.c1.continuousOn.comp_continuous hmap (fun q => ⟨hc2 _, mem_univ _⟩)
  have hsupp : ∀ t x v, f (clamp T t) x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R := fun t x v hx => by
    rw [he] at hx; exact hk.supp _ (hc2 t) x v hx
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := T)).prod
    ((isCompact_closedBall (0:E3) R).prod (isCompact_closedBall (0:E3) R))).exists_bound_of_continuousOn
    hcont.continuousOn
  have hd : ∀ t, ∀ z : E3 × E3, HasFDerivAt (unc (f (clamp T t)))
      ((fderiv ℝ (fun q : ℝ × E3 × E3 => k q.1 q.2.1 q.2.2) (clamp T t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ (E3 × E3))) z := by
    intro t z
    rw [he]
    have h1 : HasFDerivAt (fun q : ℝ × E3 × E3 => k q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × E3 × E3 => k q.1 q.2.1 q.2.2) (clamp T t, z)) (clamp T t, z) :=
      ((hk.c1.differentiableOn one_ne_zero).differentiableAt
        (hV.mem_nhds ⟨hc2 t, mem_univ _⟩)).hasFDerivAt
    exact h1.comp z (hasFDerivAt_prodMk_right (clamp T t) z)
  have hdc : Continuous fun q : ℝ × E3 × E3 =>
      (fderiv ℝ (fun q : ℝ × E3 × E3 => k q.1 q.2.1 q.2.2) (clamp T q.1, q.2)).comp
        (ContinuousLinearMap.inr ℝ ℝ (E3 × E3)) :=
    ((hk.c1.continuousOn_fderiv_of_isOpen hV le_rfl).comp_continuous hmap
      (fun q => ⟨hc2 _, mem_univ _⟩)).clm_comp continuous_const
  refine ⟨max C 0, R, R, le_max_right _ _, hR, hR, ⟨fun t => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hcont, ?_⟩⟩
  · exact hcont.comp (by fun_prop : Continuous fun z : E3 × E3 => (t, z))
  · exact h.nonneg _ (hcI t)
  · intro x v
    by_cases h0 : f (clamp T t) x v = 0
    · rw [h0]; exact le_max_right _ _
    · obtain ⟨h1, h2⟩ := hsupp t x v h0
      have := hC (clamp T t, x, v) ⟨hc t, by simpa using h1, by simpa using h2⟩
      simp only [clamp_of_mem (hc t)] at this
      exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  · exact h.symm _ (hcI t)
  · exact hsupp t
  · intro t
    rw [contDiff_one_iff_hasFDerivAt]
    exact ⟨_, hdc.comp (by fun_prop : Continuous fun z : E3 × E3 => (t, z)), hd t⟩
  · simp_rw [fun t z => (hd t z).fderiv]
    exact hdc

/-- uniform slice constants on `[0,T]` -/
theorem slice_unif (hI : TimeInt I) (h : Fam I f) {T : ℝ} (hT : T ∈ I) :
    ∃ F R P, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ 1 (unc (f t)) ∧ Slice F R P (f t) := by
  obtain ⟨F, R, P, hF, hR, hP, hs⟩ := sliceFam hI h hT
  refine ⟨F, R, P, hF, hR, hP, fun t ht => ?_⟩
  have h1 := hs.c1 t
  have h2 := hs.slice t
  simp only [clamp_of_mem ht] at h1 h2
  exact ⟨h1, h2⟩

theorem slice (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (unc (f t)) ∧ ∃ F R P, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P ∧ Slice F R P (f t) := by
  obtain ⟨F, R, P, hF, hR, hP, hs⟩ := slice_unif hI h ht
  have := hs t ⟨hI.nonneg t ht, le_rfl⟩
  exact ⟨this.1, F, R, P, hF, hR, hP, this.2⟩

/-! ### Regularity up to `t = 0` -/

theorem to_I {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hI : TimeInt I) (h : Fam I f)
    {u : ℝ × E3 → G}
    (hu : ∀ T R k, T ∈ I → 0 < T → 0 ≤ R → Ext T R f k → ∀ t ∈ Ico 0 T, ∀ x : E3, ∃ w : ℝ × E3 → G,
      ContDiffAt ℝ 1 w (t, x) ∧ ∀ q : ℝ × E3, q.1 ∈ Ico 0 T → u q = w q) :
    ContDiffOn ℝ 1 u (I ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have ht : t ∈ I := ht
  obtain ⟨T, hT, htT⟩ := hI.right t ht
  have ht0 := hI.nonneg t ht
  have hT0 : 0 < T := ht0.trans_lt htT
  obtain ⟨R, k, hR, hk⟩ := exists_ext hI h hT hT0
  obtain ⟨w, hw, he⟩ := hu T R k hT hT0 hR hk t ⟨ht0, htT⟩ x
  refine hw.contDiffWithinAt.congr_of_eventuallyEq ?_ (he _ ⟨ht0, htT⟩)
  have h1 : {q : ℝ × E3 | q.1 < T} ∈ 𝓝 (t, x) :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds htT
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with q hq1 hq2
  exact he q ⟨hI.nonneg _ hq1.1, hq2⟩

theorem mem_U {T t : ℝ} (hT0 : 0 < T) (ht : t ∈ Ico 0 T) (x : E3) :
    Ioo (-T) T ×ˢ (univ : Set E3) ∈ 𝓝 (t, x) :=
  (isOpen_U T).mem_nhds ⟨⟨by linarith [ht.1], ht.2⟩, mem_univ _⟩

theorem fam_rho_c1 (hI : TimeInt I) (h : Fam I f) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => rho (f q.1) q.2) (I ×ˢ univ) :=
  to_I hI h fun _ _ k _ hT0 _ hk _ ht x => ⟨fun q => rho (k q.1) q.2,
    hk.rho_c1.contDiffAt (mem_U hT0 ht x), fun q hq => by simp only [hk.eq _ hq]⟩

theorem fam_JJ_c1 (hI : TimeInt I) (h : Fam I f) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => JJ (f q.1) q.2) (I ×ˢ univ) :=
  to_I hI h fun _ _ k _ hT0 _ hk _ ht x => ⟨fun q => JJ (k q.1) q.2,
    hk.JJ_c1.contDiffAt (mem_U hT0 ht x), fun q hq => by simp only [hk.eq _ hq]⟩

theorem fam_mm_c1 (hI : TimeInt I) (h : Fam I f) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => mm (f q.1) q.2) (I ×ˢ univ) :=
  to_I hI h fun _ _ k _ hT0 _ hk _ ht x => ⟨fun q => mm (k q.1) q.2,
    hk.mm_c1.contDiffAt (mem_U hT0 ht x), fun q hq => by simp only [hk.eq _ hq]⟩

theorem fam_AA_c1 (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => AA (f q.1) q.2) (I ×ˢ univ) := by
  refine to_I hI h fun T _ k hT hT0 _ hk t ht x => ?_
  obtain ⟨F, S, P, -, hS, -, hs⟩ := slice_unif hI h hT
  have hsub : Ico 0 T ⊆ I := fun t ht => hI.icc T hT ⟨ht.1, ht.2.le⟩
  have ht' : t ∈ Ioo (-T) T := ⟨by linarith [ht.1], ht.2⟩
  have hDk : ∀ y, DD (k t) y ≠ 0 := fun y => by rw [hk.eq t ht]; exact (hD t (hsub ht) y).ne'
  refine ⟨fun q => exp (-(4 * π) * (Gam (k q.1) (S • e0) - Gam (k q.1) q.2)), ?_, fun q hq => ?_⟩
  · have h1 := hk.Gam_c1 ht' x (fun s _ => hDk _)
    have h2 := (hk.Gam_c1 ht' (S • e0) (fun s _ => hDk _)).comp (t, x)
      (f := fun q : ℝ × E3 => (q.1, S • e0)) (contDiffAt_fst.prodMk contDiffAt_const)
    simp only [Function.comp_def] at h2
    exact (contDiffAt_const.mul (h2.sub h1)).exp
  · simp only [hk.eq _ hq]
    exact AA_eq_Gam (hs q.1 ⟨hq.1, hq.2.le⟩).2 (hD _ (hsub hq)) le_rfl hS q.2

/-! ### Time derivatives -/

theorem hasDerivAt_vint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : ℝ → E3 → G) {U : Set ℝ} (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 (fun q : ℝ × E3 => H q.1 q.2) (U ×ˢ univ)) (P : ℝ)
    (hP : ∀ t ∈ U, ∀ v, P < ‖v‖ → H t v = 0) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun t => ∫ v, H t v) (∫ v, deriv (fun s => H s v) t) t := by
  have hO : IsOpen (U ×ˢ (univ : Set E3)) := hU.prod isOpen_univ
  set H' : ℝ → E3 → ℝ →L[ℝ] G := fun t v => (fderiv ℝ (fun q : ℝ × E3 => H q.1 q.2) (t, v)).comp
    (ContinuousLinearMap.inl ℝ ℝ E3) with hH'
  have hc : ContinuousOn (fun q : ℝ × E3 => H' q.1 q.2) (U ×ˢ univ) :=
    (hH.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp continuousOn_const
  have hd : ∀ t ∈ U, ∀ v, HasFDerivAt (fun t => H t v) (H' t v) t := fun t ht v => by
    have h1 : HasFDerivAt (fun q : ℝ × E3 => H q.1 q.2)
        (fderiv ℝ (fun q : ℝ × E3 => H q.1 q.2) (t, v)) (t, v) :=
      ((hH.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds ⟨ht, mem_univ _⟩)).hasFDerivAt
    exact HasFDerivAt.comp t (f := fun t : ℝ => (t, v)) h1 (hasFDerivAt_prodMk_left t v)
  have h1 := (hasFDerivAt_vint H H' U hU hH.continuousOn hc hd P hP t ht).hasDerivAt
  refine h1.congr_deriv ?_
  have hct : Continuous (H' t) :=
    hc.comp_continuous (by fun_prop : Continuous fun v : E3 => (t, v)) (fun v => ⟨ht, mem_univ _⟩)
  have hz : ∀ v, v ∉ Metric.closedBall (0:E3) P → H' t v = 0 := fun v hv => by
    have hv : P < ‖v‖ := by simpa using hv
    have h2 : (fun t => H t v) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hU.mem_nhds ht] with s hs using hP s hs v hv
    exact (hd t ht v).unique (((hasFDerivAt_const (0:G) t).congr_of_eventuallyEq h2))
  have hint : Integrable (H' t) :=
    hct.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0:E3) P) hz)
  rw [ContinuousLinearMap.integral_apply hint]
  exact integral_congr_ae (Eventually.of_forall fun v => ((hd t ht v).hasDerivAt.deriv).symm)

theorem hasDerivAt_iint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : ℝ × ℝ → G}
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hH : ContDiffOn ℝ 1 H O) {t : ℝ}
    (ht : ∀ s ∈ Icc (0:ℝ) 1, (t, s) ∈ O) :
    HasDerivAt (fun t => ∫ s in (0:ℝ)..1, H (t, s)) (∫ s in (0:ℝ)..1, deriv (fun t => H (t, s)) t) t := by
  obtain ⟨hc, hd⟩ := fld_partial hO hH
  refine (fld_hasFDerivAt_iint hO hH.continuousOn hc hd ht).hasDerivAt.congr_deriv ?_
  rw [ContinuousLinearMap.intervalIntegral_apply]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact ((hd (t, s) (ht s hs)).hasDerivAt.deriv).symm
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact fld_aesm hc ht

/-- time interval `(0,T)` around a positive time -/
theorem exists_T (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) :
    ∃ T R, t ∈ Ioo 0 T ∧ Ioo 0 T ⊆ I ∧ ∀ s ∈ Ioo 0 T, ∀ x v, R < ‖v‖ → f s x v = 0 := by
  obtain ⟨T, hT, htT⟩ := hI.right t ht
  obtain ⟨R, hR⟩ := h.supp T hT
  have hsub : Ioo 0 T ⊆ I := fun s hs => hI.icc T hT ⟨hs.1.le, hs.2.le⟩
  refine ⟨T, R, ⟨h0, htT⟩, hsub, fun s hs x v hv => ?_⟩
  by_contra hc
  exact absurd (hR s (hsub hs) hs.2.le x v hc).2 (not_le.2 hv)

theorem fam_c1_at (h : Fam I f) {T : ℝ} (hT : Ioo 0 T ⊆ I) (x : E3) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => f q.1 x q.2) (Ioo 0 T ×ˢ univ) :=
  h.c1.comp (g := fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) (f := fun q : ℝ × E3 => (q.1, x, q.2))
    (ContDiff.contDiffOn (by fun_prop)) (fun q hq => ⟨hT hq.1, mem_univ _⟩)

theorem hasDerivAt_rho (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => rho (f s) x) (∫ v, en v * deriv (fun s => f s x v) t) t := by
  obtain ⟨T, R, htT, hT, hz⟩ := exists_T hI h ht h0
  have h1 := hasDerivAt_vint (fun s v => en v * f s x v) isOpen_Ioo
    ((contDiff_en.comp contDiff_snd).contDiffOn.mul (fam_c1_at h hT x)) R
    (fun s hs v hv => by rw [hz s hs x v hv, mul_zero]) htT
  simpa only [rho, deriv_const_mul_field] using h1

theorem hasDerivAt_JJ (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => JJ (f s) x) (∫ v, deriv (fun s => f s x v) t • v) t := by
  obtain ⟨T, R, htT, hT, hz⟩ := exists_T hI h ht h0
  have hf := fam_c1_at h hT x
  have h1 := hasDerivAt_vint (fun s v => f s x v • v) isOpen_Ioo
    (hf.smul contDiff_snd.contDiffOn) R
    (fun s hs v hv => by rw [hz s hs x v hv, zero_smul]) htT
  refine h1.congr_deriv (integral_congr_ae (Eventually.of_forall fun v => ?_))
  have hd : DifferentiableAt ℝ (fun s => f s x v) t := by
    have h2 : DifferentiableAt ℝ (fun q : ℝ × E3 => f q.1 x q.2) (t, v) :=
      (hf.differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htT, mem_univ _⟩)
    exact h2.comp t (f := fun s => (s, v)) (by fun_prop)
  exact deriv_smul_const hd v

theorem hasDerivAt_mm (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => mm (f s) x)
      (4 * π * ∫ s in (0:ℝ)..1, s ^ 2 * deriv (fun τ => rho (f τ) (s • x)) t) t := by
  obtain ⟨T, R, htT, hT, hz⟩ := exists_T hI h ht h0
  have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.2 ^ 2 * rho (f p.1) (p.2 • x)) (Ioo 0 T ×ˢ univ) := by
    refine ContDiffOn.mul (ContDiff.contDiffOn (by fun_prop)) ?_
    exact (fam_rho_c1 hI h).comp (g := fun q : ℝ × E3 => rho (f q.1) q.2)
      (f := fun p : ℝ × ℝ => (p.1, p.2 • x)) (ContDiff.contDiffOn (by fun_prop))
      (fun q hq => ⟨hT hq.1, mem_univ _⟩)
  have h2 := (hasDerivAt_iint (isOpen_Ioo.prod isOpen_univ) h1
    (fun s _ => ⟨htT, mem_univ _⟩)).const_mul (4 * π)
  simpa only [mm, deriv_const_mul_field] using h2

end Fld
end EV
