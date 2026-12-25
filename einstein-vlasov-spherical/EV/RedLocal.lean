/- Local existence, uniqueness and characteristic representation for the reduced system. -/
import EV.QL
import EV.Estimates
import EV.RedLocalAux

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

theorem timeInt_Ico {T : ℝ} (hT : 0 < T) : TimeInt (Ico 0 T) :=
  ⟨⟨le_rfl, hT⟩, fun _ h => h.1, fun _ ht _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩,
    fun t ht => ⟨(t + T) / 2, ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩, by linarith [ht.2]⟩⟩
theorem timeInt_Ici : TimeInt (Ici 0) :=
  ⟨mem_Ici.2 le_rfl, fun _ h => h, fun _ _ _ hs => hs.1,
    fun t ht => ⟨t + 1, by simp only [mem_Ici] at *; linarith, by linarith⟩⟩

/-- local existence, with a time of existence depending only on the listed bounds -/
theorem red_local (F R P δ G : ℝ) (hF : 0 ≤ F) (hR : 0 ≤ R) (hP : 0 ≤ P) (hδ : 0 < δ) (hG : 0 ≤ G) :
    ∃ T0 > 0, ∀ g0 : E3 → E3 → ℝ, Slice F R P g0 → ContDiff ℝ 1 (unc g0) →
      (∀ x, δ ≤ DD g0 x) → (∀ z, ‖fderiv ℝ (unc g0) z‖ ≤ G) →
      ∃ f, IsRed (Ico 0 T0) f ∧ f 0 = g0 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (R + 1) (P + 1) := ⟨_, rfl⟩
  have hQR : R + 1 ≤ Q := hQ ▸ le_max_left _ _
  have hQP : P + 1 ≤ Q := hQ ▸ le_max_right _ _
  obtain ⟨C, hC, e1, e2, e3⟩ := estimates F (R + 1) (P + 1) (δ / 2) (2 * G + 1) Q hF
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨CD, hCD, hdd⟩ := abs_DD_sub_le F (R + 1) (P + 1)
  obtain ⟨T1, hT1, hT1a, hT1b⟩ : ∃ T1 > 0, C * T1 ≤ 1 ∧ CD * (G * (C * T1)) ≤ δ / 2 := by
    have hB : 0 ≤ CD * G * C := by positivity
    refine ⟨min (1 / (C + 1)) (δ / 2 / (CD * G * C + 1)), by positivity, ?_, ?_⟩
    · calc C * min (1 / (C + 1)) (δ / 2 / (CD * G * C + 1)) ≤ C * (1 / (C + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hC
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
    · calc CD * (G * (C * min (1 / (C + 1)) (δ / 2 / (CD * G * C + 1))))
          = (CD * G * C) * min (1 / (C + 1)) (δ / 2 / (CD * G * C + 1)) := by ring
        _ ≤ (CD * G * C) * (δ / 2 / (CD * G * C + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hB
        _ = δ / 2 * ((CD * G * C) / (CD * G * C + 1)) := by ring
        _ ≤ δ / 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            rw [div_le_one (by linarith)]; linarith
        _ = δ / 2 := by ring
  obtain ⟨T0, hT0, hT01, H⟩ := ql_exists (E := E3 × E3) (fun h => Kc Q (cur h))
    (Adm F (R + 1) (P + 1) (δ / 2)) (fun h => Slice F R P (cur h) ∧ ∀ x, δ ≤ DD (cur h) x)
    Q C G T1 hC hG hT1
    (fun g hg z hz => rl_slice_zero hg.slice hQR hQP hz)
    (fun u g hu hlim => Adm.lim (by linarith) u g hu hlim)
    (fun g hg => ⟨rl_slice_mono hg.1 le_rfl (by linarith) (by linarith),
      fun x => by linarith [hg.2 x]⟩)
    (fun g a b c => e1 g ⟨a, b, c⟩)
    (fun g g' a b c a' b' c' => e2 g g' ⟨a, b, c⟩ ⟨a', b', c'⟩)
    (fun g g' a b c a' b' c' => e3 g g' ⟨a, b, c⟩ ⟨a', b', c'⟩)
    (by
      intro g0 hg0 hc0 hG0 f hf t ht ζ hζ hchar
      have hsub : ∀ s ∈ Ioo 0 t, s ∈ Icc 0 T1 := fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
      have hcls : ∀ s ∈ Ioo 0 t, Cls F (R + 1) (P + 1) (δ / 2) (2 * G + 1) (f s) := fun s hs =>
        ⟨(hf s (hsub s hs)).1, (hf s (hsub s hs)).2.1, (hf s (hsub s hs)).2.2⟩
      have hCt : C * t ≤ C * T1 := mul_le_mul_of_nonneg_left ht.2 hC
      -- displacement
      have hdisp : ∀ z, ‖ζ z - z‖ ≤ C * t := by
        intro z
        obtain ⟨c, h1, h2, h3, h4⟩ := hchar z
        have := rl_mvt h3 h4 (fun s hs => ((e1 _ (hcls s hs)).2 _).1) 0 ⟨le_rfl, ht.1⟩
        rwa [h1, h2, sub_zero] at this
      have hdg : ∀ z, |g0 (ζ z) - g0 z| ≤ G * (C * t) := by
        intro z
        have h1 : ‖g0 (ζ z) - g0 z‖ ≤ G * ‖ζ z - z‖ :=
          convex_univ.norm_image_sub_le_of_norm_fderiv_le
            (fun x _ => hc0.differentiable one_ne_zero x) (fun x _ => hG0 x) (mem_univ _) (mem_univ _)
        rw [Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hdisp z) hG)
      -- equivariance of ζ
      have hsym : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) (z : E3 × E3), ζ (A z.1, A z.2) = (A (ζ z).1, A (ζ z).2) := by
        intro A z
        obtain ⟨c, h1, h2, h3, h4⟩ := hchar z
        obtain ⟨c', h1', h2', h3', h4'⟩ := hchar (A z.1, A z.2)
        obtain ⟨AA', hAA'⟩ : ∃ L : E3 × E3 →L[ℝ] E3 × E3, ∀ z, L z = (A z.1, A z.2) :=
          ⟨(A.toContinuousLinearEquiv : E3 →L[ℝ] E3).prodMap (A.toContinuousLinearEquiv : E3 →L[ℝ] E3),
            fun z => rfl⟩
        have hK : ∀ s ∈ Ioo 0 t, ∀ z, AA' (Kc Q (cur (f s)) z) = Kc Q (cur (f s)) (AA' z) := by
          intro s hs z
          rw [hAA', Kc, Kc, hAA', chi_symm, (hcls s hs).slice.Kt_symm A z]
          simp
        have hL : ∀ s ∈ Ioo 0 t, LipschitzWith C.toNNReal (Kc Q (cur (f s))) := by
          intro s hs
          refine lipschitzWith_of_nnnorm_fderiv_le ((e1 _ (hcls s hs)).1.differentiable one_ne_zero) ?_
          intro x
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC]
          exact ((e1 _ (hcls s hs)).2 x).2
        have := ode_unique (K := fun s => Kc Q (cur (f s))) hL h3'
          (AA'.continuous.comp_continuousOn h3) h4'
          (fun s hs => by
            have := AA'.hasFDerivAt.comp_hasDerivAt s (h4 s hs)
            rw [hK s hs] at this
            exact this)
          (t0 := t) ⟨ht.1, le_rfl⟩ (by simp only [Function.comp, h2, h2', hAA'])
          ⟨le_rfl, ht.1⟩
        simp only [Function.comp, h1, h1', hAA'] at this
        exact this
      have hsl : Slice F (R + 1) (P + 1) (cur fun z => g0 (ζ z)) := by
        refine ⟨hc0.continuous.comp hζ, fun x v => hg0.1.nonneg _ _, fun x v => hg0.1.le_F _ _, ?_, ?_⟩
        · intro A x v
          have h1 := hsym A (x, v)
          simp only at h1
          change g0 (ζ (A x, A v)) = g0 (ζ (x, v))
          rw [h1]
          exact hg0.1.symm A _ _
        · intro x v hne
          obtain ⟨h1, h2⟩ := hg0.1.supp (ζ (x, v)).1 (ζ (x, v)).2 hne
          have h3 : ‖ζ (x, v) - (x, v)‖ ≤ 1 := (hdisp _).trans (hCt.trans hT1a)
          have h4 := (norm_fst_le _).trans h3
          have h5 := (norm_snd_le _).trans h3
          simp only [Prod.fst_sub, Prod.snd_sub] at h4 h5
          have h6 := norm_sub_norm_le x (ζ (x, v)).1
          have h7 := norm_sub_norm_le v (ζ (x, v)).2
          rw [norm_sub_rev] at h6 h7
          exact ⟨by linarith, by linarith⟩
      refine ⟨hsl, fun x => ?_⟩
      have h1 := hdd _ _ hsl (rl_slice_mono hg0.1 le_rfl (by linarith) (by linarith))
        (G * (C * t)) (mul_nonneg hG (mul_nonneg hC ht.1)) (fun x v => hdg (x, v)) x
      have h2 : CD * (G * (C * t)) ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCt hG) hCD).trans hT1b
      have h3 := (abs_le.1 (h1.trans h2)).1
      have h4 := hg0.2 x
      linarith)
  refine ⟨T0, hT0, fun g0 hs hc hD hd => ?_⟩
  obtain ⟨f, hf0, hfc, hfa, hfv⟩ := H (unc g0) ⟨hs, hD⟩ hc hd
  refine ⟨fun t => cur (f t), ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact hfc.contDiffOn
  · exact fun t ht x v => (hfa t ⟨ht.1, ht.2.le⟩).1.slice.nonneg x v
  · exact fun t ht A x v => (hfa t ⟨ht.1, ht.2.le⟩).1.slice.symm A x v
  · refine fun t ht => ⟨Q, fun s hs hst x v hne => ?_⟩
    have := (hfa s ⟨hs.1, hs.2.le⟩).1.slice.supp x v hne
    exact ⟨this.1.trans hQR, this.2.trans hQP⟩
  · intro t ht x
    have := (hfa t ⟨ht.1, ht.2.le⟩).1.dd x
    linarith
  · intro t ht ht0 z
    have h1 := hfv t ⟨ht.1, ht.2.le⟩ z
    have h2 := rl_fderiv_Kc (hfa t ⟨ht.1, ht.2.le⟩).1.slice hQR hQP z
    change HasDerivAt (fun s => f s z) (-(fderiv ℝ (unc (cur (f t))) z (Kt (cur (f t)) z))) t
    rw [← h2]
    exact h1
  · funext x v
    simp [hf0]

theorem red_unique {I I' : Set ℝ} {f f' : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (hI' : TimeInt I')
    (h : IsRed I f) (h' : IsRed I' f') (h0 : f 0 = f' 0) : ∀ t ∈ I ∩ I', f t = f' t := by
  rintro T ⟨hT, hT'⟩
  have hT0 := hI.nonneg T hT
  obtain ⟨F1, R1, P1, δ1, G1, hF1, hR1, hP1, hδ1, hG1, -, c1⟩ := rl_data hI h hT
  obtain ⟨F2, R2, P2, δ2, G2, hF2, hR2, hP2, hδ2, hG2, -, c2⟩ := rl_data hI' h' hT'
  obtain ⟨F, hF⟩ : ∃ F, F = max F1 F2 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = max R1 R2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = max P1 P2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min δ1 δ2 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = max G1 G2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max R P := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := hR ▸ hR1.trans (le_max_left _ _)
  have hG0 : 0 ≤ G := hG ▸ hG1.trans (le_max_left _ _)
  have hQR : R ≤ Q := hQ ▸ le_max_left _ _
  have hQP : P ≤ Q := hQ ▸ le_max_right _ _
  have k1 : ∀ t ∈ Icc 0 T, Cls F R P δ G (unc (f t)) := by
    intro t ht
    have := c1 t
    rw [clamp_of_mem ht] at this
    exact rl_cls_mono this (hF ▸ le_max_left _ _) (hR ▸ le_max_left _ _) (hP ▸ le_max_left _ _)
      (hδ ▸ min_le_left _ _) (hG ▸ le_max_left _ _)
  have k2 : ∀ t ∈ Icc 0 T, Cls F R P δ G (unc (f' t)) := by
    intro t ht
    have := c2 t
    rw [clamp_of_mem ht] at this
    exact rl_cls_mono this (hF ▸ le_max_right _ _) (hR ▸ le_max_right _ _) (hP ▸ le_max_right _ _)
      (hδ ▸ min_le_right _ _) (hG ▸ le_max_right _ _)
  obtain ⟨C, hC, e1, e2, -⟩ := estimates F R P δ G Q (hF ▸ hF1.trans (le_max_left _ _)) hR0
    (hP ▸ hP1.trans (le_max_left _ _)) (hδ ▸ lt_min hδ1 hδ2) hG0 (hR0.trans hQR)
  have key := ql_unique (E := E3 × E3) (fun h => Kc Q (cur h)) (Cls F R P δ G) Q C G T hC hG0 hT0
    (fun g hg z hz => rl_slice_zero hg.slice hQR hQP hz) (fun g hg => ⟨hg.c1, hg.bd⟩) e1 e2
    (fun t => unc (f t)) (fun t => unc (f' t))
    (h.c1.continuousOn.mono (prod_mono (hI.icc T hT) le_rfl))
    (h'.c1.continuousOn.mono (prod_mono (hI'.icc T hT') le_rfl))
    (h.c1.mono (prod_mono (Ioo_subset_Icc_self.trans (hI.icc T hT)) le_rfl))
    (h'.c1.mono (prod_mono (Ioo_subset_Icc_self.trans (hI'.icc T hT')) le_rfl))
    k1 k2
    (fun t ht z => by
      have h1 := h.vlasov t (hI.icc T hT ⟨ht.1.le, ht.2.le⟩) ht.1 z
      rw [← rl_fderiv_Kc (k1 t ⟨ht.1.le, ht.2.le⟩).slice hQR hQP z] at h1
      exact h1)
    (fun t ht z => by
      have h1 := h'.vlasov t (hI'.icc T hT' ⟨ht.1.le, ht.2.le⟩) ht.1 z
      rw [← rl_fderiv_Kc (k2 t ⟨ht.1.le, ht.2.le⟩).slice hQR hQP z] at h1
      exact h1)
    (by simp only [h0]) T ⟨hT0, le_rfl⟩
  funext x v
  exact congrFun key (x, v)

/-- characteristics of a solution through all points of a ball, up to time `t` -/
theorem red_rep {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f) {t : ℝ}
    (ht : t ∈ I) (B : ℝ) :
    ∃ (Φ : ℝ → E3 × E3 → E3 × E3) (W : ℝ → E3 × E3 → (E3 × E3 →L[ℝ] E3 × E3)),
      ∀ z, ‖z‖ < B → Φ t z = z ∧ W t z = ContinuousLinearMap.id ℝ (E3 × E3) ∧
        ContinuousOn (fun s => Φ s z) (Icc 0 t) ∧ ContinuousOn (fun s => W s z) (Icc 0 t) ∧
        (∀ s ∈ Ioo 0 t, HasDerivAt (fun s => Φ s z) (Kt (f s) (Φ s z)) s ∧
          HasDerivAt (fun s => W s z) ((fderiv ℝ (Kt (f s)) (Φ s z)).comp (W s z)) s) ∧
        ∀ s ∈ Icc 0 t, HasFDerivAt (Φ s) (W s z) z ∧ f t z.1 z.2 = f s (Φ s z).1 (Φ s z).2 := by
  have ht0 := hI.nonneg t ht
  obtain ⟨F, R, P, δ, G, hF, hR, hP, hδ, hG, hS, hcls⟩ := rl_data hI h ht
  have hD : ∀ s x, 0 < DD (f (clamp t s)) x := fun s x => hδ.trans_le ((hcls s).dd x)
  obtain ⟨CΘ, hCΘ0, hCΘ⟩ := exists_rho_le P
  obtain ⟨Cv, hCv0, hCv⟩ := exists_norm_Kt_snd_le
  obtain ⟨L, hL⟩ : ∃ L, L = Cv * (CΘ * F) * R := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hsnd : ∀ s z, ‖(Kt (f (clamp t s)) z).2‖ ≤ L * ‖z.2‖ + L := by
    intro s z
    have h1 := hCv F R P _ (hS.slice s) hR (hD s) (CΘ * F) (hCΘ F R _ (hS.slice s)) z
    have h2 : Cv * en z.2 * (CΘ * F) * R = L * en z.2 := by rw [hL]; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left (en_le z.2) hL0
    linarith
  obtain ⟨B', hB'⟩ : ∃ B', B' = max B 0 := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := hB' ▸ le_max_right _ _
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (max R P) (max (B' + t) (gronwallBound B' L L t)) + 1 := ⟨_, rfl⟩
  have hQ1 : R < Q := by
    rw [hQ]; exact lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_left _ _)) one_pos
  have hQ3 : B' + t < Q := by
    rw [hQ]; exact lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_right _ _)) one_pos
  have hQ4 : gronwallBound B' L L t < Q := by
    rw [hQ]; exact lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_right _ _)) one_pos
  obtain ⟨C, hC, e1, -, -⟩ := estimates F R P δ G Q hF hR hP hδ hG (hR.trans hQ1.le)
  obtain ⟨Φ, W, hΦ⟩ := exists_flow (fun s => Kc Q (f (clamp t s)))
    (fun s z => fderiv ℝ (Kc Q (f (clamp t s))) z) (rl_Kc_cont hS hD Q)
    (fun s z => ((e1 _ (hcls s)).1.differentiable one_ne_zero z).hasFDerivAt)
    (rl_Kc_dcont hS hD Q) C (fun s z => ((e1 _ (hcls s)).2 z).2)
  refine ⟨fun s z => Φ s t z, fun s z => W s t z, fun z hz => ?_⟩
  have hzB : ‖z‖ ≤ B' := hz.le.trans (hB' ▸ le_max_left _ _)
  have hchi : ∀ (y w : E3 × E3), ‖(chi Q y • w).1‖ ≤ ‖w.1‖ ∧ ‖(chi Q y • w).2‖ ≤ ‖w.2‖ := by
    intro y w
    obtain ⟨a, b⟩ := chi_mem Q y
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg a]
    exact ⟨mul_le_of_le_one_left (norm_nonneg _) b, mul_le_of_le_one_left (norm_nonneg _) b⟩
  have hc := fun s => hΦ.deriv s t z
  have hccont : Continuous (fun s => Φ s t z) :=
    continuous_iff_continuousAt.2 fun s => (hc s).continuousAt
  -- the trajectory stays in the region where the cut off is inactive
  have hin : ∀ s ∈ Icc 0 t, ‖Φ s t z‖ < Q := by
    intro s hs
    obtain ⟨h1, h2⟩ := rl_traj_bound (c := fun s => Φ s t z) hB'0 hL0 hc
      (fun s => (hchi _ _).1.trans ((hS.slice s).norm_Kt_fst_le (hD s) _))
      (fun s => (hchi _ _).2.trans (hsnd _ _)) (by rw [hΦ.self]; exact hzB) s hs
    rw [Prod.norm_def]
    exact max_lt (h1.trans_lt hQ3) (h2.trans_lt hQ4)
  have hder : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => Φ s t z) (Kt (f s) (Φ s t z)) s := by
    intro s hs
    have h1 := hc s
    rw [clamp_of_mem ⟨hs.1.le, hs.2.le⟩, Kc, chi_eq_one (hin s ⟨hs.1.le, hs.2.le⟩).le, one_smul] at h1
    exact h1
  refine ⟨hΦ.self t z, hΦ.W_self t z, hccont.continuousOn, ?_, ?_, ?_⟩
  · exact (continuous_iff_continuousAt.2 fun s => (hΦ.W_deriv s t z).continuousAt).continuousOn
  · intro s hs
    refine ⟨hder s hs, ?_⟩
    have h1 := hΦ.W_deriv s t z
    rw [clamp_of_mem ⟨hs.1.le, hs.2.le⟩,
      (rl_Kc_eventuallyEq (f s) (hin s ⟨hs.1.le, hs.2.le⟩)).fderiv_eq] at h1
    exact h1
  · intro s hs
    refine ⟨hΦ.hasFDeriv s t z, ?_⟩
    have := rl_const hI h ht hccont.continuousOn hder s hs
    simp only [hΦ.self] at this
    exact this

/-- a single characteristic through any point, and finite speed of propagation -/
theorem red_char {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f) {t : ℝ}
    (ht : t ∈ I) (z : E3 × E3) :
    ∃ c : ℝ → E3 × E3, c t = z ∧ ContinuousOn c (Icc 0 t) ∧
      (∀ s ∈ Ioo 0 t, HasDerivAt c (Kt (f s) (c s)) s) ∧
      (∀ s ∈ Icc 0 t, f t z.1 z.2 = f s (c s).1 (c s).2 ∧ ‖(c s).1 - z.1‖ ≤ t - s) := by
  obtain ⟨Φ, W, H⟩ := red_rep hI h ht (‖z‖ + 1)
  obtain ⟨h1, -, h2, -, h3, h4⟩ := H z (by linarith)
  refine ⟨fun s => Φ s z, h1, h2, fun s hs => (h3 s hs).1, fun s hs => ⟨(h4 s hs).2, ?_⟩⟩
  have h5 := rl_mvt (c := fun s => (Φ s z).1) (a := 0) (b := t) (C := 1)
    (continuous_fst.comp_continuousOn h2)
    (fun s hs => (hasFDerivAt_fst.comp_hasDerivAt s (h3 s hs).1))
    (fun s hs => by
      have hsI := hI.icc t ht ⟨hs.1.le, hs.2.le⟩
      obtain ⟨-, F, R, P, -, -, -, hS⟩ := Fam.slice hI h.toFam hsI
      exact hS.norm_Kt_fst_le (h.dpos s hsI) _) s hs
  simp only [h1, one_mul] at h5
  exact h5

/-- sup bound and spatial support are propagated -/
theorem red_supp {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f) {F R : ℝ}
    (hF : ∀ x v, f 0 x v ≤ F) (hR : ∀ x v, f 0 x v ≠ 0 → ‖x‖ ≤ R) {t : ℝ} (ht : t ∈ I) :
    (∀ x v, f t x v ≤ F) ∧ ∀ x v, f t x v ≠ 0 → ‖x‖ ≤ R + t := by
  have ht0 := hI.nonneg t ht
  refine ⟨fun x v => ?_, fun x v hne => ?_⟩
  · obtain ⟨c, -, -, -, hc⟩ := red_char hI h ht (x, v)
    have := (hc 0 ⟨le_rfl, ht0⟩).1
    simp only at this
    rw [this]; exact hF _ _
  · obtain ⟨c, -, -, -, hc⟩ := red_char hI h ht (x, v)
    obtain ⟨h1, h2⟩ := hc 0 ⟨le_rfl, ht0⟩
    simp only at h1 h2
    rw [h1] at hne
    have h3 := hR _ _ hne
    have h4 := norm_sub_norm_le x (c 0).1
    rw [norm_sub_rev] at h4
    linarith

/-- time translation -/
theorem IsRed.shift {T t0 : ℝ} {f : ℝ → E3 → E3 → ℝ} (h : IsRed (Ico 0 T) f) (h0 : 0 ≤ t0)
    (h1 : t0 < T) : IsRed (Ico 0 (T - t0)) (fun s => f (t0 + s)) := by
  have hm : ∀ s ∈ Ico 0 (T - t0), t0 + s ∈ Ico 0 T := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨⟨?_, fun t ht => h.nonneg _ (hm t ht), fun t ht => h.symm _ (hm t ht), ?_⟩,
    fun t ht => h.dpos _ (hm t ht), ?_⟩
  · have hφ : ContDiff ℝ 1 (fun q : ℝ × E3 × E3 => (t0 + q.1, q.2)) := by fun_prop
    exact h.c1.comp hφ.contDiffOn (fun q hq => ⟨hm _ hq.1, mem_univ _⟩)
  · intro t ht
    obtain ⟨R, hR⟩ := h.supp _ (hm t ht)
    exact ⟨R, fun s hs hst x v hne => hR _ (hm s hs) (by linarith) x v hne⟩
  · intro t ht ht0 z
    exact (h.vlasov _ (hm t ht) (by linarith) z).comp_const_add t0 t

/-- a function that locally in time coincides with solutions on `[0,T)` is a solution -/
theorem rl_of_local {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I)
    (H : ∀ t ∈ I, ∃ T, t < T ∧ ∃ f', IsRed (Ico 0 T) f' ∧ ∀ s ∈ Ico 0 T, f s = f' s) :
    IsRed I f := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨t, z⟩ ⟨ht, -⟩
    obtain ⟨T, htT, f', hf', he⟩ := H t ht
    have htm : t ∈ Ico 0 T := ⟨hI.nonneg t ht, htT⟩
    have hn : Ico 0 T ×ˢ (univ : Set (E3 × E3)) ∈ 𝓝[I ×ˢ univ] (t, z) := by
      have h1 : {q : ℝ × E3 × E3 | q.1 < T} ∈ 𝓝 (t, z) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds htT
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq hq'
      exact ⟨⟨hI.nonneg _ hq'.1, hq⟩, mem_univ _⟩
    refine ((hf'.c1 (t, z) ⟨htm, mem_univ _⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hn] with q hq
      rw [he _ hq.1]
    · simp only [he t htm]
  · intro t ht
    obtain ⟨T, htT, f', hf', he⟩ := H t ht
    have htm : t ∈ Ico 0 T := ⟨hI.nonneg t ht, htT⟩
    rw [he t htm]; exact hf'.nonneg t htm
  · intro t ht
    obtain ⟨T, htT, f', hf', he⟩ := H t ht
    have htm : t ∈ Ico 0 T := ⟨hI.nonneg t ht, htT⟩
    rw [he t htm]; exact hf'.symm t htm
  · intro t ht
    obtain ⟨T, htT, f', hf', he⟩ := H t ht
    have htm : t ∈ Ico 0 T := ⟨hI.nonneg t ht, htT⟩
    obtain ⟨R, hR⟩ := hf'.supp t htm
    refine ⟨R, fun s hs hst => ?_⟩
    have hsm : s ∈ Ico 0 T := ⟨hI.nonneg s hs, hst.trans_lt htT⟩
    rw [he s hsm]; exact hR s hsm hst
  · intro t ht
    obtain ⟨T, htT, f', hf', he⟩ := H t ht
    have htm : t ∈ Ico 0 T := ⟨hI.nonneg t ht, htT⟩
    rw [he t htm]; exact hf'.dpos t htm
  · intro t ht ht0 z
    obtain ⟨T, htT, f', hf', he⟩ := H t ht
    have htm : t ∈ Ico 0 T := ⟨hI.nonneg t ht, htT⟩
    rw [he t htm]
    refine (hf'.vlasov t htm ht0 z).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht0 htT] with s hs
    rw [he s ⟨hs.1.le, hs.2⟩]

/-- gluing: a solution on `[0,T)` and a solution `f'` starting at time `t0 < T` with the same
values on the overlap -/
theorem IsRed.glue {T t0 τ : ℝ} {f f' : ℝ → E3 → E3 → ℝ} (h : IsRed (Ico 0 T) f) (h0 : 0 ≤ t0)
    (h1 : t0 < T) (h' : IsRed (Ico 0 τ) f') (hτ : T < t0 + τ) (hf : f' 0 = f t0) :
    ∃ g, IsRed (Ico 0 (t0 + τ)) g ∧ ∀ t ∈ Ico 0 T, g t = f t := by
  have hτ0 : 0 < τ := by linarith
  have hov : ∀ t, t0 ≤ t → t < T → f t = f' (t - t0) := by
    intro t ht htT
    have := red_unique (timeInt_Ico (by linarith : 0 < T - t0)) (timeInt_Ico hτ0) (h.shift h0 h1) h'
      (by simp [hf]) (t - t0) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    simpa using this
  obtain ⟨g, hg⟩ : ∃ g : ℝ → E3 → E3 → ℝ, g = fun t => if t < T then f t else f' (t - t0) := ⟨_, rfl⟩
  have g1 : ∀ t, t < T → g t = f t := fun t ht => by rw [hg]; simp [ht]
  have g2 : ∀ t, t0 ≤ t → g t = f' (t - t0) := by
    intro t ht
    rcases lt_or_ge t T with htT | htT
    · rw [g1 t htT, hov t ht htT]
    · rw [hg]; simp [htT.not_gt]
  have hm : ∀ t, t0 ≤ t → t < t0 + τ → t - t0 ∈ Ico 0 τ := fun t a b => ⟨by linarith, by linarith⟩
  refine ⟨g, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun t ht => g1 t ht.2⟩
  · rintro ⟨t, z⟩ ⟨ht, -⟩
    simp only at ht
    rcases lt_or_ge t T with htT | htT
    · have hn : Ico 0 T ×ˢ (univ : Set (E3 × E3)) ∈ 𝓝[Ico 0 (t0 + τ) ×ˢ univ] (t, z) := by
        have h1 : {q : ℝ × E3 × E3 | q.1 < T} ∈ 𝓝 (t, z) :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds htT
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq hq'
        exact ⟨⟨hq'.1.1, hq⟩, mem_univ _⟩
      refine ((h.c1 (t, z) ⟨⟨ht.1, htT⟩, mem_univ _⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [hn] with q hq
        rw [g1 _ hq.1.2]
      · simp only [g1 t htT]
    · have hn : Ico 0 τ ×ˢ (univ : Set (E3 × E3)) ∈ 𝓝 (t - t0, z) :=
        prod_mem_nhds (Ico_mem_nhds (by linarith) (by linarith [ht.2])) univ_mem
      have hφ : ContDiffAt ℝ 1 (fun q : ℝ × E3 × E3 => (q.1 - t0, q.2)) (t, z) := by fun_prop
      have h2 := ContDiffAt.comp (t, z) (h'.c1.contDiffAt hn) hφ
      refine (h2.congr_of_eventuallyEq ?_).contDiffWithinAt
      have h3 : {q : ℝ × E3 × E3 | t0 < q.1} ∈ 𝓝 (t, z) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (h1.trans_le htT)
      filter_upwards [h3] with q hq
      rw [g2 _ (le_of_lt hq)]; rfl
  · intro t ht
    rcases lt_or_ge t T with htT | htT
    · rw [g1 t htT]; exact h.nonneg t ⟨ht.1, htT⟩
    · rw [g2 t (h1.le.trans htT)]; exact h'.nonneg _ (hm t (h1.le.trans htT) ht.2)
  · intro t ht
    rcases lt_or_ge t T with htT | htT
    · rw [g1 t htT]; exact h.symm t ⟨ht.1, htT⟩
    · rw [g2 t (h1.le.trans htT)]; exact h'.symm _ (hm t (h1.le.trans htT) ht.2)
  · intro t ht
    obtain ⟨R1, hR1⟩ := h.supp t0 ⟨h0, h1⟩
    obtain ⟨R2, hR2⟩ := h'.supp (max (t - t0) 0) ⟨le_max_right _ _, max_lt (by linarith [ht.2]) hτ0⟩
    refine ⟨max R1 R2, fun s hs hst x v hne => ?_⟩
    rcases lt_or_ge s t0 with hs0 | hs0
    · rw [g1 s (hs0.trans h1)] at hne
      obtain ⟨a, b⟩ := hR1 s ⟨hs.1, hs0.trans h1⟩ hs0.le x v hne
      exact ⟨a.trans (le_max_left _ _), b.trans (le_max_left _ _)⟩
    · rw [g2 s hs0] at hne
      obtain ⟨a, b⟩ := hR2 _ (hm s hs0 hs.2) ((sub_le_sub_right hst _).trans (le_max_left _ _)) x v hne
      exact ⟨a.trans (le_max_right _ _), b.trans (le_max_right _ _)⟩
  · intro t ht
    rcases lt_or_ge t T with htT | htT
    · rw [g1 t htT]; exact h.dpos t ⟨ht.1, htT⟩
    · rw [g2 t (h1.le.trans htT)]; exact h'.dpos _ (hm t (h1.le.trans htT) ht.2)
  · intro t ht ht0 z
    rcases lt_or_ge t T with htT | htT
    · rw [g1 t htT]
      refine (h.vlasov t ⟨ht.1, htT⟩ ht0 z).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds htT] with s hs
      rw [g1 s hs]
    · rw [g2 t (h1.le.trans htT)]
      have h2 := (h'.vlasov _ (hm t (h1.le.trans htT) ht.2) (by linarith) z).comp_sub_const t t0
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (h1.trans_le htT)] with s hs
      rw [g2 s (le_of_lt hs)]

/-- union of solutions on `[0,T)`, `T < Tmax`, bounded and unbounded version -/
theorem red_union {g0 : E3 → E3 → ℝ} {Tm : ℝ} (hTm : 0 < Tm)
    (h : ∀ T, 0 < T → T < Tm → ∃ f, IsRed (Ico 0 T) f ∧ f 0 = g0) :
    ∃ f, IsRed (Ico 0 Tm) f ∧ f 0 = g0 := by
  choose! u hu hu0 using h
  refine ⟨fun t => u ((t + Tm) / 2) t, ?_, hu0 _ (by linarith) (by linarith)⟩
  refine rl_of_local (timeInt_Ico hTm) fun t ht => ?_
  have h1 : 0 < (t + Tm) / 2 := by linarith [ht.1]
  have h2 : (t + Tm) / 2 < Tm := by linarith [ht.2]
  refine ⟨(t + Tm) / 2, by linarith [ht.2], u ((t + Tm) / 2), hu _ h1 h2, fun s hs => ?_⟩
  have hsT : s < Tm := hs.2.trans h2
  have h3 : 0 < (s + Tm) / 2 := by linarith [hs.1]
  have h4 : (s + Tm) / 2 < Tm := by linarith
  exact red_unique (timeInt_Ico h3) (timeInt_Ico h1) (hu _ h3 h4) (hu _ h1 h2)
    ((hu0 _ h3 h4).trans (hu0 _ h1 h2).symm) s ⟨⟨hs.1, by linarith⟩, hs⟩
theorem red_union_top {g0 : E3 → E3 → ℝ}
    (h : ∀ T, 0 < T → ∃ f, IsRed (Ico 0 T) f ∧ f 0 = g0) :
    ∃ f, IsRed (Ici 0) f ∧ f 0 = g0 := by
  choose! u hu hu0 using h
  refine ⟨fun t => u (t + 1) t, ?_, hu0 _ (by linarith)⟩
  refine rl_of_local timeInt_Ici fun t ht => ?_
  have ht' : 0 ≤ t := ht
  have h1 : 0 < t + 1 := by linarith
  refine ⟨t + 1, by linarith, u (t + 1), hu _ h1, fun s hs => ?_⟩
  have h3 : 0 < s + 1 := by linarith [hs.1]
  exact red_unique (timeInt_Ico h3) (timeInt_Ico h1) (hu _ h3) (hu _ h1)
    ((hu0 _ h3).trans (hu0 _ h1).symm) s ⟨⟨hs.1, by linarith⟩, hs⟩

theorem IsRed.mono {I I' : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI' : TimeInt I') (h : IsRed I f)
    (hs : I' ⊆ I) : IsRed I' f :=
  ⟨⟨h.c1.mono (prod_mono hs le_rfl), fun t ht => h.nonneg t (hs ht), fun t ht => h.symm t (hs ht),
    fun t ht => (h.supp t (hs ht)).imp fun _ hR s hs' => hR s (hs hs')⟩,
    fun t ht => h.dpos t (hs ht), fun t ht => h.vlasov t (hs ht)⟩

end EV
