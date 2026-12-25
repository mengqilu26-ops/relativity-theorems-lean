/- Small data: the dispersion estimate for the momentum support. -/
import EV.SmallDataAux2
import EV.GoodCont

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-- `D_v X(0;t,x,v) h = -t D(v/E) h + O(η (1+t))` -/
theorem sd_deriv (R P : ℝ) (hR : 0 ≤ R) (hP : 0 ≤ P) : ∃ K A, 0 ≤ K ∧ 0 ≤ A ∧
    ∀ η I f T, 0 ≤ η → η ≤ 1 → η * (R + 1) ^ 2 ≤ 1 / 20 → K * η ≤ 1 / 2 →
      2 * (K * η) * (2 + P) ≤ 1 → A * η ≤ 1 / 10 → SdHyp R P η I f T →
      (∀ s ∈ Icc 0 T, ∀ z : E3 × E3, ‖(Kt (f s) z).2‖ ≤ K * η * en z.2 / (1 + s) ^ 2) ∧
      ∀ t ∈ Icc 0 T, ∀ (z : E3 × E3) (h : E3) (c w : ℝ → E3 × E3), ‖z.2‖ ≤ P + 1 →
        c t = z → w t = (0, h) → ContinuousOn c (Icc 0 t) → ContinuousOn w (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt c (Kt (f s) (c s)) s) →
        (∀ s ∈ Ioo 0 t, HasDerivAt w (fderiv ℝ (Kt (f s)) (c s) (w s)) s) →
        ‖(w 0).1 + t • velD z.2 h‖ ≤ 29 * (A * η) * ‖h‖ * (1 + t) := by
  obtain ⟨K, hK, hcoeff⟩ := sd_coeff R hR
  obtain ⟨C, hC, htrick⟩ := trick
  obtain ⟨L, hL, hLip⟩ := sd_velD_lip (P + 2)
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = P + 2 := ⟨_, rfl⟩
  have hE0p : 0 < E0 := by rw [hE0]; linarith
  have hC0 : 0 ≤ C := by linarith
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = 16 * C * E0 ^ 2 * (1 + (R + 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = 4 * C * E0 * (R + 1) := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3, A3 = 44 * (R + 1) ^ 2 + L * (2 * K * E0) := ⟨_, rfl⟩
  have hA1p : 0 ≤ A1 := by rw [hA1]; positivity
  have hA2p : 0 ≤ A2 := by rw [hA2]; positivity
  have hA3p : 0 ≤ A3 := by rw [hA3]; positivity
  refine ⟨K, A1 + A2 + A3, hK, by positivity, ?_⟩
  intro η I f T hη hη1 hηR hKη hKP hAη H
  have hco := hcoeff P η I f T hη hηR H
  have hb := fun s hs => (hco s hs).1
  refine ⟨hb, ?_⟩
  intro t ht z h c w hz hct hwt hcc hwc dc dw
  have hI := H.int
  have htI : t ∈ I := hI.icc T H.mem ht
  have ht0 := ht.1
  have hsub : ∀ s ∈ Icc 0 t, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hsubI : ∀ s ∈ Icc 0 t, s ∈ I := hI.icc t htI
  have htt : t ∈ Icc 0 t := right_mem_Icc.2 ht0
  -- velocities
  have hEz : en z.2 ≤ E0 := (en_le _).trans (by rw [hE0]; linarith)
  have hvel : ∀ s ∈ Icc 0 t, en (c s).2 ≤ 2 * E0 ∧ ‖(c s).2 - z.2‖ ≤ 2 * (K * η) * E0 := by
    intro s hs
    obtain ⟨h1, h2⟩ := sd_char_vel hη hK hKη hb ht hcc dc s hs t htt
    rw [hct] at h1 h2
    have := en_pos z.2
    exact ⟨h1.trans (by linarith), h2.trans (by gcongr)⟩
  have hE0' : 2 * (K * η) * E0 ≤ 1 := by rw [hE0]; linarith
  have hvQ : ∀ s ∈ Icc 0 t, ‖(c s).2‖ ≤ P + 2 := by
    intro s hs
    have h1 := (hvel s hs).2.trans hE0'
    calc ‖(c s).2‖ = ‖z.2 + ((c s).2 - z.2)‖ := by congr 1; abel
      _ ≤ ‖z.2‖ + ‖(c s).2 - z.2‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  -- the good unknown
  set G : ℝ → E3 := fun s => good (f s) (c s).1 (c s).2 (w s).1 (w s).2 with hG
  have hGc : ContinuousOn G (Icc 0 t) := good_cont hI H.red htI hcc hwc
  have key : ∀ s ∈ Ioo 0 t, ∃ ηd e : E3, HasDerivAt G ηd s ∧
      (fderiv ℝ (Kt (f s)) (c s) (w s)).1
        = (AA (f s) (c s).1 * DD (f s) (c s).1) • velD (c s).2 (G s) + e ∧
      ‖e‖ ≤ A2 * η / (1 + s) ^ 2 * ‖(w s).1‖ ∧
      ‖ηd‖ ≤ A1 * η / (1 + s) ^ 3 * ‖(w s).1‖ + A2 * η / (1 + s) ^ 2 * ‖G s‖ := by
    intro s hs
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
    have hsI := hsubI s hs'
    have hsT := hsub s hs'
    have p : 0 < 1 + s := by linarith [hs.1]
    have hRs : 0 ≤ R + s := by linarith [hs.1]
    obtain ⟨F, Pb, hsl⟩ := sd_sliceAt hI H.red H.supp0 hsI
    obtain ⟨ηd, e, h1, h2, h3, h4⟩ := htrick I f hI H.red s hsI hs.1 (η / (1 + s) ^ 3) (R + s) 2
      (by positivity) (by linarith [hs.1]) (by norm_num) (H.rho_le s hsT)
      (fun x v hx => (hsl.supp x v hx).1) (hco s hsT).2.1 c w (dc s hs) (dw s hs)
    refine ⟨ηd, e, h1, h2, h3.trans ?_, h4.trans ?_⟩
    · have a := sd_num2 hR hs.1.le hη
      have b := (hvel s hs').1
      have b0 := en_pos (c s).2
      calc C * 2 * en (c s).2 * (η / (1 + s) ^ 3 * (R + s)) * ‖(w s).1‖
          ≤ C * 2 * (2 * E0) * (η * (R + 1) / (1 + s) ^ 2) * ‖(w s).1‖ := by gcongr
        _ = _ := by rw [hA2]; ring
    · have a := sd_num2 hR hs.1.le hη
      have a3 := sd_num3 hR hs.1.le hη hη1
      have b := (hvel s hs').1
      have b0 := en_pos (c s).2
      calc C * 2 ^ 2 * en (c s).2 ^ 2 * (η / (1 + s) ^ 3 + (η / (1 + s) ^ 3) ^ 2 * (R + s) ^ 2) * ‖(w s).1‖
            + C * 2 * en (c s).2 * (η / (1 + s) ^ 3 * (R + s)) * ‖G s‖
          ≤ C * 2 ^ 2 * (2 * E0) ^ 2 * (η * (1 + (R + 1) ^ 2) / (1 + s) ^ 3) * ‖(w s).1‖
            + C * 2 * (2 * E0) * (η * (R + 1) / (1 + s) ^ 2) * ‖G s‖ := by gcongr
        _ = _ := by rw [hA1, hA2]; ring
  have hGt : G t = h := by simp [hG, good, hwt]
  have hα : 0 ≤ (A1 + A2 + A3) * η := by positivity
  have hw1 : ContinuousOn (fun s => (w s).1) (Icc 0 t) := continuous_fst.comp_continuousOn hwc
  have dw1 : ∀ s ∈ Ioo 0 t, HasDerivAt (fun s => (w s).1) (fderiv ℝ (Kt (f s)) (c s) (w s)).1 s :=
    fun s hs => (dw s hs).fst
  have hvn : ∀ v u : E3, ‖velD v u‖ ≤ ‖u‖ := fun v u => by
    simpa using (velD v).le_of_opNorm_le (velD_norm_le v) u
  have m1 : ∀ s, 0 ≤ s → A2 * η / (1 + s) ^ 2 ≤ (A1 + A2 + A3) * η / (1 + s) ^ 2 := fun s hs => by
    gcongr; linarith
  have m2 : ∀ s, 0 ≤ s → A1 * η / (1 + s) ^ 3 ≤ (A1 + A2 + A3) * η / (1 + s) ^ 3 := fun s hs => by
    gcongr; linarith
  refine sd_disp_abs' (y := fun s => (w s).1) (w := G) (wd := deriv G) (k := velD z.2 h) ht0 hα hAη
    hw1 hGc dw1 ?_ ?_ ?_ ?_ (by simp [hwt]) hGt
  · intro s hs
    obtain ⟨ηd, e, h1, -⟩ := key s hs
    exact h1.differentiableAt.hasDerivAt
  · intro s hs
    obtain ⟨ηd, e, h1, h2, h3, h4⟩ := key s hs
    have hsT := hsub s ⟨hs.1.le, hs.2.le⟩
    obtain ⟨-, a0, a1⟩ := (hco s hsT).2.2 (c s).1
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (h3.trans ?_))
    · rw [norm_smul, Real.norm_of_nonneg a0]
      calc _ ≤ 1 * ‖G s‖ := mul_le_mul a1 (hvn _ _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · exact mul_le_mul_of_nonneg_right (m1 s hs.1.le) (norm_nonneg _)
  · intro s hs
    obtain ⟨ηd, e, h1, h2, h3, h4⟩ := key s hs
    have hs' : s ∈ Icc 0 t := ⟨hs.1.le, hs.2.le⟩
    obtain ⟨a2, a0, a1⟩ := (hco s (hsub s hs')).2.2 (c s).1
    rw [h2]
    generalize AA (f s) (c s).1 * DD (f s) (c s).1 = a at a0 a1 a2
    have e1 : a • velD (c s).2 (G s) + e - velD z.2 h = a • velD (c s).2 (G s - h)
        + ((a - 1) • velD (c s).2 h + (velD (c s).2 - velD z.2) h) + e := by
      rw [map_sub, ContinuousLinearMap.sub_apply]; module
    rw [e1]
    have n1 : ‖a • velD (c s).2 (G s - h)‖ ≤ ‖G s - h‖ := by
      rw [norm_smul, Real.norm_of_nonneg a0]
      calc _ ≤ 1 * ‖G s - h‖ := mul_le_mul a1 (hvn _ _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have n2 : ‖(a - 1) • velD (c s).2 h‖ ≤ 44 * (R + 1) ^ 2 * η * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul a2 (hvn _ _) (norm_nonneg _) (by positivity)
    have n3 : ‖(velD (c s).2 - velD z.2) h‖ ≤ L * (2 * (K * η) * E0) * ‖h‖ := by
      refine ContinuousLinearMap.le_of_opNorm_le _ ((hLip _ _ (hvQ s hs') (by linarith)).trans ?_) h
      exact mul_le_mul_of_nonneg_left (hvel s hs').2 hL
    have n4 : ‖(a - 1) • velD (c s).2 h + (velD (c s).2 - velD z.2) h‖ ≤ (A1 + A2 + A3) * η * ‖h‖ := by
      refine (norm_add_le _ _).trans ((add_le_add n2 n3).trans ?_)
      calc _ = A3 * η * ‖h‖ := by rw [hA3]; ring
        _ ≤ _ := by gcongr; linarith
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add n1 n4)) (h3.trans ?_))
    exact mul_le_mul_of_nonneg_right (m1 s hs.1.le) (norm_nonneg _)
  · intro s hs
    obtain ⟨ηd, e, h1, h2, h3, h4⟩ := key s hs
    rw [h1.deriv]
    exact h4.trans (add_le_add (mul_le_mul_of_nonneg_right (m2 s hs.1.le) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (m1 s hs.1.le) (norm_nonneg _)))

end EV
