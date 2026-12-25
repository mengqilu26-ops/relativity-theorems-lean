/- Small data: consequences of the bootstrap assumption for the coefficients and the characteristics. -/
import EV.SmallDataAux1
import EV.RedLocal
import EV.Trick

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

theorem sd_num0 {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) : R + s ≤ (R + 1) * (1 + s) := by nlinarith

theorem sd_num1 {R s η : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hη : 0 ≤ η) :
    η / (1 + s) ^ 3 * (R + s) ^ 2 ≤ η * (R + 1) ^ 2 := by
  have p : 0 < 1 + s := by linarith
  have h1 : (R + s) ^ 2 ≤ (R + 1) ^ 2 * (1 + s) ^ 3 := by
    calc (R + s) ^ 2 ≤ ((R + 1) * (1 + s)) ^ 2 := by gcongr; exact sd_num0 hR hs
      _ = (R + 1) ^ 2 * (1 + s) ^ 2 := by ring
      _ ≤ _ := by gcongr <;> linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  gcongr

theorem sd_num2 {R s η : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hη : 0 ≤ η) :
    η / (1 + s) ^ 3 * (R + s) ≤ η * (R + 1) / (1 + s) ^ 2 := by
  have p : 0 < 1 + s := by linarith
  have h1 := sd_num0 hR hs
  calc η / (1 + s) ^ 3 * (R + s) ≤ η / (1 + s) ^ 3 * ((R + 1) * (1 + s)) := by gcongr
    _ = _ := by field_simp

theorem sd_num3 {R s η : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    η / (1 + s) ^ 3 + (η / (1 + s) ^ 3) ^ 2 * (R + s) ^ 2 ≤ η * (1 + (R + 1) ^ 2) / (1 + s) ^ 3 := by
  have p : 0 < 1 + s := by linarith
  have h1 := sd_num1 hR hs hη
  have h2 : (η / (1 + s) ^ 3) ^ 2 * (R + s) ^ 2 ≤ η / (1 + s) ^ 3 * (R + 1) ^ 2 := by
    calc (η / (1 + s) ^ 3) ^ 2 * (R + s) ^ 2
        = η / (1 + s) ^ 3 * (η / (1 + s) ^ 3 * (R + s) ^ 2) := by ring
      _ ≤ η / (1 + s) ^ 3 * (η * (R + 1) ^ 2) := by gcongr
      _ ≤ η / (1 + s) ^ 3 * (1 * (R + 1) ^ 2) := by gcongr
      _ = _ := by ring
  calc _ ≤ η / (1 + s) ^ 3 + η / (1 + s) ^ 3 * (R + 1) ^ 2 := by gcongr
    _ = _ := by ring

/-- the metric coefficients of a slice with small `Θ S²` -/
theorem sd_slice {F S Pb Θ : ℝ} {g : E3 → E3 → ℝ} (h : Slice F S Pb g) (hS : 0 ≤ S)
    (hΘ : ∀ x, rho g x ≤ Θ) (hsm : Θ * S ^ 2 ≤ 1 / 20) :
    (∀ x, 1 / 2 ≤ DD g x) ∧ ∀ x, |AA g x * DD g x - 1| ≤ 44 * (Θ * S ^ 2) ∧
      0 ≤ AA g x * DD g x ∧ AA g x * DD g x ≤ 1 := by
  have hΘ0 : 0 ≤ Θ := (h.rho_nonneg 0).trans (hΘ 0)
  have hq0 : 0 ≤ Θ * S ^ 2 := by positivity
  have hpi : π ≤ 3.15 := Real.pi_lt_d2.le
  have hpi0 := Real.pi_pos
  have hD1 : ∀ x, 1 - 8.4 * (Θ * S ^ 2) ≤ DD g x := by
    intro x
    have h1 := h.mm_le hS Θ hΘ 2 (by norm_num) x
    have h2 : 4 * π / 3 * Θ * S ^ 2 ≤ 4.2 * (Θ * S ^ 2) := by nlinarith
    unfold DD
    nlinarith
  have hD : ∀ x, 1 / 2 ≤ DD g x := fun x => by have := hD1 x; norm_num at *; linarith
  refine ⟨hD, fun x => ?_⟩
  have hDpos : ∀ x, 0 < DD g x := fun x => by linarith [hD x]
  have a1 := h.AA_le_one hDpos x
  have a0 : 0 < AA g x := Slice.AA_pos x
  have d1 := h.DD_le_one x
  have a2 := h.AA_ge hS (1 / 2) (by norm_num) hD Θ hΘ x
  have a3 : 1 - 25.2 * (Θ * S ^ 2) ≤ AA g x := by
    refine le_trans ?_ a2
    refine le_trans ?_ (Real.one_sub_le_exp_neg _)
    have : 4 * π * Θ * S ^ 2 / (1 / 2) = 8 * π * (Θ * S ^ 2) := by ring
    rw [this]
    nlinarith
  have hp : AA g x * DD g x ≤ 1 := by
    have := hDpos x
    nlinarith
  refine ⟨?_, by have := hDpos x; positivity, hp⟩
  rw [abs_le]
  constructor
  · have h3 := hD1 x
    have : 1 - 33.6 * (Θ * S ^ 2) ≤ AA g x * DD g x := by
      nlinarith [mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 d1)]
    norm_num at *; linarith
  · linarith

/-- the bootstrap assumption on `[0,T]` -/
structure SdHyp (R P η : ℝ) (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ) (T : ℝ) : Prop where
  int : TimeInt I
  red : IsRed I f
  supp0 : ∀ x v, f 0 x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ P
  mem : T ∈ I
  rho_le : ∀ s ∈ Icc 0 T, ∀ x, rho (f s) x ≤ η / (1 + s) ^ 3

theorem sd_sliceAt {R P : ℝ} {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f)
    (h0 : ∀ x v, f 0 x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ P) {t : ℝ} (ht : t ∈ I) :
    ∃ F Pb, Slice F (R + t) Pb (f t) := by
  obtain ⟨_, F, R', Pb, _, _, _, hs⟩ := h.toFam.slice hI ht
  obtain ⟨_, F0, R0, P0, _, _, _, hs0⟩ := h.toFam.slice hI hI.zero_mem
  have := red_supp hI h (F := F0) (R := R) hs0.le_F (fun x v hx => (h0 x v hx).1) ht
  exact ⟨F, Pb, hs.cont, hs.nonneg, hs.le_F, hs.symm, fun x v hx => ⟨this.2 x v hx, (hs.supp x v hx).2⟩⟩

theorem sd_coeff (R : ℝ) (hR : 0 ≤ R) : ∃ K, 0 ≤ K ∧ ∀ P η I f T, 0 ≤ η → η * (R + 1) ^ 2 ≤ 1 / 20 →
    SdHyp R P η I f T → ∀ s ∈ Icc 0 T,
      (∀ z : E3 × E3, ‖(Kt (f s) z).2‖ ≤ K * η * en z.2 / (1 + s) ^ 2) ∧ (∀ x, 1 / 2 ≤ DD (f s) x) ∧
      ∀ x, |AA (f s) x * DD (f s) x - 1| ≤ 44 * (R + 1) ^ 2 * η ∧
        0 ≤ AA (f s) x * DD (f s) x ∧ AA (f s) x * DD (f s) x ≤ 1 := by
  obtain ⟨C, hC, hCv⟩ := exists_norm_Kt_snd_le
  refine ⟨C * (R + 1), by positivity, ?_⟩
  intro P η I f T hη hηR H s hs
  have hsI : s ∈ I := H.int.icc T H.mem hs
  obtain ⟨F, Pb, hsl⟩ := sd_sliceAt H.int H.red H.supp0 hsI
  have hS : 0 ≤ R + s := add_nonneg hR hs.1
  have hn := sd_num1 hR hs.1 hη
  obtain ⟨h1, h2⟩ := sd_slice hsl hS (H.rho_le s hs) (hn.trans hηR)
  refine ⟨fun z => ?_, h1, fun x => ⟨(h2 x).1.trans ?_, (h2 x).2⟩⟩
  · have h3 := hCv F (R + s) Pb (f s) hsl hS (H.red.dpos s hsI) _ (H.rho_le s hs) z
    refine h3.trans ?_
    have h4 := sd_num2 hR hs.1 hη
    have h5 : 0 ≤ C * en z.2 := mul_nonneg hC (en_pos _).le
    calc C * en z.2 * (η / (1 + s) ^ 3) * (R + s) = C * en z.2 * (η / (1 + s) ^ 3 * (R + s)) := by ring
      _ ≤ C * en z.2 * (η * (R + 1) / (1 + s) ^ 2) := by gcongr
      _ = _ := by ring
  · nlinarith

/-- velocities along characteristics -/
theorem sd_char_vel {η K : ℝ} {f : ℝ → E3 → E3 → ℝ} {T : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hKη : K * η ≤ 1 / 2)
    (hb : ∀ s ∈ Icc 0 T, ∀ z : E3 × E3, ‖(Kt (f s) z).2‖ ≤ K * η * en z.2 / (1 + s) ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) {c : ℝ → E3 × E3} (hc : ContinuousOn c (Icc 0 t))
    (dc : ∀ s ∈ Ioo 0 t, HasDerivAt c (Kt (f s) (c s)) s) :
    ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, en (c s).2 ≤ 2 * en (c s').2 ∧
      ‖(c s).2 - (c s').2‖ ≤ 2 * (K * η) * en (c s').2 := by
  refine sd_vel_abs (V := fun s => (c s).2) (V' := fun s => (Kt (f s) (c s)).2) ht.1 (by positivity) hKη
    (continuous_snd.comp_continuousOn hc) (fun s hs => (dc s hs).snd)
    (fun s hs => hb s ⟨hs.1.le, hs.2.le.trans ht.2⟩ _)

theorem sd_supp {R P η K : ℝ} (hP : 0 ≤ P) {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} {T : ℝ}
    (hη : 0 ≤ η) (hK : 0 ≤ K) (hKη : K * η ≤ 1 / 2) (hKP : 2 * (K * η) * (1 + P) ≤ 1)
    (H : SdHyp R P η I f T)
    (hb : ∀ s ∈ Icc 0 T, ∀ z : E3 × E3, ‖(Kt (f s) z).2‖ ≤ K * η * en z.2 / (1 + s) ^ 2)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x v : E3) (hf : f t x v ≠ 0) : ‖x‖ ≤ R + t ∧ ‖v‖ ≤ P + 1 := by
  obtain ⟨c, hct, hc, dc, hcf⟩ := red_char H.int H.red (H.int.icc T H.mem ht) (x, v)
  have h0 : (0:ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht.1
  obtain ⟨h1, h2⟩ := hcf 0 h0
  simp only at h1
  rw [h1] at hf
  obtain ⟨hx, hv⟩ := H.supp0 _ _ hf
  obtain ⟨_, h3⟩ := sd_char_vel hη hK hKη hb ht hc dc t (right_mem_Icc.2 ht.1) 0 h0
  rw [hct] at h3
  simp only at h2 h3
  constructor
  · calc ‖x‖ = ‖(c 0).1 - ((c 0).1 - x)‖ := by congr 1; abel
      _ ≤ ‖(c 0).1‖ + ‖(c 0).1 - x‖ := norm_sub_le _ _
      _ ≤ R + t := by linarith
  · have h4 : en (c 0).2 ≤ 1 + P := (en_le _).trans (by linarith)
    have h5 : 2 * (K * η) * en (c 0).2 ≤ 2 * (K * η) * (1 + P) := by gcongr
    calc ‖v‖ = ‖(c 0).2 + (v - (c 0).2)‖ := by congr 1; abel
      _ ≤ ‖(c 0).2‖ + ‖v - (c 0).2‖ := norm_add_le _ _
      _ ≤ P + 1 := by linarith

theorem sd_velD_lip (Q : ℝ) : ∃ L, 0 ≤ L ∧ ∀ v w : E3, ‖v‖ ≤ Q → ‖w‖ ≤ Q →
    ‖velD v - velD w‖ ≤ L * ‖v - w‖ := by
  have hc : ContDiff ℝ 1 velD := by
    have : ContDiff ℝ 2 (fun w : E3 => (1 / en w) • w) :=
      (contDiff_const.div contDiff_en (fun v => (en_pos v).ne')).smul contDiff_id
    exact this.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := hc.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E3) Q)
  refine ⟨L, L.2, fun v w hv hw => ?_⟩
  have := hL.dist_le_mul v (by simpa using hv) w (by simpa using hw)
  simpa [dist_eq_norm] using this

end EV
