/- Small data: abstract real-variable / ODE lemmas. -/
import EV.Moments

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

section abs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- mean value inequality with a primitive, derivatives only in the open interval -/
theorem sd_mvt {g g' : ℝ → E} {B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (dg : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s) (dB : ∀ s ∈ Ioo a b, HasDerivAt B (B' s) s)
    (hb : ∀ s ∈ Ioo a b, ‖g' s‖ ≤ B' s) : ‖g b - g a‖ ≤ B b - B a := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have key : ∀ c ∈ Ioo a b, ‖g b - g c‖ ≤ B b - B c := by
    intro c hc
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1.le
    have hio : ∀ x ∈ Ico c b, x ∈ Ioo a b := fun x hx => ⟨hc.1.trans_le hx.1, hx.2⟩
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => g s - g c)
      (f' := g') (a := c) (b := b) ((hg.mono hsub).sub continuousOn_const)
      (fun x hx => ((dg x (hio x hx)).sub_const _).hasDerivWithinAt)
      (B := fun s => B s - B c) (B' := B') (by simp) ((hB.mono hsub).sub continuousOn_const)
      (fun x hx => ((dB x (hio x hx)).sub_const _).hasDerivWithinAt)
      (fun x hx => hb x (hio x hx)) (right_mem_Icc.2 hc.2.le)
    exact this
  have hne : (𝓝[Ioo a b] a).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab'.ne]
    exact left_mem_Icc.2 hab
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have t1 : Tendsto (fun c => ‖g b - g c‖) (𝓝[Ioo a b] a) (𝓝 ‖g b - g a‖) :=
    (tendsto_const_nhds.sub ((hg a ha).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))).norm
  have t2 : Tendsto (fun c => B b - B c) (𝓝[Ioo a b] a) (𝓝 (B b - B a)) :=
    tendsto_const_nhds.sub ((hB a ha).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
  exact le_of_tendsto_of_tendsto t1 t2 (eventually_nhdsWithin_of_forall key)

/-- the only integral estimate that is needed -/
theorem sd_mvt3 {g g' : ℝ → E} {s t a b c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg : ContinuousOn g (Icc s t))
    (dg : ∀ σ ∈ Ioo s t, HasDerivAt g (g' σ) σ)
    (h : ∀ σ ∈ Ioo s t, ‖g' σ‖ ≤ a + b / (1 + σ) ^ 2 + 2 * c / (1 + σ) ^ 3) :
    ‖g t - g s‖ ≤ a * (t - s) + b / (1 + s) + c / (1 + s) ^ 2 := by
  have hd : ∀ σ : ℝ, 0 ≤ σ → HasDerivAt (fun σ : ℝ => a * σ - b * (1 + σ)⁻¹ - c * ((1 + σ) ^ 2)⁻¹)
      (a + b / (1 + σ) ^ 2 + 2 * c / (1 + σ) ^ 3) σ := by
    intro σ hσ
    have h1 : (1 + σ) ≠ 0 := by positivity
    have e1 : HasDerivAt (fun σ : ℝ => 1 + σ) 1 σ := (hasDerivAt_id σ).const_add 1
    have := (((hasDerivAt_id σ).const_mul a).sub ((e1.inv h1).const_mul b)).sub
      (((e1.pow 2).inv (pow_ne_zero 2 h1)).const_mul c)
    refine HasDerivAt.congr_deriv (f' := _) this ?_
    simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring
  have := sd_mvt (B := fun σ : ℝ => a * σ - b * (1 + σ)⁻¹ - c * ((1 + σ) ^ 2)⁻¹) hst hg
    (fun σ hσ => (hd σ (hs.trans hσ.1)).continuousAt.continuousWithinAt) dg
    (fun σ hσ => hd σ (hs.trans hσ.1.le)) h
  refine this.trans ?_
  have ht : 0 ≤ t := hs.trans hst
  have p1 : 0 ≤ b * (1 + t)⁻¹ := by positivity
  have p2 : 0 ≤ c * ((1 + t) ^ 2)⁻¹ := by positivity
  simp only [div_eq_mul_inv]
  linarith

omit [NormedSpace ℝ E] in
/-- on a compact interval a continuous function attains a weighted maximum -/
theorem sd_max {g : ℝ → E} {ω : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hg : ContinuousOn g (Icc 0 t))
    (hω : ContinuousOn ω (Icc 0 t)) (hp : ∀ s ∈ Icc 0 t, 0 < ω s) :
    ∃ N, 0 ≤ N ∧ (∀ s ∈ Icc 0 t, ‖g s‖ ≤ N * ω s) ∧ ∃ s ∈ Icc 0 t, ‖g s‖ = N * ω s := by
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht)
    (hg.norm.div hω (fun s hs => (hp s hs).ne'))
  refine ⟨‖g s‖ / ω s, div_nonneg (norm_nonneg _) (hp s hs).le, fun σ hσ => ?_, s, hs, ?_⟩
  · exact (div_le_iff₀ (hp σ hσ)).1 (hm hσ)
  · exact (div_mul_cancel₀ _ (hp s hs).ne').symm

/-- the dispersion estimate for the linearised system, abstract form -/
theorem sd_disp_abs {t α : ℝ} (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 10)
    {y w yd wd : ℝ → E} {h : E} (hy : ContinuousOn y (Icc 0 t)) (hw : ContinuousOn w (Icc 0 t))
    (dy : ∀ s ∈ Ioo 0 t, HasDerivAt y (yd s) s) (dw : ∀ s ∈ Ioo 0 t, HasDerivAt w (wd s) s)
    (by1 : ∀ s ∈ Ioo 0 t, ‖yd s‖ ≤ ‖w s‖ + α / (1 + s) ^ 2 * ‖y s‖)
    (bw : ∀ s ∈ Ioo 0 t, ‖wd s‖ ≤ α / (1 + s) ^ 3 * ‖y s‖ + α / (1 + s) ^ 2 * ‖w s‖)
    (y0 : y t = 0) (w0 : w t = h) :
    (∀ s ∈ Icc 0 t, ‖y s‖ ≤ 8 * ‖h‖ * (1 + t - s)) ∧
    ∀ s ∈ Icc 0 t, ‖w s - h‖ ≤ 10 * α * ‖h‖ * (1 + (1 + t - s) / (1 + s) ^ 2) := by
  have hpos : ∀ s ∈ Icc (0:ℝ) t, 0 < 1 + s := fun s hs => by linarith [hs.1]
  have hcω : ContinuousOn (fun s : ℝ => 1 + (1 + t - s) / (1 + s) ^ 2) (Icc 0 t) := by
    refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    intro s hs; exact (pow_pos (hpos s hs) 2).ne'
  have hω1 : ∀ s ∈ Icc (0:ℝ) t, 1 ≤ 1 + (1 + t - s) / (1 + s) ^ 2 := by
    intro s hs
    have : 0 ≤ (1 + t - s) / (1 + s) ^ 2 :=
      div_nonneg (by linarith [hs.2]) (pow_pos (hpos s hs) 2).le
    linarith
  obtain ⟨Y, hY0, hY, s1, hs1, eY⟩ := sd_max (ω := fun s => 1 + t - s) ht hy (by fun_prop)
    (fun s hs => by linarith [hs.2])
  obtain ⟨N, hN0, hN, s2, hs2, eN⟩ := sd_max (ω := fun s => 1 + (1 + t - s) / (1 + s) ^ 2) ht hw hcω
    (fun s hs => by linarith [hω1 s hs])
  -- first component
  have A : ∀ s ∈ Icc 0 t, ‖y s‖ ≤ (2 * N + α * Y) * (1 + t - s) := by
    intro s hs
    have hτ : 0 < 1 + t - s := by linarith [hs.2]
    have := sd_mvt3 (g := y) (g' := yd) (s := s) (t := t) (a := N)
      (b := (N + α * Y) * (1 + t - s)) (c := 0) hs.1 hs.2 (by positivity) le_rfl
      (hy.mono (Icc_subset_Icc_left hs.1)) (fun σ hσ => dy σ ⟨hs.1.trans_lt hσ.1, hσ.2⟩) (by
        intro σ hσ
        have hσ' : σ ∈ Ioo 0 t := ⟨hs.1.trans_lt hσ.1, hσ.2⟩
        have hσ'' : σ ∈ Icc 0 t := ⟨hσ'.1.le, hσ'.2.le⟩
        have p := pow_pos (hpos σ hσ'') 2
        have q : 1 + t - σ ≤ 1 + t - s := by linarith [hσ.1]
        calc ‖yd σ‖ ≤ ‖w σ‖ + α / (1 + σ) ^ 2 * ‖y σ‖ := by1 σ hσ'
          _ ≤ N * (1 + (1 + t - s) / (1 + σ) ^ 2) + α / (1 + σ) ^ 2 * (Y * (1 + t - s)) := by
              refine add_le_add ((hN σ hσ'').trans ?_) ?_
              · gcongr
              · refine mul_le_mul_of_nonneg_left ((hY σ hσ'').trans ?_) (by positivity)
                gcongr
          _ = _ := by field_simp; ring)
    rw [y0, zero_sub, norm_neg] at this
    refine this.trans ?_
    have h1 : (N + α * Y) * (1 + t - s) / (1 + s) ≤ (N + α * Y) * (1 + t - s) :=
      div_le_self (by positivity) (by linarith [hs.1])
    have h2 : N * (t - s) ≤ N * (1 + t - s) := by gcongr; linarith
    have h3 : (0:ℝ) / (1 + s) ^ 2 = 0 := zero_div _
    rw [h3]
    nlinarith
  have hYN : Y ≤ 4 * N := by
    have h1 := A s1 hs1
    have hτ : 0 < 1 + t - s1 := by linarith [hs1.2]
    rw [eY] at h1
    have h2 := le_of_mul_le_mul_right h1 hτ
    nlinarith
  -- second component
  have Bw : ∀ s ∈ Icc 0 t, ‖w s - h‖ ≤ 5 * α * N * (1 + (1 + t - s) / (1 + s) ^ 2) := by
    intro s hs
    have hτ : 0 < 1 + t - s := by linarith [hs.2]
    have := sd_mvt3 (g := w) (g' := wd) (s := s) (t := t) (a := 0)
      (b := α * N) (c := α * (Y + N) * (1 + t - s) / 2) hs.1 hs.2 (by positivity) (by positivity)
      (hw.mono (Icc_subset_Icc_left hs.1)) (fun σ hσ => dw σ ⟨hs.1.trans_lt hσ.1, hσ.2⟩) (by
        intro σ hσ
        have hσ' : σ ∈ Ioo 0 t := ⟨hs.1.trans_lt hσ.1, hσ.2⟩
        have hσ'' : σ ∈ Icc 0 t := ⟨hσ'.1.le, hσ'.2.le⟩
        have p := pow_pos (hpos σ hσ'') 2
        have p3 := pow_pos (hpos σ hσ'') 3
        have q : 1 + t - σ ≤ 1 + t - s := by linarith [hσ.1]
        have p0 := hpos σ hσ''
        calc ‖wd σ‖ ≤ α / (1 + σ) ^ 3 * ‖y σ‖ + α / (1 + σ) ^ 2 * ‖w σ‖ := bw σ hσ'
          _ ≤ α / (1 + σ) ^ 3 * (Y * (1 + t - s))
              + α / (1 + σ) ^ 2 * (N * (1 + (1 + t - s) / (1 + σ))) := by
              refine add_le_add ?_ ?_
              · refine mul_le_mul_of_nonneg_left ((hY σ hσ'').trans ?_) (by positivity)
                gcongr
              · refine mul_le_mul_of_nonneg_left ((hN σ hσ'').trans ?_) (by positivity)
                have : (1 + t - σ) / (1 + σ) ^ 2 ≤ (1 + t - s) / (1 + σ) := by
                  refine div_le_div₀ hτ.le q p0 ?_
                  nlinarith [hσ'.1]
                gcongr
          _ = _ := by field_simp; ring)
    rw [w0, ← norm_neg, neg_sub] at this
    refine this.trans ?_
    have hp := hpos s hs
    have h1 : α * N / (1 + s) ≤ α * N := div_le_self (by positivity) (by linarith [hs.1])
    have h3 : α * (Y + N) * (1 + t - s) / 2 / (1 + s) ^ 2
        ≤ 5 * α * N * ((1 + t - s) / (1 + s) ^ 2) := by
      have : α * (Y + N) * (1 + t - s) / 2 / (1 + s) ^ 2
        = α * (Y + N) / 2 * ((1 + t - s) / (1 + s) ^ 2) := by ring
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_nonneg hα0 hN0, mul_nonneg hα0 (sub_nonneg.2 hYN)]
    nlinarith [mul_nonneg hα0 hN0]
  have hNh : N ≤ 2 * ‖h‖ := by
    have h1 := Bw s2 hs2
    have h2 : ‖w s2‖ ≤ ‖h‖ + ‖w s2 - h‖ := by
      calc ‖w s2‖ = ‖h + (w s2 - h)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h3 := hω1 s2 hs2
    rw [eN] at h2
    have h4 : N * (1 + (1 + t - s2) / (1 + s2) ^ 2)
        ≤ (‖h‖ + 5 * α * N) * (1 + (1 + t - s2) / (1 + s2) ^ 2) := by
      nlinarith [norm_nonneg h]
    have h5 := le_of_mul_le_mul_right h4 (by linarith)
    nlinarith
  refine ⟨fun s hs => (hY s hs).trans ?_, fun s hs => (Bw s hs).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right (by linarith) (by linarith [hs.2])
  · refine mul_le_mul_of_nonneg_right ?_ (by linarith [hω1 s hs])
    nlinarith

/-- the resulting asymptotics `y(0) = -t k + O(α (1+t))` -/
theorem sd_disp_abs' {t α : ℝ} (ht : 0 ≤ t) (hα0 : 0 ≤ α) (hα : α ≤ 1 / 10)
    {y w yd wd : ℝ → E} {h k : E} (hy : ContinuousOn y (Icc 0 t)) (hw : ContinuousOn w (Icc 0 t))
    (dy : ∀ s ∈ Ioo 0 t, HasDerivAt y (yd s) s) (dw : ∀ s ∈ Ioo 0 t, HasDerivAt w (wd s) s)
    (by1 : ∀ s ∈ Ioo 0 t, ‖yd s‖ ≤ ‖w s‖ + α / (1 + s) ^ 2 * ‖y s‖)
    (by2 : ∀ s ∈ Ioo 0 t, ‖yd s - k‖ ≤ ‖w s - h‖ + α * ‖h‖ + α / (1 + s) ^ 2 * ‖y s‖)
    (bw : ∀ s ∈ Ioo 0 t, ‖wd s‖ ≤ α / (1 + s) ^ 3 * ‖y s‖ + α / (1 + s) ^ 2 * ‖w s‖)
    (y0 : y t = 0) (w0 : w t = h) :
    ‖y 0 + t • k‖ ≤ 29 * α * ‖h‖ * (1 + t) := by
  obtain ⟨Ay, Aw⟩ := sd_disp_abs ht hα0 hα hy hw dy dw by1 bw y0 w0
  have := sd_mvt3 (g := fun s => y s - s • k) (g' := fun s => yd s - k) (s := 0) (t := t)
    (a := 11 * α * ‖h‖) (b := 18 * α * ‖h‖ * (1 + t)) (c := 0) le_rfl ht (by positivity) le_rfl
    (hy.sub (by fun_prop)) (fun σ hσ => by
      have := (dy σ hσ).sub ((hasDerivAt_id σ).smul_const k)
      rw [one_smul] at this
      exact this) (by
      intro σ hσ
      have hσ'' : σ ∈ Icc 0 t := ⟨hσ.1.le, hσ.2.le⟩
      have p0 : 0 < 1 + σ := by linarith [hσ.1]
      have p := pow_pos p0 2
      have q : 1 + t - σ ≤ 1 + t := by linarith [hσ.1]
      calc ‖yd σ - k‖ ≤ ‖w σ - h‖ + α * ‖h‖ + α / (1 + σ) ^ 2 * ‖y σ‖ := by2 σ hσ
        _ ≤ 10 * α * ‖h‖ * (1 + (1 + t) / (1 + σ) ^ 2) + α * ‖h‖
            + α / (1 + σ) ^ 2 * (8 * ‖h‖ * (1 + t)) := by
            refine add_le_add (add_le_add ((Aw σ hσ'').trans ?_) le_rfl) ?_
            · gcongr
            · refine mul_le_mul_of_nonneg_left ((Ay σ hσ'').trans ?_) (by positivity)
              gcongr
        _ = _ := by field_simp; ring)
  simp only [y0, zero_sub, zero_smul, sub_zero] at this
  rw [← norm_neg, neg_sub, sub_neg_eq_add] at this
  refine this.trans ?_
  have hh := norm_nonneg h
  have : 0 ≤ α * ‖h‖ := by positivity
  norm_num
  nlinarith

end abs

/-! ### velocities -/

theorem sd_en_lip (v w : E3) : en v ≤ en w + ‖v - w‖ := by
  have h1 := en_sq v
  have h2 := en_sq w
  have h3 := norm_lt_en w
  have h4 := en_pos w
  have h5 : ‖v‖ ≤ ‖w‖ + ‖v - w‖ := by
    calc ‖v‖ = ‖w + (v - w)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have h6 := norm_nonneg (v - w)
  have h7 := norm_nonneg w
  have h8 := norm_nonneg v
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith

theorem sd_vel_abs {t k : ℝ} (ht : 0 ≤ t) (hk0 : 0 ≤ k) (hk : k ≤ 1 / 2) {V V' : ℝ → E3}
    (hV : ContinuousOn V (Icc 0 t)) (dV : ∀ s ∈ Ioo 0 t, HasDerivAt V (V' s) s)
    (hb : ∀ s ∈ Ioo 0 t, ‖V' s‖ ≤ k * en (V s) / (1 + s) ^ 2) :
    ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, en (V s) ≤ 2 * en (V s') ∧ ‖V s - V s'‖ ≤ 2 * k * en (V s') := by
  have cen : ContinuousOn (fun s => en (V s)) (Icc 0 t) :=
    (contDiff_en (n := 0)).continuous.comp_continuousOn hV
  obtain ⟨s1, hs1, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht) cen
  have hE := en_pos (V s1)
  have key : ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, s ≤ s' → ‖V s' - V s‖ ≤ k * en (V s1) := by
    intro s hs s' hs' hss
    have := sd_mvt3 (g := V) (g' := V') (s := s) (t := s') (a := 0) (b := k * en (V s1)) (c := 0)
      hs.1 hss (by positivity) le_rfl (hV.mono (Icc_subset_Icc hs.1 hs'.2))
      (fun σ hσ => dV σ ⟨hs.1.trans_lt hσ.1, hσ.2.trans_le hs'.2⟩) (by
        intro σ hσ
        have hσ' : σ ∈ Ioo 0 t := ⟨hs.1.trans_lt hσ.1, hσ.2.trans_le hs'.2⟩
        refine (hb σ hσ').trans ?_
        have p0 : 0 < 1 + σ := by linarith [hσ'.1]
        have h1 : en (V σ) ≤ en (V s1) := hm ⟨hσ'.1.le, hσ'.2.le⟩
        have : k * en (V σ) / (1 + σ) ^ 2 ≤ k * en (V s1) / (1 + σ) ^ 2 := by gcongr
        simpa using this)
    have h1 : k * en (V s1) / (1 + s) ≤ k * en (V s1) :=
      div_le_self (by positivity) (by linarith [hs.1])
    simp only [zero_mul, zero_add, zero_div, add_zero] at this
    exact this.trans h1
  have key' : ∀ s ∈ Icc 0 t, ∀ s' ∈ Icc 0 t, ‖V s - V s'‖ ≤ k * en (V s1) := by
    intro s hs s' hs'
    rcases le_total s s' with h | h
    · rw [norm_sub_rev]; exact key s hs s' hs' h
    · exact key s' hs' s hs h
  intro s hs s' hs'
  have h1 : en (V s1) ≤ 2 * en (V s') := by
    have := sd_en_lip (V s1) (V s')
    have := key' s1 hs1 s' hs'
    nlinarith
  refine ⟨le_trans (hm hs) h1, (key' s hs s' hs').trans ?_⟩
  nlinarith

end EV
