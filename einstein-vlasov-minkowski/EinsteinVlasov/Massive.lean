import EinsteinVlasov.Completeness

/-! # Dispersal of massive matter on a decaying background: `T = O(t⁻³)` -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

/-! ### Calculus helpers -/

private theorem mv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    {B B' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hB : ∀ s ∈ Icc a b, HasDerivAt B (B' s) s)
    (hle : ∀ s ∈ Icc a b, ‖f' s‖ ≤ B' s) : ‖f b - f a‖ ≤ B b - B a := by
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => f s - f a)
    (f' := f') (B := fun s => B s - B a) (B' := B') (a := a) (b := b)
    (fun s hs => ((hf s hs).continuousWithinAt).sub continuousWithinAt_const)
    (fun s hs => (((hf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)).sub_const _))
    (by simp)
    (fun s hs => ((hB s hs).continuousAt.continuousWithinAt).sub continuousWithinAt_const)
    (fun s hs => ((hB s (Ico_subset_Icc_self hs)).hasDerivWithinAt.sub_const _))
    (fun s hs => hle s (Ico_subset_Icc_self hs))
  exact key ⟨hab, le_rfl⟩

private theorem bootstrap {F : ℝ → ℝ} {t R : ℝ} (hF : ContinuousOn F (Icc 0 t)) (h0 : F 0 ≤ R)
    (h : ∀ s ∈ Icc 0 t, (∀ σ ∈ Icc 0 s, F σ ≤ R) → F s < R) : ∀ s ∈ Icc 0 t, F s < R := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs, hsR⟩ := hcon
  have hcomp : IsCompact (Icc 0 t ∩ F ⁻¹' (Ici R)) :=
    isCompact_Icc.of_isClosed_subset (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
      inter_subset_left
  obtain ⟨s1, hs1, hmin⟩ := hcomp.exists_isLeast ⟨s, hs, hsR⟩
  have hlt : ∀ σ ∈ Ico 0 s1, F σ < R := by
    intro σ hσ
    by_contra hc
    push Not at hc
    exact absurd (hmin ⟨⟨hσ.1, hσ.2.le.trans hs1.1.2⟩, hc⟩) (not_le.mpr hσ.2)
  refine absurd (h s1 hs1.1 ?_) (not_lt.mpr hs1.2)
  intro σ hσ
  rcases hσ.2.eq_or_lt with rfl | hlt'
  · rcases hσ.1.eq_or_lt with rfl | hpos
    · exact h0
    · have hc : ContinuousWithinAt F (Ico 0 σ) σ :=
        (hF σ hs1.1).mono (fun y hy => ⟨hy.1, hy.2.le.trans hs1.1.2⟩)
      have hne : (𝓝[Ico 0 σ] σ).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hpos.ne]
        exact ⟨hpos.le, le_rfl⟩
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun y hy => (hlt y hy).le)
  · exact (hlt σ ⟨hσ.1, hlt'⟩).le

private theorem hasDerivAt_neg_inv {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun σ : ℝ => -(1 + σ)⁻¹) ((1 + s) ^ 2)⁻¹ s := by
  have h1 : HasDerivAt (fun σ : ℝ => 1 + σ) 1 s := (hasDerivAt_id s).const_add 1
  have h2 := (h1.fun_inv (by positivity)).fun_neg
  convert h2 using 1
  field_simp

private theorem hasDerivAt_neg_sqrt {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun σ : ℝ => -2 * (1 + σ) ^ (-(1 / 2) : ℝ)) ((1 + s) ^ (-(3 / 2) : ℝ)) s := by
  have h1 : HasDerivAt (fun σ : ℝ => 1 + σ) 1 s := (hasDerivAt_id s).const_add 1
  have h2 := (h1.rpow_const (p := -(1 / 2)) (Or.inl (by positivity))).const_mul (-2)
  convert h2 using 1
  norm_num
  ring

/-! ### Decay of the metric derivatives in the support region -/

private theorem one_add_abs_ge {K c t r : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hr : r ≤ K + c * t) : (1 - c) / (1 + K) * (1 + t) ≤ 1 + |t - r| := by
  have h1 := le_abs_self (t - r)
  have h2 := abs_nonneg (t - r)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg h2 hK.le]

private theorem rpow_weight {δ t : ℝ} (hδ' : δ ≤ 1 / 8) (ht : 0 ≤ t) (n : ℕ) :
    (1 + t) ^ δ * ((1 + t) ^ n)⁻¹ ≤ (1 + t) ^ (1 / 2 - n : ℝ) := by
  have h1 : (0 : ℝ) < 1 + t := by linarith
  rw [Real.rpow_sub h1, Real.rpow_natCast, div_eq_mul_inv]
  gcongr
  · linarith
  · linarith

private theorem dh_decay {g : Spacetime → Bil Spacetime} {ε δ K c t : ℝ} {x : Space}
    (hg : MetricDecay g ε δ) (hε : 0 ≤ ε) (hδ' : δ ≤ 1 / 8) (hK : 0 < K)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 ≤ t) (hx : ‖x‖ ≤ K + c * t) :
    ‖fderiv ℝ g (t, x)‖ ≤ ε * ((1 - c) / (1 + K))⁻¹ * (1 + t) ^ (-(3 / 2) : ℝ) := by
  have h1 := hg.dh_le t x ht
  have h2 := one_add_abs_ge hK hc hx
  have hκ : 0 < (1 - c) / (1 + K) := div_pos (by linarith) (by linarith)
  have hw := rpow_weight hδ' ht 2
  have he : (1 / 2 - (2 : ℕ) : ℝ) = -(3 / 2) := by norm_num
  rw [he] at hw
  have hu : (0 : ℝ) < 1 + t := by linarith
  have hd : (1 + t) * ((1 - c) / (1 + K) * (1 + t)) ≤ (1 + t + ‖x‖) * (1 + |t - ‖x‖|) := by
    refine mul_le_mul (by linarith [norm_nonneg x]) (by gcongr) (by positivity) ?_
    linarith [norm_nonneg x]
  calc _ ≤ _ := h1
    _ ≤ ε * (1 + t) ^ δ / ((1 + t) * ((1 - c) / (1 + K) * (1 + t))) := by
        gcongr
    _ = ε * ((1 - c) / (1 + K))⁻¹ * ((1 + t) ^ δ * ((1 + t) ^ 2)⁻¹) := by
        generalize (1 - c) / (1 + K) = κ at *
        field_simp
    _ ≤ _ := by gcongr

private theorem ddh_decay {g : Spacetime → Bil Spacetime} {ε δ K c t : ℝ} {x : Space}
    (hg : MetricDecay g ε δ) (hε : 0 ≤ ε) (hδ' : δ ≤ 1 / 8) (hK : 0 < K)
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 ≤ t) (hx : ‖x‖ ≤ K + c * t) :
    ‖fderiv ℝ (fderiv ℝ g) (t, x)‖
      ≤ ε * ((1 - c) / (1 + K))⁻¹ ^ 2 * (1 + t) ^ (-(5 / 2) : ℝ) := by
  have h1 := hg.ddh_le t x ht
  have h2 := one_add_abs_ge hK hc hx
  have hκ : 0 < (1 - c) / (1 + K) := div_pos (by linarith) (by linarith)
  have hw := rpow_weight hδ' ht 3
  have he : (1 / 2 - (3 : ℕ) : ℝ) = -(5 / 2) := by norm_num
  rw [he] at hw
  have hu : (0 : ℝ) < 1 + t := by linarith
  have hd : (1 + t) * ((1 - c) / (1 + K) * (1 + t)) ^ 2
      ≤ (1 + t + ‖x‖) * (1 + |t - ‖x‖|) ^ 2 := by
    refine mul_le_mul (by linarith [norm_nonneg x]) (by gcongr) (by positivity) ?_
    linarith [norm_nonneg x]
  calc _ ≤ _ := h1
    _ ≤ ε * (1 + t) ^ δ / ((1 + t) * ((1 - c) / (1 + K) * (1 + t)) ^ 2) := by
        gcongr
    _ = ε * ((1 - c) / (1 + K))⁻¹ ^ 2 * ((1 + t) ^ δ * ((1 + t) ^ 3)⁻¹) := by
        generalize (1 - c) / (1 + K) = κ at *
        field_simp
    _ ≤ _ := by gcongr

/-! ### Mass shell -/

private theorem abs_g_le {g : Spacetime → Bil Spacetime} {z : Spacetime}
    (hz : ‖g z - eta‖ ≤ 1 / 100) (u v : Spacetime) : |g z u v| ≤ 3 * ‖u‖ * ‖v‖ := by
  have h1 : g z u v = eta u v + (g z - eta) u v := by
    simp [sub_apply]
  have h2 : |(g z - eta) u v| ≤ 1 / 100 * ‖u‖ * ‖v‖ := by
    refine ((g z - eta).le_opNorm₂ u v).trans ?_
    gcongr
  have h3 : |eta u v| ≤ 2 * ‖u‖ * ‖v‖ := by
    rw [eta_apply]
    have a1 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
    have a2 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have a3 : ‖u.2‖ ≤ ‖u‖ := norm_snd_le u
    have a4 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
    have b1 : |u.1 * v.1| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_mul]; exact mul_le_mul a1 a2 (abs_nonneg _) (norm_nonneg _)
    have b2 : |⟪u.2, v.2⟫| ≤ ‖u‖ * ‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul a3 a4 (norm_nonneg _) (norm_nonneg _))
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  rw [h1]
  have hp : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  refine (abs_add_le _ _).trans ?_
  nlinarith

private theorem speed_le {g : Spacetime → Bil Spacetime} {z P : Spacetime} {ε m K' M : ℝ}
    (hm : 0 < m) (hK' : 0 < K') (hε : ε ≤ 1 / 100) (hz : ‖g z - eta‖ ≤ ε)
    (hM : M = 2 * (m + (K' + 1))) (hεM : 8 * ε * M ^ 2 ≤ m ^ 2)
    (hP : g z P P = -m ^ 2) (h0 : 0 < P.1) (hp : ‖P.2‖ ≤ K' + 1) :
    P.1 ≤ M ∧ ‖P.2‖ ≤ (1 - m ^ 2 / (4 * M ^ 2)) * P.1 := by
  have hz' := hz.trans hε
  have hneg : g z P P ≤ 0 := by rw [hP]; nlinarith
  have hE : P.1 ≤ M := by
    have := energy_le_of_shell hm.le hz' hP h0.le
    rw [hM]; linarith
  have hMpos : 0 < M := h0.trans_le hE
  have hn := norm_le_of_causal hz' hneg h0.le
  have h1 : g z P P = eta P P + (g z - eta) P P := by simp [sub_apply]
  have h2 : |(g z - eta) P P| ≤ ε * ‖P‖ * ‖P‖ := by
    refine ((g z - eta).le_opNorm₂ P P).trans ?_
    gcongr
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hz
  have h3 : ε * ‖P‖ * ‖P‖ ≤ 4 * ε * P.1 ^ 2 := by
    have : ‖P‖ * ‖P‖ ≤ (2 * P.1) * (2 * P.1) := by gcongr
    nlinarith
  rw [eta_apply, real_inner_self_eq_norm_sq] at h1
  have h4 : ‖P.2‖ ^ 2 ≤ P.1 ^ 2 + 4 * ε * P.1 ^ 2 - m ^ 2 := by
    have := (abs_le.mp h2).1
    nlinarith
  refine ⟨hE, ?_⟩
  set μ := m ^ 2 / (4 * M ^ 2) with hμ
  have hμM : 4 * μ * M ^ 2 = m ^ 2 := by rw [hμ]; field_simp
  have hEM : P.1 ^ 2 ≤ M ^ 2 := by gcongr
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμ, div_le_one (by positivity)]
    have : m ≤ M := by rw [hM]; linarith
    nlinarith
  have hεμ : 2 * ε ≤ μ := by
    have : 0 < M ^ 2 := by positivity
    by_contra hc
    push Not at hc
    nlinarith
  have hsq : ‖P.2‖ ^ 2 ≤ ((1 - μ) * P.1) ^ 2 := by
    have a1 : 4 * μ * P.1 ^ 2 ≤ m ^ 2 := by rw [← hμM]; gcongr
    have a2 : 2 * ε * P.1 ^ 2 ≤ μ * P.1 ^ 2 := by gcongr
    nlinarith [sq_nonneg (μ * P.1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by apply mul_nonneg <;> linarith)).mp hsq
/-! ### The support estimate -/

private theorem fst_deriv {f : ℝ → Spacetime} {f' : Spacetime} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt f f' S s) : HasDerivWithinAt (fun σ => (f σ).1) f'.1 S s :=
  (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt s h

private theorem snd_deriv {f : ℝ → Spacetime} {f' : Spacetime} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt f f' S s) : HasDerivWithinAt (fun σ => (f σ).2) f'.2 S s :=
  (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt s h

private theorem support_curve {g : Spacetime → Bil Spacetime} {γ P : ℝ → Spacetime}
    {ε δ m K K' M c t : ℝ} (hm : 0 < m) (hK : 0 < K) (hK' : 0 < K') (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 100) (hδ' : δ ≤ 1 / 8) (hg : MetricDecay g ε δ)
    (hM : M = 2 * (m + (K' + 1))) (hεM : 8 * ε * M ^ 2 ≤ m ^ 2)
    (hc : c = 1 - m ^ 2 / (4 * M ^ 2)) (hc0 : 0 < c) (hc1 : c < 1)
    (hεκ : 128 * M * (ε * ((1 - c) / (1 + K))⁻¹) ≤ 1)
    (hγ : IsCharacteristicOn m g γ P (Icc 0 t)) (ht : 0 ≤ t)
    (hX0 : ‖(γ 0).2‖ ≤ K) (hP0 : ‖(P 0).2‖ ≤ K') :
    ∀ s ∈ Icc 0 t, ‖(P s).2‖ ≤ K' + 1 ∧ ‖(γ s).2‖ ≤ K + c * s ∧ (P s).1 ≤ M := by
  have hMpos : 0 < M := by rw [hM]; positivity
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have hnear : ∀ s ∈ Icc 0 t, ‖g (γ s) - eta‖ ≤ ε := fun s hs =>
    hg.norm_sub_eta_le hε (by linarith) (by rw [hγ.time s hs]; exact hs.1)
  have hsp : ∀ s ∈ Icc 0 t, ‖(P s).2‖ ≤ K' + 1 → (P s).1 ≤ M ∧ ‖(P s).2‖ ≤ c * (P s).1 := by
    intro s hs hp
    rw [hc]
    exact speed_le hm hK' hε' (hnear s hs) hM hεM (hγ.shell s hs) (hγ.future s hs) hp
  -- position bound, assuming the momentum bound
  have hpos : ∀ s ∈ Icc 0 t, (∀ σ ∈ Icc 0 s, ‖(P σ).2‖ ≤ K' + 1) → ‖(γ s).2‖ ≤ K + c * s := by
    intro s hs hσ
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have h1 := mv_le (f := fun σ => (γ σ).2) (f' := fun σ => (((P σ).1)⁻¹ • P σ).2)
      (B := fun σ => c * σ) (B' := fun _ => c) hs.1
      (fun σ h => (snd_deriv (hγ.pregeodesic σ (hsub h)).1).mono hsub)
      (fun σ _ => by simpa using (hasDerivAt_id σ).const_mul c)
      (fun σ h => by
        have hf := hγ.future σ (hsub h)
        have h2 := (hsp σ (hsub h) (hσ σ h)).2
        rw [Prod.smul_snd, norm_smul, norm_inv, Real.norm_of_nonneg hf.le, inv_mul_le_iff₀ hf]
        linarith)
    have h3 := norm_le_norm_add_norm_sub' (γ s).2 (γ 0).2
    simp only [mul_zero, sub_zero] at h1
    linarith
  have hcont : ContinuousOn (fun s => ‖(P s).2‖) (Icc 0 t) := fun s hs =>
    (snd_deriv (hγ.pregeodesic s hs).2).continuousWithinAt.norm
  have hboot := bootstrap (R := K' + 1) hcont (by linarith) (fun s hs hσ => by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    set A := ε * ((1 - c) / (1 + K))⁻¹ with hA
    have hA0 : 0 ≤ A := mul_nonneg hε (inv_nonneg.mpr (div_nonneg (by linarith) (by linarith)))
    have h1 := mv_le (f := P) (f' := fun σ => ((P σ).1)⁻¹ • accel g (γ σ) (P σ))
      (B := fun σ => (32 * M * A) * (-2 * (1 + σ) ^ (-(1 / 2) : ℝ)))
      (B' := fun σ => (32 * M * A) * (1 + σ) ^ (-(3 / 2) : ℝ)) hs.1
      (fun σ h => (hγ.pregeodesic σ (hsub h)).2.mono hsub)
      (fun σ h => (hasDerivAt_neg_sqrt h.1).const_mul _)
      (fun σ h => by
        have hsσ := hsub h
        have hf := hγ.future σ hsσ
        have hE := (hsp σ hsσ (hσ σ h)).1
        have hz : 0 ≤ (γ σ).1 := by rw [hγ.time σ hsσ]; exact h.1
        have hz' := (hnear σ hsσ).trans hε'
        have hn := norm_le_of_causal hz' (by rw [hγ.shell σ hsσ]; nlinarith) hf.le
        have ha := norm_accel_le (hg.symm _ hz) hz' ((hg.smooth _ hz).differentiableAt (by simp))
          (P σ)
        have hd : ‖fderiv ℝ g (γ σ)‖ ≤ A * (1 + σ) ^ (-(3 / 2) : ℝ) := by
          have e : γ σ = (σ, (γ σ).2) := Prod.ext (hγ.time σ hsσ) rfl
          rw [e]
          exact dh_decay hg hε hδ' hK hc0 hc1 h.1
            (hpos σ hsσ fun τ hτ => hσ τ ⟨hτ.1, hτ.2.trans h.2⟩)
        set w := (1 + σ) ^ (-(3 / 2) : ℝ) with hw
        have hw0 : 0 ≤ w := Real.rpow_nonneg (by linarith [h.1]) _
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hf.le, inv_mul_le_iff₀ hf]
        calc _ ≤ _ := ha
          _ ≤ 8 * (A * w) * (2 * (P σ).1) ^ 2 := by gcongr
          _ = 32 * A * w * (P σ).1 * (P σ).1 := by ring
          _ ≤ 32 * A * w * (P σ).1 * M := by gcongr
          _ = _ := by ring)
    have h2 : 0 ≤ (1 + s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith [hs.1]) _
    have h3 : ‖P s - P 0‖ ≤ 1 / 2 := by
      refine h1.trans ?_
      simp only [add_zero, Real.one_rpow]
      have : 0 ≤ M * A * (1 + s) ^ (-(1 / 2) : ℝ) := by positivity
      nlinarith
    have h4 : ‖(P s).2 - (P 0).2‖ ≤ ‖P s - P 0‖ := norm_snd_le (P s - P 0)
    have h5 := norm_le_norm_add_norm_sub' (P s).2 (P 0).2
    linarith)
  intro s hs
  refine ⟨(hboot s hs).le, hpos s hs fun σ hσ => (hboot σ ⟨hσ.1, hσ.2.trans hs.2⟩).le, ?_⟩
  exact (hsp s hs (hboot s hs).le).1

/-! ### The normalised velocity and its acceleration -/

/-- `V' = accel(V) - accel(V)⁰ V` for the velocity `V = P / P⁰`. -/
private def vacc (g : Spacetime → Bil Spacetime) (z v : Spacetime) : Spacetime :=
  accel g z v - (accel g z v).1 • v

private theorem velocity_deriv {g : Spacetime → Bil Spacetime} {γ P : ℝ → Spacetime} {m : ℝ}
    {S : Set ℝ} (hγ : IsCharacteristicOn m g γ P S) {s : ℝ} (hs : s ∈ S) :
    HasDerivWithinAt γ (((P s).1)⁻¹ • P s) S s ∧
    HasDerivWithinAt (fun σ => ((P σ).1)⁻¹ • P σ) (vacc g (γ s) (((P s).1)⁻¹ • P s)) S s := by
  have hf := (hγ.future s hs).ne'
  obtain ⟨h1, h2⟩ := hγ.pregeodesic s hs
  refine ⟨h1, ?_⟩
  have h3 := ((fst_deriv h2).inv hf).smul h2
  convert h3 using 1
  rw [vacc, accel_smul]
  simp only [Prod.smul_fst, smul_smul, smul_eq_mul, Pi.inv_apply]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2 <;> field_simp

private theorem mvt_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Spacetime → E} {s ρ C : ℝ} {x x' : Space}
    (hd : ∀ y : Space, ‖y‖ ≤ ρ → DifferentiableAt ℝ G (s, y))
    (hb : ∀ y : Space, ‖y‖ ≤ ρ → ‖fderiv ℝ G (s, y)‖ ≤ C) (hx : ‖x‖ ≤ ρ) (hx' : ‖x'‖ ≤ ρ) :
    ‖G (s, x) - G (s, x')‖ ≤ C * ‖x - x'‖ := by
  have hconv : Convex ℝ (({s} : Set ℝ) ×ˢ Metric.closedBall (0 : Space) ρ) :=
    (convex_singleton s).prod (convex_closedBall 0 ρ)
  have mem : ∀ y : Space, ‖y‖ ≤ ρ →
      ((s, y) : Spacetime) ∈ ({s} : Set ℝ) ×ˢ Metric.closedBall (0 : Space) ρ := fun y hy =>
    ⟨rfl, by simpa using hy⟩
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G) (C := C)
    (x := (s, x')) (y := (s, x))
    (by
      rintro ⟨a, y⟩ ⟨ha, hy⟩
      obtain rfl : a = s := ha
      exact hd y (by simpa using hy))
    (by
      rintro ⟨a, y⟩ ⟨ha, hy⟩
      obtain rfl : a = s := ha
      exact hb y (by simpa using hy))
    (mem x' hx') (mem x hx)
  have e : ((s, x) : Spacetime) - (s, x') = (0, x - x') := by simp
  rw [e] at h
  simpa [Prod.norm_def] using h

/-- Lipschitz estimate for the coordinate acceleration in the support region. -/
private theorem vacc_sub_le {g : Spacetime → Bil Spacetime} {ε δ K c s a b : ℝ}
    {x x' : Space} {v v' : Spacetime}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100) (hδ' : δ ≤ 1 / 8) (hg : MetricDecay g ε δ) (hs : 0 ≤ s)
    (hx : ‖x‖ ≤ K + c * s) (hx' : ‖x'‖ ≤ K + c * s) (hv : ‖v‖ ≤ 2) (hv' : ‖v'‖ ≤ 2)
    (ha : ∀ y : Space, ‖y‖ ≤ K + c * s → ‖fderiv ℝ g (s, y)‖ ≤ a)
    (hb : ∀ y : Space, ‖y‖ ≤ K + c * s → ‖fderiv ℝ (fderiv ℝ g) (s, y)‖ ≤ b) :
    ‖vacc g (s, x) v - vacc g (s, x') v'‖
      ≤ (96 * b + 768 * a ^ 2) * ‖x - x'‖ + 128 * a * ‖v - v'‖ := by
  have hsm : ∀ y : Space, ContDiffAt ℝ 2 g (s, y) := fun y => hg.smooth (s, y) hs
  have hd1 : ∀ y : Space, DifferentiableAt ℝ g (s, y) := fun y =>
    (hsm y).differentiableAt (by simp)
  have hd2 : ∀ y : Space, DifferentiableAt ℝ (fderiv ℝ g) (s, y) := fun y =>
    ((hsm y).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have m1 := mvt_slice (G := g) (fun y _ => hd1 y) ha hx hx'
  have m2 := mvt_slice (G := fderiv ℝ g) (fun y _ => hd2 y) hb hx hx'
  have hnear : ∀ y : Space, ‖g (s, y) - eta‖ ≤ 1 / 100 := fun y =>
    (hg.norm_sub_eta_le (z := (s, y)) hε (by linarith) hs).trans hε'
  have hA := norm_accel_sub_le (hg.symm (s, x) hs) (hnear x) (hd1 x) (hg.symm (s, x') hs)
    (hnear x') (hd1 x') v v'
  have hA' := norm_accel_le (hg.symm (s, x') hs) (hnear x') (hd1 x') v'
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha x hx)
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb x hx)
  have hax := ha x' hx'
  set A := accel g (s, x) v
  set A' := accel g (s, x') v'
  set D := ‖x - x'‖ with hD
  set W := ‖v - v'‖ with hW
  have hD0 : 0 ≤ D := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have hA2 : ‖A - A'‖ ≤ 32 * b * D + 32 * a * W + 256 * a ^ 2 * D := by
    calc _ ≤ _ := hA
      _ ≤ 8 * (b * D * 2 ^ 2 + a * (2 + 2) * W + 8 * (a * D) * a * 2 ^ 2) := by gcongr
      _ = _ := by ring
  have hA3 : ‖A'‖ ≤ 32 * a := by
    calc _ ≤ _ := hA'
      _ ≤ 8 * a * 2 ^ 2 := by gcongr
      _ = _ := by ring
  have e : vacc g (s, x) v - vacc g (s, x') v'
      = (A - A') - (A - A').1 • v - A'.1 • (v - v') := by
    simp only [vacc, Prod.fst_sub, sub_smul, smul_sub]
    abel
  have f1 : ‖(A - A').1 • v‖ ≤ ‖A - A'‖ * 2 := by
    rw [norm_smul]; gcongr; exact norm_fst_le _
  have f2 : ‖A'.1 • (v - v')‖ ≤ 32 * a * W := by
    rw [norm_smul]; gcongr; exact (norm_fst_le _).trans hA3
  rw [e]
  have f3 := norm_sub_le ((A - A') - (A - A').1 • v) (A'.1 • (v - v'))
  have f4 := norm_sub_le (A - A') ((A - A').1 • v)
  nlinarith

/-! ### Velocity separation -/

private theorem separation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D W W₁ : ℝ → E} {t η : ℝ} (ht : 1 ≤ t) (hη : 0 ≤ η) (hη' : 24 * η ≤ 1)
    (hD : ∀ s ∈ Icc 0 t, HasDerivWithinAt D (W s) (Icc 0 t) s)
    (hW : ∀ s ∈ Icc 0 t, HasDerivWithinAt W (W₁ s) (Icc 0 t) s)
    (hb : ∀ s ∈ Icc 0 t, ‖W₁ s‖ ≤ η * ((1 + s) ^ (-(5 / 2) : ℝ) * ‖D s‖
      + (1 + s) ^ (-(3 / 2) : ℝ) * ‖W s‖)) (hDt : D t = 0) : t * ‖W t‖ ≤ 2 * ‖D 0‖ := by
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, by linarith⟩
  have htt : t ∈ Icc 0 t := ⟨by linarith, le_rfl⟩
  have cD : ContinuousOn (fun s => ‖D s‖) (Icc 0 t) := fun s hs =>
    (hD s hs).continuousWithinAt.norm
  have cW : ContinuousOn (fun s => (1 + s) * ‖W s‖) (Icc 0 t) := fun s hs =>
    (continuousWithinAt_const.add continuousWithinAt_id).mul (hW s hs).continuousWithinAt.norm
  obtain ⟨sN, hsN, hN⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0t⟩ cD
  obtain ⟨sQ, hsQ, hQ⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0t⟩ cW
  set N := ‖D sN‖ with hNdef
  set Q := (1 + sQ) * ‖W sQ‖ with hQdef
  have hN' : ∀ s ∈ Icc 0 t, ‖D s‖ ≤ N := fun s hs => hN hs
  have hQ' : ∀ s ∈ Icc 0 t, (1 + s) * ‖W s‖ ≤ Q := fun s hs => hQ hs
  have hN0 : 0 ≤ N := norm_nonneg _
  have hQ0 : 0 ≤ Q := mul_nonneg (by linarith [hsQ.1]) (norm_nonneg _)
  set w := W t with hw
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have hηS : 0 ≤ η * (N + Q) := by positivity
  have hb1 : ∀ s ∈ Icc 0 t, ‖W₁ s‖ ≤ η * (N + Q) * (1 + s) ^ (-(5 / 2) : ℝ) := by
    intro s hs
    have h1 : (0 : ℝ) < 1 + s := by linarith [hs.1]
    have e : (1 + s) ^ (-(3 / 2) : ℝ) = (1 + s) ^ (-(5 / 2) : ℝ) * (1 + s) := by
      rw [← Real.rpow_add_one h1.ne']; norm_num
    have h2 := hb s hs
    rw [e] at h2
    have h3 : (0 : ℝ) ≤ (1 + s) ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg h1.le _
    calc _ ≤ _ := h2
      _ = η * (1 + s) ^ (-(5 / 2) : ℝ) * (‖D s‖ + (1 + s) * ‖W s‖) := by ring
      _ ≤ η * (1 + s) ^ (-(5 / 2) : ℝ) * (N + Q) := by
          gcongr
          · exact hN' s hs
          · exact hQ' s hs
      _ = _ := by ring
  have hb2 : ∀ s ∈ Icc 0 t, ‖W₁ s‖ ≤ η * (N + Q) * ((1 + s) ^ 2)⁻¹ := by
    intro s hs
    refine (hb1 s hs).trans ?_
    have h1 : (1 : ℝ) ≤ 1 + s := by linarith [hs.1]
    gcongr
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  -- the velocity difference
  have s1 : ∀ s ∈ Icc 0 t, (1 + s) * ‖w - W s‖ ≤ η * (N + Q) := by
    intro s hs
    have hsub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.1
    have h := mv_le (B := fun σ => η * (N + Q) * -(1 + σ)⁻¹) hs.2
      (fun σ h => (hW σ (hsub h)).mono hsub)
      (fun σ h => (hasDerivAt_neg_inv (hsub h).1).const_mul (η * (N + Q)))
      (fun σ h => hb2 σ (hsub h))
    have h1 : (0 : ℝ) < 1 + s := by linarith [hs.1]
    have h2 : (0 : ℝ) ≤ (1 + t)⁻¹ := by positivity
    have h3 : ‖w - W s‖ ≤ η * (N + Q) * (1 + s)⁻¹ := by
      refine h.trans ?_
      nlinarith
    calc _ ≤ (1 + s) * (η * (N + Q) * (1 + s)⁻¹) := by gcongr
      _ = _ := by field_simp
  -- the position difference
  have s2 : ∀ s ∈ Icc 0 t, ‖(D t - t • w) - (D s - s • W s)‖ ≤ 2 * (η * (N + Q)) := by
    intro s hs
    have hsub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.1
    have h := mv_le (f := fun σ => D σ - σ • W σ) (f' := fun σ => -(σ • W₁ σ))
      (B := fun σ => η * (N + Q) * (-2 * (1 + σ) ^ (-(1 / 2) : ℝ))) hs.2
      (fun σ h => by
        have h1 := ((hD σ (hsub h)).sub ((hasDerivWithinAt_id σ _).smul (hW σ (hsub h)))).mono hsub
        have h2 : HasDerivWithinAt (fun σ => D σ - σ • W σ)
          (W σ - (σ • W₁ σ + (1 : ℝ) • W σ)) (Icc s t) σ := h1
        convert h2 using 1
        module)
      (fun σ h => (hasDerivAt_neg_sqrt (hsub h).1).const_mul (η * (N + Q)))
      (fun σ h => by
        have hσ := (hsub h).1
        have h1 : (0 : ℝ) < 1 + σ := by linarith
        have e : (1 + σ) ^ (-(3 / 2) : ℝ) = (1 + σ) ^ (-(5 / 2) : ℝ) * (1 + σ) := by
          rw [← Real.rpow_add_one h1.ne']; norm_num
        have h3 : (0 : ℝ) ≤ (1 + σ) ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg h1.le _
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hσ, e]
        calc _ ≤ (1 + σ) * (η * (N + Q) * (1 + σ) ^ (-(5 / 2) : ℝ)) := by
              gcongr
              · linarith
              · exact hb1 σ (hsub h)
          _ = _ := by ring)
    refine h.trans ?_
    have h1 : (1 + s) ^ (-(1 / 2) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hs.1]) (by norm_num)
    have h2 : 0 ≤ (1 + t) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have s3 : N ≤ t * ‖w‖ + 3 * (η * (N + Q)) := by
    have h1 := s1 sN hsN
    have h2 := s2 sN hsN
    have h0 := hsN.1
    have h0' := hsN.2
    have e : D sN = -(sN • (w - W sN)) - (t - sN) • w
        - ((D t - t • w) - (D sN - sN • W sN)) := by
      rw [hDt]; module
    have e1 : ‖sN • (w - W sN)‖ ≤ η * (N + Q) := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      nlinarith [norm_nonneg (w - W sN)]
    have e2 : ‖(t - sN) • w‖ ≤ t * ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      gcongr; linarith
    have e3 := norm_sub_le (-(sN • (w - W sN)) - (t - sN) • w)
      ((D t - t • w) - (D sN - sN • W sN))
    have e4 := norm_sub_le (-(sN • (w - W sN))) ((t - sN) • w)
    rw [← e] at e3
    rw [norm_neg] at e4
    linarith
  have s4 : Q ≤ (1 + t) * ‖w‖ + η * (N + Q) := by
    have h1 := s1 sQ hsQ
    have h2 := norm_le_norm_add_norm_sub w (W sQ)
    have h3 : (0 : ℝ) ≤ 1 + sQ := by linarith [hsQ.1]
    calc Q ≤ (1 + sQ) * (‖w‖ + ‖w - W sQ‖) := by rw [hQdef]; gcongr
      _ = (1 + sQ) * ‖w‖ + (1 + sQ) * ‖w - W sQ‖ := by ring
      _ ≤ _ := by gcongr; exact hsQ.2
  have s5 : N + Q ≤ 6 * (t * ‖w‖) := by
    have h1 : η * (N + Q) ≤ 1 / 24 * (N + Q) := by gcongr; linarith
    nlinarith
  have s6 : t * ‖w‖ ≤ ‖D 0‖ + 2 * (η * (N + Q)) := by
    have h1 := s2 0 h0t
    have e : t • w = -(D 0) - ((D t - t • w) - (D 0 - (0 : ℝ) • W 0)) := by
      rw [hDt]; module
    have h2 := norm_sub_le (-(D 0)) ((D t - t • w) - (D 0 - (0 : ℝ) • W 0))
    rw [← e, norm_smul, Real.norm_of_nonneg (by linarith), norm_neg] at h2
    linarith
  have s7 : η * (N + Q) ≤ 1 / 24 * (6 * (t * ‖w‖)) := by gcongr; linarith
  linarith

/-! ### Momentum from velocity -/

private theorem momentum_sub_le {g : Spacetime → Bil Spacetime} {z P P' : Spacetime} {m M : ℝ}
    (hm : 0 < m) (hz : ‖g z - eta‖ ≤ 1 / 100) (hP : g z P P = -m ^ 2) (hP' : g z P' P' = -m ^ 2)
    (h0 : 0 < P.1) (h0' : 0 < P'.1) (hM : P.1 ≤ M) (hM' : P'.1 ≤ M) :
    ‖P - P'‖ ≤ (M + 24 * M ^ 4 / m ^ 3) * ‖(P.1)⁻¹ • P - (P'.1)⁻¹ • P'‖ := by
  have hn := norm_le_of_causal hz (by rw [hP]; nlinarith) h0.le
  have hn' := norm_le_of_causal hz (by rw [hP']; nlinarith) h0'.le
  have hmE := mass_le_of_shell hm.le hz hP h0.le
  have hmE' := mass_le_of_shell hm.le hz hP' h0'.le
  set E := P.1
  set E' := P'.1
  set V := E⁻¹ • P with hV
  set V' := E'⁻¹ • P' with hV'
  have eP : P = E • V := by rw [hV, smul_inv_smul₀ h0.ne']
  have eP' : P' = E' • V' := by rw [hV', smul_inv_smul₀ h0'.ne']
  have nV : ‖V‖ ≤ 2 := by
    rw [hV, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0]; linarith
  have nV' : ‖V'‖ ≤ 2 := by
    rw [hV', norm_smul, norm_inv, Real.norm_of_nonneg h0'.le, inv_mul_le_iff₀ h0']; linarith
  set w := V - V' with hw
  have q1 : E ^ 2 * g z V V = -m ^ 2 := by
    rw [← hP]; conv_rhs => rw [eP]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have q2 : E' ^ 2 * g z V' V' = -m ^ 2 := by
    rw [← hP']; conv_rhs => rw [eP']
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  have q3 : g z V V - g z V' V' = g z w V + g z V' w := by
    simp only [hw, map_sub, sub_apply]; ring
  have q4 : |g z V V - g z V' V'| ≤ 12 * ‖w‖ := by
    rw [q3]
    have a1 := abs_g_le hz w V
    have a2 := abs_g_le hz V' w
    have hw0 := norm_nonneg w
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have q5 : m ^ 2 * ((E - E') * (E + E')) = E ^ 2 * E' ^ 2 * (g z V V - g z V' V') := by
    linear_combination (-E' ^ 2) * q1 + E ^ 2 * q2
  have q6 : m ^ 2 * (|E - E'| * (E + E')) ≤ M ^ 4 * (12 * ‖w‖) := by
    have e : m ^ 2 * (|E - E'| * (E + E')) = |m ^ 2 * ((E - E') * (E + E'))| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < m ^ 2),
        abs_of_pos (by positivity : 0 < E + E')]
    rw [e, q5, abs_mul, abs_of_pos (by positivity : 0 < E ^ 2 * E' ^ 2)]
    have h1 : E ^ 2 * E' ^ 2 ≤ M ^ 2 * M ^ 2 := by gcongr
    calc _ ≤ (M ^ 2 * M ^ 2) * (12 * ‖w‖) := by gcongr
      _ = _ := by ring
  have q7 : |E - E'| ≤ 12 * M ^ 4 / m ^ 3 * ‖w‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h1 : m ^ 2 * (|E - E'| * m) ≤ m ^ 2 * (|E - E'| * (E + E')) := by
      gcongr; linarith
    nlinarith
  have e : P - P' = E • w + (E - E') • V' := by
    rw [eP, eP', hw]
    module
  have hw0 := norm_nonneg w
  have hMpos : 0 < M := h0.trans_le hM
  rw [e]
  calc _ ≤ ‖E • w‖ + ‖(E - E') • V'‖ := norm_add_le _ _
    _ = E * ‖w‖ + |E - E'| * ‖V'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le, Real.norm_eq_abs]
    _ ≤ M * ‖w‖ + (12 * M ^ 4 / m ^ 3 * ‖w‖) * 2 := by gcongr
    _ = _ := by ring

/-! ### Two characteristics through the same point -/

private theorem two_points {g : Spacetime → Bil Spacetime} {γ P γ' P' : ℝ → Spacetime}
    {ε δ m K c M t κ : ℝ} (hm : 0 < m) (hK : 0 < K) (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 100) (hδ' : δ ≤ 1 / 8) (hg : MetricDecay g ε δ)
    (hc0 : 0 < c) (hc1 : c < 1) (hκ : κ = ((1 - c) / (1 + K))⁻¹)
    (hεκ : 24 * (1000 * (ε * κ ^ 2)) ≤ 1) (ht : 1 ≤ t)
    (hγ : IsCharacteristicOn m g γ P (Icc 0 t)) (hγ' : IsCharacteristicOn m g γ' P' (Icc 0 t))
    (hX0 : ‖(γ 0).2‖ ≤ K) (hX0' : ‖(γ' 0).2‖ ≤ K) (hγt : γ t = γ' t)
    (hS : ∀ s ∈ Icc 0 t, ‖(γ s).2‖ ≤ K + c * s ∧ (P s).1 ≤ M)
    (hS' : ∀ s ∈ Icc 0 t, ‖(γ' s).2‖ ≤ K + c * s ∧ (P' s).1 ≤ M) :
    ‖P t - P' t‖ ≤ (M + 24 * M ^ 4 / m ^ 3) * (4 * K / t) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht0.le⟩
  have htt : t ∈ Icc 0 t := ⟨ht0.le, le_rfl⟩
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    have h1 : 0 < (1 - c) / (1 + K) := div_pos (by linarith) (by linarith)
    refine (one_le_inv₀ h1).mpr ?_
    rw [div_le_one (by linarith)]; linarith
  have vel : ∀ {γ P : ℝ → Spacetime}, IsCharacteristicOn m g γ P (Icc 0 t) → ∀ s ∈ Icc 0 t,
      ‖((P s).1)⁻¹ • P s‖ ≤ 2 := by
    intro γ P hγ s hs
    have hz : 0 ≤ (γ s).1 := by rw [hγ.time s hs]; exact hs.1
    have hf := hγ.future s hs
    have hn := norm_le_of_causal ((hg.norm_sub_eta_le hε (by linarith) hz).trans hε')
      (by rw [hγ.shell s hs]; nlinarith) hf.le
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hf.le, inv_mul_le_iff₀ hf]; linarith
  have key := separation (D := fun s => γ s - γ' s)
    (W := fun s => ((P s).1)⁻¹ • P s - ((P' s).1)⁻¹ • P' s)
    (W₁ := fun s => vacc g (γ s) (((P s).1)⁻¹ • P s) - vacc g (γ' s) (((P' s).1)⁻¹ • P' s))
    (t := t) (η := 1000 * (ε * κ ^ 2)) ht (by positivity) hεκ
    (fun s hs => (velocity_deriv hγ hs).1.sub (velocity_deriv hγ' hs).1)
    (fun s hs => (velocity_deriv hγ hs).2.sub (velocity_deriv hγ' hs).2)
    (fun s hs => by
      have e : γ s = (s, (γ s).2) := Prod.ext (hγ.time s hs) rfl
      have e' : γ' s = (s, (γ' s).2) := Prod.ext (hγ'.time s hs) rfl
      have h1 := vacc_sub_le hε hε' hδ' hg hs.1 (hS s hs).1 (hS' s hs).1 (vel hγ s hs)
        (vel hγ' s hs)
        (fun y hy => dh_decay hg hε hδ' hK hc0 hc1 hs.1 hy)
        (fun y hy => ddh_decay hg hε hδ' hK hc0 hc1 hs.1 hy)
      rw [← e, ← e', ← hκ] at h1
      refine h1.trans ?_
      have hu : (0 : ℝ) < 1 + s := by linarith [hs.1]
      have hx : ‖(γ s).2 - (γ' s).2‖ ≤ ‖γ s - γ' s‖ := norm_snd_le (γ s - γ' s)
      have hsq : ((1 + s) ^ (-(3 / 2) : ℝ)) ^ 2 ≤ (1 + s) ^ (-(5 / 2) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.1]) (by norm_num)
      have h3 : (0 : ℝ) ≤ (1 + s) ^ (-(3 / 2) : ℝ) := Real.rpow_nonneg hu.le _
      have h5 : (0 : ℝ) ≤ (1 + s) ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hu.le _
      set a := (1 + s) ^ (-(3 / 2) : ℝ)
      set b := (1 + s) ^ (-(5 / 2) : ℝ)
      have c1 : 96 * (ε * κ ^ 2 * b) + 768 * (ε * κ * a) ^ 2 ≤ 1000 * (ε * κ ^ 2) * b := by
        have : (ε * κ * a) ^ 2 ≤ 1 / 100 * (ε * κ ^ 2 * b) := by
          calc _ = ε * (ε * κ ^ 2 * a ^ 2) := by ring
            _ ≤ 1 / 100 * (ε * κ ^ 2 * b) := by gcongr
        have h6 : 0 ≤ ε * κ ^ 2 * b := by positivity
        linarith
      have c2 : 128 * (ε * κ * a) ≤ 1000 * (ε * κ ^ 2) * a := by
        have h6 : ε * κ * a ≤ ε * κ ^ 2 * a := by
          gcongr
          exact le_self_pow₀ hκ1 (by norm_num)
        have h7 : 0 ≤ ε * κ ^ 2 * a := by positivity
        linarith
      calc _ ≤ 1000 * (ε * κ ^ 2) * b * ‖γ s - γ' s‖
            + 1000 * (ε * κ ^ 2) * a * ‖((P s).1)⁻¹ • P s - ((P' s).1)⁻¹ • P' s‖ := by gcongr
        _ = _ := by ring)
    (by simp [hγt])
  have hD0 : ‖γ 0 - γ' 0‖ ≤ 2 * K := by
    have e1 : (γ 0 - γ' 0).1 = 0 := by
      rw [Prod.fst_sub, hγ.time 0 h0t, hγ'.time 0 h0t, sub_zero]
    have e2 : ‖(γ 0 - γ' 0).2‖ ≤ 2 * K := by
      rw [Prod.snd_sub]
      refine (norm_sub_le _ _).trans ?_
      linarith
    rw [Prod.norm_def, e1, norm_zero]
    exact max_le (by linarith) e2
  have hz : 0 ≤ (γ t).1 := by rw [hγ.time t htt]; exact ht0.le
  have h1 := momentum_sub_le hm ((hg.norm_sub_eta_le hε (by linarith) hz).trans hε')
    (hγ.shell t htt) (by rw [hγt]; exact hγ'.shell t htt) (hγ.future t htt) (hγ'.future t htt)
    (hS t htt).2 (hS' t htt).2
  refine h1.trans ?_
  have hM : 0 < M := (hγ.future t htt).trans_le (hS t htt).2
  gcongr
  rw [le_div_iff₀ ht0]
  linarith

/-! ### The integral bound -/

private theorem norm_stBasis_le (μ : Fin 4) : ‖stBasis μ‖ ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [stBasis, Prod.norm_def]
  · simp [stBasis, Prod.norm_def, spaceBasis]

private theorem integrand_le {g : Spacetime → Bil Spacetime} {z P : Spacetime} {m M φ F₀ : ℝ}
    (hm : 0 < m) (hz : ‖g z - eta‖ ≤ 1 / 100) (hP : g z P P = -m ^ 2) (h0 : 0 < P.1)
    (hM : P.1 ≤ M) (hφ : |φ| ≤ F₀) (μ ν : Fin 4) :
    |φ * g z P (stBasis μ) * g z P (stBasis ν)
        * (√|(Coord.gDown stBasis g z).det| / (-(g z P dt)))|
      ≤ F₀ * (6 * M) * (6 * M) * (10 * (4 / m)) := by
  have hneg : g z P P ≤ 0 := by rw [hP]; nlinarith
  have hn := norm_le_of_causal hz hneg h0.le
  have hmE := mass_le_of_shell hm.le hz hP h0.le
  have hE := le_neg_dt_of_causal hz hneg h0.le
  have hM0 : 0 < M := h0.trans_le hM
  have hF : 0 ≤ F₀ := (abs_nonneg _).trans hφ
  have hb : ∀ μ, |g z P (stBasis μ)| ≤ 6 * M := by
    intro μ
    have h1 := abs_g_le hz P (stBasis μ)
    have h2 := norm_stBasis_le μ
    calc _ ≤ _ := h1
      _ ≤ 3 * (2 * M) * 1 := by gcongr; linarith
      _ = _ := by ring
  have hs : √|(Coord.gDown stBasis g z).det| ≤ 10 := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (abs_det_gDown_le hz)
  have hE' : m / 4 ≤ -(g z P dt) := by linarith
  have hE0 : 0 < -(g z P dt) := lt_of_lt_of_le (by positivity) hE'
  have hq : |√|(Coord.gDown stBasis g z).det| / (-(g z P dt))| ≤ 10 * (4 / m) := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hE0, div_eq_mul_inv]
    have : (-(g z P dt))⁻¹ ≤ 4 / m := by
      rw [inv_le_comm₀ hE0 (by positivity), inv_div]; exact hE'
    gcongr
  rw [abs_mul, abs_mul, abs_mul]
  gcongr
  · exact hb μ
  · exact hb ν

private theorem integral_bound {φ : Space → ℝ} {B R : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : ∀ p, φ p ≠ 0 → |φ p| ≤ B) (hd : ∀ p q, φ p ≠ 0 → φ q ≠ 0 → ‖p - q‖ ≤ R) :
    |∫ p, φ p| ≤ B * (R ^ 3 * volume.real (Metric.ball (0 : Space) 1)) := by
  by_cases hφ : ∃ q, φ q ≠ 0
  · obtain ⟨q, hq⟩ := hφ
    have h1 : ∫ p in Metric.closedBall q R, φ p = ∫ p, φ p := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
      by_contra hne
      exact hp (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd p q hne hq)
    rw [← h1, ← Real.norm_eq_abs]
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := φ)
      (s := Metric.closedBall q R) (C := B) measure_closedBall_lt_top (fun p _ => by
        by_cases hp : φ p = 0
        · rw [hp]; simpa using hB
        · exact h p hp)
    refine h2.trans (le_of_eq ?_)
    rw [Measure.addHaar_real_closedBall volume q hR]
    simp
  · push Not at hφ
    simp only [hφ, integral_zero, abs_zero]
    positivity

/-- **Massive particles.** On a background with the decay rates `MetricDecay` of small size, a
solution of the massive Vlasov equation with compactly supported data keeps bounded momentum
support, is supported away from the wave zone in `|x| ≤ K + c t` with `c < 1`, and its
energy-momentum tensor decays like `t⁻³`. -/
theorem massive_dispersal {m K K' δ : ℝ} (hm : 0 < m) (hK : 0 < K) (hK' : 0 < K') (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 1 / 8) :
    ∃ ε₀ C c : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (ε F₀ : ℝ),
        0 ≤ ε → ε ≤ ε₀ → MetricDecay g ε δ → IsVlasovSolution m g f →
        (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
        (∀ (t : ℝ) (x p : Space), 0 ≤ t → f (t, x) p ≠ 0 → ‖x‖ ≤ K + c * t ∧ ‖p‖ ≤ K' + 1) ∧
        ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
          |energyMomentum m g f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ (-3 : ℝ) := by
  obtain ⟨ε₁, hε₁, hε₁', hchar⟩ := exists_characteristic
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (m + (K' + 1)) := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; positivity
  have hmM : m ≤ M := by rw [hM]; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = 1 - m ^ 2 / (4 * M ^ 2) := ⟨_, rfl⟩
  have hc1 : c < 1 := by
    have : 0 < m ^ 2 / (4 * M ^ 2) := by positivity
    linarith
  have hc0 : 0 < c := by
    have : m ^ 2 / (4 * M ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ((1 - c) / (1 + K))⁻¹ := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by
    rw [hκ]; exact inv_pos.mpr (div_pos (by linarith) (by linarith))
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = M + 24 * M ^ 4 / m ^ 3 := ⟨_, rfl⟩
  have hC₂0 : 0 < C₂ := by rw [hC₂]; positivity
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = 8 * K * C₂ + 4 * (K' + 1) := ⟨_, rfl⟩
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  set v₀ := volume.real (Metric.ball (0 : Space) 1)
  have hv₀ : 0 ≤ v₀ := measureReal_nonneg
  refine ⟨min ε₁ (min (m ^ 2 / (8 * M ^ 2)) (min (1 / (128 * M * κ)) (1 / (24000 * κ ^ 2)))),
    (6 * M) * (6 * M) * (10 * (4 / m)) * (C₃ ^ 3 * v₀) + 1, c, by positivity, by positivity,
    hc0, hc1, ?_⟩
  intro g f ε F₀ hε hεle hg hf hsupp hF
  simp only [le_min_iff] at hεle
  obtain ⟨he1, he2, he3, he4⟩ := hεle
  have hε' : ε ≤ 1 / 100 := he1.trans hε₁'
  have he2' : 8 * ε * M ^ 2 ≤ m ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at he2; linarith
  have he3' : 128 * M * (ε * κ) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at he3; linarith
  have he4' : 24 * (1000 * (ε * κ ^ 2)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at he4; linarith
  have hF0 : 0 ≤ F₀ := (abs_nonneg _).trans (hF 0 0)
  -- the characteristic through a point of the support
  have main : ∀ (t : ℝ) (x p : Space), 0 ≤ t → f (t, x) p ≠ 0 →
      ∃ γ P : ℝ → Spacetime, IsCharacteristicOn m g γ P (Icc 0 t) ∧ γ t = (t, x) ∧
        P t = mom m g (t, x) p ∧ ‖(γ 0).2‖ ≤ K ∧ |f (t, x) p| ≤ F₀ ∧
        ∀ s ∈ Icc 0 t, ‖(P s).2‖ ≤ K' + 1 ∧ ‖(γ s).2‖ ≤ K + c * s ∧ (P s).1 ≤ M := by
    intro t x p ht hp
    obtain ⟨γ, P, hγ, hγt, hPt⟩ := hchar m g ε δ hm.le hε he1 hδ hδ' hg t x p ht (Or.inl hm)
    have hv := vlasov_const hm.le hε hε' (by linarith) hg hf ht hγ (s := t) ⟨ht, le_rfl⟩
    have hP2 : (P t).2 = p := by rw [hPt]; rfl
    have e0 : γ 0 = (0, (γ 0).2) := Prod.ext (hγ.time 0 ⟨le_rfl, ht⟩) rfl
    rw [hγt, hP2, e0] at hv
    obtain ⟨hX, hP⟩ := hsupp (γ 0).2 (P 0).2 (by rw [← hv]; exact hp)
    refine ⟨γ, P, hγ, hγt, hPt, hX, by rw [hv]; exact hF _ _, ?_⟩
    exact support_curve hm hK hK' hε hε' hδ' hg hM he2' hc hc0 hc1 (by rw [← hκ]; exact he3')
      hγ ht hX hP
  refine ⟨?_, ?_⟩
  · intro t x p ht hp
    obtain ⟨γ, P, -, hγt, hPt, -, -, hS⟩ := main t x p ht hp
    have h := hS t ⟨ht, le_rfl⟩
    rw [hγt, hPt] at h
    exact ⟨h.2.1, h.1⟩
  · intro t x ht μ ν
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have hz : ‖g (t, x) - eta‖ ≤ 1 / 100 :=
      (hg.norm_sub_eta_le (z := (t, x)) hε (by linarith) ht).trans hε'
    have hdiam : ∀ p q, f (t, x) p ≠ 0 → f (t, x) q ≠ 0 → ‖p - q‖ ≤ C₃ / (1 + t) := by
      intro p q hp hq
      obtain ⟨γ, P, hγ, hγt, hPt, hX, -, hS⟩ := main t x p ht hp
      obtain ⟨γ', P', hγ', hγt', hPt', hX', -, hS'⟩ := main t x q ht hq
      rw [le_div_iff₀ h1t]
      rcases le_total 1 t with h1 | h1
      · have h2 := two_points hm hK hε hε' hδ' hg hc0 hc1 hκ he4' h1 hγ hγ' hX hX'
          (hγt.trans hγt'.symm) (fun s hs => (hS s hs).2) (fun s hs => (hS' s hs).2)
        have h3 : ‖p - q‖ ≤ ‖P t - P' t‖ := by
          rw [hPt, hPt']; exact norm_snd_le (mom m g (t, x) p - mom m g (t, x) q)
        have ht0 : 0 < t := by linarith
        have h4 : ‖p - q‖ ≤ C₂ * (4 * K / t) := by rw [hC₂]; exact h3.trans h2
        calc _ ≤ C₂ * (4 * K / t) * (2 * t) := by gcongr; linarith
          _ = 8 * K * C₂ := by field_simp; ring
          _ ≤ C₃ := by rw [hC₃]; linarith
      · have h2 := (hS t ⟨ht, le_rfl⟩).1
        have h3 := (hS' t ⟨ht, le_rfl⟩).1
        rw [hPt] at h2
        rw [hPt'] at h3
        have h4 : ‖p - q‖ ≤ 2 * (K' + 1) := (norm_sub_le p q).trans (by
          change ‖p‖ ≤ _ at h2
          change ‖q‖ ≤ _ at h3
          linarith)
        calc _ ≤ 2 * (K' + 1) * 2 := by gcongr; linarith
          _ ≤ C₃ := by rw [hC₃]; nlinarith [mul_pos hK hC₂0]
    have hbound := integral_bound (φ := fun p => f (t, x) p
        * g (t, x) (mom m g (t, x) p) (stBasis μ) * g (t, x) (mom m g (t, x) p) (stBasis ν)
        * (√|(Coord.gDown stBasis g (t, x)).det| / (-(g (t, x) (mom m g (t, x) p) dt))))
      (B := F₀ * (6 * M) * (6 * M) * (10 * (4 / m))) (R := C₃ / (1 + t)) (by positivity)
      (by positivity)
      (fun p hp => by
        have hp' : f (t, x) p ≠ 0 := fun h => hp (by simp only [h, zero_mul])
        obtain ⟨γ, P, hγ, hγt, hPt, hX, hfF, hS⟩ := main t x p ht hp'
        have hst := mom_spec hm.le (hg.symm (t, x) ht) hz p (Or.inl hm)
        have hE := (hS t ⟨ht, le_rfl⟩).2.2
        rw [hPt] at hE
        exact integrand_le hm hz hst.1 hst.2 hE hfF μ ν)
      (fun p q hp hq => hdiam p q (fun h => hp (by simp only [h, zero_mul]))
        (fun h => hq (by simp only [h, zero_mul])))
    have e : (1 + t) ^ (-3 : ℝ) = ((1 + t) ^ 3)⁻¹ := by
      rw [Real.rpow_neg h1t.le]; norm_cast
    rw [e]
    calc _ ≤ _ := hbound
      _ = ((6 * M) * (6 * M) * (10 * (4 / m)) * (C₃ ^ 3 * v₀)) * F₀ * ((1 + t) ^ 3)⁻¹ := by
          rw [div_pow]; ring
      _ ≤ _ := by gcongr; linarith

end EinsteinVlasov
