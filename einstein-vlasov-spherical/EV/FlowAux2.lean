/- Auxiliary lemmas for `EV.Flow`: continuous and differentiable dependence on parameters. -/
import EV.FlowAux

open MeasureTheory Set Filter Topology Real

noncomputable section
namespace EV
namespace FlowAux
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- tube lemma in metric form -/
theorem unif_near {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    (A : ℝ → X → F) (hA : Continuous fun p : ℝ × X => A p.1 p.2) (q0 : X) {J : Set ℝ}
    (hJ : IsCompact J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 q0, ∀ s ∈ J, ‖A s q - A s q0‖ < ε := by
  apply hJ.eventually_forall_of_forall_eventually
  intro s _
  have h1 : Continuous fun p : X × ℝ => ‖A p.2 p.1 - A p.2 q0‖ :=
    ((hA.comp (continuous_snd.prodMk continuous_fst)).sub
      (hA.comp (continuous_snd.prodMk continuous_const))).norm
  have h2 := h1.tendsto (q0, s)
  simp only [sub_self, norm_zero] at h2
  exact h2.eventually (gt_mem_nhds hε)

theorem abs_sub_le_of_uIcc {t s σ : ℝ} (h : σ ∈ uIcc t s) : |σ - t| ≤ |s - t| :=
  abs_sub_left_of_mem_uIcc h

/-- Joint continuity of solutions in `(s, t, y)`; `t` is the initial time, `y` a parameter. -/
theorem param_cont {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : ℝ → ℝ → Y → F) (g : ℝ → ℝ × Y → F → F) (i : Y → F) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ s q u v, ‖g s q u - g s q v‖ ≤ L * ‖u - v‖)
    (hx : ∀ s t y, HasDerivAt (fun s => x s t y) (g s (t, y) (x s t y)) s)
    (hg : Continuous fun p : (ℝ × ℝ × Y) × F => g p.1.1 p.1.2 p.2)
    (hi : Continuous i) (h0 : ∀ t y, x t t y = i y) :
    Continuous fun q : ℝ × ℝ × Y => x q.1 q.2.1 q.2.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s0, t0, y0⟩
  -- step 1: continuity of `(t,y) ↦ x t0 t y` at `(t0,y0)`
  have step1 : Tendsto (fun q : ℝ × Y => ‖x t0 q.1 q.2 - x t0 t0 y0‖) (𝓝 (t0, y0)) (𝓝 0) := by
    set c := x t0 t0 y0 with hc
    set B := ‖g t0 (t0, y0) c‖ + 1 with hB
    have hB0 : 0 ≤ B := by positivity
    have e1 : ∀ᶠ p : ℝ × ℝ × Y in 𝓝 (t0, t0, y0), ‖g p.1 p.2 c‖ < B := by
      have : Continuous fun p : ℝ × ℝ × Y => ‖g p.1 p.2 c‖ :=
        (hg.comp (continuous_id.prodMk continuous_const)).norm
      exact (this.tendsto (t0, t0, y0)).eventually (gt_mem_nhds (by simp [hB]))
    rw [nhds_prod_eq] at e1
    obtain ⟨u, hu, v, hv, huv⟩ := Filter.eventually_prod_iff.1 e1
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hu
    have e2 : ∀ᶠ q : ℝ × Y in 𝓝 (t0, y0),
        ‖x t0 q.1 q.2 - c‖ ≤ (‖i q.2 - c‖ + B * |t0 - q.1|) * exp (L * |t0 - q.1|) := by
      have e3 : ∀ᶠ q : ℝ × Y in 𝓝 (t0, y0), |q.1 - t0| < r := by
        have : Continuous fun q : ℝ × Y => |q.1 - t0| := by fun_prop
        exact (this.tendsto (t0, y0)).eventually (gt_mem_nhds (by simpa using hr))
      filter_upwards [e3, hv] with q hq hvq
      have := gron (γ := fun σ => x σ q.1 q.2 - c) (γ' := fun σ => g σ (q.1, q.2) (x σ q.1 q.2))
        (t := q.1) (s := t0) hL0 hB0 (fun σ _ => (hx σ q.1 q.2).sub_const c) ?_
      · simpa [h0] using this
      · intro σ hσ
        have h1 : |σ - t0| < r := by
          rw [uIcc_comm] at hσ
          exact (abs_sub_le_of_uIcc hσ).trans_lt hq
        have h2 : ‖g σ (q.1, q.2) c‖ < B := huv (hball (by rwa [Real.dist_eq])) hvq
        have h3 := hL σ (q.1, q.2) (x σ q.1 q.2) c
        have h4 := norm_add_le (g σ (q.1, q.2) (x σ q.1 q.2) - g σ (q.1, q.2) c)
          (g σ (q.1, q.2) c)
        rw [sub_add_cancel] at h4
        linarith
    have e4 : Tendsto (fun q : ℝ × Y =>
        (‖i q.2 - c‖ + B * |t0 - q.1|) * exp (L * |t0 - q.1|)) (𝓝 (t0, y0)) (𝓝 0) := by
      have : Continuous fun q : ℝ × Y =>
        (‖i q.2 - c‖ + B * |t0 - q.1|) * exp (L * |t0 - q.1|) := by fun_prop
      have h := this.tendsto (t0, y0)
      simpa [hc, h0] using h
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) e2 e4
  -- step 2: propagation from `t0` to `s` near `s0`
  set R := |s0 - t0| + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have step2 : Tendsto (fun q : ℝ × ℝ × Y => x q.1 q.2.1 q.2.2 - x q.1 t0 y0)
      (𝓝 (s0, t0, y0)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η := ε / ((1 + R) * exp (L * R)) with hη
    have hη0 : 0 < η := by positivity
    have hA : Continuous fun p : ℝ × ℝ × Y => g p.1 p.2 (x p.1 t0 y0) := by
      have h1 : Continuous fun s => x s t0 y0 :=
        continuous_iff_continuousAt.2 fun s => (hx s t0 y0).continuousAt
      exact hg.comp (continuous_id.prodMk (h1.comp continuous_fst))
    have e1 := unif_near (fun s q => g s q (x s t0 y0)) hA (t0, y0)
      (isCompact_Icc (a := t0 - R) (b := t0 + R)) hη0
    have e2 := step1.eventually (gt_mem_nhds hη0)
    have e3 : ∀ᶠ s in 𝓝 s0, |s - s0| < 1 := by
      have : Continuous fun s : ℝ => |s - s0| := by fun_prop
      exact (this.tendsto s0).eventually (gt_mem_nhds (by simp))
    rw [nhds_prod_eq]
    filter_upwards [e3.prod_mk (e1.and e2)] with q hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    rw [dist_zero_right]
    have hs : |q.1 - t0| ≤ R := by
      have := abs_sub_le q.1 s0 t0
      linarith
    have := gron (γ := fun σ => x σ q.2.1 q.2.2 - x σ t0 y0)
      (γ' := fun σ => g σ (q.2.1, q.2.2) (x σ q.2.1 q.2.2) - g σ (t0, y0) (x σ t0 y0))
      (t := t0) (s := q.1) hL0 hη0.le (fun σ _ => (hx σ _ _).sub (hx σ _ _)) ?_
    · refine this.trans_lt ?_
      calc (‖x t0 q.2.1 q.2.2 - x t0 t0 y0‖ + η * |q.1 - t0|) * exp (L * |q.1 - t0|)
          ≤ (‖x t0 q.2.1 q.2.2 - x t0 t0 y0‖ + η * R) * exp (L * R) := by gcongr
        _ < (η + η * R) * exp (L * R) := by
            have : 0 < exp (L * R) := exp_pos _
            gcongr
        _ = ε := by rw [hη]; field_simp
    · intro σ hσ
      have h1 : |σ - t0| ≤ R := (abs_sub_le_of_uIcc hσ).trans hs
      have h2 := hq2 σ ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
      have h3 := hL σ (q.2.1, q.2.2) (x σ q.2.1 q.2.2) (x σ t0 y0)
      have h4 := norm_add_le (g σ (q.2.1, q.2.2) (x σ q.2.1 q.2.2) - g σ (q.2.1, q.2.2) (x σ t0 y0))
        (g σ (q.2.1, q.2.2) (x σ t0 y0) - g σ (t0, y0) (x σ t0 y0))
      rw [sub_add_sub_cancel] at h4
      have h5 : ‖g σ (q.2.1, q.2.2) (x σ t0 y0) - g σ (t0, y0) (x σ t0 y0)‖ < η := h2
      linarith
  have step3 : Tendsto (fun q : ℝ × ℝ × Y => x q.1 t0 y0) (𝓝 (s0, t0, y0)) (𝓝 (x s0 t0 y0)) :=
    (hx s0 t0 y0).continuousAt.tendsto.comp (continuous_fst.tendsto (s0, t0, y0))
  have := step2.add step3
  simpa [ContinuousAt] using this

/-- Lipschitz dependence on initial data -/
theorem lip_dep {K : ℝ → E → E} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ s u v, ‖K s u - K s v‖ ≤ L * ‖u - v‖) {γ₁ γ₂ : ℝ → E}
    (h1 : ∀ s, HasDerivAt γ₁ (K s (γ₁ s)) s) (h2 : ∀ s, HasDerivAt γ₂ (K s (γ₂ s)) s) (s t : ℝ) :
    ‖γ₁ s - γ₂ s‖ ≤ exp (L * |s - t|) * ‖γ₁ t - γ₂ t‖ := by
  have := gron (γ := fun σ => γ₁ σ - γ₂ σ) (γ' := fun σ => K σ (γ₁ σ) - K σ (γ₂ σ)) (t := t) (s := s)
    hL0 le_rfl (fun σ _ => (h1 σ).sub (h2 σ)) (fun σ _ => by simpa using hL σ _ _)
  simpa [mul_comm] using this

/-- differentiable dependence on initial data -/
theorem diff_dep {K : ℝ → E → E} {DK : ℝ → E → E →L[ℝ] E} {L : ℝ} (hL0 : 0 ≤ L)
    (hD : ∀ t y, HasFDerivAt (K t) (DK t y) y)
    (hDK : Continuous (fun q : ℝ × E => DK q.1 q.2)) (hDL : ∀ t y, ‖DK t y‖ ≤ L)
    (hL : ∀ s u v, ‖K s u - K s v‖ ≤ L * ‖u - v‖) {t : ℝ} {φ : ℝ → E → E} {W : ℝ → E →L[ℝ] E}
    (y0 : E) (h0 : ∀ y, φ t y = y) (h1 : ∀ s y, HasDerivAt (fun s => φ s y) (K s (φ s y)) s)
    (hW0 : W t = ContinuousLinearMap.id ℝ E)
    (hW : ∀ s, HasDerivAt W ((DK s (φ s y0)).comp (W s)) s) (s : ℝ) :
    HasFDerivAt (φ s) (W s) y0 := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set T := |s - t| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  set C := exp (L * T) with hC
  have hC0 : 0 < C := exp_pos _
  set ε := c / (C * (T + 1) * C) with hε
  have hε0 : 0 < ε := by positivity
  have hφc : Continuous fun s => φ s y0 :=
    continuous_iff_continuousAt.2 fun s => (h1 s y0).continuousAt
  have hA : Continuous fun p : ℝ × E => DK p.1 (φ p.1 y0 + p.2) :=
    hDK.comp (continuous_fst.prodMk ((hφc.comp continuous_fst).add continuous_snd))
  have e1 := unif_near (fun s w => DK s (φ s y0 + w)) hA 0 (isCompact_uIcc (a := t) (b := s)) hε0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 e1
  have e2 : ∀ᶠ y in 𝓝 y0, ‖y - y0‖ < δ / C := by
    have : Continuous fun y : E => ‖y - y0‖ := by fun_prop
    exact (this.tendsto y0).eventually (gt_mem_nhds (by simpa using div_pos hδ hC0))
  filter_upwards [e2] with y hy
  have hlip : ∀ σ ∈ uIcc t s, ‖φ σ y - φ σ y0‖ ≤ C * ‖y - y0‖ := by
    intro σ hσ
    have h2 := lip_dep hL0 hL (fun s => h1 s y) (fun s => h1 s y0) σ t
    simp only [h0] at h2
    refine h2.trans ?_
    have := abs_sub_le_of_uIcc hσ
    rw [hC, hT]
    gcongr
  have := gron (γ := fun σ => φ σ y - φ σ y0 - W σ (y - y0))
    (γ' := fun σ => K σ (φ σ y) - K σ (φ σ y0) - ((DK σ (φ σ y0)).comp (W σ)) (y - y0))
    (t := t) (s := s) (ε := ε * (C * ‖y - y0‖)) hL0 (by positivity)
    (fun σ _ => ((h1 σ y).sub (h1 σ y0)).sub ((hW σ).clm_apply (hasDerivAt_const σ (y - y0)) |>.congr_deriv
      (by simp))) ?_
  · simp only [h0, hW0, ContinuousLinearMap.id_apply, sub_self, norm_zero, zero_add] at this
    refine this.trans ?_
    calc ε * (C * ‖y - y0‖) * T * C = (ε * (C * T * C)) * ‖y - y0‖ := by ring
      _ ≤ (ε * (C * (T + 1) * C)) * ‖y - y0‖ := by gcongr; linarith
      _ = c * ‖y - y0‖ := by rw [hε]; field_simp
  · intro σ hσ
    have h3 : ‖φ σ y - φ σ y0‖ < δ := by
      refine (hlip σ hσ).trans_lt ?_
      rwa [lt_div_iff₀' hC0] at hy
    have h4 : ‖K σ (φ σ y) - K σ (φ σ y0) - DK σ (φ σ y0) (φ σ y - φ σ y0)‖
        ≤ ε * ‖φ σ y - φ σ y0‖ := by
      refine (convex_ball (φ σ y0) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f' := DK σ) (fun z _ => (hD σ z).hasFDerivWithinAt) ?_ (Metric.mem_ball_self hδ) ?_
      · intro z hz
        have h5 := hball (y := z - φ σ y0) (by simpa [dist_eq_norm] using hz) σ hσ
        simpa using h5.le
      · simpa [dist_eq_norm] using h3
    have h6 : K σ (φ σ y) - K σ (φ σ y0) - ((DK σ (φ σ y0)).comp (W σ)) (y - y0)
        = DK σ (φ σ y0) (φ σ y - φ σ y0 - W σ (y - y0))
          + (K σ (φ σ y) - K σ (φ σ y0) - DK σ (φ σ y0) (φ σ y - φ σ y0)) := by
      simp only [ContinuousLinearMap.comp_apply, map_sub]; abel
    rw [h6]
    refine (norm_add_le _ _).trans ?_
    have h7 := (DK σ (φ σ y0)).le_of_opNorm_le (hDL σ (φ σ y0)) (φ σ y - φ σ y0 - W σ (y - y0))
    have h8 : ε * ‖φ σ y - φ σ y0‖ ≤ ε * (C * ‖y - y0‖) := by
      have := hlip σ hσ
      gcongr
    linarith

end FlowAux
end EV
