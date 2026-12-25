/- Abstract ODE theory: global solutions, C¹ flows, transport of functions along flows. -/
import EV.Red
import EV.FlowAux
import EV.FlowAux2

open MeasureTheory Set Filter Topology Real

noncomputable section
namespace EV
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_global_solution [CompleteSpace E] (K : ℝ → E → E) (L : NNReal)
    (hc : ∀ y, Continuous (fun t => K t y)) (hL : ∀ t, LipschitzWith L (K t)) (t0 : ℝ) (y0 : E) :
    ∃ γ : ℝ → E, γ t0 = y0 ∧ ∀ t, HasDerivAt γ (K t (γ t)) t := by
  set h : ℝ := 1 / (2 * (L + 1)) with hh
  have h0 : 0 < h := by positivity
  have hh2 : L * h ≤ 1 / 2 := by
    rw [hh, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [L.2]
  choose g hg0 hg using FlowAux.sol_nat K L hc hL h0.le hh2 t0 y0
  have hd : ∀ (n : ℕ) t, |t - t0| < n * h → HasDerivAt (g n) (K t (g n t)) t := by
    intro n t ht
    rw [abs_lt] at ht
    exact (hg n t ⟨by linarith, by linarith⟩).hasDerivAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have agree : ∀ m n : ℕ, m ≤ n → ∀ t, |t - t0| < m * h → g m t = g n t := by
    intro m n hmn t ht
    have h1 : (m:ℝ) * h ≤ n * h := by gcongr
    have h2 : 0 < (m:ℝ) * h := (abs_nonneg _).trans_lt ht
    have mem : ∀ s ∈ Ioo (t0 - m * h) (t0 + m * h), |s - t0| < m * h := by
      intro s hs
      rw [abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have := ODE_solution_unique_of_mem_Ioo (v := K) (s := fun _ => univ) (K := L)
      (a := t0 - m * h) (b := t0 + m * h) (t₀ := t0) (f := g m) (g := g n)
      (fun t _ => (hL t).lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun s hs => ⟨hd m s (mem s hs), mem_univ _⟩)
      (fun s hs => ⟨hd n s ((mem s hs).trans_le h1), mem_univ _⟩) (by rw [hg0, hg0])
    rw [abs_lt] at ht
    exact this ⟨by linarith, by linarith⟩
  let N : ℝ → ℕ := fun t => ⌈|t - t0| / h⌉₊ + 1
  have hN : ∀ t, |t - t0| < N t * h := by
    intro t
    have := Nat.le_ceil (|t - t0| / h)
    rw [div_le_iff₀ h0] at this
    simp only [N]
    push_cast
    linarith
  have agree' : ∀ (n : ℕ) t, |t - t0| < n * h → g (N t) t = g n t := by
    intro n t ht
    rcases le_total (N t) n with h1 | h1
    · exact agree _ _ h1 t (hN t)
    · exact (agree _ _ h1 t ht).symm
  refine ⟨fun t => g (N t) t, hg0 _, fun t => ?_⟩
  have e : (fun s => g (N s) s) =ᶠ[𝓝 t] g (N t) := by
    have : Continuous fun s : ℝ => |s - t0| := by fun_prop
    filter_upwards [(this.tendsto t).eventually (gt_mem_nhds (hN t))] with s hs
    exact agree' _ _ hs
  exact (hd (N t) t (hN t)).congr_of_eventuallyEq e

theorem exists_flow [FiniteDimensional ℝ E] (K : ℝ → E → E) (DK : ℝ → E → E →L[ℝ] E)
    (hK : Continuous (fun q : ℝ × E => K q.1 q.2))
    (hD : ∀ t y, HasFDerivAt (K t) (DK t y) y)
    (hDK : Continuous (fun q : ℝ × E => DK q.1 q.2))
    (L : ℝ) (hL : ∀ t y, ‖DK t y‖ ≤ L) : ∃ Φ W, IsFlow K DK Φ W := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 0)
  lift L to NNReal using hL0
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hLip : ∀ t, LipschitzWith L (K t) := fun t =>
    lipschitzWith_of_nnnorm_fderiv_le (fun y => (hD t y).differentiableAt)
      (fun y => by rw [(hD t y).fderiv]; exact hL t y)
  have hLip' : ∀ s u v, ‖K s u - K s v‖ ≤ L * ‖u - v‖ := fun s u v => (hLip s).norm_sub_le u v
  have hKt : ∀ y, Continuous fun t => K t y := fun y =>
    hK.comp (continuous_id.prodMk continuous_const)
  choose γ hγ0 hγ using exists_global_solution K L hKt hLip
  -- `γ t y` is the solution with value `y` at `t`
  have hΦc : Continuous fun q : ℝ × ℝ × E => γ q.2.1 q.2.2 q.1 :=
    FlowAux.param_cont (fun s t y => γ t y s) (fun s _ u => K s u) (fun y => y) L.2
      (fun s _ u v => hLip' s u v) (fun s t y => hγ t y s)
      (hK.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_id hγ0
  let G : ℝ → ℝ × E → (E →L[ℝ] E) → (E →L[ℝ] E) := fun s q M => (DK s (γ q.1 q.2 s)).comp M
  have hG : Continuous fun p : (ℝ × ℝ × E) × (E →L[ℝ] E) => G p.1.1 p.1.2 p.2 := by
    have h1 : Continuous fun p : (ℝ × ℝ × E) × (E →L[ℝ] E) => DK p.1.1 (γ p.1.2.1 p.1.2.2 p.1.1) :=
      hDK.comp ((continuous_fst.comp continuous_fst).prodMk (hΦc.comp continuous_fst))
    exact h1.clm_comp continuous_snd
  have hGL : ∀ s q u v, ‖G s q u - G s q v‖ ≤ L * ‖u - v‖ := by
    intro s q u v
    simp only [G, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hL _ _)
  have hW : ∀ t y, ∃ W : ℝ → E →L[ℝ] E, W t = ContinuousLinearMap.id ℝ E ∧
      ∀ s, HasDerivAt W (G s (t, y) (W s)) s := fun t y =>
    exists_global_solution (fun s M => G s (t, y) M) L
      (fun M => hG.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const))
      (fun s => LipschitzWith.of_dist_le_mul fun u v => by
        simpa only [dist_eq_norm] using! hGL s (t, y) u v) t _
  choose W hW0 hWd using hW
  refine ⟨fun s t y => γ t y s, fun s t y => W t y s, ?_⟩
  refine ⟨hγ0, fun s t y => hγ t y s, ?_, hW0, fun s t y => hWd t y s, ?_, hΦc, ?_⟩
  · intro s r t y
    have := ODE_solution_unique_univ (v := K) (s := fun _ => univ) (K := L) (t₀ := r)
      (f := γ r (γ t y r)) (g := γ t y) (fun t => (hLip t).lipschitzOnWith)
      (fun s => ⟨hγ _ _ s, mem_univ _⟩) (fun s => ⟨hγ _ _ s, mem_univ _⟩) (hγ0 _ _)
    exact congrFun this s
  · intro s t y
    exact FlowAux.diff_dep (φ := fun s y => γ t y s) L.2 hD hDK hL hLip' y (hγ0 t)
      (fun s y => hγ t y s) (hW0 t y) (hWd t y) s
  · exact FlowAux.param_cont (fun s t y => W t y s) G (fun _ => ContinuousLinearMap.id ℝ E) L.2
      hGL (fun s t y => hWd t y s) hG continuous_const hW0

/-- derivative of the flow in the initial time, at the diagonal -/
theorem IsFlow.hasDerivAt_diag {K : ℝ → E → E} {DK : ℝ → E → E →L[ℝ] E}
    {Φ W} (h : IsFlow K DK Φ W) (hK : Continuous (fun q : ℝ × E => K q.1 q.2)) (t : ℝ) (y : E) :
    HasDerivAt (fun s => Φ t s y) (-K t y) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous fun p : ℝ × ℝ => ‖K p.1 (Φ p.1 p.2 y) - K t y‖ := by
    have h1 : Continuous fun p : ℝ × ℝ => Φ p.1 p.2 y :=
      h.cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    exact ((hK.comp (continuous_fst.prodMk h1)).sub continuous_const).norm
  have h1 := (hc.tendsto (t, t)).eventually (gt_mem_nhds
    (show ‖K t (Φ t t y) - K t y‖ < ε by simpa [h.self] using hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  have key := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => Φ σ s y - σ • K t y) (f' := fun σ => K σ (Φ σ s y) - K t y) (C := ε)
    (fun σ _ => ((h.deriv σ s y).sub ((hasDerivAt_id σ).smul_const (K t y)) |>.congr_deriv
      (by simp)).hasDerivWithinAt) ?_ left_mem_uIcc right_mem_uIcc
  · simp only [h.self] at key ⊢
    rw [norm_sub_rev t s] at key
    refine le_trans (le_of_eq ?_) key
    congr 1
    module
  · intro σ hσ
    refine (hball (y := (σ, s)) ?_).le
    have h2 : |σ - t| ≤ |s - t| := FlowAux.abs_sub_le_of_uIcc (by rwa [uIcc_comm])
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (h2.trans_lt hs) hs

theorem IsFlow.transport [FiniteDimensional ℝ E] {K : ℝ → E → E} {DK : ℝ → E → E →L[ℝ] E}
    {Φ W} (h : IsFlow K DK Φ W) (hK : Continuous (fun q : ℝ × E => K q.1 q.2))
    (f0 : E → ℝ) (hf0 : ContDiff ℝ 1 f0) :
    ContDiff ℝ 1 (fun q : ℝ × E => f0 (Φ 0 q.1 q.2)) ∧
    ∀ t y, HasDerivAt (fun s => f0 (Φ 0 s y)) (-(fderiv ℝ (fun y => f0 (Φ 0 t y)) y (K t y))) t := by
  have hf0' : ∀ z, HasFDerivAt f0 (fderiv ℝ f0 z) z := fun z =>
    (hf0.differentiable one_ne_zero z).hasFDerivAt
  have hy : ∀ t y, HasFDerivAt (fun y => f0 (Φ 0 t y)) ((fderiv ℝ f0 (Φ 0 t y)).comp (W 0 t y)) y :=
    fun t y => (hf0' _).comp y (h.hasFDeriv 0 t y)
  have ht : ∀ t y, HasDerivAt (fun s => f0 (Φ 0 s y))
      (-(((fderiv ℝ f0 (Φ 0 t y)).comp (W 0 t y)) (K t y))) t := by
    intro t y
    have h1 : HasFDerivAt (Φ 0 t) (W 0 t y) (Φ t t y) := by
      rw [h.self]; exact h.hasFDeriv 0 t y
    have h2 := h1.comp_hasDerivAt t (h.hasDerivAt_diag hK t y)
    have h3 := (hf0' (Φ 0 t (Φ t t y))).comp_hasDerivAt t h2
    simp only [h.self, map_neg] at h3
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    simp [Function.comp, h.comp]
  refine ⟨?_, fun t y => by rw [(hy t y).fderiv]; exact ht t y⟩
  have c0 : Continuous fun q : ℝ × E => Φ 0 q.1 q.2 := h.cont.comp (continuous_const.prodMk continuous_id)
  have cW : Continuous fun q : ℝ × E => W 0 q.1 q.2 :=
    h.W_cont.comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous fun q : ℝ × E => (fderiv ℝ f0 (Φ 0 q.1 q.2)).comp (W 0 q.1 q.2) :=
    ((hf0.continuous_fderiv one_ne_zero).comp c0).clm_comp cW
  have c1 : Continuous fun q : ℝ × E => ContinuousLinearMap.toSpanSingleton ℝ
      (-(((fderiv ℝ f0 (Φ 0 q.1 q.2)).comp (W 0 q.1 q.2)) (K q.1 q.2))) :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp (c2.clm_apply hK).neg
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun q => (ContinuousLinearMap.toSpanSingleton ℝ
      (-(((fderiv ℝ f0 (Φ 0 q.1 q.2)).comp (W 0 q.1 q.2)) (K q.1 q.2)))).coprod
      ((fderiv ℝ f0 (Φ 0 q.1 q.2)).comp (W 0 q.1 q.2)), ?_, fun q => ?_⟩
  · have e : ∀ (f : ℝ →L[ℝ] ℝ) (g : E →L[ℝ] ℝ), f.coprod g =
        f.comp (ContinuousLinearMap.fst ℝ ℝ E) + g.comp (ContinuousLinearMap.snd ℝ ℝ E) := by
      intro f g; ext <;> simp
    simp only [e]
    exact (c1.clm_comp continuous_const).add (c2.clm_comp continuous_const)
  · exact (hasStrictFDerivAt_uncurry_coprod (u := q) (f := fun t y => f0 (Φ 0 t y))
      (f₁ := fun t y => ContinuousLinearMap.toSpanSingleton ℝ
        (-(((fderiv ℝ f0 (Φ 0 t y)).comp (W 0 t y)) (K t y))))
      (f₂ := fun t y => (fderiv ℝ f0 (Φ 0 t y)).comp (W 0 t y))
      (Eventually.of_forall fun v => (ht v.1 v.2).hasFDerivAt)
      (Eventually.of_forall fun v => hy v.1 v.2) c1.continuousAt c2.continuousAt).hasFDerivAt

/-- backward/forward uniqueness on `[a,b]` for fields Lipschitz in `y` (no regularity in time). -/
theorem ode_unique {K : ℝ → E → E} {L : NNReal} {a b : ℝ} (hL : ∀ t ∈ Ioo a b, LipschitzWith L (K t))
    {γ₁ γ₂ : ℝ → E} (h1 : ContinuousOn γ₁ (Icc a b)) (h2 : ContinuousOn γ₂ (Icc a b))
    (d1 : ∀ t ∈ Ioo a b, HasDerivAt γ₁ (K t (γ₁ t)) t)
    (d2 : ∀ t ∈ Ioo a b, HasDerivAt γ₂ (K t (γ₂ t)) t)
    {t0 : ℝ} (ht0 : t0 ∈ Icc a b) (h0 : γ₁ t0 = γ₂ t0) : EqOn γ₁ γ₂ (Icc a b) := by
  rcases (ht0.1.trans ht0.2).eq_or_lt with hab | hab
  · subst hab
    intro t ht
    simp only [Icc_self, mem_singleton_iff] at ht ht0
    rw [ht, ← ht0, h0]
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have hc : ContinuousOn (fun t => ‖γ₁ t - γ₂ t‖) (Icc a b) := (h1.sub h2).norm
  have key : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b,
      ‖γ₁ t - γ₂ t‖ ≤ ‖γ₁ s - γ₂ s‖ * exp (L * (b - a)) := by
    intro t ht s hs
    have hsub : uIcc s t ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset hs ht
    have := FlowAux.gron (γ := fun σ => γ₁ σ - γ₂ σ) (γ' := fun σ => K σ (γ₁ σ) - K σ (γ₂ σ))
      (t := s) (s := t) L.2 le_rfl (fun σ hσ => (d1 σ (hsub hσ)).sub (d2 σ (hsub hσ)))
      (fun σ hσ => by simpa using! (hL σ (hsub hσ)).norm_sub_le _ _)
    simp only [zero_mul, add_zero] at this
    refine this.trans ?_
    have h3 : |t - s| ≤ b - a := by
      rw [abs_le]; exact ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    have h4 : (L:ℝ) * |t - s| ≤ L * (b - a) := mul_le_mul_of_nonneg_left h3 L.2
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h4) (norm_nonneg _)
  have hz : ∀ t ∈ Ioo a b, γ₁ t = γ₂ t := by
    intro t ht
    have hne : (𝓝[Ioo a b] t0).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl ▸ ht0)
    have h3 : Tendsto (fun s => ‖γ₁ s - γ₂ s‖ * exp (L * (b - a))) (𝓝[Ioo a b] t0)
        (𝓝 (‖γ₁ t0 - γ₂ t0‖ * exp (L * (b - a)))) :=
      ((hc t0 ht0).mono Ioo_subset_Icc_self).tendsto.mul_const _
    have h4 := ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun s hs => key t ht s hs)
    rw [h0, sub_self, norm_zero, zero_mul] at h4
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  exact EqOn.of_subset_closure hz h1 h2 Ioo_subset_Icc_self hcl.ge

end EV
