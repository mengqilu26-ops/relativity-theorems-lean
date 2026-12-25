/- Abstract quasi-linear transport equation  ∂ₜ f + 𝒦(f)·D f = 0: existence and uniqueness. -/
import EV.Flow
import EV.QLAux3
import EV.QLAux4

open MeasureTheory Set Filter Topology Real

noncomputable section
namespace EV
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem ql_exists (𝒦 : (E → ℝ) → E → E) (Adm Init : (E → ℝ) → Prop) (Q C G T1 : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hT1 : 0 < T1)
    (h0 : ∀ g, Adm g → ∀ z, Q < ‖z‖ → g z = 0)
    (hlim : ∀ (u : ℕ → E → ℝ) (g : E → ℝ), (∀ n, Adm (u n)) → TendstoUniformly u g atTop → Adm g)
    (hinit : ∀ g, Init g → Adm g)
    (h1 : ∀ g, Adm g → ContDiff ℝ 1 g → (∀ z, ‖fderiv ℝ g z‖ ≤ 2 * G + 1) →
      ContDiff ℝ 1 (𝒦 g) ∧ ∀ z, ‖𝒦 g z‖ ≤ C ∧ ‖fderiv ℝ (𝒦 g) z‖ ≤ C)
    (h3 : ∀ g g', Adm g → ContDiff ℝ 1 g → (∀ z, ‖fderiv ℝ g z‖ ≤ 2 * G + 1) →
      Adm g' → ContDiff ℝ 1 g' → (∀ z, ‖fderiv ℝ g' z‖ ≤ 2 * G + 1) →
      ∀ ε, 0 ≤ ε → (∀ z, |g z - g' z| ≤ ε) → ∀ z, ‖𝒦 g z - 𝒦 g' z‖ ≤ C * ε)
    (h4 : ∀ g g', Adm g → ContDiff ℝ 1 g → (∀ z, ‖fderiv ℝ g z‖ ≤ 2 * G + 1) →
      Adm g' → ContDiff ℝ 1 g' → (∀ z, ‖fderiv ℝ g' z‖ ≤ 2 * G + 1) →
      ∀ ε N, 0 ≤ ε → 0 ≤ N → (∀ z, |g z - g' z| ≤ ε) →
      (∀ z z', ‖fderiv ℝ g z - fderiv ℝ g' z'‖ ≤ ε + N * ‖z - z'‖) →
      ∀ z z', ‖fderiv ℝ (𝒦 g) z - fderiv ℝ (𝒦 g') z'‖ ≤ C * (ε + (N + 1) * ‖z - z'‖))
    (hstab : ∀ g0, Init g0 → ContDiff ℝ 1 g0 → (∀ z, ‖fderiv ℝ g0 z‖ ≤ G) →
      ∀ f : ℝ → E → ℝ, (∀ t ∈ Icc 0 T1, Adm (f t) ∧ ContDiff ℝ 1 (f t) ∧
          ∀ z, ‖fderiv ℝ (f t) z‖ ≤ 2 * G + 1) →
      ∀ t ∈ Icc 0 T1, ∀ ζ : E → E, Continuous ζ →
        (∀ z, ∃ c : ℝ → E, c 0 = ζ z ∧ c t = z ∧ ContinuousOn c (Icc 0 t) ∧
          ∀ s ∈ Ioo 0 t, HasDerivAt c (𝒦 (f s) (c s)) s) →
        Adm (fun z => g0 (ζ z))) :
    ∃ T0, 0 < T0 ∧ T0 ≤ T1 ∧ ∀ g0, Init g0 → ContDiff ℝ 1 g0 → (∀ z, ‖fderiv ℝ g0 z‖ ≤ G) →
      ∃ f : ℝ → E → ℝ, f 0 = g0 ∧ ContDiff ℝ 1 (fun q : ℝ × E => f q.1 q.2) ∧
        (∀ t ∈ Icc 0 T0, Adm (f t) ∧ ContDiff ℝ 1 (f t) ∧ ∀ z, ‖fderiv ℝ (f t) z‖ ≤ 2 * G + 1) ∧
        ∀ t ∈ Icc 0 T0, ∀ z,
          HasDerivAt (fun s => f s z) (-(fderiv ℝ (f t) z (𝒦 (f t) z))) t := by
  have hC1 : 0 < C + 1 := by linarith
  have hG1 : 0 < G + 1 := by linarith
  set T0 := min T1 (1 / (16 * (G + 1) * (C + 1))) with hT0def
  have hT0 : 0 < T0 := lt_min hT1 (by positivity)
  have hT01 : T0 ≤ T1 := min_le_left _ _
  have hT02 : 16 * (G + 1) * (C + 1) * T0 ≤ 1 := by
    have : T0 ≤ 1 / (16 * (G + 1) * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have p1 : 0 ≤ G * T0 := by positivity
  have p2 : 0 ≤ C * T0 := by positivity
  have p3 : 0 ≤ G * C * T0 := by positivity
  have hct : C * T0 ≤ 1 / 2 := by nlinarith
  have hGT : 8 * G * T0 * C ≤ 1 / 2 := by nlinarith
  have h : QLD 𝒦 Adm Q C G :=
    ⟨hC, hG, h0, fun g hg => h1 g hg.1 hg.2.1 hg.2.2,
      fun g g' hg hg' => h3 g g' hg.1 hg.2.1 hg.2.2 hg'.1 hg'.2.1 hg'.2.2,
      fun g g' hg hg' => h4 g g' hg.1 hg.2.1 hg.2.2 hg'.1 hg'.2.1 hg'.2.2⟩
  refine ⟨T0, hT0, hT01, fun g0 hI hg0 hg0' => ?_⟩
  have hstep : ∀ f Φ W, QFam Adm G f → QFlow 𝒦 f Φ W → ∀ t, Adm (qstep T0 g0 Φ t) := by
    intro f Φ W hf hΦ t
    have hc := clamp_mem hT0.le t
    refine hstab g0 hI hg0 hg0' f (fun s _ => hf.cl s) (clamp T0 t) ⟨hc.1, hc.2.trans hT01⟩
      (fun z => Φ 0 (clamp T0 t) z) ?_ fun z => ?_
    · exact hΦ.cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    · exact ⟨fun s => Φ s (clamp T0 t) z, rfl, hΦ.self _ _,
        fun s _ => (hΦ.deriv s _ z).continuousAt.continuousWithinAt, fun s _ => hΦ.deriv s _ z⟩
  obtain ⟨F, Ψ, V, hF, hΨ, hfix⟩ :=
    h.fixed_point hlim hT0.le hct hGT (hinit g0 hI) hg0 hg0' hstep
  obtain ⟨t1, t2⟩ := IsFlow.transport hΨ (h.field_cont hF) g0 hg0
  have heq : ∀ t ∈ Icc 0 T0, (fun z => g0 (Ψ 0 t z)) = F t := by
    intro t ht
    rw [hfix]
    funext z
    simp only [qstep, clamp_of_mem ht]
  refine ⟨fun t z => g0 (Ψ 0 t z), ?_, t1, fun t ht => ?_, fun t ht z => ?_⟩
  · funext z
    simp only [hΨ.self]
  · beta_reduce
    rw [heq t ht]
    exact hF.cl t
  · have := t2 t z
    beta_reduce
    rw [heq t ht] at this ⊢
    exact this

theorem ql_unique (𝒦 : (E → ℝ) → E → E) (Cls : (E → ℝ) → Prop) (Q C G T : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (h0 : ∀ g, Cls g → ∀ z, Q < ‖z‖ → g z = 0)
    (hc : ∀ g, Cls g → ContDiff ℝ 1 g ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ G)
    (h1 : ∀ g, Cls g → ContDiff ℝ 1 (𝒦 g) ∧ ∀ z, ‖𝒦 g z‖ ≤ C ∧ ‖fderiv ℝ (𝒦 g) z‖ ≤ C)
    (h3 : ∀ g g', Cls g → Cls g' → ∀ ε, 0 ≤ ε → (∀ z, |g z - g' z| ≤ ε) →
      ∀ z, ‖𝒦 g z - 𝒦 g' z‖ ≤ C * ε)
    (f f' : ℝ → E → ℝ)
    (hf : ContinuousOn (fun q : ℝ × E => f q.1 q.2) (Icc 0 T ×ˢ univ))
    (hf' : ContinuousOn (fun q : ℝ × E => f' q.1 q.2) (Icc 0 T ×ˢ univ))
    (hd : ContDiffOn ℝ 1 (fun q : ℝ × E => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hd' : ContDiffOn ℝ 1 (fun q : ℝ × E => f' q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hcl : ∀ t ∈ Icc 0 T, Cls (f t)) (hcl' : ∀ t ∈ Icc 0 T, Cls (f' t))
    (he : ∀ t ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => f s z) (-(fderiv ℝ (f t) z (𝒦 (f t) z))) t)
    (he' : ∀ t ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => f' s z) (-(fderiv ℝ (f' t) z (𝒦 (f' t) z))) t)
    (h00 : f 0 = f' 0) : ∀ t ∈ Icc 0 T, f t = f' t := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:E) Q)).exists_bound_of_continuousOn
    ((hf.sub hf').mono (prod_mono_right (subset_univ _)) : ContinuousOn _
      (Icc (0:ℝ) T ×ˢ Metric.closedBall (0:E) Q))
  have hbase : ∀ t ∈ Icc 0 T, ∀ z, |f t z - f' t z| ≤ max M 0 := by
    intro t ht z
    by_cases hz : Q < ‖z‖
    · rw [h0 _ (hcl t ht) z hz, h0 _ (hcl' t ht) z hz]; simp
    · exact (hM (t, z) ⟨ht, by simpa using hz⟩).trans (le_max_left _ _)
  have hall : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z,
      |f t z - f' t z| ≤ max M 0 * ((G * C * t) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      exact uniq_step 𝒦 Cls Q C G T hC hG hT h0 hc h1 h3 f f' hf hf' hd hd' hcl hcl' he he' h00
        n ih
  intro t ht
  funext z
  have hlim : Tendsto (fun n : ℕ => max M 0 * ((G * C * t) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (G * C * t)).const_mul (max M 0)
  have := ge_of_tendsto' hlim fun n => hall n t ht z
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end EV
