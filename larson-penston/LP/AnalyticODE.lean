import LP.PolySeries
/-!
# Solutions of polynomial (and of the reduced) ODE systems are real-analytic
-/
open Set Filter Topology
namespace LarsonPenston

/-- A polynomial vector field is Lipschitz near every point. -/
private theorem analyticODE_lipschitz {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ)
    (x₀ : Fin k → ℝ) : ∃ K, ∃ s ∈ 𝓝 x₀,
      LipschitzOnWith K (fun x : Fin k → ℝ => fun i => MvPolynomial.eval x (p i)) s := by
  have h : ContDiffAt ℝ 1 (fun x : Fin k → ℝ => fun i => MvPolynomial.eval x (p i)) x₀ := by
    rw [contDiffAt_pi]
    intro i
    exact (AnalyticOnNhd.eval_mvPolynomial (p i) x₀ (mem_univ _)).contDiffAt
  exact h.exists_lipschitzOnWith

/-- Existence of an analytic local solution of a polynomial system. -/
private theorem analyticODE_exists {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ)
    (x₀ : Fin k → ℝ) (t₀ : ℝ) : ∃ v : ℝ → Fin k → ℝ, v t₀ = x₀ ∧
      (∀ i, AnalyticAt ℝ (fun s => v s i) t₀) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ i, HasDerivAt (fun s => v s i) (MvPolynomial.eval (v t) (p i)) t := by
  obtain ⟨r, hr, H⟩ := polySeries_family p (∑ i, |x₀ i|)
  obtain ⟨f, h1, -, h3, -, -, h6⟩ := H Unit (fun i _ => x₀ i)
    (fun _ n _ => if n = 0 then 1 else 1 / (n : ℝ))
    (fun i => continuous_const) (fun i n => continuous_const)
    (fun i _ => Finset.single_le_sum (f := fun i => |x₀ i|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i))
    (by
      intro _ n _
      by_cases hn : n = 0
      · simp [hn]
      · have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have h0 : (0:ℝ) < n := by linarith
        simp only [hn, ite_false]
        rw [abs_of_pos (by positivity), div_le_one h0]
        exact h1)
  have hmem : ∀ᶠ t in 𝓝 t₀, t - t₀ ∈ Ioo (-r) r := by
    have : ContinuousAt (fun t : ℝ => t - t₀) t₀ := by fun_prop
    apply this.eventually
    apply Ioo_mem_nhds <;> simp [hr]
  refine ⟨fun t i => f i () (t - t₀), ?_, ?_, ?_⟩
  · funext i
    have := h3 i ()
    simpa using this
  · intro i
    have h := h1 i () (0:ℝ) ⟨by linarith, hr⟩
    have h' : AnalyticAt ℝ (f i ()) ((fun s : ℝ => s - t₀) t₀) := by simpa using h
    exact h'.comp (f := fun s : ℝ => s - t₀) (by fun_prop)
  · filter_upwards [hmem] with t ht i
    have := h6 i () (by simp) (by intro n; simp) (t - t₀) ht
    simpa using this.comp_sub_const t t₀

/-- A differentiable solution of an autonomous polynomial system is real-analytic. -/
theorem analyticAt_of_polynomial_ode {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ)
    (w : ℝ → Fin k → ℝ) (t₀ : ℝ)
    (hw : ∀ᶠ t in 𝓝 t₀, ∀ i, HasDerivAt (fun s => w s i) (MvPolynomial.eval (w t) (p i)) t) :
    ∀ i, AnalyticAt ℝ (fun s => w s i) t₀ := by
  obtain ⟨v, hv0, hva, hv⟩ := analyticODE_exists p (w t₀) t₀
  obtain ⟨K, s, hs, hL⟩ := analyticODE_lipschitz p (w t₀)
  have hw' : ∀ᶠ t in 𝓝 t₀, HasDerivAt w (fun i => MvPolynomial.eval (w t) (p i)) t :=
    hw.mono fun t ht => hasDerivAt_pi.mpr ht
  have hv' : ∀ᶠ t in 𝓝 t₀, HasDerivAt v (fun i => MvPolynomial.eval (v t) (p i)) t :=
    hv.mono fun t ht => hasDerivAt_pi.mpr ht
  have hws : ∀ᶠ t in 𝓝 t₀, w t ∈ s := hw'.self_of_nhds.continuousAt.eventually hs
  have hvs : ∀ᶠ t in 𝓝 t₀, v t ∈ s :=
    hv'.self_of_nhds.continuousAt.eventually (by rw [hv0]; exact hs)
  have heq : v =ᶠ[𝓝 t₀] w :=
    ODE_solution_unique_of_eventually
      (v := fun _ x => fun i => MvPolynomial.eval x (p i)) (s := fun _ => s) (K := K)
      (Eventually.of_forall fun _ => hL) (hv'.and hvs) (hw'.and hws) hv0
  intro i
  exact (hva i).congr (heq.mono fun t ht => congrFun ht i)

open MvPolynomial in
/-- The polynomial vector field for `(M, P, 1/q, 1/(M²-q))`. -/
private noncomputable def analyticODE_field (lam : ℝ) : Fin 4 → MvPolynomial (Fin 4) ℝ :=
  ![C (1/2) * X 2 * (X 0 * (1 - C lam * X 0) + C 2 * X 0 ^ 3 * (1 - X 1) * X 3),
    C (1/2) * X 2 * X 1 * (C lam * X 0 - 1),
    - X 2 ^ 2,
    - X 3 ^ 2 * (C 2 * X 0 *
      (C (1/2) * X 2 * (X 0 * (1 - C lam * X 0) + C 2 * X 0 ^ 3 * (1 - X 1) * X 3)) - 1)]

theorem analyticAt_of_solAt {lam q₀ : ℝ} {M P : ℝ → ℝ} (hq : 0 < q₀) (hne : M q₀ ^ 2 ≠ q₀)
    (h : ∀ᶠ q in 𝓝 q₀, SolAt lam M P q) : AnalyticAt ℝ M q₀ ∧ AnalyticAt ℝ P q₀ := by
  have hMc : ContinuousAt M q₀ := h.self_of_nhds.hM.continuousAt
  have hne' : ∀ᶠ q in 𝓝 q₀, M q ^ 2 - q ≠ 0 := by
    have : ContinuousAt (fun q => M q ^ 2 - q) q₀ := by fun_prop
    exact this.eventually_ne (sub_ne_zero.mpr hne)
  have key := analyticAt_of_polynomial_ode (analyticODE_field lam)
    (fun q => ![M q, P q, q⁻¹, (M q ^ 2 - q)⁻¹]) q₀ (by
      filter_upwards [h, hne', lt_mem_nhds hq] with q hs hD hq0
      have hq1 : q ≠ 0 := hq0.ne'
      have hM := hs.hM
      have hP := hs.hP
      intro i
      fin_cases i
      · simp only [analyticODE_field]
        simp
        convert hM using 1
        unfold fM
        field_simp
      · simp only [analyticODE_field]
        simp
        convert hP using 1
        unfold fP
        field_simp
      · simp only [analyticODE_field]
        simp
        convert hasDerivAt_inv hq1 using 1
      · simp only [analyticODE_field]
        simp
        have a3 := ((hM.fun_pow 2).fun_sub (hasDerivAt_id' q)).fun_inv hD
        convert a3 using 1
        unfold fM
        field_simp
        ring)
  exact ⟨by simpa using key 0, by simpa using key 1⟩

end LarsonPenston
