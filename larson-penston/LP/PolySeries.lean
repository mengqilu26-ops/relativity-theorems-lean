import LP.Defs
/-!
# A majorant lemma for polynomial Briot–Bouquet type systems

Given polynomials `p i` in `k` unknowns, data `g i` and multipliers `|m i n| ≤ 1`, the recursion
`c i 0 = m i 0 * g i`, `c i (n+1) = m i (n+1) * coeff n (p i (c))` defines convergent power series
`f i` with a radius of convergence bounded below only in terms of `p` and a bound for `g`.
-/
open Set Filter Topology
namespace LarsonPenston

/-- weighted partial `ℓ¹` sums of the coefficients of a power series -/
noncomputable def polySeriesS (r : ℝ) (N : ℕ) (a : PowerSeries ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, |PowerSeries.coeff n a| * r ^ n

lemma polySeriesS_nonneg {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (a : PowerSeries ℝ) :
    0 ≤ polySeriesS r N a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

lemma polySeriesS_add {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (a b : PowerSeries ℝ) :
    polySeriesS r N (a + b) ≤ polySeriesS r N a + polySeriesS r N b := by
  unfold polySeriesS
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr _)

lemma polySeriesS_mul {r : ℝ} (hr : 0 ≤ r) (N : ℕ) (a b : PowerSeries ℝ) :
    polySeriesS r N (a * b) ≤ polySeriesS r N a * polySeriesS r N b := by
  unfold polySeriesS
  set F : ℕ → ℕ → ℝ := fun i j =>
    (|PowerSeries.coeff i a| * r ^ i) * (|PowerSeries.coeff j b| * r ^ j) with hF
  have hF0 : ∀ i j, 0 ≤ F i j := fun i j => by positivity
  calc ∑ n ∈ Finset.range N, |PowerSeries.coeff n (a * b)| * r ^ n
      ≤ ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range (n + 1), F i (n - i) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ F n, PowerSeries.coeff_mul]
        calc _ ≤ (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
                |PowerSeries.coeff q.1 a * PowerSeries.coeff q.2 b|) * r ^ n :=
              mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr _)
          _ = _ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hq, hF, abs_mul, pow_add]
              ring
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N - i), F i j :=
        Finset.sum_range_diag_flip N F
    _ ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => hF0 i j
        exact Finset.range_mono (Nat.sub_le _ _)
    _ = _ := by rw [Finset.sum_mul_sum]

lemma polySeriesS_C {r : ℝ} (N : ℕ) (x : ℝ) :
    polySeriesS r N (PowerSeries.C x) ≤ |x| := by
  unfold polySeriesS
  rcases N with _ | N
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp
    · intro n _
      simp

/-- a polynomial expression has bounded partial sums, uniformly in the weight and the length -/
lemma polySeries_aeval_bound {k : ℕ} (M : ℝ) (q : MvPolynomial (Fin k) ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (r : ℝ) (_ : 0 ≤ r) (N : ℕ) (c : Fin k → PowerSeries ℝ),
      (∀ i, polySeriesS r N (c i) ≤ M) → polySeriesS r N (MvPolynomial.aeval c q) ≤ B := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    refine ⟨|x|, abs_nonneg _, fun r _ N c _ => ?_⟩
    rw [MvPolynomial.aeval_C]
    exact polySeriesS_C N x
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨B₁, h0₁, h₁⟩ := h₁
    obtain ⟨B₂, h0₂, h₂⟩ := h₂
    refine ⟨B₁ + B₂, add_nonneg h0₁ h0₂, fun r hr N c hc => ?_⟩
    rw [map_add]
    exact (polySeriesS_add hr N _ _).trans (add_le_add (h₁ r hr N c hc) (h₂ r hr N c hc))
  | mul_X q i h =>
    obtain ⟨B, h0, h⟩ := h
    refine ⟨B * |M|, mul_nonneg h0 (abs_nonneg _), fun r hr N c hc => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    exact (polySeriesS_mul hr N _ _).trans
      (mul_le_mul (h r hr N c hc) ((hc i).trans (le_abs_self M)) (polySeriesS_nonneg hr N _) h0)

/-- `coeff n (aeval c q)` only depends on the coefficients of `c` up to order `n` -/
lemma polySeries_aeval_congr {k : ℕ} (N : ℕ) (c d : Fin k → PowerSeries ℝ)
    (h : ∀ i, ∀ n < N, PowerSeries.coeff n (c i) = PowerSeries.coeff n (d i))
    (q : MvPolynomial (Fin k) ℝ) :
    ∀ n < N, PowerSeries.coeff n (MvPolynomial.aeval c q)
      = PowerSeries.coeff n (MvPolynomial.aeval d q) := by
  induction q using MvPolynomial.induction_on with
  | C x => intro n _; rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  | add q₁ q₂ h₁ h₂ => intro n hn; rw [map_add, map_add, map_add, map_add, h₁ n hn, h₂ n hn]
  | mul_X q i hq =>
    intro n hn
    rw [map_mul (MvPolynomial.aeval c), map_mul (MvPolynomial.aeval d), MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [hq x.1 (by omega), h i x.2 (by omega)]

lemma polySeries_aeval_continuous {k : ℕ} {Λ : Type} [TopologicalSpace Λ]
    (c : Λ → Fin k → PowerSeries ℝ)
    (h : ∀ i n, Continuous fun l => PowerSeries.coeff n (c l i)) (q : MvPolynomial (Fin k) ℝ) :
    ∀ n, Continuous fun l => PowerSeries.coeff n (MvPolynomial.aeval (c l) q) := by
  induction q using MvPolynomial.induction_on with
  | C x => intro n; simp only [MvPolynomial.aeval_C]; exact continuous_const
  | add q₁ q₂ h₁ h₂ => intro n; simp only [map_add]; exact (h₁ n).add (h₂ n)
  | mul_X q i hq =>
    intro n
    simp only [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hq x.1).mul (h i x.2)

/-- absolutely convergent evaluation -/
lemma polySeries_aeval_eval {k : ℕ} (c : Fin k → PowerSeries ℝ) (t : ℝ)
    (h : ∀ i, Summable fun n => ‖PowerSeries.coeff n (c i) * t ^ n‖)
    (q : MvPolynomial (Fin k) ℝ) :
    (Summable fun n => ‖PowerSeries.coeff n (MvPolynomial.aeval c q) * t ^ n‖) ∧
    ∑' n, PowerSeries.coeff n (MvPolynomial.aeval c q) * t ^ n
      = MvPolynomial.eval (fun i => ∑' n, PowerSeries.coeff n (c i) * t ^ n) q := by
  induction q using MvPolynomial.induction_on with
  | C x =>
    have h0 : ∀ n ≠ 0, PowerSeries.coeff n (MvPolynomial.aeval c (MvPolynomial.C x)) * t ^ n = 0 := by
      intro n hn
      rw [MvPolynomial.aeval_C]
      change PowerSeries.coeff n (PowerSeries.C x) * t ^ n = 0
      rw [PowerSeries.coeff_C, ite_eq_right hn, zero_mul]
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      rw [h0 n (by simpa using hn), norm_zero]
    · rw [tsum_eq_single 0 h0, MvPolynomial.aeval_C, MvPolynomial.eval_C]
      change PowerSeries.coeff 0 (PowerSeries.C x) * t ^ 0 = x
      simp
  | add q₁ q₂ h₁ h₂ =>
    simp only [map_add, add_mul]
    refine ⟨(h₁.1.add h₂.1).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => norm_add_le _ _, ?_⟩
    rw [h₁.1.of_norm.tsum_add h₂.1.of_norm, h₁.2, h₂.2]
  | mul_X q i hq =>
    have key : ∀ n, PowerSeries.coeff n (MvPolynomial.aeval c (q * MvPolynomial.X i)) * t ^ n
        = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (PowerSeries.coeff x.1 (MvPolynomial.aeval c q) * t ^ x.1)
            * (PowerSeries.coeff x.2 (c i) * t ^ x.2) := by
      intro n
      rw [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, pow_add]
      ring
    have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hq.1 (h i)
    have h3 := summable_norm_sum_mul_antidiagonal_of_summable_norm hq.1 (h i)
    simp only [key]
    refine ⟨h3, ?_⟩
    rw [map_mul, MvPolynomial.eval_X, ← hq.2]
    exact h2.symm

/-- one Picard step of the recursion -/
noncomputable def polySeriesStep {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ)
    (m : Fin k → ℕ → ℝ) (g : Fin k → ℝ) (c : Fin k → PowerSeries ℝ) : Fin k → PowerSeries ℝ :=
  fun i => PowerSeries.mk fun n =>
    match n with
    | 0 => m i 0 * g i
    | n + 1 => m i (n + 1) * PowerSeries.coeff n (MvPolynomial.aeval c (p i))

/-- Picard iterates of the recursion -/
noncomputable def polySeriesIter {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ)
    (m : Fin k → ℕ → ℝ) (g : Fin k → ℝ) : ℕ → Fin k → PowerSeries ℝ
  | 0 => 0
  | j + 1 => polySeriesStep p m g (polySeriesIter p m g j)

/-- the solution of the recursion -/
noncomputable def polySeriesSol {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ)
    (m : Fin k → ℕ → ℝ) (g : Fin k → ℝ) (i : Fin k) : PowerSeries ℝ :=
  PowerSeries.mk fun n => PowerSeries.coeff n (polySeriesIter p m g (n + 1) i)

section
variable {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ) (m : Fin k → ℕ → ℝ) (g : Fin k → ℝ)

lemma polySeriesStep_zero (c : Fin k → PowerSeries ℝ) (i : Fin k) :
    PowerSeries.coeff 0 (polySeriesStep p m g c i) = m i 0 * g i := by
  rw [polySeriesStep, PowerSeries.coeff_mk]

lemma polySeriesStep_succ (c : Fin k → PowerSeries ℝ) (i : Fin k) (n : ℕ) :
    PowerSeries.coeff (n + 1) (polySeriesStep p m g c i)
      = m i (n + 1) * PowerSeries.coeff n (MvPolynomial.aeval c (p i)) := by
  rw [polySeriesStep, PowerSeries.coeff_mk]

lemma polySeriesStep_congr (N : ℕ) (c d : Fin k → PowerSeries ℝ)
    (h : ∀ i, ∀ n < N, PowerSeries.coeff n (c i) = PowerSeries.coeff n (d i)) :
    ∀ i, ∀ n < N + 1, PowerSeries.coeff n (polySeriesStep p m g c i)
      = PowerSeries.coeff n (polySeriesStep p m g d i) := by
  intro i n hn
  rcases n with _ | n
  · rw [polySeriesStep_zero, polySeriesStep_zero]
  · rw [polySeriesStep_succ, polySeriesStep_succ,
      polySeries_aeval_congr N c d h (p i) n (by omega)]

lemma polySeriesIter_succ_agree (j : ℕ) : ∀ i, ∀ n < j,
    PowerSeries.coeff n (polySeriesIter p m g (j + 1) i)
      = PowerSeries.coeff n (polySeriesIter p m g j i) := by
  induction j with
  | zero => intro i n hn; omega
  | succ j ih => exact polySeriesStep_congr p m g j _ _ ih

lemma polySeriesIter_agree (i : Fin k) (n j : ℕ) (hj : n < j) :
    PowerSeries.coeff n (polySeriesIter p m g j i) = PowerSeries.coeff n (polySeriesSol p m g i) := by
  rw [polySeriesSol, PowerSeries.coeff_mk]
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih => rw [polySeriesIter_succ_agree p m g j i n hj, ih]

lemma polySeriesSol_zero (i : Fin k) :
    PowerSeries.coeff 0 (polySeriesSol p m g i) = m i 0 * g i := by
  rw [← polySeriesIter_agree p m g i 0 1 one_pos]
  exact polySeriesStep_zero p m g _ i

lemma polySeriesSol_succ (i : Fin k) (n : ℕ) :
    PowerSeries.coeff (n + 1) (polySeriesSol p m g i)
      = m i (n + 1) * PowerSeries.coeff n (MvPolynomial.aeval (polySeriesSol p m g) (p i)) := by
  rw [← polySeriesIter_agree p m g i (n + 1) (n + 2) (by omega)]
  have h := polySeriesStep_succ p m g (polySeriesIter p m g (n + 1)) i n
  rw [polySeries_aeval_congr (n + 1) (polySeriesIter p m g (n + 1)) (polySeriesSol p m g)
    (fun i' n' h' => polySeriesIter_agree p m g i' n' (n + 1) h') (p i) n (by omega)] at h
  exact h

/-- the majorant bound -/
lemma polySeriesSol_bound {G M r : ℝ} (hr : 0 ≤ r) (hM : |G| + 1 ≤ M) (hg : ∀ i, |g i| ≤ G)
    (hm : ∀ i n, |m i n| ≤ 1)
    (hB : ∀ (N : ℕ) (c : Fin k → PowerSeries ℝ), (∀ i, polySeriesS r N (c i) ≤ M) →
      ∀ i, r * polySeriesS r N (MvPolynomial.aeval c (p i)) ≤ 1) (N : ℕ) :
    ∀ i, polySeriesS r N (polySeriesSol p m g i) ≤ M := by
  induction N with
  | zero =>
    intro i
    have := abs_nonneg G
    simp only [polySeriesS, Finset.range_zero, Finset.sum_empty]
    linarith
  | succ N ih =>
    intro i
    have h1 := hB N _ ih i
    unfold polySeriesS
    rw [Finset.sum_range_succ', polySeriesSol_zero, pow_zero, mul_one]
    have h2 : |m i 0 * g i| ≤ |G| := by
      rw [abs_mul]
      calc |m i 0| * |g i| ≤ 1 * |G| :=
            mul_le_mul (hm i 0) ((hg i).trans (le_abs_self G)) (abs_nonneg _) zero_le_one
        _ = |G| := one_mul _
    have h3 : ∑ n ∈ Finset.range N,
        |PowerSeries.coeff (n + 1) (polySeriesSol p m g i)| * r ^ (n + 1)
        ≤ r * polySeriesS r N (MvPolynomial.aeval (polySeriesSol p m g) (p i)) := by
      unfold polySeriesS
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [polySeriesSol_succ, abs_mul, pow_succ]
      have h4 := mul_le_mul_of_nonneg_right (hm i (n + 1))
        (mul_nonneg (abs_nonneg (PowerSeries.coeff n
          (MvPolynomial.aeval (polySeriesSol p m g) (p i)))) (mul_nonneg (pow_nonneg hr n) hr))
      linarith
    linarith

lemma polySeriesSol_coeff_bound {M r : ℝ} (hr : 0 < r)
    (h : ∀ N i, polySeriesS r N (polySeriesSol p m g i) ≤ M) (i : Fin k) (n : ℕ) :
    |PowerSeries.coeff n (polySeriesSol p m g i)| * r ^ n ≤ M := by
  refine le_trans ?_ (h (n + 1) i)
  unfold polySeriesS
  exact Finset.single_le_sum
    (f := fun n => |PowerSeries.coeff n (polySeriesSol p m g i)| * r ^ n)
    (fun j _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _)) (Finset.self_mem_range_succ n)

end

lemma polySeriesIter_continuous {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ) {Λ : Type}
    [TopologicalSpace Λ] (m : Fin k → ℕ → Λ → ℝ) (g : Fin k → Λ → ℝ)
    (hg : ∀ i, Continuous (g i)) (hm : ∀ i n, Continuous (m i n)) (j : ℕ) :
    ∀ i n, Continuous fun l => PowerSeries.coeff n
      (polySeriesIter p (fun i n => m i n l) (fun i => g i l) j i) := by
  induction j with
  | zero => intro i n; simp only [polySeriesIter, Pi.zero_apply, map_zero]; exact continuous_const
  | succ j ih =>
    intro i n
    simp only [polySeriesIter]
    rcases n with _ | n
    · simp only [polySeriesStep_zero]; exact (hm i 0).mul (hg i)
    · simp only [polySeriesStep_succ]
      exact (hm i (n + 1)).mul (polySeries_aeval_continuous _ ih (p i) n)

lemma polySeriesSol_continuous {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ) {Λ : Type}
    [TopologicalSpace Λ] (m : Fin k → ℕ → Λ → ℝ) (g : Fin k → Λ → ℝ)
    (hg : ∀ i, Continuous (g i)) (hm : ∀ i n, Continuous (m i n)) (i : Fin k) (n : ℕ) :
    Continuous fun l => PowerSeries.coeff n
      (polySeriesSol p (fun i n => m i n l) (fun i => g i l) i) := by
  simp only [polySeriesSol, PowerSeries.coeff_mk]
  exact polySeriesIter_continuous p m g hg hm (n + 1) i n

/-- bound on terms for `|t| ≤ r/2` -/
lemma polySeries_term_bound {a : ℕ → ℝ} {M r t : ℝ}
    (h : ∀ n, |a n| * r ^ n ≤ M) (ht : |t| ≤ r / 2) (n : ℕ) :
    ‖a n * t ^ n‖ ≤ M * (1 / 2) ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |a n| * |t| ^ n ≤ |a n| * (r / 2) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht n) (abs_nonneg _)
    _ = |a n| * r ^ n * (1 / 2) ^ n := by rw [mul_assoc, ← mul_pow]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (h n) (by positivity)

lemma polySeries_summable {a : ℕ → ℝ} {M r t : ℝ}
    (h : ∀ n, |a n| * r ^ n ≤ M) (ht : |t| ≤ r / 2) : Summable fun n => ‖a n * t ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (polySeries_term_bound h ht)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)

lemma polySeries_analytic {a : ℕ → ℝ} {M r : ℝ} (hr : 0 < r)
    (h : ∀ n, |a n| * r ^ n ≤ M) :
    AnalyticOnNhd ℝ (fun t => ∑' n, a n * t ^ n) (Ioo (-r) r) := by
  set P := FormalMultilinearSeries.ofScalars ℝ a with hP
  have hrad : ENNReal.ofReal r ≤ P.radius := by
    refine P.le_radius_of_bound M (r := r.toNNReal) fun n => ?_
    rw [hP, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, Real.coe_toNNReal r hr.le]
    exact h n
  have hpos : 0 < P.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) hrad
  have h1 := (P.hasFPowerSeriesOnBall hpos).mono (ENNReal.ofReal_pos.mpr hr) hrad
  have h2 : P.sum = fun t => ∑' n, a n * t ^ n := by
    funext t
    exact tsum_congr fun n => by
      rw [hP, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [h2] at h1
  have h3 := h1.analyticOnNhd
  rwa [Metric.eball_ofReal, Real.ball_eq_Ioo, zero_sub, zero_add] at h3

lemma polySeries_summable_deriv (M r : ℝ) :
    Summable fun n : ℕ => (n : ℝ) * (2 * (M / r) * (1 / 2) ^ n) := by
  have := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := 1 / 2)
    (by norm_num)).mul_left (2 * (M / r))
  refine this.congr fun n => ?_
  ring

lemma polySeries_deriv_bound {a : ℕ → ℝ} {M r t : ℝ} (hr : 0 < r)
    (h : ∀ n, |a n| * r ^ n ≤ M) (ht : |t| ≤ r / 2) (n : ℕ) :
    ‖a n * (n * t ^ (n - 1))‖ ≤ (n : ℝ) * (2 * (M / r) * (1 / 2) ^ n) := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : |a (n + 1)| * |t| ^ n ≤ M / r * (1 / 2) ^ n := by
      have h2 : |a (n + 1)| * r ^ n ≤ M / r := by
        rw [le_div_iff₀ hr, mul_assoc, ← pow_succ]; exact h (n + 1)
      calc |a (n + 1)| * |t| ^ n ≤ |a (n + 1)| * (r / 2) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht n) (abs_nonneg _)
        _ = |a (n + 1)| * r ^ n * (1 / 2) ^ n := by rw [mul_assoc, ← mul_pow]; ring_nf
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h3 : (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc |a (n + 1)| * (((n + 1 : ℕ) : ℝ) * |t| ^ n)
        = ((n + 1 : ℕ) : ℝ) * (|a (n + 1)| * |t| ^ n) := by ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * (M / r * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left h1 h3
      _ = _ := by rw [pow_succ]; ring

lemma polySeries_hasDerivAt {a : ℕ → ℝ} {M r t : ℝ} (hr : 0 < r)
    (h : ∀ n, |a n| * r ^ n ≤ M) (ht : t ∈ Ioo (-(r / 2)) (r / 2)) :
    HasDerivAt (fun t => ∑' n, a n * t ^ n) (∑' n, a (n + 1) * (n + 1) * t ^ n) t := by
  have hb : ∀ y ∈ Ioo (-(r / 2)) (r / 2), |y| ≤ r / 2 := fun y hy => (abs_lt.mpr hy).le
  have h0 : (0:ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
  have key := hasDerivAt_tsum_of_isPreconnected (polySeries_summable_deriv M r) isOpen_Ioo
    isPreconnected_Ioo (g := fun n t => a n * t ^ n) (g' := fun n t => a n * (n * t ^ (n - 1)))
    (fun n y _ => (hasDerivAt_pow n y).const_mul (a n))
    (fun n y hy => polySeries_deriv_bound hr h (hb y hy) n) h0
    (polySeries_summable h (hb 0 h0)).of_norm ht
  have hs : Summable fun n => a n * (n * t ^ (n - 1)) :=
    Summable.of_norm_bounded (polySeries_summable_deriv M r)
      (polySeries_deriv_bound hr h (hb t ht))
  rw [hs.tsum_eq_zero_add] at key
  convert! key using 1
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine tsum_congr fun n => ?_
  push_cast
  ring

lemma polySeries_summable_deriv' {a : ℕ → ℝ} {M r t : ℝ} (hr : 0 < r)
    (h : ∀ n, |a n| * r ^ n ≤ M) (ht : t ∈ Ioo (-(r / 2)) (r / 2)) :
    Summable fun n => a (n + 1) * (n + 1) * t ^ n := by
  have hs : Summable fun n => a n * (n * t ^ (n - 1)) :=
    Summable.of_norm_bounded (polySeries_summable_deriv M r)
      (polySeries_deriv_bound hr h (abs_lt.mpr ht).le)
  refine ((summable_nat_add_iff 1).mpr hs).congr fun n => ?_
  push_cast
  ring

/-- termwise identity `t * D + α * F = t * E` -/
lemma polySeries_combine {a b : ℕ → ℝ} {t α : ℝ}
    (h1 : Summable fun n => a (n + 1) * (n + 1) * t ^ n)
    (h2 : Summable fun n => a (n + 1) * t ^ (n + 1))
    (h : ∀ n : ℕ, a (n + 1) * (n + 1 + α) = b n) :
    t * (∑' n, a (n + 1) * (n + 1) * t ^ n) + α * (∑' n, a (n + 1) * t ^ (n + 1))
      = t * ∑' n, b n * t ^ n := by
  rw [← (h1.hasSum.mul_left t |>.add (h2.hasSum.mul_left α)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← h n, pow_succ]
  ring

theorem polySeries_family {k : ℕ} (p : Fin k → MvPolynomial (Fin k) ℝ) (G : ℝ) :
    ∃ r > (0:ℝ), ∀ (Λ : Type) [TopologicalSpace Λ] (g : Fin k → Λ → ℝ) (m : Fin k → ℕ → Λ → ℝ),
      (∀ i, Continuous (g i)) → (∀ i n, Continuous (m i n)) →
      (∀ i l, |g i l| ≤ G) → (∀ i n l, |m i n l| ≤ 1) →
      ∃ f : Fin k → Λ → ℝ → ℝ,
        (∀ i l, AnalyticOnNhd ℝ (f i l) (Ioo (-r) r)) ∧
        (∀ i, ContinuousOn (Function.uncurry (f i)) (univ ×ˢ Ioo (-r) r)) ∧
        (∀ i l, f i l 0 = m i 0 l * g i l) ∧
        -- algebraic unknowns
        (∀ i l, (∀ n, m i n l = 1) → ∀ t ∈ Ioo (-r) r,
          f i l t = g i l + t * MvPolynomial.eval (fun j => f j l t) (p i)) ∧
        -- Briot–Bouquet (singular) unknowns
        (∀ i l (a : ℝ), 0 < a → (∀ n : ℕ, m i n l = 1 / (n + a)) → ∀ t ∈ Ioo (-r) r,
          t * deriv (f i l) t + a * f i l t
            = g i l + t * MvPolynomial.eval (fun j => f j l t) (p i)) ∧
        -- regular ODE unknowns
        (∀ i l, m i 0 l = 1 → (∀ n : ℕ, m i (n + 1) l = 1 / (n + 1)) → ∀ t ∈ Ioo (-r) r,
          HasDerivAt (f i l) (MvPolynomial.eval (fun j => f j l t) (p i)) t) := by
  choose B hB0 hB using fun i => polySeries_aeval_bound (|G| + 1) (p i)
  have hS0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB0 i
  set ρ : ℝ := 1 / (1 + ∑ i, B i) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρB : ∀ i, ρ * B i ≤ 1 := by
    intro i
    rw [hρdef, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    have := Finset.single_le_sum (fun i _ => hB0 i) (Finset.mem_univ i)
    linarith
  refine ⟨ρ / 2, half_pos hρ, ?_⟩
  intro Λ _ g m hg hm hgG hm1
  set S : Λ → Fin k → PowerSeries ℝ :=
    fun l => polySeriesSol p (fun i n => m i n l) (fun i => g i l) with hSdef
  have hS0' : ∀ l i, PowerSeries.coeff 0 (S l i) = m i 0 l * g i l :=
    fun l i => polySeriesSol_zero p _ _ i
  have hSs : ∀ l i n, PowerSeries.coeff (n + 1) (S l i)
      = m i (n + 1) l * PowerSeries.coeff n (MvPolynomial.aeval (S l) (p i)) :=
    fun l i n => polySeriesSol_succ p _ _ i n
  have hcb : ∀ l i n, |PowerSeries.coeff n (S l i)| * ρ ^ n ≤ |G| + 1 := by
    intro l i n
    refine polySeriesSol_coeff_bound p _ _ hρ (fun N => ?_) i n
    refine polySeriesSol_bound p _ _ hρ.le le_rfl (fun i => hgG i l) (fun i n => hm1 i n l) ?_ N
    intro N c hc i
    exact (mul_le_mul_of_nonneg_left (hB i ρ hρ.le N c hc) hρ.le).trans (hρB i)
  have hcont : ∀ i n, Continuous fun l => PowerSeries.coeff n (S l i) :=
    fun i n => polySeriesSol_continuous p m g hg hm i n
  clear_value S
  set f : Fin k → Λ → ℝ → ℝ := fun i l t => ∑' n, PowerSeries.coeff n (S l i) * t ^ n with hf
  have habs : ∀ t ∈ Ioo (-(ρ / 2)) (ρ / 2), |t| ≤ ρ / 2 := fun t ht => (abs_lt.mpr ht).le
  have hsum : ∀ l i, ∀ t ∈ Ioo (-(ρ / 2)) (ρ / 2),
      Summable fun n => ‖PowerSeries.coeff n (S l i) * t ^ n‖ :=
    fun l i t ht => polySeries_summable (hcb l i) (habs t ht)
  have hev : ∀ l i, ∀ t ∈ Ioo (-(ρ / 2)) (ρ / 2),
      (Summable fun n => PowerSeries.coeff n (MvPolynomial.aeval (S l) (p i)) * t ^ n) ∧
      ∑' n, PowerSeries.coeff n (MvPolynomial.aeval (S l) (p i)) * t ^ n
        = MvPolynomial.eval (fun j => f j l t) (p i) := by
    intro l i t ht
    have h := polySeries_aeval_eval (S l) t (fun i => hsum l i t ht) (p i)
    exact ⟨h.1.of_norm, h.2⟩
  have hder : ∀ l i, ∀ t ∈ Ioo (-(ρ / 2)) (ρ / 2), HasDerivAt (f i l)
      (∑' n, PowerSeries.coeff (n + 1) (S l i) * (n + 1) * t ^ n) t :=
    fun l i t ht =>
      polySeries_hasDerivAt (a := fun n => PowerSeries.coeff n (S l i)) hρ (hcb l i) ht
  have hsplit : ∀ l i, ∀ t ∈ Ioo (-(ρ / 2)) (ρ / 2), f i l t = PowerSeries.coeff 0 (S l i) +
      ∑' n, PowerSeries.coeff (n + 1) (S l i) * t ^ (n + 1) := by
    intro l i t ht
    have := (hsum l i t ht).of_norm.tsum_eq_zero_add
    rw [pow_zero, mul_one] at this
    exact this
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l
    exact (polySeries_analytic hρ (hcb l i)).mono
      (Ioo_subset_Ioo (by linarith) (by linarith))
  · intro i
    have : ContinuousOn (fun x : Λ × ℝ => ∑' n, PowerSeries.coeff n (S x.1 i) * x.2 ^ n)
        (univ ×ˢ Ioo (-(ρ / 2)) (ρ / 2)) := by
      refine continuousOn_tsum (u := fun n => (|G| + 1) * (1 / 2) ^ n) (fun n => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) ?_
      · exact (((hcont i n).comp continuous_fst).mul (continuous_snd.pow n)).continuousOn
      · intro n x hx
        exact polySeries_term_bound (hcb x.1 i) (habs x.2 hx.2) n
    exact this
  · intro i l
    rw [hsplit l i 0 ⟨by linarith, by linarith⟩, hS0' l i]
    simp
  · intro i l h1 t ht
    rw [hsplit l i t ht, hS0', h1 0, one_mul, ← (hev l i t ht).2, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n => ?_
    rw [hSs, h1 (n + 1), pow_succ]
    ring
  · intro i l a ha h1 t ht
    have hs1 : Summable fun n => PowerSeries.coeff (n + 1) (S l i) * (n + 1) * t ^ n :=
      polySeries_summable_deriv' (a := fun n => PowerSeries.coeff n (S l i)) hρ (hcb l i) ht
    have hs2 : Summable fun n => PowerSeries.coeff (n + 1) (S l i) * t ^ (n + 1) :=
      (summable_nat_add_iff 1).mpr (hsum l i t ht).of_norm
    have hs3 := polySeries_combine (a := fun n => PowerSeries.coeff n (S l i))
      (b := fun n => PowerSeries.coeff n (MvPolynomial.aeval (S l) (p i))) (α := a) hs1 hs2
      (fun n => by
        have h2 : (n : ℝ) + 1 + a ≠ 0 := by positivity
        simp only [hSs, h1 (n + 1)]
        push_cast
        field_simp)
    have h4 : a * (1 / (((0 : ℕ) : ℝ) + a) * g i l) = g i l := by
      rw [Nat.cast_zero, zero_add]
      field_simp
    rw [(hder l i t ht).deriv, hsplit l i t ht, hS0', h1 0, ← (hev l i t ht).2, mul_add, h4,
      ← hs3]
    ring
  · intro i l h0 h1 t ht
    rw [← (hev l i t ht).2]
    have h := hder l i t ht
    convert! h using 1
    refine tsum_congr fun n => ?_
    rw [hSs, h1 n]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

end LarsonPenston
