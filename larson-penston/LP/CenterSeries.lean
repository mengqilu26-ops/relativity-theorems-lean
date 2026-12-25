import LP.PolySeries
/-!
# The analytic solutions at the centre
-/
open Set Filter Topology
namespace LarsonPenston

private theorem centerSeries_aux {lam G₀ : ℝ} (hl : 0 < lam) :
    ∃ r > (0:ℝ), ∃ j κ h : ℝ → ℝ,
      AnalyticOnNhd ℝ j (Ioo (-r) r) ∧ AnalyticOnNhd ℝ κ (Ioo (-r) r) ∧
      ∀ t ∈ Ioo (-r) r,
        h t * (((3 - t * j t) / lam) ^ 2 - t) = 1 ∧
        2 * t * deriv j t + 5 * j t = t * j t ^ 2 - 2 * (3 - t * j t) *
          (1 - ((3 - t * j t) / lam) ^ 2 * (G₀ + t * (κ t + G₀ / 3 * j t))) * h t ∧
        2 * t * deriv κ t + 2 * κ t = - t * j t * (κ t + G₀ / 3 * j t) - G₀ / 3 *
          (t * j t ^ 2 - 2 * (3 - t * j t) *
          (1 - ((3 - t * j t) / lam) ^ 2 * (G₀ + t * (κ t + G₀ / 3 * j t))) * h t) := by
  -- unknowns: 0 = t, 1 = j, 2 = κ, 3 = h
  let X : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
  let J : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
  let K : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
  let H : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3
  let c : ℝ → MvPolynomial (Fin 4) ℝ := MvPolynomial.C
  let Ga : MvPolynomial (Fin 4) ℝ := K + c (G₀ / 3) * J
  let B : MvPolynomial (Fin 4) ℝ := 1 + c (1 / lam ^ 2) * (6 * J - X * J ^ 2)
  let A : MvPolynomial (Fin 4) ℝ :=
    - c (9 / lam ^ 2) * Ga + c (1 / lam ^ 2) * (6 * J - X * J ^ 2) * (c G₀ + X * Ga)
  let S : MvPolynomial (Fin 4) ℝ :=
    J ^ 2 + 2 * J * (c (1 - 9 * G₀ / lam ^ 2) + X * A) * H - 6 * A * H
      - 6 * c ((1 - 9 * G₀ / lam ^ 2) * (lam ^ 2 / 9)) * H * B
  let c0 : ℝ := -6 * (1 - 9 * G₀ / lam ^ 2) * (lam ^ 2 / 9)
  let p : Fin 4 → MvPolynomial (Fin 4) ℝ :=
    ![1, c (1/2) * S, - c (1/2) * J * Ga - c (G₀ / 6) * S, c (lam ^ 2 / 9) * H * B]
  let g : Fin 4 → ℝ := ![0, c0 / 2, - G₀ / 6 * c0, lam ^ 2 / 9]
  let m : Fin 4 → ℕ → ℝ :=
    ![fun _ => 1, fun n => 1 / (n + 5 / 2), fun n => 1 / (n + 1), fun _ => 1]
  have hm : ∀ i n, |m i n| ≤ 1 := by
    intro i n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    fin_cases i
    · simp [m]
    · simp only [m]
      show |(1:ℝ) / (n + 5 / 2)| ≤ 1
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    · show |(1:ℝ) / (n + 1)| ≤ 1
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    · simp [m]
  obtain ⟨r, hr, Hr⟩ := polySeries_family p (∑ i, |g i|)
  obtain ⟨f, han, -, -, halg, hbb, -⟩ := Hr Unit (fun i _ => g i) (fun i n _ => m i n)
    (fun i => continuous_const) (fun i n => continuous_const)
    (fun i _ => Finset.single_le_sum (f := fun i => |g i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)) (fun i n _ => hm i n)
  have hX : ∀ t ∈ Ioo (-r) r, f 0 () t = t := by
    intro t ht
    have := halg 0 () (fun n => rfl) t ht
    simpa [g, p] using this
  refine ⟨r, hr, f 1 (), f 2 (), f 3 (), han 1 (), han 2 (), fun t ht => ?_⟩
  have h3 := halg 3 () (fun n => rfl) t ht
  have h1 := hbb 1 () (5/2) (by norm_num) (fun n => rfl) t ht
  have h2 := hbb 2 () 1 (by norm_num) (fun n => rfl) t ht
  have hx := hX t ht
  simp only [p, g, S, A, B, Ga, X, J, K, H, c, c0, Matrix.cons_val, map_add, map_mul, map_sub,
    map_neg, map_pow, map_one, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C, hx] at h1 h2 h3
  generalize f 1 () t = j at *
  generalize f 2 () t = κ at *
  generalize f 3 () t = h at *
  generalize deriv (f 1 ()) t = j' at *
  generalize deriv (f 2 ()) t = κ' at *
  have hh : h * (((3 - t * j) / lam) ^ 2 - t) = 1 := by
    have : h * (((3 - t * j) / lam) ^ 2 - t) - 1 = (9 / lam ^ 2) * (h - (lam ^ 2 / 9 + t *
       (lam ^ 2 / 9 * h * (1 + 1 / lam ^ 2 * (6 * j - t * j ^ 2))))) := by
      field_simp; ring
    rw [← h3] at this
    linarith
  refine ⟨hh, ?_, ?_⟩
  · linear_combination 2 * h1 + 6 * (1 - 9 * G₀ / lam ^ 2) * h3
  · linear_combination 2 * h2 - 2 * G₀ * (1 - 9 * G₀ / lam ^ 2) * h3

/-- For every `G₀ > 0` there is a solution, analytic in `q = (y/lam)^2` at `q = 0`, with `M = 3/lam`
and `P/q = G₀` at `q = 0`. -/
theorem exists_center_series {lam G₀ : ℝ} (hl : 0 < lam) (hG : 0 < G₀) :
    ∃ ε > (0:ℝ), ∃ m g : ℝ → ℝ, AnalyticAt ℝ m 0 ∧ AnalyticAt ℝ g 0 ∧ m 0 = 3 / lam ∧ g 0 = G₀ ∧
      ∀ q ∈ Ioo 0 ε, SolAt lam m (fun x => x * g x) q ∧ q < m q ^ 2 := by
  obtain ⟨r, hr, j, κ, h, hj, hκ, H⟩ := centerSeries_aux (G₀ := G₀) hl
  have h0r : (0:ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have am : AnalyticAt ℝ (fun q => (3 - q * j q) / lam) 0 :=
    (analyticAt_const.sub (analyticAt_id.mul (hj 0 h0r))).div analyticAt_const hl.ne'
  have ag : AnalyticAt ℝ (fun q => G₀ + q * (κ q + G₀ / 3 * j q)) 0 :=
    analyticAt_const.add (analyticAt_id.mul
      ((hκ 0 h0r).add (analyticAt_const.mul (hj 0 h0r))))
  have hev : ∀ᶠ q in 𝓝 (0:ℝ), q < ((3 - q * j q) / lam) ^ 2 := by
    have hc := (am.continuousAt.pow 2)
    refine continuousAt_id.eventually_lt hc ?_
    show (0:ℝ) < ((3 - 0 * j 0) / lam) ^ 2
    have : (3 - 0 * j 0) / lam = 3 / lam := by ring
    rw [this]; positivity
  obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min r δ, lt_min hr hδ, _, _, am, ag, by simp, by simp, fun q hq => ?_⟩
  have hq0 : 0 < q := hq.1
  have hqr : q ∈ Ioo (-r) r := ⟨by linarith, hq.2.trans_le (min_le_left _ _)⟩
  have hlt : q < ((3 - q * j q) / lam) ^ 2 := Hδ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hq.2.trans_le (min_le_right _ _))
  refine ⟨?_, hlt⟩
  obtain ⟨e1, e2, e3⟩ := H q hqr
  have dj : HasDerivAt j (deriv j q) q := (hj q hqr).differentiableAt.hasDerivAt
  have dκ : HasDerivAt κ (deriv κ q) q := (hκ q hqr).differentiableAt.hasDerivAt
  have hD : ((3 - q * j q) / lam) ^ 2 - q ≠ 0 := (sub_pos.mpr hlt).ne'
  have hh : ∀ x : ℝ, x / (((3 - q * j q) / lam) ^ 2 - q) = x * h q := by
    intro x
    rw [div_eq_iff hD]; linear_combination (-x) * e1
  constructor
  · have d := (((hasDerivAt_const q (3:ℝ)).fun_sub ((hasDerivAt_id' q).fun_mul dj)).div_const lam)
    refine d.congr_deriv ?_
    unfold fM
    rw [hh, eq_div_iff (by positivity)]
    generalize deriv j q = j' at *
    generalize deriv κ q = κ' at *
    generalize κ q = k at *
    generalize h q = h at *
    generalize j q = j at *
    have : lam * ((3 - q * j) / lam) = 3 - q * j := by field_simp
    rw [this]
    linear_combination (-q / lam) * e2 -
      2 * ((3 - q * j) / lam) * e1
  · have d := (hasDerivAt_id' q).fun_mul ((hasDerivAt_const q G₀).fun_add
      ((hasDerivAt_id' q).fun_mul (dκ.fun_add (dj.const_mul (G₀ / 3)))))
    refine d.congr_deriv ?_
    unfold fP
    rw [eq_div_iff (by positivity)]
    generalize deriv j q = j' at *
    generalize deriv κ q = κ' at *
    generalize κ q = k at *
    generalize h q = h at *
    generalize j q = j at *
    have : lam * ((3 - q * j) / lam) = 3 - q * j := by field_simp
    rw [this]
    linear_combination q ^ 2 * e3 + G₀ / 3 * q ^ 2 * e2

end LarsonPenston
