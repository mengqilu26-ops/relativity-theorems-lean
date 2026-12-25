import LP.Core
import LP.PDE
/-!
# The Guo–Hadžić–Jang theorem: existence of the Larson–Penston solution
-/
open Set Filter Topology
open scoped InnerProductSpace Gradient ContDiff Laplacian
namespace LarsonPenston

/-- The profile equations in the variable `Y = y²` from the reduced system in `q = Y / lam²`. -/
private theorem main_profile {lam Y : ℝ} {M G : ℝ → ℝ} (hl : 0 < lam) (hY : 0 < Y)
    (hM : DifferentiableAt ℝ M (Y / lam ^ 2)) (hG : DifferentiableAt ℝ G (Y / lam ^ 2))
    (hMpos : 0 < M (Y / lam ^ 2))
    (e1 : 2 * (Y / lam ^ 2) * (M (Y / lam ^ 2) ^ 2 - Y / lam ^ 2) * deriv M (Y / lam ^ 2) =
        M (Y / lam ^ 2) * (1 - lam * M (Y / lam ^ 2)) * (M (Y / lam ^ 2) ^ 2 - Y / lam ^ 2)
          + 2 * M (Y / lam ^ 2) ^ 3 * (1 - Y / lam ^ 2 * G (Y / lam ^ 2)))
    (e2 : 2 * (Y / lam ^ 2) * deriv G (Y / lam ^ 2) =
        G (Y / lam ^ 2) * (lam * M (Y / lam ^ 2) - 3)) :
    let w := fun Y => 1 / (lam * M (Y / lam ^ 2))
    let g := fun Y => M (Y / lam ^ 2) * G (Y / lam ^ 2) / lam
    2 * Y * (deriv g Y * w Y + g Y * deriv w Y) = g Y - 3 * g Y * w Y ∧
    g Y * w Y * (w Y + 2 * Y * deriv w Y - 1) + 2 * deriv g Y + 2 * g Y ^ 2 * w Y = 0 := by
  intro w g
  have hd : HasDerivAt (fun Y => Y / lam ^ 2) (1 / lam ^ 2) Y := (hasDerivAt_id' Y).div_const _
  have hM' : HasDerivAt (fun Y => M (Y / lam ^ 2)) (deriv M (Y / lam ^ 2) * (1 / lam ^ 2)) Y :=
    hM.hasDerivAt.comp Y hd
  have hG' : HasDerivAt (fun Y => G (Y / lam ^ 2)) (deriv G (Y / lam ^ 2) * (1 / lam ^ 2)) Y :=
    hG.hasDerivAt.comp Y hd
  have hw : HasDerivAt w _ Y :=
    (hasDerivAt_const Y (1:ℝ)).fun_div (hM'.const_mul lam) (by positivity)
  have hg : HasDerivAt g _ Y := (hM'.fun_mul hG').div_const lam
  rw [hw.deriv, hg.deriv]
  simp only [w, g]
  have hq : 0 < Y / lam ^ 2 := by positivity
  have hYq : Y = lam ^ 2 * (Y / lam ^ 2) := by field_simp
  generalize Y / lam ^ 2 = q at *
  subst hYq
  generalize deriv M q = M' at *
  generalize deriv G q = G' at *
  generalize M q = m at *
  generalize G q = γ at *
  constructor
  · field_simp
    linear_combination m * e2
  · field_simp
    refine mul_left_cancel₀ hq.ne' ?_
    linear_combination γ * e1 + m ^ 3 * e2

/-- The self-similar ODE system from the profile equations in `Y = y²`. -/
private theorem main_ode {w g : ℝ → ℝ} {y : ℝ} (hy : 0 < y)
    (hw : DifferentiableAt ℝ w (y ^ 2)) (hg : DifferentiableAt ℝ g (y ^ 2)) (hgpos : 0 < g (y ^ 2))
    (h1 : 2 * y ^ 2 * (deriv g (y ^ 2) * w (y ^ 2) + g (y ^ 2) * deriv w (y ^ 2)) =
      g (y ^ 2) - 3 * g (y ^ 2) * w (y ^ 2))
    (h2 : g (y ^ 2) * w (y ^ 2) * (w (y ^ 2) + 2 * y ^ 2 * deriv w (y ^ 2) - 1)
      + 2 * deriv g (y ^ 2) + 2 * g (y ^ 2) ^ 2 * w (y ^ 2) = 0) :
    SelfSimilarODE (fun y => g (y ^ 2) / (2 * Real.pi)) (fun y => y * (w (y ^ 2) - 1)) y := by
  have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have hw' : HasDerivAt (fun y => w (y ^ 2)) (deriv w (y ^ 2) * (2 * y)) y :=
    HasDerivAt.comp (h₂ := w) y hw.hasDerivAt hd
  have hg' : HasDerivAt (fun y => g (y ^ 2)) (deriv g (y ^ 2) * (2 * y)) y :=
    HasDerivAt.comp (h₂ := g) y hg.hasDerivAt hd
  have hu := (hasDerivAt_id' y).fun_mul (hw'.sub_const 1)
  have hr := hg'.div_const (2 * Real.pi)
  have hpi := Real.pi_pos
  constructor
  · rw [hu.deriv, hr.deriv]
    field_simp
    linear_combination h1
  · rw [hu.deriv, hr.deriv]
    field_simp
    linear_combination 2 * y * h2

/-- **Larson–Penston self-similar gravitational collapse** (Guo–Hadžić–Jang 2021). -/
theorem larson_penston_collapse :
    ∃ ρt ut : ℝ → ℝ,
      -- real-analytic profiles on `[0,∞)`, regular at the centre, positive density
      AnalyticOnNhd ℝ ρt (Ici 0) ∧ AnalyticOnNhd ℝ ut (Ici 0) ∧
      (∀ y, 0 ≤ y → 0 < ρt y) ∧ ut 0 = 0 ∧
      -- the self-similar system
      (∀ y, 0 < y → SelfSimilarODE ρt ut y) ∧
      -- exactly one sonic point; it lies in `(2,3)` and is crossed along the Larson–Penston
      -- branch, `ũ'(y⋆) = -1/y⋆` (on the other, Hunter, branch `ũ'(y⋆) = 1/y⋆ - 1`)
      (∃ ystar : ℝ, 2 < ystar ∧ ystar < 3 ∧ (∀ y, 0 ≤ y → ((ut y + y) ^ 2 = 1 ↔ y = ystar)) ∧
        HasDerivAt ut (-1 / ystar) ystar) ∧
      -- far field: `y² ρ̃` and `ũ` have finite non-zero limits, and `ρ(t,x) → a / |x|²`
      (∃ a : ℝ, 0 < a ∧ Tendsto (fun y => y ^ 2 * ρt y) atTop (𝓝 a) ∧
        ∀ x : E3, x ≠ 0 → Tendsto (fun t => ssDensity ρt t x) (𝓝[<] 0) (𝓝 (a / ‖x‖ ^ 2))) ∧
      (∃ b : ℝ, b ≠ 0 ∧ Tendsto ut atTop (𝓝 b)) ∧
      -- a smooth solution of the isothermal Euler–Poisson system on `ℝ³` for `t < 0`
      (∃ Φ : ℝ → E3 → ℝ,
        ContDiffOn ℝ ∞ (fun z : ℝ × E3 => ssDensity ρt z.1 z.2) (Iio 0 ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E3 => ssVelocity ut z.1 z.2) (Iio 0 ×ˢ univ) ∧
        ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Φ z.1 z.2) (Iio 0 ×ˢ univ) ∧
        IsothermalEulerPoisson (Iio 0) (ssDensity ρt) (ssDensity ρt) Φ (ssVelocity ut)) ∧
      -- blow-up of the central density
      (∀ t < 0, ssDensity ρt t 0 = ρt 0 * ((-t) ^ 2)⁻¹) ∧
      Tendsto (fun t => ssDensity ρt t 0) (𝓝[<] 0) atTop := by
  obtain ⟨lam, hl, M, G, aM, aG, hpos, hM1, hdM1, hsL, hsR, e1, e2, ⟨a, ha, hla⟩, b, hb, hlb⟩ :=
    exists_reduced_solution
  have hl0 : 0 < lam := by linarith [hl.1]
  have hpi := Real.pi_pos
  let w : ℝ → ℝ := fun Y => 1 / (lam * M (Y / lam ^ 2))
  let g : ℝ → ℝ := fun Y => M (Y / lam ^ 2) * G (Y / lam ^ 2) / lam
  have hq0 : ∀ Y : ℝ, 0 ≤ Y → 0 ≤ Y / lam ^ 2 := fun Y hY => by positivity
  have aq : ∀ Y : ℝ, AnalyticAt ℝ (fun Y : ℝ => Y / lam ^ 2) Y := fun Y =>
    analyticAt_id.fun_div analyticAt_const (by positivity)
  have aM' : ∀ Y ∈ Ici (0:ℝ), AnalyticAt ℝ (fun Y => M (Y / lam ^ 2)) Y := fun Y hY =>
    AnalyticAt.fun_comp (g := M) (f := fun Y => Y / lam ^ 2) (aM _ (hq0 Y hY)) (aq Y)
  have aG' : ∀ Y ∈ Ici (0:ℝ), AnalyticAt ℝ (fun Y => G (Y / lam ^ 2)) Y := fun Y hY =>
    AnalyticAt.fun_comp (g := G) (f := fun Y => Y / lam ^ 2) (aG _ (hq0 Y hY)) (aq Y)
  have aw : AnalyticOnNhd ℝ w (Ici 0) := fun Y hY => by
    have := (hpos _ (hq0 Y hY)).1
    exact analyticAt_const.fun_div (analyticAt_const.fun_mul (aM' Y hY)) (by positivity)
  have ag : AnalyticOnNhd ℝ g (Ici 0) := fun Y hY =>
    ((aM' Y hY).fun_mul (aG' Y hY)).fun_div analyticAt_const hl0.ne'
  have wpos : ∀ Y, 0 ≤ Y → 0 < w Y := fun Y hY => by
    have := (hpos _ (hq0 Y hY)).1
    positivity
  have gpos : ∀ Y, 0 ≤ Y → 0 < g Y := fun Y hY => by
    have h1 := (hpos _ (hq0 Y hY)).1
    have h2 := (hpos _ (hq0 Y hY)).2
    positivity
  have hprof : ∀ Y, 0 < Y → 2 * Y * (deriv g Y * w Y + g Y * deriv w Y) = g Y - 3 * g Y * w Y ∧
      g Y * w Y * (w Y + 2 * Y * deriv w Y - 1) + 2 * deriv g Y + 2 * g Y ^ 2 * w Y = 0 := by
    intro Y hY
    have hq : 0 < Y / lam ^ 2 := by positivity
    exact main_profile hl0 hY (aM _ hq.le).differentiableAt (aG _ hq.le).differentiableAt
      (hpos _ hq.le).1 (e1 _ hq) (e2 _ hq)
  obtain ⟨Φ, hΦ⟩ := euler_poisson_of_profile aw ag gpos (fun Y hY => (hprof Y hY).1)
    (fun Y hY => (hprof Y hY).2)
  have asq : ∀ y : ℝ, AnalyticAt ℝ (fun y : ℝ => y ^ 2) y := fun y => analyticAt_id.fun_pow 2
  -- limit of `M` at infinity
  have limq : Tendsto (fun y : ℝ => y ^ 2 / lam ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity)
  have limMinv : Tendsto (fun q => 1 / M q) atTop (𝓝 lam) := by
    have h1 : Tendsto (fun q => (Real.sqrt q)⁻¹ * (Real.sqrt q * (lam - 1 / M q))) atTop
        (𝓝 (0 * b)) :=
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul hlb
    have h2 := h1.const_sub lam
    rw [zero_mul, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq
    have : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    rw [← mul_assoc, inv_mul_cancel₀ this]; ring
  have limM : Tendsto M atTop (𝓝 (1 / lam)) := by
    have := limMinv.inv₀ hl0.ne'
    simpa using this
  have limρ : Tendsto (fun y : ℝ => y ^ 2 * (g (y ^ 2) / (2 * Real.pi))) atTop
      (𝓝 (a / (2 * Real.pi))) := by
    have h1 := (((limM.mul hla).const_mul lam).div_const (2 * Real.pi)).comp limq
    have h2 : lam * (1 / lam * a) / (2 * Real.pi) = a / (2 * Real.pi) := by field_simp
    rw [h2] at h1
    refine h1.congr fun y => ?_
    simp only [g, Function.comp]
    field_simp
  have limu : Tendsto (fun y : ℝ => y * (w (y ^ 2) - 1)) atTop (𝓝 (-b)) := by
    have h1 := (hlb.comp limq).neg
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have hs : Real.sqrt (y ^ 2 / lam ^ 2) = y / lam := by
      rw [← div_pow, Real.sqrt_sq (by positivity)]
    have := (hpos _ (hq0 (y ^ 2) (by positivity))).1
    simp only [w, Function.comp, hs]
    field_simp
    ring
  refine ⟨fun y => g (y ^ 2) / (2 * Real.pi), fun y => y * (w (y ^ 2) - 1),
    ?_, ?_, ?_, ?_, ?_, ⟨lam, hl.1, hl.2, ?_, ?_⟩, ⟨a / (2 * Real.pi), by positivity, limρ, ?_⟩,
    ⟨-b, by linarith, limu⟩, ⟨Φ, hΦ⟩, ?_, ?_⟩
  · intro y _
    exact (AnalyticAt.fun_comp (g := g) (f := fun y => y ^ 2) (ag _ (sq_nonneg y)) (asq y)).fun_div
      analyticAt_const (by positivity)
  · intro y _
    exact analyticAt_id.fun_mul ((AnalyticAt.fun_comp (g := w) (f := fun y => y ^ 2)
      (aw _ (sq_nonneg y)) (asq y)).fun_sub analyticAt_const)
  · intro y _
    have := gpos _ (sq_nonneg y)
    positivity
  · simp
  · intro y hy
    have hY : 0 < y ^ 2 := by positivity
    exact main_ode hy (aw _ hY.le).differentiableAt (ag _ hY.le).differentiableAt (gpos _ hY.le)
      (hprof _ hY).1 (hprof _ hY).2
  · intro y hy
    have hq := hq0 (y ^ 2) (sq_nonneg y)
    have hMp := (hpos _ hq).1
    have h1 : (y * (w (y ^ 2) - 1) + y) ^ 2 = (y ^ 2 / lam ^ 2) / M (y ^ 2 / lam ^ 2) ^ 2 := by
      simp only [w]
      field_simp
      ring
    have h2 : y ^ 2 / lam ^ 2 = 1 ↔ y = lam := by
      rw [div_eq_one_iff_eq (by positivity)]
      exact pow_left_inj₀ hy hl0.le two_ne_zero
    rw [h1, div_eq_one_iff_eq (by positivity), ← h2]
    constructor
    · intro h
      rcases lt_trichotomy (y ^ 2 / lam ^ 2) 1 with h3 | h3 | h3
      · exact absurd h (hsL _ ⟨hq, h3⟩).ne
      · exact h3
      · exact absurd h (hsR _ h3).ne'
    · intro h; rw [h, hM1]; norm_num
  · have hq1 : lam ^ 2 / lam ^ 2 = 1 := div_self (by positivity)
    have hd : HasDerivAt (fun Y => Y / lam ^ 2) (1 / lam ^ 2) (lam ^ 2) :=
      (hasDerivAt_id' _).div_const _
    have hM' : HasDerivAt (fun Y => M (Y / lam ^ 2)) ((1 - lam / 2) * (1 / lam ^ 2)) (lam ^ 2) :=
      HasDerivAt.comp (h₂ := M) (lam ^ 2) (by rw [hq1]; exact hdM1) hd
    have hw : HasDerivAt w _ (lam ^ 2) :=
      (hasDerivAt_const (lam ^ 2) (1:ℝ)).fun_div (hM'.const_mul lam)
        (by rw [hq1, hM1]; positivity)
    have hy2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * lam) lam := by simpa using hasDerivAt_pow 2 lam
    have hu := (hasDerivAt_id' lam).fun_mul ((HasDerivAt.comp (h₂ := w) (h := fun y : ℝ => y ^ 2) lam hw hy2).sub_const 1)
    have hwl : (w ∘ fun y : ℝ => y ^ 2) lam = 1 / lam := by
      change 1 / (lam * M (lam ^ 2 / lam ^ 2)) = 1 / lam
      rw [hq1, hM1, mul_one]
    rw [hwl, hq1, hM1] at hu
    refine HasDerivAt.congr_deriv hu ?_
    field_simp
    ring
  · intro x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : Tendsto (fun t : ℝ => ‖x‖ / (-t)) (𝓝[<] 0) atTop := by
      have h2 : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
        simpa using tendsto_neg_nhdsLT (a := (0:ℝ))
      exact (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hx0
    have h3 := (limρ.comp h1).div_const (‖x‖ ^ 2)
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t < 0 := ht
    have ht' : -t ≠ 0 := by linarith
    simp only [Function.comp, ssDensity]
    generalize g ((‖x‖ / -t) ^ 2) = z
    field_simp
  · intro t _
    simp [ssDensity, mul_comm]
  · have h2 : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa using tendsto_neg_nhdsLT (a := (0:ℝ))
    have h3 : Tendsto (fun t : ℝ => ((-t)⁻¹) ^ 2) (𝓝[<] 0) atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_inv_nhdsGT_zero.comp h2)
    have hg0 : 0 < g (0 ^ 2) / (2 * Real.pi) := by
      have := gpos (0 ^ 2) (by norm_num)
      positivity
    refine (h3.atTop_mul_const hg0).congr fun t => ?_
    simp [ssDensity]

end LarsonPenston
