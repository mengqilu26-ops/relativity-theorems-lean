/- Estimates of the individual terms. -/
import EV.TrickAuxC

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace TrickAux

theorem four_pi_le : 4 * π ≤ 13 := by have := Real.pi_lt_d2; linarith

/-- the twelve terms -/
theorem alg_bound (L Θ κ Z : ℝ) (x v y u J H G Δ B y' X' : E3) (A D E M dA dM dE dD : ℝ)
    (hL : 0 ≤ L) (hΘ : 0 ≤ Θ) (hκ : 1 ≤ κ) (hZ : 0 ≤ Z) (hE : 1 ≤ E) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hD0 : 0 < D) (hDκ : 1 / D ≤ κ) (hM0 : 0 ≤ M) (hM : M ≤ 5 * Θ) (hv : ‖v‖ ≤ E)
    (hJ : ‖J‖ ≤ Θ) (hxJ : ‖x‖ * ‖J‖ ≤ L) (hH : ‖H‖ ≤ 18 * L) (hG : ‖G‖ ≤ 31 * E * L)
    (hΔ : ‖Δ‖ ≤ 7 * E * Θ * ‖y‖) (hB : ‖x‖ * ‖B‖ ≤ 62 * L ^ 2)
    (hy' : ‖y'‖ ≤ Z + 75 * E * L * ‖y‖) (hu : ‖u‖ ≤ Z + 13 * E * κ * L * ‖y‖)
    (hX' : ‖X'‖ ≤ A * D)
    (hdA : |dA| ≤ 26 * κ * L * ‖y‖) (hdM : |dM| * ‖x‖ ≤ 26 * Θ * ‖y‖) (hdE : |dE| ≤ 31 * E * L)
    (hdD : |dD| ≤ 62 * L * D) :
    ‖(4 * π * A) • Δ
      + dA • G + (4 * π * A * ⟪J, u⟫) • x - (A * ⟪v, u⟫ / E) • H + (4 * π * A * ⟪J, v⟫) • y
      - (A * E * dM) • x - (A * E * M) • y - (4 * π * ⟪x, y⟫ * dE / D) • J
      + (4 * π * E * ⟪x, y⟫ * dD / D ^ 2) • J - (4 * π * E / D * ⟪X', y⟫) • J
      - (4 * π * E / D * ⟪x, y'⟫) • J
      - (4 * π * E / D * ⟪x, y⟫ * A) • B‖
      ≤ 10000 * κ ^ 2 * E ^ 2 * (Θ + L ^ 2) * ‖y‖ + 10000 * κ * E * L * Z := by
  have hE0 : 0 < E := by linarith
  have hκ0 : 0 < κ := by linarith
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hY := norm_nonneg y
  have hr := norm_nonneg x
  have hU := norm_nonneg u
  have hj := norm_nonneg J
  have hxy : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
  -- monomials
  have hκE : 1 ≤ κ * E := one_le_mul_of_one_le_of_one_le hκ hE
  have m1 : E * Θ * ‖y‖ ≤ κ ^ 2 * E ^ 2 * Θ * ‖y‖ := by
    have : E ≤ κ ^ 2 * E ^ 2 := by
      calc E = 1 * E := by ring
        _ ≤ (κ * (κ * E)) * E := by gcongr; exact one_le_mul_of_one_le_of_one_le hκ hκE
        _ = _ := by ring
    gcongr
  have m3 : κ * E ^ 2 * L ^ 2 * ‖y‖ ≤ κ ^ 2 * E ^ 2 * L ^ 2 * ‖y‖ := by
    have : κ * E ^ 2 ≤ κ ^ 2 * E ^ 2 := by
      calc κ * E ^ 2 = 1 * (κ * E ^ 2) := by ring
        _ ≤ κ * (κ * E ^ 2) := by gcongr
        _ = _ := by ring
    gcongr
  have m2 : κ * E * L ^ 2 * ‖y‖ ≤ κ ^ 2 * E ^ 2 * L ^ 2 * ‖y‖ := by
    have : κ * E ≤ κ ^ 2 * E ^ 2 := by
      calc κ * E = 1 * (κ * E) := by ring
        _ ≤ (κ * E) * (κ * E) := by gcongr
        _ = _ := by ring
    gcongr
  have m5 : L * Z ≤ κ * E * L * Z := by
    calc L * Z = 1 * (L * Z) := by ring
      _ ≤ (κ * E) * (L * Z) := by gcongr
      _ = _ := by ring
  have m6 : 0 ≤ κ * E * L * Z := by positivity
  have m7 : 0 ≤ κ ^ 2 * E ^ 2 * L ^ 2 * ‖y‖ := by positivity
  have m8 : 0 ≤ κ ^ 2 * E ^ 2 * Θ * ‖y‖ := by positivity
  have hDi : 0 < 1 / D := by positivity
  have t1 : ‖(4 * π * A) • Δ‖ ≤ 91 * (E * Θ * ‖y‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 4 * π * A * ‖Δ‖ ≤ 13 * 1 * (7 * E * Θ * ‖y‖) := by gcongr
      _ = _ := by ring
  have t2 : ‖dA • G‖ ≤ 806 * (κ * E * L ^ 2 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |dA| * ‖G‖ ≤ (26 * κ * L * ‖y‖) * (31 * E * L) := by gcongr
      _ = _ := by ring
  have t3 : ‖(4 * π * A * ⟪J, u⟫) • x‖ ≤ 13 * (L * Z) + 169 * (κ * E * L ^ 2 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * A)]
    calc 4 * π * A * |⟪J, u⟫| * ‖x‖ ≤ 13 * 1 * (‖J‖ * ‖u‖) * ‖x‖ := by
          gcongr; exact abs_real_inner_le_norm J u
      _ = 13 * (‖x‖ * ‖J‖) * ‖u‖ := by ring
      _ ≤ 13 * L * (Z + 13 * E * κ * L * ‖y‖) := by gcongr
      _ = _ := by ring
  have t4 : ‖(A * ⟪v, u⟫ / E) • H‖ ≤ 18 * (L * Z) + 234 * (κ * E * L ^ 2 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hE0, abs_of_nonneg hA0]
    calc A * |⟪v, u⟫| / E * ‖H‖ ≤ 1 * (E * ‖u‖) / E * (18 * L) := by
          gcongr; exact (abs_real_inner_le_norm v u).trans (by gcongr)
      _ = 18 * L * ‖u‖ := by field_simp
      _ ≤ 18 * L * (Z + 13 * E * κ * L * ‖y‖) := by gcongr
      _ = _ := by ring
  have t5 : ‖(4 * π * A * ⟪J, v⟫) • y‖ ≤ 13 * (E * Θ * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * A)]
    calc 4 * π * A * |⟪J, v⟫| * ‖y‖ ≤ 13 * 1 * (Θ * E) * ‖y‖ := by
          gcongr; exact (abs_real_inner_le_norm J v).trans (by gcongr)
      _ = _ := by ring
  have t6 : ‖(A * E * dM) • x‖ ≤ 26 * (E * Θ * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ A * E)]
    calc A * E * |dM| * ‖x‖ = A * E * (|dM| * ‖x‖) := by ring
      _ ≤ 1 * E * (26 * Θ * ‖y‖) := by gcongr
      _ = _ := by ring
  have t7 : ‖(A * E * M) • y‖ ≤ 5 * (E * Θ * ‖y‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc A * E * M * ‖y‖ ≤ 1 * E * (5 * Θ) * ‖y‖ := by gcongr
      _ = _ := by ring
  have t8 : ‖(4 * π * ⟪x, y⟫ * dE / D) • J‖ ≤ 403 * (κ * E * L ^ 2 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos hD0]
    calc 4 * π * |⟪x, y⟫| * |dE| / D * ‖J‖ = 4 * π * |⟪x, y⟫| * |dE| * (1 / D) * ‖J‖ := by ring
      _ ≤ 13 * (‖x‖ * ‖y‖) * (31 * E * L) * κ * ‖J‖ := by gcongr
      _ = 403 * (E * L * κ * ‖y‖) * (‖x‖ * ‖J‖) := by ring
      _ ≤ 403 * (E * L * κ * ‖y‖) * L := by gcongr
      _ = _ := by ring
  have t9 : ‖(4 * π * E * ⟪x, y⟫ * dD / D ^ 2) • J‖ ≤ 806 * (κ * E * L ^ 2 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 * π * E),
      abs_of_pos (by positivity : 0 < D ^ 2)]
    calc 4 * π * E * |⟪x, y⟫| * |dD| / D ^ 2 * ‖J‖
        ≤ 13 * E * (‖x‖ * ‖y‖) * (62 * L * D) / D ^ 2 * ‖J‖ := by gcongr
      _ = 806 * (E * L * ‖y‖) * (‖x‖ * ‖J‖) * (1 / D) := by field_simp; ring
      _ ≤ 806 * (E * L * ‖y‖) * L * κ := by gcongr
      _ = _ := by ring
  have t10 : ‖(4 * π * E / D * ⟪X', y⟫) • J‖ ≤ 13 * (E * Θ * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * E / D)]
    calc 4 * π * E / D * |⟪X', y⟫| * ‖J‖ ≤ 13 * E / D * (1 * D * ‖y‖) * Θ := by
          gcongr
          exact (abs_real_inner_le_norm X' y).trans (by gcongr; exact hX'.trans (by gcongr))
      _ = _ := by field_simp
  have t11 : ‖(4 * π * E / D * ⟪x, y'⟫) • J‖
      ≤ 13 * (κ * E * L * Z) + 975 * (κ * E ^ 2 * L ^ 2 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * π * E / D)]
    calc 4 * π * E / D * |⟪x, y'⟫| * ‖J‖ = 4 * π * E * (1 / D) * |⟪x, y'⟫| * ‖J‖ := by ring
      _ ≤ 13 * E * κ * (‖x‖ * ‖y'‖) * ‖J‖ := by gcongr; exact abs_real_inner_le_norm x y'
      _ = 13 * E * κ * (‖x‖ * ‖J‖) * ‖y'‖ := by ring
      _ ≤ 13 * E * κ * L * (Z + 75 * E * L * ‖y‖) := by gcongr
      _ = _ := by ring
  have t12 : ‖(4 * π * E / D * ⟪x, y⟫ * A) • B‖ ≤ 806 * (κ * E * L ^ 2 * ‖y‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hA0,
      abs_of_nonneg (by positivity : 0 ≤ 4 * π * E / D)]
    calc 4 * π * E / D * |⟪x, y⟫| * A * ‖B‖ = 4 * π * E * (1 / D) * |⟪x, y⟫| * A * ‖B‖ := by ring
      _ ≤ 13 * E * κ * (‖x‖ * ‖y‖) * 1 * ‖B‖ := by gcongr
      _ = 13 * E * κ * ‖y‖ * (‖x‖ * ‖B‖) := by ring
      _ ≤ 13 * E * κ * ‖y‖ * (62 * L ^ 2) := by gcongr
      _ = _ := by ring
  refine (norm_sum12 _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  have e : 10000 * κ ^ 2 * E ^ 2 * (Θ + L ^ 2) * ‖y‖ + 10000 * κ * E * L * Z
      = 10000 * (κ ^ 2 * E ^ 2 * Θ * ‖y‖) + 10000 * (κ ^ 2 * E ^ 2 * L ^ 2 * ‖y‖)
        + 10000 * (κ * E * L * Z) := by ring
  rw [e]
  linarith

section slice
variable {F S P : ℝ} {g : E3 → E3 → ℝ} {Θ : ℝ}

theorem x_rho_le (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) :
    ‖x‖ * rho g x ≤ Θ * S := by
  by_cases hx : ‖x‖ ≤ S
  · calc ‖x‖ * rho g x ≤ S * Θ := mul_le_mul hx (hΘ x) (h.rho_nonneg x) hS
      _ = _ := by ring
  · rw [h.rho_supp x (not_le.1 hx), mul_zero]; positivity

theorem mm_le0 (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) :
    mm g x ≤ 5 * Θ ∧ ‖x‖ * mm g x ≤ 5 * (Θ * S) := by
  have hp := four_pi_le
  have h0 := h.mm_le hS Θ hΘ 0 (by norm_num) x
  have h1 := h.mm_le hS Θ hΘ 1 (by norm_num) x
  simp only [pow_zero, one_mul, mul_one, pow_one] at h0 h1
  have h2 : 4 * π / 3 ≤ 5 := by linarith
  constructor
  · exact h0.trans (by gcongr)
  · calc _ ≤ _ := h1
      _ ≤ 5 * Θ * S := by gcongr
      _ = _ := by ring

theorem norm_HH_le (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) :
    ‖HH g x‖ ≤ 18 * (Θ * S) := by
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have h1 := (mm_le0 h hS hΘ0 hΘ x).2
  have h2 := (h.norm_PP_le x).trans (x_rho_le h hS hΘ0 hΘ x)
  have h3 : ‖(4 * π) • PP g x‖ ≤ 13 * (Θ * S) := by
    rw [norm_smul, Real.norm_of_nonneg hp0.le]; gcongr
  have h4 : ‖mm g x • x‖ ≤ 5 * (Θ * S) := by
    rw [norm_smul, Real.norm_of_nonneg (h.mm_nonneg x), mul_comm]; exact h1
  unfold HH
  linarith [norm_add_le (mm g x • x) ((4 * π) • PP g x)]

theorem x_JJ_le (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) :
    ‖x‖ * ‖JJ g x‖ ≤ Θ * S :=
  (mul_le_mul_of_nonneg_left (h.norm_JJ_le x) (norm_nonneg x)).trans (x_rho_le h hS hΘ0 hΘ x)

theorem norm_GG_le (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (x v : E3) :
    ‖GG g x v‖ ≤ 31 * en v * (Θ * S) := by
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hE := en_pos v
  have hv := (norm_lt_en v).le
  have h1 : ‖(4 * π * ⟪JJ g x, v⟫) • x‖ ≤ 13 * en v * (Θ * S) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hp0]
    calc 4 * π * |⟪JJ g x, v⟫| * ‖x‖ ≤ 13 * (‖JJ g x‖ * en v) * ‖x‖ := by
          gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = 13 * en v * (‖x‖ * ‖JJ g x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (x_JJ_le h hS hΘ0 hΘ x) (by positivity)
  have h2 : ‖en v • HH g x‖ ≤ en v * (18 * (Θ * S)) := by
    rw [norm_smul, Real.norm_of_nonneg hE.le]; gcongr; exact norm_HH_le h hS hΘ0 hΘ x
  unfold GG
  linarith [norm_sub_le ((4 * π * ⟪JJ g x, v⟫) • x) (en v • HH g x)]

theorem x_BB_le (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) :
    ‖x‖ * ‖BB g x‖ ≤ 62 * (Θ * S) ^ 2 := by
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hL : 0 ≤ Θ * S := by positivity
  have hr := norm_nonneg x
  have hm := h.mm_nonneg x
  have hq := h.prs_nonneg x
  have hρ := h.rho_nonneg x
  have h1 := x_JJ_le h hS hΘ0 hΘ x
  have h2 := x_rho_le h hS hΘ0 hΘ x
  have h3 := (h.norm_PP_le x).trans h2
  have h4 : ‖x‖ * (mm g x + 4 * π * prs g x) ≤ 18 * (Θ * S) := by
    have := (mm_le0 h hS hΘ0 hΘ x).2
    have h5 : ‖x‖ * (4 * π * prs g x) ≤ 13 * (Θ * S) := by
      calc ‖x‖ * (4 * π * prs g x) ≤ ‖x‖ * (13 * rho g x) := by gcongr; exact h.prs_le_rho x
        _ = 13 * (‖x‖ * rho g x) := by ring
        _ ≤ _ := by gcongr
    linarith
  have t1 : ‖(4 * π * ⟪JJ g x, x⟫) • JJ g x‖ * ‖x‖ ≤ 13 * (Θ * S) ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hp0]
    calc 4 * π * |⟪JJ g x, x⟫| * ‖JJ g x‖ * ‖x‖ ≤ 13 * (‖JJ g x‖ * ‖x‖) * ‖JJ g x‖ * ‖x‖ := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = 13 * (‖x‖ * ‖JJ g x‖) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t2 : ‖(mm g x + 4 * π * prs g x) • PP g x‖ * ‖x‖ ≤ 18 * (Θ * S) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (mm g x + 4 * π * prs g x) * ‖PP g x‖ * ‖x‖
        = (‖x‖ * (mm g x + 4 * π * prs g x)) * ‖PP g x‖ := by ring
      _ ≤ (18 * (Θ * S)) * (Θ * S) := by gcongr
      _ = _ := by ring
  have t3 : ‖(4 * π * ‖JJ g x‖ ^ 2) • x‖ * ‖x‖ ≤ 13 * (Θ * S) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc 4 * π * ‖JJ g x‖ ^ 2 * ‖x‖ * ‖x‖ = 4 * π * (‖x‖ * ‖JJ g x‖) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have t4 : ‖((mm g x + 4 * π * prs g x) * rho g x) • x‖ * ‖x‖ ≤ 18 * (Θ * S) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (mm g x + 4 * π * prs g x) * rho g x * ‖x‖ * ‖x‖
        = (‖x‖ * (mm g x + 4 * π * prs g x)) * (‖x‖ * rho g x) := by ring
      _ ≤ (18 * (Θ * S)) * (Θ * S) := by gcongr
      _ = _ := by ring
  have hn : ‖BB g x‖ ≤ ‖(4 * π * ⟪JJ g x, x⟫) • JJ g x‖ + ‖(mm g x + 4 * π * prs g x) • PP g x‖
      + ‖(4 * π * ‖JJ g x‖ ^ 2) • x‖ + ‖((mm g x + 4 * π * prs g x) * rho g x) • x‖ := by
    unfold BB
    exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
      (add_le_add_left (norm_sub_le _ _) _)) _)
  calc ‖x‖ * ‖BB g x‖ ≤ ‖x‖ * _ := mul_le_mul_of_nonneg_left hn hr
    _ ≤ _ := by linarith

theorem dA0_le (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ)
    (hD : ∀ x, 0 < DD g x) (x y : E3) :
    |dA0 g x y| * DD g x ≤ 26 * AA g x * (Θ * S) * ‖y‖ := by
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hA := Slice.AA_pos (g := g) x
  have hDx := hD x
  have hρ := h.rho_nonneg x
  have h2 := x_rho_le h hS hΘ0 hΘ x
  have h3 := (h.norm_PP_le x).trans h2
  have h4 : |rho g x * ⟪x, y⟫ + ⟪PP g x, y⟫| ≤ 2 * (Θ * S) * ‖y‖ := by
    have h5 : |rho g x * ⟪x, y⟫| ≤ (Θ * S) * ‖y‖ := by
      rw [abs_mul, abs_of_nonneg hρ]
      calc rho g x * |⟪x, y⟫| ≤ rho g x * (‖x‖ * ‖y‖) := by gcongr; exact abs_real_inner_le_norm _ _
        _ = (‖x‖ * rho g x) * ‖y‖ := by ring
        _ ≤ _ := by gcongr
    have h6 : |⟪PP g x, y⟫| ≤ (Θ * S) * ‖y‖ := (abs_real_inner_le_norm _ _).trans (by gcongr)
    linarith [abs_add_le (rho g x * ⟪x, y⟫) ⟪PP g x, y⟫]
  unfold dA0
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * π * AA g x / DD g x)]
  calc 4 * π * AA g x / DD g x * |rho g x * ⟪x, y⟫ + ⟪PP g x, y⟫| * DD g x
      = 4 * π * AA g x * |rho g x * ⟪x, y⟫ + ⟪PP g x, y⟫| := by field_simp
    _ ≤ 13 * AA g x * (2 * (Θ * S) * ‖y‖) := by gcongr
    _ = _ := by ring

theorem dD0_le (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ) (hΘ : ∀ x, rho g x ≤ Θ) (x y : E3) :
    |dD0 g x y| ≤ 23 * (Θ * S) * ‖y‖ + 13 * (Θ * S) * ‖y‖ := by
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hρ := h.rho_nonneg x
  have hm := h.mm_nonneg x
  have h2 := x_rho_le h hS hΘ0 hΘ x
  have h3 := (mm_le0 h hS hΘ0 hΘ x).2
  have h4 : |2 * mm g x - 8 * π * rho g x| ≤ 2 * mm g x + 26 * rho g x := by
    have : 8 * π * rho g x ≤ 26 * rho g x := by gcongr; linarith
    have h0 : 0 ≤ 8 * π * rho g x := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  unfold dD0
  rw [abs_mul]
  calc |2 * mm g x - 8 * π * rho g x| * |⟪x, y⟫| ≤ (2 * mm g x + 26 * rho g x) * (‖x‖ * ‖y‖) := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ = (2 * (‖x‖ * mm g x) + 26 * (‖x‖ * rho g x)) * ‖y‖ := by ring
    _ ≤ (2 * (5 * (Θ * S)) + 26 * (Θ * S)) * ‖y‖ := by gcongr
    _ = _ := by ring

theorem dM_le (h : Slice F S P g) (hc : ContDiff ℝ 1 (unc g)) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ)
    (hΘ : ∀ x, rho g x ≤ Θ) (x y : E3) :
    |fderiv ℝ (mm g) x y| * ‖x‖ ≤ 26 * Θ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp; positivity
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hρ := h.rho_nonneg x
  have hm := h.mm_nonneg x
  have h3 := (mm_le0 h hS hΘ0 hΘ x).1
  have h4 : |4 * π * rho g x - 3 * mm g x| ≤ 26 * Θ := by
    have : 4 * π * rho g x ≤ 13 * Θ := by gcongr; exact hΘ x
    have h0 : 0 ≤ 4 * π * rho g x := by positivity
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [h.fderiv_mm_radial hc x y hx, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ‖x‖ ^ 2)]
  calc |4 * π * rho g x - 3 * mm g x| * |⟪x, y⟫| / ‖x‖ ^ 2 * ‖x‖
      ≤ (26 * Θ) * (‖x‖ * ‖y‖) / ‖x‖ ^ 2 * ‖x‖ := by gcongr; exact abs_real_inner_le_norm _ _
    _ = _ := by field_simp

end slice
end TrickAux
end EV
