/- The good unknown for the variational equation along characteristics: the terms containing derivatives of j and p form a total derivative and cancel. -/
import EV.Fields
import EV.Equiv
import EV.TrickAuxD

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

namespace TrickAux

/-- the error term in the equation for `y'` -/
theorem first_le {F S P : ℝ} {g : E3 → E3 → ℝ} {Θ : ℝ} (h : Slice F S P g) (hS : 0 ≤ S) (hΘ0 : 0 ≤ Θ)
    (hΘ : ∀ x, rho g x ≤ Θ) (hD : ∀ x, 0 < DD g x) (x v y u : E3) :
    ‖dK1 g x v y u - (AA g x * DD g x) • velD v (good g x v y u)‖
      ≤ 75 * en v * (Θ * S) * ‖y‖ := by
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hE := en_pos v
  have hE1 := one_le_en v
  have hv := (norm_lt_en v).le
  have hA := Slice.AA_pos (g := g) x
  have hA1 := h.AA_le_one hD x
  have hDx := hD x
  have hL : 0 ≤ Θ * S := by positivity
  have hY := norm_nonneg y
  have e1 : dK1 g x v y u - (AA g x * DD g x) • velD v (good g x v y u)
      = (AA g x * DD g x * (4 * π * en v / DD g x * ⟪x, y⟫)) • velD v (JJ g x)
        + (AA g x * dD0 g x y + dA0 g x y * DD g x) • ((1 / en v) • v) := by
    unfold dK1 good
    rw [map_sub, map_smul]
    module
  have h1 : ‖(AA g x * DD g x * (4 * π * en v / DD g x * ⟪x, y⟫)) • velD v (JJ g x)‖
      ≤ 13 * en v * (Θ * S) * ‖y‖ := by
    have h2 : ‖velD v (JJ g x)‖ ≤ ‖JJ g x‖ := by
      simpa using (velD v).le_of_opNorm_le (velD_norm_le v) (JJ g x)
    have h3 : AA g x * DD g x * (4 * π * en v / DD g x * ⟪x, y⟫) = (4 * π * en v * AA g x) * ⟪x, y⟫ := by
      field_simp
    rw [h3, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * π * en v * AA g x)]
    calc 4 * π * en v * AA g x * |⟪x, y⟫| * ‖velD v (JJ g x)‖
        ≤ 13 * en v * 1 * (‖x‖ * ‖y‖) * ‖JJ g x‖ := by gcongr; exact abs_real_inner_le_norm x y
      _ = 13 * en v * (‖x‖ * ‖JJ g x‖) * ‖y‖ := by ring
      _ ≤ _ := by have := x_JJ_le h hS hΘ0 hΘ x; gcongr
  have h4 : ‖(1 / en v) • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ hE]
    linarith
  have h5 : |AA g x * dD0 g x y + dA0 g x y * DD g x| ≤ 62 * (Θ * S) * ‖y‖ := by
    have h6 : |AA g x * dD0 g x y| ≤ 36 * (Θ * S) * ‖y‖ := by
      rw [abs_mul, abs_of_pos hA]
      calc AA g x * |dD0 g x y| ≤ 1 * (23 * (Θ * S) * ‖y‖ + 13 * (Θ * S) * ‖y‖) := by
            gcongr; exact dD0_le h hS hΘ0 hΘ x y
        _ = _ := by ring
    have h7 : |dA0 g x y * DD g x| ≤ 26 * (Θ * S) * ‖y‖ := by
      rw [abs_mul, abs_of_pos hDx]
      calc _ ≤ 26 * AA g x * (Θ * S) * ‖y‖ := dA0_le h hS hΘ0 hΘ hD x y
        _ ≤ 26 * 1 * (Θ * S) * ‖y‖ := by gcongr
        _ = _ := by ring
    linarith [abs_add_le (AA g x * dD0 g x y) (dA0 g x y * DD g x)]
  have h8 : ‖(AA g x * dD0 g x y + dA0 g x y * DD g x) • ((1 / en v) • v)‖ ≤ 62 * en v * (Θ * S) * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ 62 * (Θ * S) * ‖y‖ * 1 := by gcongr
      _ = 62 * 1 * (Θ * S) * ‖y‖ := by ring
      _ ≤ _ := by gcongr
  rw [e1]
  linarith [norm_add_le ((AA g x * DD g x * (4 * π * en v / DD g x * ⟪x, y⟫)) • velD v (JJ g x))
    ((AA g x * dD0 g x y + dA0 g x y * DD g x) • ((1 / en v) • v))]

theorem trick_core {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (hf : IsRed I f)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) {Θ S κ : ℝ} (hΘ0 : 0 ≤ Θ) (hS : 0 ≤ S) (hκ : 1 ≤ κ)
    (hΘ : ∀ x, rho (f t) x ≤ Θ) {F P : ℝ} (h : Slice F S P (f t)) (hc : ContDiff ℝ 1 (unc (f t)))
    (hDκ : ∀ x, 1 / κ ≤ DD (f t) x) (X V Y U : ℝ → E3)
    (hX : HasDerivAt X (Kt (f t) (X t, V t)).1 t) (hV : HasDerivAt V (Kt (f t) (X t, V t)).2 t)
    (hY : HasDerivAt Y (dK1 (f t) (X t) (V t) (Y t) (U t)) t)
    (hU : HasDerivAt U (dK2 (f t) (X t) (V t) (Y t) (U t)) t) :
    ∃ ηd : E3, HasDerivAt (fun s => good (f s) (X s) (V s) (Y s) (U s)) ηd t ∧
      ‖ηd‖ ≤ 10000 * κ ^ 2 * en (V t) ^ 2 * (Θ + (Θ * S) ^ 2) * ‖Y t‖
        + 10000 * κ * en (V t) * (Θ * S) * ‖good (f t) (X t) (V t) (Y t) (U t)‖ := by
  have hκ0 : 0 < κ := by linarith
  have hD : ∀ x, 0 < DD (f t) x := fun x => lt_of_lt_of_le (by positivity) (hDκ x)
  have hfst := first_le h hS hΘ0 hΘ hD (X t) (V t) (Y t) (U t)
  have hX1 : (Kt (f t) (X t, V t)).1 = (AA (f t) (X t) * DD (f t) (X t) / en (V t)) • V t := rfl
  have hV1 : (Kt (f t) (X t, V t)).2 = AA (f t) (X t) • GG (f t) (X t) (V t) := rfl
  rw [hX1] at hX
  rw [hV1] at hV
  -- derivatives of the ingredients
  have dD := hasDerivAt_along hI ht h0 (fun s => DD (f s)) (hf.toFam.DD_c1 hI) X _ hX _
    (hf.hasDerivAt_DD hI ht h0 (X t)) _ (h.hasFDerivAt_DD hc (X t))
  have dJ := hasDerivAt_along hI ht h0 (fun s => JJ (f s)) (hf.toFam.JJ_c1 hI) X _ hX _
    (hasDerivAt_JJ hI hf ht h0 (X t)) _
    (((h.JJ_c1 hc).differentiable one_ne_zero (X t)).hasFDerivAt)
  have dE := hasDerivAt_en_comp hV
  have dxy := hX.inner ℝ hY
  have hDx := hD (X t)
  have hE := en_pos (V t)
  have dgood := hU.fun_sub ((((dE.const_mul (4 * π)).fun_div dD hDx.ne').fun_mul dxy).fun_smul dJ)
  refine ⟨_, dgood, ?_⟩
  -- abstract the values at time `t`
  clear dgood dxy dE dJ dD hU hY hV hX hX1 hV1
  generalize X t = x at *
  generalize V t = v at *
  generalize Y t = y at *
  generalize U t = u at *
  generalize hg : f t = g at *
  clear hg
  have hE1 := one_le_en v
  have hv := (norm_lt_en v).le
  have hA := Slice.AA_pos (g := g) x
  have hA1 := h.AA_le_one hD x
  have hD1 := h.DD_le_one x
  have hL : 0 ≤ Θ * S := by positivity
  have hp := four_pi_le
  have hp0 : 0 < 4 * π := by positivity
  have hDi : 1 / DD g x ≤ κ := by
    have := one_div_le_one_div_of_le (by positivity) (hDκ x)
    simpa using this
  have hX' : ‖(AA g x * DD g x / en v) • v‖ ≤ AA g x * DD g x := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hE]
    gcongr
  rw [map_smul, dK2]
  rw [identity x y (JJ g x) (HH g x) (GG g x v) (fderiv ℝ (JJ g) x v) (fderiv ℝ (PP g) x y)
    (NN g x) (BB g x) (AA g x) (DD g x) (en v) (mm g x) _ _ _ _ _ _ _ _ _ _ _ hDx.ne' hE.ne']
  refine alg_bound (Θ * S) Θ κ ‖good g x v y u‖ x v y u (JJ g x) (HH g x) (GG g x v) _ (BB g x)
    (dK1 g x v y u) ((AA g x * DD g x / en v) • v) (AA g x) (DD g x) (en v) (mm g x) _ _ _ _
    hL hΘ0 hκ (norm_nonneg _) hE1 hA.le hA1 hDx hDi (h.mm_nonneg x) (mm_le0 h hS hΘ0 hΘ x).1 hv
    ((h.norm_JJ_le x).trans (hΘ x)) (x_JJ_le h hS hΘ0 hΘ x) (norm_HH_le h hS hΘ0 hΘ x)
    (norm_GG_le h hS hΘ0 hΘ x v) ?_ (x_BB_le h hS hΘ0 hΘ x) ?_ ?_ hX' ?_ (dM_le h hc hS hΘ0 hΘ x y) ?_ ?_
  · -- the key cancellation
    refine (Delta_le h hc x v y).trans ?_
    have := hΘ x
    gcongr
  · -- `y'`
    have h1 : ‖(AA g x * DD g x) • velD v (good g x v y u)‖ ≤ ‖good g x v y u‖ := by
      have h2 : ‖velD v (good g x v y u)‖ ≤ ‖good g x v y u‖ := by
        simpa using (velD v).le_of_opNorm_le (velD_norm_le v) (good g x v y u)
      have h3 : AA g x * DD g x ≤ 1 := mul_le_one₀ hA1 hDx.le hD1
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 * ‖good g x v y u‖ := by gcongr
        _ = _ := one_mul _
    have h4 := norm_le_norm_add_norm_sub' (dK1 g x v y u) ((AA g x * DD g x) • velD v (good g x v y u))
    linarith
  · -- `u`
    have h1 : u = good g x v y u + (4 * π * en v / DD g x * ⟪x, y⟫) • JJ g x := by unfold good; module
    have h2 : ‖(4 * π * en v / DD g x * ⟪x, y⟫) • JJ g x‖ ≤ 13 * en v * κ * (Θ * S) * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * π * en v / DD g x)]
      calc 4 * π * en v / DD g x * |⟪x, y⟫| * ‖JJ g x‖
          = 4 * π * en v * (1 / DD g x) * |⟪x, y⟫| * ‖JJ g x‖ := by ring
        _ ≤ 13 * en v * κ * (‖x‖ * ‖y‖) * ‖JJ g x‖ := by gcongr; exact abs_real_inner_le_norm x y
        _ = 13 * en v * κ * ‖y‖ * (‖x‖ * ‖JJ g x‖) := by ring
        _ ≤ 13 * en v * κ * ‖y‖ * (Θ * S) := by
            have := x_JJ_le h hS hΘ0 hΘ x
            gcongr
        _ = _ := by ring
    calc ‖u‖ = ‖good g x v y u + (4 * π * en v / DD g x * ⟪x, y⟫) • JJ g x‖ := by rw [← h1]
      _ ≤ _ := (norm_add_le _ _).trans (by gcongr)
  · -- `dA`
    have h1 := dA0_le h hS hΘ0 hΘ hD x y
    have h2 : |dA0 g x y| ≤ 26 * AA g x * (Θ * S) * ‖y‖ * (1 / DD g x) := by
      rw [mul_one_div, le_div_iff₀ hDx]; exact h1
    calc _ ≤ _ := h2
      _ ≤ 26 * 1 * (Θ * S) * ‖y‖ * κ := by gcongr
      _ = _ := by ring
  · -- `dE`
    have h1 := norm_GG_le h hS hΘ0 hΘ x v
    have h2 : |⟪v, AA g x • GG g x v⟫| ≤ en v * (31 * en v * (Θ * S)) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hA.le]
      calc ‖v‖ * (AA g x * ‖GG g x v‖) ≤ en v * (1 * (31 * en v * (Θ * S))) := by gcongr
        _ = _ := by ring
    rw [abs_div, abs_of_pos hE, div_le_iff₀ hE]
    linarith
  · -- `dD`
    have h1 : |8 * π * (AA g x * DD g x) * ⟪x, JJ g x⟫| ≤ 26 * (Θ * S) * DD g x := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 8 * π * (AA g x * DD g x))]
      have h2 : |⟪x, JJ g x⟫| ≤ Θ * S := (abs_real_inner_le_norm _ _).trans (x_JJ_le h hS hΘ0 hΘ x)
      calc 8 * π * (AA g x * DD g x) * |⟪x, JJ g x⟫| = 2 * (4 * π) * (AA g x * DD g x) * |⟪x, JJ g x⟫| := by ring
        _ ≤ 2 * 13 * (1 * DD g x) * (Θ * S) := by gcongr
        _ = _ := by ring
    have h3 := dD0_le h hS hΘ0 hΘ x ((AA g x * DD g x / en v) • v)
    have h4 : ‖(AA g x * DD g x / en v) • v‖ ≤ DD g x :=
      hX'.trans (by nlinarith)
    have h5 : (Θ * S) * ‖(AA g x * DD g x / en v) • v‖ ≤ (Θ * S) * DD g x := by gcongr
    refine (abs_add_le _ _).trans ?_
    change _ + |dD0 g x ((AA g x * DD g x / en v) • v)| ≤ _
    linarith

end TrickAux
end EV
