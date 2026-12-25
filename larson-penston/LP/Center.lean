import LP.CenterSeries
import LP.Invariants
/-!
# Regularity at the centre of the shooting solution
-/
open Set Filter Topology
namespace LarsonPenston

/-- `J ≤ 4 p` near the centre, algebraic form. -/
private theorem center_J_le {lam q m p : ℝ} (hq : 0 < q) (hq2 : q ≤ 1/2) (hm : 1 ≤ m)
    (h3 : lam * m ≤ 3) (hf : fM lam q m p ≤ 0) : 3 - lam * m ≤ 4 * p := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hD : 0 < m ^ 2 - q := by linarith
  have h0 : m * (1 - lam * m) + 2 * m ^ 3 * (1 - p) / (m ^ 2 - q) ≤ 0 := by
    unfold fM at hf
    by_contra hc
    push Not at hc
    exact absurd hf (not_le.mpr (div_pos hc (by positivity)))
  have h1 : (m * (1 - lam * m) * (m ^ 2 - q) + 2 * m ^ 3 * (1 - p)) / (m ^ 2 - q) ≤ 0 := by
    rw [add_div, mul_div_cancel_right₀ _ hD.ne']; exact h0
  have h2 : m * ((1 - lam * m) * (m ^ 2 - q) + 2 * m ^ 2 * (1 - p)) ≤ 0 := by
    have := (div_le_iff₀ hD).mp h1
    linarith
  have h4 : (1 - lam * m) * (m ^ 2 - q) + 2 * m ^ 2 * (1 - p) ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd h2 (not_le.mpr (mul_pos (by linarith) hc))
  -- J (m²-q) ≤ 2 (m² p - q) ≤ 2 m² p, m² - q ≥ m²/2
  have h5 : (3 - lam * m) * (m ^ 2 / 2) ≤ (3 - lam * m) * (m ^ 2 - q) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h6 : (3 - lam * m) * m ^ 2 ≤ 4 * p * m ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h6 (by linarith)

/-- Bounds near the centre. -/
theorem center_bounds {lam : ℝ} (hl : lam ∈ Ioo (2:ℝ) 3) {m p : ℝ → ℝ}
    (h : ∀ q ∈ Ioo (0:ℝ) 1, SolAt lam m p q ∧ 1 ≤ m q ∧ lam * m q ≤ 3 ∧ 0 < p q ∧ p q < 1)
    (hanti : AntitoneOn m (Ioo 0 1)) :
    ∃ G₀ > (0:ℝ), ∃ C : ℝ, ∀ q ∈ Ioo (0:ℝ) (1/2),
      3 - lam * m q ≤ C * q ∧ |p q / q - G₀| ≤ C * q := by
  obtain ⟨hl2, hl3⟩ := hl
  have hfM : ∀ q ∈ Ioo (0:ℝ) 1, fM lam q (m q) (p q) ≤ 0 := by
    intro q hq
    have h1 := (h q hq).1.hM
    rw [← h1.deriv]
    have h2 : derivWithin m (Ioo 0 1) q = deriv m q :=
      derivWithin_of_isOpen isOpen_Ioo hq
    rw [← h2]
    exact hanti.derivWithin_nonpos
  have hJ : ∀ q ∈ Ioo (0:ℝ) (1/2), 3 - lam * m q ≤ 4 * p q := by
    intro q hq
    have hq1 : q ∈ Ioo (0:ℝ) 1 := ⟨hq.1, by linarith [hq.2]⟩
    obtain ⟨-, a, b, c, -⟩ := h q hq1
    exact center_J_le hq.1 hq.2.le a b (hfM q hq1)
  -- p² ≤ 2 q
  have hcp : ContinuousOn p (Ioo 0 1) := fun q hq => (h q hq).1.hP.continuousAt.continuousWithinAt
  have hsq : ∀ q ∈ Ioo (0:ℝ) (1/2), p q ^ 2 ≤ 2 * q := by
    have hmono : MonotoneOn (fun q => p q ^ 2 / q) (Ioo 0 1) := by
      have hd : ∀ q ∈ Ioo (0:ℝ) 1, HasDerivAt (fun q => p q ^ 2 / q)
          (p q ^ 2 * (lam * m q - 2) / q ^ 2) q := by
        intro q hq
        have hq0 := hq.1
        have := ((h q hq).1.hP.fun_pow 2).fun_div (hasDerivAt_id' q) hq0.ne'
        refine this.congr_deriv ?_
        unfold fP
        field_simp
        push_cast
        ring
      refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
        (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
        (fun q hq => ?_) (fun q hq => ?_)
      · rw [interior_Ioo] at hq
        exact (hd q hq).differentiableAt.differentiableWithinAt
      · rw [interior_Ioo] at hq
        rw [(hd q hq).deriv]
        obtain ⟨-, a, b, c, -⟩ := h q hq
        have : 0 ≤ lam * m q - 2 := by nlinarith
        positivity
    intro q hq
    have hq0 := hq.1
    have h1 := hmono (a := q) (b := 1/2) ⟨hq.1, by linarith [hq.2]⟩ ⟨by norm_num, by norm_num⟩ hq.2.le
    obtain ⟨-, -, -, c, d⟩ := h (1/2) ⟨by norm_num, by norm_num⟩
    have h2 : p (1/2) ^ 2 ≤ 1 := by nlinarith
    have h3 : p q ^ 2 / q ≤ 2 := by
      refine h1.trans ?_
      show p (1/2) ^ 2 / (1/2) ≤ 2
      linarith
    exact (div_le_iff₀ hq0).mp h3
  -- `N = q / p` has derivative in `[0,2]`
  have hdN : ∀ q ∈ Ioo (0:ℝ) (1/2), HasDerivAt (fun q => q / p q)
      ((3 - lam * m q) / (2 * p q)) q := by
    intro q hq
    have hq0 := hq.1
    obtain ⟨a, -, -, c, -⟩ := h q ⟨hq.1, by linarith [hq.2]⟩
    refine ((hasDerivAt_id' q).fun_div a.hP c.ne').congr_deriv ?_
    unfold fP
    field_simp
    ring
  have hN1 : MonotoneOn (fun q => q / p q) (Ioo 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun q hq => (hdN q hq).continuousAt.continuousWithinAt)
      (fun q hq => ?_) (fun q hq => ?_) <;> rw [interior_Ioo] at hq
    · exact (hdN q hq).differentiableAt.differentiableWithinAt
    · rw [(hdN q hq).deriv]
      obtain ⟨-, -, b, c, -⟩ := h q ⟨hq.1, by linarith [hq.2]⟩
      exact div_nonneg (by linarith) (by linarith)
  have hN2 : MonotoneOn (fun q => 2 * q - q / p q) (Ioo 0 (1/2)) := by
    have hd : ∀ q ∈ Ioo (0:ℝ) (1/2), HasDerivAt (fun q => 2 * q - q / p q)
      (2 * 1 - (3 - lam * m q) / (2 * p q)) q := fun q hq =>
        ((hasDerivAt_id' q).const_mul 2).fun_sub (hdN q hq)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
      (fun q hq => ?_) (fun q hq => ?_) <;> rw [interior_Ioo] at hq
    · exact (hd q hq).differentiableAt.differentiableWithinAt
    · rw [(hd q hq).deriv]
      obtain ⟨-, -, b, c, -⟩ := h q ⟨hq.1, by linarith [hq.2]⟩
      have := hJ q hq
      have : (3 - lam * m q) / (2 * p q) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  have hp16 : ∀ q ∈ Ioo (0:ℝ) (1/2), p q ≤ 16 * q := by
    have hm0 : (1/32 : ℝ) ∈ Ioo (0:ℝ) (1/2) := ⟨by norm_num, by norm_num⟩
    obtain ⟨-, -, -, c0, -⟩ := h (1/32) ⟨by norm_num, by norm_num⟩
    have h0 : p (1/32) ≤ 1/4 := by
      have := hsq _ hm0
      nlinarith
    have h1 : 1/8 ≤ (1/32) / p (1/32) := by
      rw [le_div_iff₀ c0]; linarith
    intro q hq
    obtain ⟨-, -, -, c, -⟩ := h q ⟨hq.1, by linarith [hq.2]⟩
    have h2 : 1/16 ≤ q / p q := by
      rcases le_total q (1/32) with hle | hle
      · have := hN2 hq hm0 hle
        simp only at this
        linarith [hq.1]
      · have := hN1 hm0 hq hle
        simp only at this
        linarith
    rw [le_div_iff₀ c] at h2
    linarith
  have hJ64 : ∀ q ∈ Ioo (0:ℝ) (1/2), 3 - lam * m q ≤ 64 * q := by
    intro q hq
    linarith [hJ q hq, hp16 q hq]
  -- `G = p / q`
  have hdG : ∀ q ∈ Ioo (0:ℝ) (1/2), HasDerivAt (fun q => p q / q)
      (- (p q * (3 - lam * m q) / (2 * q ^ 2))) q := by
    intro q hq
    have hq0 := hq.1
    obtain ⟨a, -, -, c, -⟩ := h q ⟨hq.1, by linarith [hq.2]⟩
    refine (a.hP.fun_div (hasDerivAt_id' q) hq0.ne').congr_deriv ?_
    unfold fP
    field_simp
    ring
  have hG1 : AntitoneOn (fun q => p q / q) (Ioo 0 (1/2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun q hq => (hdG q hq).continuousAt.continuousWithinAt)
      (fun q hq => ?_) (fun q hq => ?_) <;> rw [interior_Ioo] at hq
    · exact (hdG q hq).differentiableAt.differentiableWithinAt
    · rw [(hdG q hq).deriv]
      obtain ⟨-, -, b, c, -⟩ := h q ⟨hq.1, by linarith [hq.2]⟩
      have : 0 ≤ 3 - lam * m q := by linarith
      have : 0 ≤ p q * (3 - lam * m q) / (2 * q ^ 2) := by positivity
      linarith
  have hG2 : MonotoneOn (fun q => 512 * q + p q / q) (Ioo 0 (1/2)) := by
    have hd : ∀ q ∈ Ioo (0:ℝ) (1/2), HasDerivAt (fun q => 512 * q + p q / q)
      (512 * 1 + - (p q * (3 - lam * m q) / (2 * q ^ 2))) q := fun q hq =>
        ((hasDerivAt_id' q).const_mul 512).fun_add (hdG q hq)
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
      (fun q hq => ?_) (fun q hq => ?_) <;> rw [interior_Ioo] at hq
    · exact (hd q hq).differentiableAt.differentiableWithinAt
    · rw [(hd q hq).deriv]
      have hq0 := hq.1
      obtain ⟨-, -, b, c, -⟩ := h q ⟨hq.1, by linarith [hq.2]⟩
      have : p q * (3 - lam * m q) ≤ (16 * q) * (64 * q) :=
        mul_le_mul (hp16 q hq) (hJ64 q hq) (by linarith) (by linarith)
      have : p q * (3 - lam * m q) / (2 * q ^ 2) ≤ 512 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
  have hne : ((fun q => p q / q) '' Ioo (0:ℝ) (1/2)).Nonempty :=
    ⟨_, 1/4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd : BddAbove ((fun q => p q / q) '' Ioo (0:ℝ) (1/2)) := by
    refine ⟨16, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact (div_le_iff₀ hq.1).mpr (hp16 q hq)
  have hle : ∀ q ∈ Ioo (0:ℝ) (1/2), p q / q ≤ sSup ((fun q => p q / q) '' Ioo (0:ℝ) (1/2)) :=
    fun q hq => le_csSup hbdd ⟨q, hq, rfl⟩
  refine ⟨sSup ((fun q => p q / q) '' Ioo (0:ℝ) (1/2)), ?_, 512, fun q hq => ⟨?_, ?_⟩⟩
  · obtain ⟨-, -, -, c, -⟩ := h (1/4) ⟨by norm_num, by norm_num⟩
    exact lt_of_lt_of_le (by positivity) (hle (1/4) ⟨by norm_num, by norm_num⟩)
  · linarith [hJ64 q hq, hq.1]
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [hle q hq])]
    have : sSup ((fun q => p q / q) '' Ioo (0:ℝ) (1/2)) ≤ 512 * q + p q / q := by
      refine csSup_le hne ?_
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s q with hsq' | hsq'
      · have := hG2 hs hq hsq'
        simp only at this ⊢
        linarith [hs.1]
      · have := hG1 hq hs hsq'
        simp only at this ⊢
        linarith [hq.1]
    linarith

/-- the difference of the two "nonlinear" terms, exact algebra -/
private theorem center_Phi_sub {q m n G g : ℝ} (hm : m ^ 2 - q ≠ 0) (hn : n ^ 2 - q ≠ 0) :
    m * (1 - m ^ 2 * G) / (m ^ 2 - q) - n * (1 - n ^ 2 * g) / (n ^ 2 - q) =
      ((m - n) * (-(m * n) - q - g * m ^ 2 * n ^ 2 + g * q * (m ^ 2 + m * n + n ^ 2))
        - (G - g) * (m ^ 3 * (n ^ 2 - q))) / ((m ^ 2 - q) * (n ^ 2 - q)) := by
  rw [div_sub_div _ _ hm hn]
  congr 1
  ring

/-- Lipschitz bound with explicit constant in terms of `Γ ≥ |g|`. -/
private theorem center_Phi_lip {q m n G g Γ : ℝ} (hq : 0 < q) (hq2 : q ≤ 1/2)
    (hm : 1 ≤ m) (hm2 : m ≤ 2) (hn : 1 ≤ n) (hn2 : n ≤ 2) (hg : |g| ≤ Γ) :
    |m * (1 - m ^ 2 * G) / (m ^ 2 - q) - n * (1 - n ^ 2 * g) / (n ^ 2 - q)| ≤
      (200 + 200 * Γ) * (|m - n| + |G - g|) := by
  have hm2' : 1 ≤ m ^ 2 := by nlinarith
  have hn2' : 1 ≤ n ^ 2 := by nlinarith
  have hm4 : m ^ 2 ≤ 4 := by nlinarith
  have hn4 : n ^ 2 ≤ 4 := by nlinarith
  have hmn : m * n ≤ 4 := by nlinarith
  have hmn1 : 1 ≤ m * n := by nlinarith
  have hΓ : 0 ≤ Γ := (abs_nonneg g).trans hg
  have h1 : 1/2 ≤ m ^ 2 - q := by linarith
  have h2 : 1/2 ≤ n ^ 2 - q := by linarith
  have h3 : 1/4 ≤ (m ^ 2 - q) * (n ^ 2 - q) := by nlinarith
  rw [center_Phi_sub (by linarith) (by linarith), abs_div, abs_of_pos (by linarith : 0 < (m ^ 2 - q) * (n ^ 2 - q)),
    div_le_iff₀ (by linarith)]
  have h4 : |-(m * n) - q - g * m ^ 2 * n ^ 2 + g * q * (m ^ 2 + m * n + n ^ 2)| ≤ 5 + 22 * Γ := by
    have e1 : |g * (m ^ 2 * n ^ 2)| ≤ Γ * 16 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < m ^ 2 * n ^ 2)]
      exact mul_le_mul hg (by nlinarith) (by positivity) hΓ
    have e2 : |g * (q * (m ^ 2 + m * n + n ^ 2))| ≤ Γ * 6 := by
      have : 0 < q * (m ^ 2 + m * n + n ^ 2) := by positivity
      rw [abs_mul, abs_of_pos this]
      exact mul_le_mul hg (by nlinarith) this.le hΓ
    rw [abs_le] at e1 e2 ⊢
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  have h5 : |m ^ 3 * (n ^ 2 - q)| ≤ 32 := by
    have e0 : 0 < n ^ 2 - q := by linarith
    have e1 : m ^ 3 ≤ 8 := by
      have : m ^ 3 = m ^ 2 * m := by ring
      rw [this]; nlinarith
    have : 0 < m ^ 3 * (n ^ 2 - q) := by positivity
    rw [abs_of_pos this]
    calc m ^ 3 * (n ^ 2 - q) ≤ 8 * 4 := mul_le_mul e1 (by linarith) e0.le (by norm_num)
      _ = 32 := by norm_num
  calc _ ≤ |m - n| * (5 + 22 * Γ) + |G - g| * 32 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))
    _ ≤ (200 + 200 * Γ) * (|m - n| + |G - g|) * (1/4) := by
        have := abs_nonneg (m - n)
        have := abs_nonneg (G - g)
        nlinarith [mul_nonneg hΓ (abs_nonneg (m - n)), mul_nonneg hΓ (abs_nonneg (G - g))]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left h3 ?_
        positivity

/-- The differential inequality, algebraic form. `D = m - n`, `d = G - g`, `Dphi = Φ - Φ̂`. -/
private theorem center_energy_ineq {lam q m n G g Γ L Dphi : ℝ} (hl : lam ∈ Ioo (2:ℝ) 3) (hq : 0 < q)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h3 : lam * m ≤ 3) (hg : |g| ≤ Γ) (hL : 0 ≤ L)
    (hPhi : |Dphi| ≤ L * (|m - n| + |G - g|)) :
    ((m - n) ^ 2 * (2 - lam * (m + n)) / q ^ 2 + 2 * (m - n) * Dphi / q)
      + ((G - g) ^ 2 * (lam * m - 3) / q + g * lam * (m - n) * (G - g) / q)
      ≤ (2 * L + L ^ 2 + 9 * Γ ^ 2) * ((m - n) ^ 2 / q + (G - g) ^ 2) := by
  obtain ⟨hl2, hl3⟩ := hl
  have hΓ : 0 ≤ Γ := (abs_nonneg g).trans hg
  set D := m - n
  set d := G - g
  have a1 : D ^ 2 * (2 - lam * (m + n)) / q ^ 2 ≤ - 2 * (|D| / q) ^ 2 := by
    rw [div_pow, sq_abs, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : 2 - lam * (m + n) ≤ -2 := by nlinarith
    nlinarith [sq_nonneg D]
  have a2 : 2 * D * Dphi / q ≤ 2 * L * (D ^ 2 / q) + 2 * (|D| / q) * (L * |d|) := by
    have : 2 * D * Dphi ≤ 2 * |D| * (L * (|D| + |d|)) := by
      calc 2 * D * Dphi ≤ |2 * D * Dphi| := le_abs_self _
        _ = 2 * |D| * |Dphi| := by rw [abs_mul, abs_mul, abs_two]
        _ ≤ _ := mul_le_mul_of_nonneg_left hPhi (by positivity)
    calc 2 * D * Dphi / q ≤ 2 * |D| * (L * (|D| + |d|)) / q := div_le_div_of_nonneg_right this hq.le
      _ = 2 * L * (|D| ^ 2 / q) + 2 * (|D| / q) * (L * |d|) := by ring
      _ = _ := by rw [sq_abs]
  have a3 : d ^ 2 * (lam * m - 3) / q ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) hq.le
  have a4 : g * lam * D * d / q ≤ (|D| / q) * (3 * Γ * |d|) := by
    have : g * lam * D * d ≤ |D| * (3 * Γ * |d|) := by
      calc g * lam * D * d ≤ |g * lam * D * d| := le_abs_self _
        _ = (|g| * lam) * (|D| * |d|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < lam)]; ring
        _ ≤ (Γ * 3) * (|D| * |d|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hg hl3.le (by linarith) hΓ) (by positivity)
        _ = _ := by ring
    calc _ ≤ |D| * (3 * Γ * |d|) / q := div_le_div_of_nonneg_right this hq.le
      _ = _ := by ring
  have a5 : 0 ≤ D ^ 2 / q := by positivity
  set u := |D| / q
  have hd : |d| ^ 2 = d ^ 2 := sq_abs d
  have a6 : 2 * u * (L * |d|) ≤ u ^ 2 + L ^ 2 * d ^ 2 := by
    rw [← hd]; nlinarith [sq_nonneg (u - L * |d|)]
  have a7 : u * (3 * Γ * |d|) ≤ u ^ 2 + 9 * Γ ^ 2 * d ^ 2 := by
    rw [← hd]; nlinarith [sq_nonneg (u - 3 * Γ * |d|), sq_nonneg u, sq_nonneg (Γ * |d|)]
  have a8 : 0 ≤ (L ^ 2 + 9 * Γ ^ 2) * (D ^ 2 / q) := by positivity
  have a9 : 0 ≤ 2 * L * d ^ 2 := by positivity
  nlinarith

private theorem center_fM_eq {lam q m p : ℝ} (hq : 0 < q) (hD : q < m ^ 2) :
    fM lam q m p = m * (3 - lam * m) / (2 * q) + m * (1 - m ^ 2 * (p / q)) / (m ^ 2 - q) := by
  have : m ^ 2 - q ≠ 0 := (sub_pos.mpr hD).ne'
  unfold fM
  field_simp
  ring

private theorem center_energy_deriv {lam q : ℝ} {m p n r : ℝ → ℝ} (hq : 0 < q)
    (h1 : SolAt lam m p q) (h2 : SolAt lam n r q) (hm : q < m q ^ 2) (hn : q < n q ^ 2) :
    HasDerivAt (fun q => (m q - n q) ^ 2 / q + (p q / q - r q / q) ^ 2)
      (((m q - n q) ^ 2 * (2 - lam * (m q + n q)) / q ^ 2 + 2 * (m q - n q) *
          (m q * (1 - m q ^ 2 * (p q / q)) / (m q ^ 2 - q)
            - n q * (1 - n q ^ 2 * (r q / q)) / (n q ^ 2 - q)) / q)
        + ((p q / q - r q / q) ^ 2 * (lam * m q - 3) / q
          + (r q / q) * lam * (m q - n q) * (p q / q - r q / q) / q)) q := by
  have d1 := h1.hM
  have d2 := h2.hM
  have e1 := h1.hP
  have e2 := h2.hP
  rw [center_fM_eq hq hm] at d1
  rw [center_fM_eq hq hn] at d2
  have hid := hasDerivAt_id' q
  refine ((((d1.fun_sub d2).fun_pow 2).fun_div hid hq.ne').fun_add
    (((e1.fun_div hid hq.ne').fun_sub (e2.fun_div hid hq.ne')).fun_pow 2)).congr_deriv ?_
  unfold fP
  generalize m q * (1 - m q ^ 2 * (p q / q)) / (m q ^ 2 - q) = A
  generalize n q * (1 - n q ^ 2 * (r q / q)) / (n q ^ 2 - q) = B
  norm_num only [Nat.cast_ofNat, pow_one]
  field_simp
  ring

theorem center_regular {lam : ℝ} (hl : lam ∈ Ioo (2:ℝ) 3) {m p : ℝ → ℝ}
    (h : ∀ q ∈ Ioo (0:ℝ) 1, SolAt lam m p q ∧ 1 ≤ m q ∧ lam * m q ≤ 3 ∧ 0 < p q ∧ p q < 1)
    (hanti : AntitoneOn m (Ioo 0 1)) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∃ mh gh : ℝ → ℝ, AnalyticAt ℝ mh 0 ∧ AnalyticAt ℝ gh 0 ∧
      mh 0 = 3 / lam ∧ 0 < gh 0 ∧ ∀ q ∈ Ioo 0 ε, m q = mh q ∧ p q = q * gh q := by
  obtain ⟨G₀, hG₀, C, hC⟩ := center_bounds hl h hanti
  obtain ⟨hl2, hl3⟩ := id hl
  have hl0 : 0 < lam := by linarith
  obtain ⟨ε₁, hε₁, mh, gh, amh, agh, hmh0, hgh0, Hs⟩ := exists_center_series hl0 hG₀
  -- local bounds of the series solution
  obtain ⟨C₁, hC₁⟩ := (amh.differentiableAt.isBigO_sub).bound
  obtain ⟨C₂, hC₂⟩ := (agh.differentiableAt.isBigO_sub).bound
  have hmh1 : 1 < 3 / lam := by rw [lt_div_iff₀ hl0]; linarith
  have hmh2 : 3 / lam < 2 := by rw [div_lt_iff₀ hl0]; linarith
  have b1 : ∀ᶠ x in 𝓝 (0:ℝ), 1 < mh x := amh.continuousAt.eventually_const_lt (by rw [hmh0]; exact hmh1)
  have b2 : ∀ᶠ x in 𝓝 (0:ℝ), mh x < 2 := amh.continuousAt.eventually_lt_const (by rw [hmh0]; exact hmh2)
  have b3 : ∀ᶠ x in 𝓝 (0:ℝ), |gh x| < G₀ + 1 :=
    agh.continuousAt.abs.eventually_lt_const (by
      show |gh 0| < G₀ + 1
      rw [hgh0, abs_of_pos hG₀]; linarith)
  obtain ⟨δ, hδ, Hδ⟩ := Metric.eventually_nhds_iff.mp (b1.and (b2.and (b3.and (hC₁.and hC₂))))
  have hεpos : 0 < min (min ε₁ δ) (1/2) := lt_min (lt_min hε₁ hδ) (by norm_num)
  refine ⟨min (min ε₁ δ) (1/2), ⟨hεpos, (min_le_right _ _).trans_lt (by norm_num)⟩,
    mh, gh, amh, agh, hmh0, by rw [hgh0]; exact hG₀, ?_⟩
  set ε := min (min ε₁ δ) (1/2)
  have hεε₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have hε2 : ε ≤ 1/2 := min_le_right _ _
  set L : ℝ := 200 + 200 * (G₀ + 1)
  have hL : 0 ≤ L := by positivity
  set K : ℝ := 2 * L + L ^ 2 + 9 * (G₀ + 1) ^ 2
  have hK : 0 ≤ K := by positivity
  let E : ℝ → ℝ := fun q => (m q - mh q) ^ 2 / q + (p q / q - (q * gh q) / q) ^ 2
  have hE : ∀ q ∈ Ioo 0 ε, ∃ E', HasDerivAt E E' q ∧ E' ≤ K * E q := by
    intro q hq
    have hq0 := hq.1
    have hq12 : q < 1/2 := hq.2.trans_le hε2
    obtain ⟨s1, m1, m3, -, -⟩ := h q ⟨hq0, by linarith⟩
    obtain ⟨s2, n0⟩ := Hs q ⟨hq0, hq.2.trans_le hεε₁⟩
    obtain ⟨n1, n2, g1, -, -⟩ := @Hδ q (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hq.2.trans_le hεδ)
    refine ⟨_, center_energy_deriv hq0 s1 s2 (by nlinarith) n0, ?_⟩
    have hg : (q * gh q) / q = gh q := by field_simp
    have hg' : |(q * gh q) / q| ≤ G₀ + 1 := by rw [hg]; exact g1.le
    exact center_energy_ineq hl hq0 m1 n1.le m3 hg' hL
      (center_Phi_lip hq0 hq12.le m1 (by nlinarith) n1.le n2.le hg')
  have hE0 : ∀ q, 0 < q → 0 ≤ E q := by
    intro q hq
    show 0 ≤ (m q - mh q) ^ 2 / q + (p q / q - (q * gh q) / q) ^ 2
    positivity
  -- smallness
  have hEs : ∃ B : ℝ, ∀ q ∈ Ioo 0 ε, E q ≤ B * q := by
    refine ⟨(|C| + |C₁|) ^ 2 + (|C| + |C₂|) ^ 2, fun q hq => ?_⟩
    have hq0 := hq.1
    have hq12 : q < 1/2 := hq.2.trans_le hε2
    obtain ⟨-, m1, m3, -, -⟩ := h q ⟨hq0, by linarith⟩
    obtain ⟨-, -, -, k1, k2⟩ := @Hδ q (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hq.2.trans_le hεδ)
    obtain ⟨c1, c2⟩ := hC q ⟨hq0, hq12⟩
    simp only [sub_zero, Real.norm_eq_abs, hmh0, hgh0, abs_of_pos hq0] at k1 k2
    have f1 : |m q - mh q| ≤ (|C| + |C₁|) * q := by
      have : |m q - 3 / lam| ≤ |C| * q := by
        have e : m q - 3 / lam = - ((3 - lam * m q) / lam) := by field_simp; ring
        have e' : 0 ≤ (3 - lam * m q) / lam := div_nonneg (by linarith) hl0.le
        rw [e, abs_neg, abs_of_nonneg e', div_le_iff₀ hl0]
        have : 0 ≤ |C| * q := by positivity
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hq0.le]
      calc |m q - mh q| ≤ |m q - 3 / lam| + |mh q - 3 / lam| := by
            rw [abs_sub_comm (mh q)]; exact abs_sub_le _ _ _
        _ ≤ |C| * q + C₁ * q := add_le_add this k1
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) hq0.le]
    have f2 : |p q / q - (q * gh q) / q| ≤ (|C| + |C₂|) * q := by
      have hg : (q * gh q) / q = gh q := by field_simp
      rw [hg]
      calc |p q / q - gh q| ≤ |p q / q - G₀| + |gh q - G₀| := by
            rw [abs_sub_comm (gh q)]; exact abs_sub_le _ _ _
        _ ≤ C * q + C₂ * q := add_le_add c2 k2
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₂) hq0.le,
              mul_le_mul_of_nonneg_right (le_abs_self C) hq0.le]
    have f1' : (m q - mh q) ^ 2 ≤ (|C| + |C₁|) ^ 2 * q ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) f1 2
    have f2' : (p q / q - (q * gh q) / q) ^ 2 ≤ (|C| + |C₂|) ^ 2 * q ^ 2 := by
      rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) f2 2
    have f3 : (m q - mh q) ^ 2 / q ≤ (|C| + |C₁|) ^ 2 * q := by
      rw [div_le_iff₀ hq0]; linarith
    have f4 : (|C| + |C₂|) ^ 2 * q ^ 2 ≤ (|C| + |C₂|) ^ 2 * q :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    show (m q - mh q) ^ 2 / q + (p q / q - (q * gh q) / q) ^ 2 ≤ _
    linarith
  -- Gronwall
  have hd : ∀ q ∈ Ioo 0 ε, ∃ F', HasDerivAt (fun q => E q * Real.exp (-(K * q))) F' q ∧ F' ≤ 0 := by
    intro q hq
    obtain ⟨E', h1, h2⟩ := hE q hq
    refine ⟨_, h1.fun_mul ((((hasDerivAt_id' q).const_mul K).fun_neg).exp), ?_⟩
    have := Real.exp_pos (-(K * q))
    have : E' * Real.exp (-(K * q)) + E q * (Real.exp (-(K * q)) * -(K * 1)) =
      (E' - K * E q) * Real.exp (-(K * q)) := by ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hF : AntitoneOn (fun q => E q * Real.exp (-(K * q))) (Ioo 0 ε) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
    · obtain ⟨_, h1, -⟩ := hd q hq
      exact h1.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hq
      obtain ⟨_, h1, -⟩ := hd q hq
      exact h1.differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at hq
      obtain ⟨_, h1, h2⟩ := hd q hq
      rw [h1.deriv]; exact h2
  obtain ⟨B, hB⟩ := hEs
  intro q hq
  have hq0 := hq.1
  have hEq : E q * Real.exp (-(K * q)) ≤ 0 := by
    have ht : Tendsto (fun s : ℝ => B * s) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => B * s) (𝓝 0) (𝓝 (B * 0)) := (continuous_const_mul B).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT hq0] with s hs
    have hs' : s ∈ Ioo 0 ε := ⟨hs.1, hs.2.trans hq.2⟩
    have h1 : E q * Real.exp (-(K * q)) ≤ E s * Real.exp (-(K * s)) := hF hs' hq hs.2.le
    have h2 : Real.exp (-(K * s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg hK hs.1.le
      linarith
    calc _ ≤ E s * Real.exp (-(K * s)) := h1
      _ ≤ E s * 1 := mul_le_mul_of_nonneg_left h2 (hE0 s hs.1)
      _ ≤ B * s := by rw [mul_one]; exact hB s hs'
  have hEq0 : E q ≤ 0 := by
    by_contra hc
    push Not at hc
    exact absurd hEq (not_le.mpr (mul_pos hc (Real.exp_pos _)))
  have e1 : 0 ≤ (m q - mh q) ^ 2 / q := by positivity
  have e2 : 0 ≤ (p q / q - (q * gh q) / q) ^ 2 := by positivity
  have e3 : (m q - mh q) ^ 2 / q + (p q / q - (q * gh q) / q) ^ 2 ≤ 0 := hEq0
  constructor
  · have : (m q - mh q) ^ 2 / q = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h' | h'
    · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h')
    · exact absurd h' hq0.ne'
  · have : (p q / q - (q * gh q) / q) ^ 2 = 0 := by linarith
    have := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
    exact (div_left_inj' hq0.ne').mp this

end LarsonPenston
