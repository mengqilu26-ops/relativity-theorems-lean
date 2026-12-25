/- Auxiliary lemmas for `EV.Flow`: two-sided Gronwall inequality and global existence. -/
import EV.Red

open MeasureTheory Set Filter Topology Real

noncomputable section
namespace EV
namespace FlowAux
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- a simple upper bound for `gronwallBound` -/
theorem gronwallBound_le {δ L ε x : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) :
    gronwallBound δ L ε x ≤ (δ + ε * x) * exp (L * x) ∨ x < 0 := by
  rcases lt_or_ge x 0 with hx | hx
  · exact Or.inr hx
  left
  by_cases h : L = 0
  · simp [gronwallBound, h]
  have hL' : 0 < L := lt_of_le_of_ne hL (Ne.symm h)
  rw [gronwallBound_of_K_ne_0 h]
  have h1 : exp (L * x) - 1 ≤ (L * x) * exp (L * x) := by
    have h2 := add_one_le_exp (-(L * x))
    have h3 : exp (-(L * x)) * exp (L * x) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (L * x)]
  have h4 : ε / L * (exp (L * x) - 1) ≤ ε / L * ((L * x) * exp (L * x)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : ε / L * ((L * x) * exp (L * x)) = ε * x * exp (L * x) := by field_simp
  have h6 : (δ + ε * x) * exp (L * x) = δ * exp (L * x) + ε * x * exp (L * x) := by ring
  show δ * exp (L * x) + ε / L * (exp (L * x) - 1) ≤ _
  linarith

theorem gron_right {γ γ' : ℝ → E} {L ε t s : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hts : t ≤ s)
    (hd : ∀ σ ∈ Icc t s, HasDerivAt γ (γ' σ) σ)
    (hb : ∀ σ ∈ Icc t s, ‖γ' σ‖ ≤ L * ‖γ σ‖ + ε) :
    ‖γ s‖ ≤ (‖γ t‖ + ε * (s - t)) * exp (L * (s - t)) := by
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := γ) (f' := γ') (δ := ‖γ t‖)
    (K := L) (ε := ε) (a := t) (b := s)
    (fun σ hσ => (hd σ hσ).continuousAt.continuousWithinAt)
    (fun σ hσ => (hd σ (Ico_subset_Icc_self hσ)).hasDerivWithinAt) le_rfl
    (fun σ hσ => hb σ (Ico_subset_Icc_self hσ)) s ⟨hts, le_rfl⟩
  rcases gronwallBound_le (δ := ‖γ t‖) (x := s - t) hL hε with h1 | h1
  · exact h.trans h1
  · linarith

/-- two-sided Gronwall inequality -/
theorem gron {γ γ' : ℝ → E} {L ε t s : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hd : ∀ σ ∈ uIcc t s, HasDerivAt γ (γ' σ) σ)
    (hb : ∀ σ ∈ uIcc t s, ‖γ' σ‖ ≤ L * ‖γ σ‖ + ε) :
    ‖γ s‖ ≤ (‖γ t‖ + ε * |s - t|) * exp (L * |s - t|) := by
  rcases le_total t s with h | h
  · rw [uIcc_of_le h] at hd hb
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact gron_right hL hε h hd hb
  · rw [uIcc_of_ge h] at hd hb
    rw [abs_of_nonpos (sub_nonpos.2 h)]
    have key := gron_right (γ := fun σ => γ (-σ)) (γ' := fun σ => -γ' (-σ)) (t := -t) (s := -s)
      hL hε (neg_le_neg h) ?_ ?_
    · simp only [neg_neg] at key
      convert key using 3 <;> ring
    · intro σ hσ
      have hσ' : -σ ∈ Icc s t := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
      have := (hd _ hσ').scomp σ (hasDerivAt_neg σ)
      simpa using! this
    · intro σ hσ
      have hσ' : -σ ∈ Icc s t := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
      simpa using hb _ hσ'

/-! ### Global existence -/

/-- `γ` solves the equation on `[a,b]` -/
def Sol (K : ℝ → E → E) (a b : ℝ) (γ : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, HasDerivWithinAt γ (K t (γ t)) (Icc a b) t

theorem Sol.mono {K : ℝ → E → E} {a b a' b' : ℝ} {γ : ℝ → E} (h : Sol K a b γ) (ha : a ≤ a')
    (hb : b' ≤ b) : Sol K a' b' γ := fun t ht =>
  (h t ⟨ha.trans ht.1, ht.2.trans hb⟩).mono (Icc_subset_Icc ha hb)

theorem Sol.congr {K : ℝ → E → E} {a b : ℝ} {γ γ₁ : ℝ → E} (h : Sol K a b γ)
    (e : EqOn γ₁ γ (Icc a b)) : Sol K a b γ₁ := fun t ht => by
  rw [e ht]; exact (h t ht).congr e (e ht)

theorem Sol.glue {K : ℝ → E → E} {a b c : ℝ} {γ : ℝ → E} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : Sol K a b γ) (h2 : Sol K b c γ) : Sol K a c γ := by
  have key : ∀ a b, Sol K a b γ → ∀ t, HasDerivWithinAt γ (K t (γ t)) (Icc a b) t := by
    intro a b h t
    by_cases ht : t ∈ Icc a b
    · exact h t ht
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [isClosed_Icc.closure_eq])
  intro t _
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  exact (key a b h1 t).union (key b c h2 t)

theorem local_sol [CompleteSpace E] (K : ℝ → E → E) (L : NNReal)
    (hc : ∀ y, Continuous (fun t => K t y)) (hL : ∀ t, LipschitzWith L (K t)) {h : ℝ} (hh : 0 ≤ h)
    (hh2 : L * h ≤ 1 / 2) (c : ℝ) (y0 : E) :
    ∃ γ : ℝ → E, γ c = y0 ∧ Sol K (c - h) (c + h) γ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := c - h) (b := c + h)).exists_bound_of_continuousOn
    (hc y0).continuousOn
  have hcm : c ∈ Icc (c - h) (c + h) := ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c hcm)
  let a : NNReal := ⟨2 * B * h, by positivity⟩
  let M : NNReal := ⟨B + L * (2 * B * h), by positivity⟩
  have hPL : IsPicardLindelof K (tmin := c - h) (tmax := c + h) ⟨c, hcm⟩ y0 a 0 M L := by
    refine ⟨fun t _ => (hL t).lipschitzOnWith, fun x _ => (hc x).continuousOn, ?_, ?_⟩
    · intro t ht x hx
      have h1 := (hL t).norm_sub_le x y0
      have h2 : ‖x - y0‖ ≤ 2 * B * h := by simpa [dist_eq_norm] using! hx
      have h3 := hB t ht
      have h4 : ‖K t x‖ ≤ ‖K t x - K t y0‖ + ‖K t y0‖ := by
        simpa using norm_add_le (K t x - K t y0) (K t y0)
      have h5 : (L:ℝ) * ‖x - y0‖ ≤ L * (2 * B * h) := by gcongr
      show ‖K t x‖ ≤ B + L * (2 * B * h)
      linarith
    · show (B + L * (2 * B * h)) * max (c + h - c) (c - (c - h)) ≤ 2 * B * h - ((0:NNReal):ℝ)
      have : max (c + h - c) (c - (c - h)) = h := by
        rw [show c + h - c = h by ring, show c - (c - h) = h by ring, max_self]
      rw [this]
      have h6 : B * h * (L * h) ≤ B * h * (1 / 2) := by gcongr
      simp only [NNReal.coe_zero]
      nlinarith
  obtain ⟨α, h1, h2⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, h1, h2⟩

theorem extend_sol [CompleteSpace E] (K : ℝ → E → E) (L : NNReal)
    (hc : ∀ y, Continuous (fun t => K t y)) (hL : ∀ t, LipschitzWith L (K t)) {h : ℝ} (hh : 0 ≤ h)
    (hh2 : L * h ≤ 1 / 2) {a b : ℝ} (hab : a ≤ b) {γ : ℝ → E} (hγ : Sol K a b γ) :
    ∃ γ₁ : ℝ → E, EqOn γ₁ γ (Icc a b) ∧ Sol K (a - h) (b + h) γ₁ := by
  obtain ⟨α, hα0, hα⟩ := local_sol K L hc hL hh hh2 a (γ a)
  obtain ⟨β, hβ0, hβ⟩ := local_sol K L hc hL hh hh2 b (γ b)
  let γ₁ : ℝ → E := fun t => if t < a then α t else if t ≤ b then γ t else β t
  have e1 : EqOn γ₁ γ (Icc a b) := by
    intro t ht
    simp [γ₁, not_lt.2 ht.1, ht.2]
  have e2 : EqOn γ₁ α (Icc (a - h) a) := by
    intro t ht
    rcases ht.2.lt_or_eq with h1 | h1
    · simp [γ₁, h1]
    · subst h1; rw [e1 ⟨le_rfl, hab⟩, hα0]
  have e3 : EqOn γ₁ β (Icc b (b + h)) := by
    intro t ht
    rcases ht.1.lt_or_eq with h1 | h1
    · simp [γ₁, not_lt.2 (hab.trans ht.1), not_le.2 h1]
    · subst h1; rw [e1 ⟨hab, le_rfl⟩, hβ0]
  refine ⟨γ₁, e1, ?_⟩
  refine Sol.glue (b := b) (by linarith) (by linarith) (Sol.glue (b := a) (by linarith) hab ?_ ?_) ?_
  · exact (hα.mono le_rfl (by linarith)).congr e2
  · exact hγ.congr e1
  · exact (hβ.mono (by linarith) le_rfl).congr e3

theorem sol_nat [CompleteSpace E] (K : ℝ → E → E) (L : NNReal)
    (hc : ∀ y, Continuous (fun t => K t y)) (hL : ∀ t, LipschitzWith L (K t)) {h : ℝ} (hh : 0 ≤ h)
    (hh2 : L * h ≤ 1 / 2) (t0 : ℝ) (y0 : E) (n : ℕ) :
    ∃ γ : ℝ → E, γ t0 = y0 ∧ Sol K (t0 - n * h) (t0 + n * h) γ := by
  induction n with
  | zero =>
    refine ⟨fun _ => y0, rfl, fun t ht => ?_⟩
    have : Icc (t0 - ((0:ℕ):ℝ) * h) (t0 + ((0:ℕ):ℝ) * h) = {t0} := by simp
    rw [this] at ht ⊢
    rw [mem_singleton_iff.1 ht]
    exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton
  | succ n ih =>
    obtain ⟨γ, h0, h1⟩ := ih
    have hn : 0 ≤ (n:ℝ) * h := by positivity
    obtain ⟨γ₁, h2, h3⟩ := extend_sol K L hc hL hh hh2 (by linarith) h1
    refine ⟨γ₁, by rw [h2 ⟨by linarith, by linarith⟩, h0], ?_⟩
    convert h3 using 1 <;> push_cast <;> ring

end FlowAux
end EV
