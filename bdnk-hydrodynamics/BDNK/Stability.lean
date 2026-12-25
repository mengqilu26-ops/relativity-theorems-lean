import BDNK.Rest

/-!
# Mode stability in every inertial frame (algebra)

`quartic_hurwitz` is the Routh-Hurwitz criterion for quartics, `homotopy_roots` a continuity
argument for families of polynomials without imaginary roots, `DispForm` the abstract passage from
the rest frame to a moving frame, and `rest_mode_stable` the resulting stability theorem.
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix Topology
open Filter Set

/-- Routh–Hurwitz criterion for real quartics. -/
theorem quartic_hurwitz {a₀ a₁ a₂ a₃ a₄ : ℝ} (h0 : 0 < a₀) (h1 : 0 < a₁) (h2 : 0 < a₂)
    (h3 : 0 < a₃) (h4 : 0 < a₄) (hH : a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀ < a₃ * a₂ * a₁) {z : ℂ}
    (hz : (a₄ : ℂ) * z ^ 4 + a₃ * z ^ 3 + a₂ * z ^ 2 + a₁ * z + a₀ = 0) : z.re < 0 := by
  by_contra hx
  push Not at hx
  obtain ⟨x, y⟩ := z
  simp only at hx
  by_cases hy : y = 0
  · subst hy
    have h := congrArg Complex.re hz
    have e : (⟨x, 0⟩ : ℂ) = (x : ℂ) := rfl
    rw [e] at h
    have h' : a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ = 0 := by
      have : ((a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ : ℝ) : ℂ).re = 0 := by
        push_cast; exact h
      rwa [Complex.ofReal_re] at this
    have : 0 < a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ := by positivity
    linarith
  · -- quadratic factor `Z² + a Z + q`, `a = -2x`, `q = x² + y²`
    obtain ⟨a, ha⟩ : ∃ a, a = -2 * x := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = x ^ 2 + y ^ 2 := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, c = a₃ - a₄ * a := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, d = a₂ - a₄ * q - a * c := ⟨_, rfl⟩
    have hsq : (⟨x, y⟩ : ℂ) ^ 2 + a * ⟨x, y⟩ + q = 0 := by
      apply Complex.ext
      · simp [pow_two, ha, hq]; ring
      · simp [pow_two, ha, hq]; ring
    have hrem : ((a₁ - a * d - q * c : ℝ) : ℂ) * ⟨x, y⟩ + ((a₀ - q * d : ℝ) : ℂ) = 0 := by
      have hc' : (c : ℂ) = a₃ - a₄ * a := by rw [hc]; push_cast; ring
      have hd' : (d : ℂ) = a₂ - a₄ * q - a * c := by rw [hd]; push_cast; ring
      push_cast
      rw [hd', hc']
      linear_combination hz - (a₄ * (⟨x, y⟩ : ℂ) ^ 2 + (a₃ - a₄ * a) * ⟨x, y⟩ +
        (a₂ - a₄ * q - a * (a₃ - a₄ * a))) * hsq
    have hi := congrArg Complex.im hrem
    have hr := congrArg Complex.re hrem
    simp at hi hr
    have r1 : a₁ - a * d - q * c = 0 := by
      rcases hi with h | h
      · exact h
      · exact absurd h hy
    have r0 : a₀ - q * d = 0 := by rw [r1] at hr; linarith
    have hqpos : 0 < q := by rw [hq]; positivity
    have hdpos : 0 < d := by
      by_contra hd0
      push Not at hd0
      nlinarith [mul_nonneg hqpos.le (sub_nonneg.2 hd0)]
    have ha0 : a ≤ 0 := by rw [ha]; linarith
    have hcpos : 0 < c := by rw [hc]; nlinarith [mul_nonneg h4.le (neg_nonneg.2 ha0)]
    have key : a₃ * a₂ * a₁ - (a₄ * a₁ ^ 2 + a₃ ^ 2 * a₀)
        = a * c * ((a₄ * q - d) ^ 2 + a₃ * a₁) := by
      have e3 : a₃ = c + a₄ * a := by linarith
      have e2 : a₂ = d + a₄ * q + a * c := by linarith
      have e1 : a₁ = a * d + q * c := by linarith
      have e0 : a₀ = q * d := by linarith
      rw [e3, e2, e1, e0]; ring
    have : a * c * ((a₄ * q - d) ^ 2 + a₃ * a₁) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg ha0 hcpos.le
      · positivity
    linarith

/-! ### Continuity of roots -/

/-- The polynomial function with coefficients `c 0, …, c N`. -/
def polyFn (N : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range (N + 1), c i * z ^ i

/-- Roots of a polynomial of exact degree `N`: the value at `z₀` controls the distance to a root. -/
theorem exists_root_near {N : ℕ} {c : ℕ → ℂ} (hN : c N ≠ 0) (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε)
    (h : ‖polyFn N c z₀‖ < ‖c N‖ * ε ^ N) : ∃ z, polyFn N c z = 0 ∧ ‖z₀ - z‖ < ε := by
  classical
  by_contra hcon
  push Not at hcon
  set p : Polynomial ℂ := ∑ i ∈ Finset.range (N + 1), Polynomial.C (c i) * Polynomial.X ^ i with hp
  have hev : ∀ z, p.eval z = polyFn N c z := by
    intro z; simp [hp, polyFn, Polynomial.eval_finsetSum]
  have hcoeff : ∀ k, p.coeff k = if k < N + 1 then c k else 0 := by
    intro k
    simp [hp, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hdeg : p.natDegree = N := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hcoeff, ite_eq_right (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff, ite_eq_left (by omega)]; exact hN
  have hlead : p.leadingCoeff = c N := by
    rw [Polynomial.leadingCoeff, hdeg, hcoeff, ite_eq_left (by omega)]
  have hp0 : p ≠ 0 := by
    intro h0; rw [h0] at hlead; simp at hlead; exact hN hlead.symm
  have hs := IsAlgClosed.splits p
  have hcard : p.roots.card = N := by rw [← hdeg]; exact hs.natDegree_eq_card_roots.symm
  have hprod : p.eval z₀ = p.leadingCoeff * (p.roots.map (z₀ - ·)).prod :=
    hs.eval_eq_prod_roots z₀
  have hge : ε ^ N ≤ ‖(p.roots.map (z₀ - ·)).prod‖ := by
    have : ∀ s : Multiset ℂ, (∀ r ∈ s, ε ≤ ‖z₀ - r‖) → ε ^ s.card ≤ ‖(s.map (z₀ - ·)).prod‖ := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons r s ih =>
        intro hr
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
        rw [pow_succ, mul_comm]
        exact mul_le_mul (hr r (by simp)) (ih fun r' h' => hr r' (by simp [h']))
          (by positivity) (norm_nonneg _)
    rw [← hcard]
    apply this
    intro r hr
    apply hcon
    rw [← hev]
    exact (Polynomial.mem_roots hp0).1 hr
  rw [← hev, hprod, norm_mul, hlead] at h
  exact absurd h (not_lt.2 (mul_le_mul_of_nonneg_left hge (norm_nonneg _)))

/-- Roots depend continuously on the coefficients. -/
theorem root_continuity {X : Type*} {l : Filter X} {N : ℕ} {c : ℕ → X → ℂ} {d : ℕ → ℂ}
    (hc : ∀ i ≤ N, Tendsto (c i) l (𝓝 (d i))) (hN : d N ≠ 0) {z₀ : ℂ}
    (hz : polyFn N d z₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, ∃ z, polyFn N (fun i => c i x) z = 0 ∧ ‖z₀ - z‖ < ε := by
  have h1 : Tendsto (fun x => polyFn N (fun i => c i x) z₀) l (𝓝 (polyFn N d z₀)) := by
    unfold polyFn
    apply tendsto_finsetSum
    intro i hi
    exact (hc i (by simpa [Nat.lt_succ_iff] using hi)).mul_const _
  rw [hz] at h1
  have h2 : Tendsto (fun x => ‖polyFn N (fun i => c i x) z₀‖) l (𝓝 0) := by simpa using h1.norm
  have h3 : Tendsto (fun x => ‖c N x‖ * ε ^ N) l (𝓝 (‖d N‖ * ε ^ N)) :=
    (hc N le_rfl).norm.mul_const _
  have h4 : (0 : ℝ) < ‖d N‖ * ε ^ N := by have := norm_pos_iff.2 hN; positivity
  have h5 : ∀ᶠ x in l, c N x ≠ 0 := (hc N le_rfl).eventually_ne hN
  filter_upwards [h2.eventually_lt h3 h4, h5] with x hx hx'
  exact exists_root_near (c := fun i => c i x) hx' z₀ hε hx

theorem root_bound {N : ℕ} {c : ℕ → ℂ} (hN : c N ≠ 0) {z : ℂ} (hz : polyFn N c z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range N, ‖c i‖ / ‖c N‖ := by
  by_contra hcon
  push Not at hcon
  set S := ∑ i ∈ Finset.range N, ‖c i‖ / ‖c N‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => by positivity
  have hNp : 0 < ‖c N‖ := norm_pos_iff.2 hN
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hzp : 0 < ‖z‖ := by linarith
  rw [polyFn, Finset.sum_range_succ] at hz
  have h1 : ‖c N‖ * ‖z‖ ^ N ≤ ∑ i ∈ Finset.range N, ‖c i‖ * ‖z‖ ^ i := by
    have : c N * z ^ N = -∑ i ∈ Finset.range N, c i * z ^ i := by linear_combination hz
    calc ‖c N‖ * ‖z‖ ^ N = ‖c N * z ^ N‖ := by rw [norm_mul, norm_pow]
      _ ≤ ∑ i ∈ Finset.range N, ‖c i * z ^ i‖ := by rw [this, norm_neg]; exact norm_sum_le _ _
      _ = _ := by simp [norm_pow]
  have h2 : (∑ i ∈ Finset.range N, ‖c i‖ * ‖z‖ ^ i) * ‖z‖ ≤ (S * ‖c N‖) * ‖z‖ ^ N := by
    rw [hS, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [div_mul_cancel₀ _ hNp.ne', mul_assoc, ← pow_succ]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact pow_le_pow_right₀ hz1 (by have := Finset.mem_range.1 hi; omega)
  have h3 : ‖c N‖ * ‖z‖ ^ N * ‖z‖ ≤ (S * ‖c N‖) * ‖z‖ ^ N :=
    (mul_le_mul_of_nonneg_right h1 hzp.le).trans h2
  have h4 : 0 < ‖c N‖ * ‖z‖ ^ N := by positivity
  have : ‖z‖ ≤ S := by
    by_contra h5
    push Not at h5
    nlinarith [mul_pos h4 (sub_pos.2 h5)]
  linarith

/-- A continuous family of polynomials of constant degree without imaginary roots: if all roots
at `t = 0` lie in the left half-plane, so do all roots at `t = 1`. -/
theorem homotopy_roots {N : ℕ} {c : ℕ → ℝ → ℂ} (hc : ∀ i, Continuous (c i))
    (hlead : ∀ t ∈ Icc (0 : ℝ) 1, c N t ≠ 0)
    (h0 : ∀ z, polyFn N (fun i => c i 0) z = 0 → z.re < 0)
    (him : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, polyFn N (fun i => c i t) z = 0 → z.re ≠ 0) :
    ∀ z, polyFn N (fun i => c i 1) z = 0 → z.re < 0 := by
  intro z₁ hz₁
  by_contra hcon
  push Not at hcon
  -- a uniform bound for the roots
  have hbd : ∃ R, ∀ t ∈ Icc (0 : ℝ) 1, 1 + ∑ i ∈ Finset.range N, ‖c i t‖ / ‖c N t‖ ≤ R := by
    have hcont : ContinuousOn (fun t => 1 + ∑ i ∈ Finset.range N, ‖c i t‖ / ‖c N t‖)
        (Icc (0 : ℝ) 1) := by
      apply ContinuousOn.add continuousOn_const
      apply continuousOn_finsetSum
      intro i _
      exact (hc i).norm.continuousOn.div (hc N).norm.continuousOn
        fun t ht => (norm_pos_iff.2 (hlead t ht)).ne'
    obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    exact ⟨R, fun t ht => hR ⟨t, ht, rfl⟩⟩
  obtain ⟨R, hR⟩ := hbd
  have hjoint : Continuous (fun p : ℝ × ℂ => polyFn N (fun i => c i p.1) p.2) := by
    unfold polyFn
    apply continuous_finsetSum
    intro i _
    exact ((hc i).comp continuous_fst).mul (continuous_snd.pow i)
  let K : Set (ℝ × ℂ) := (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 R) ∩
    ({p | polyFn N (fun i => c i p.1) p.2 = 0} ∩ {p | 0 ≤ p.2.re})
  have hK : IsCompact K := by
    apply (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    apply IsClosed.inter
    · exact isClosed_eq hjoint continuous_const
    · exact isClosed_le continuous_const (Complex.continuous_re.comp continuous_snd)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, polyFn N (fun i => c i t) z = 0 → 0 ≤ z.re →
      t ∈ Prod.fst '' K := by
    intro t ht z hz hre
    refine ⟨(t, z), ⟨⟨ht, ?_⟩, hz, hre⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (root_bound (c := fun i => c i t) (hlead t ht) hz).trans (hR t ht)
  obtain ⟨t₀, ht₀, hmin⟩ := (hK.image continuous_fst).exists_isLeast
    ⟨1, hmem 1 (by simp) z₁ hz₁ hcon⟩
  obtain ⟨⟨t, z⟩, ⟨⟨ht, -⟩, hz, hre⟩, rfl⟩ := ht₀
  simp only at ht hz hre hmin
  simp only [mem_ofPred_eq] at hz hre
  have hre' : 0 < z.re := lt_of_le_of_ne hre (him t ht z hz).symm
  have htpos : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · subst h; exact absurd (h0 z hz) (not_lt.2 hre)
    · exact h
  have hev := root_continuity (l := 𝓝[<] t) (c := c) (d := fun i => c i t) (N := N)
    (fun i _ => ((hc i).tendsto t).mono_left nhdsWithin_le_nhds) (hlead t ht) hz hre'
  have hev2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo 0 t := Ioo_mem_nhdsLT htpos
  obtain ⟨s, ⟨w, hw, hwz⟩, hs⟩ := (hev.and hev2).exists
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hwre : 0 ≤ w.re := by
    have := (Complex.re_le_norm (z - w)).trans_lt hwz
    simp at this; linarith
  exact absurd (hmin (hmem s hsI w hw hwre)) (not_le.2 hs.2)

/-! ### From the rest frame to a moving frame -/

theorem sum_cov_sq (a q : Fin 3 → ℝ) (t : ℝ) (z : ℂ) :
    ∑ j, (z * ((t * a j : ℝ) : ℂ) + Complex.I * q j) ^ 2
      = ((t ^ 2 * ∑ j, a j ^ 2 : ℝ) : ℂ) * z ^ 2
        + (2 * Complex.I * ((t * ∑ j, a j * q j : ℝ) : ℂ)) * z + ((-∑ j, q j ^ 2 : ℝ) : ℂ) := by
  simp only [Fin.sum_univ_three]
  push_cast
  linear_combination ((q 0 : ℂ) ^ 2 + (q 1 : ℂ) ^ 2 + (q 2 : ℂ) ^ 2) * Complex.I_sq

theorem sum_sq_pos_of_ne {q : Fin 3 → ℝ} (hq : q ≠ 0) : 0 < ∑ j, q j ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hq
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by
    have : q j ≠ 0 := hj
    positivity⟩

theorem eq_zero_of_sum_sq {q : Fin 3 → ℝ} (hq : ∑ j, q j ^ 2 = 0) : q = 0 := by
  by_contra h
  exact (sum_sq_pos_of_ne h).ne' hq

/-- A dispersion form `G(b, y)`, polynomial of degree `N` in `Γ` along affine families of
covectors, together with the facts about it in the rest frame which imply stability in all
inertial frames. -/
structure DispForm (N : ℕ) (G : ℂ → ℂ → ℂ) (C : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ) : Prop where
  cont : ∀ (i : ℕ) (f₀ f₁ f₂ f₃ f₄ : ℝ → ℂ), Continuous f₀ → Continuous f₁ → Continuous f₂ →
    Continuous f₃ → Continuous f₄ → Continuous fun t => C i (f₀ t) (f₁ t) (f₂ t) (f₃ t) (f₄ t)
  expand : ∀ b₀ b₁ y₀ y₁ y₂ z : ℂ, G (z * b₁ + b₀) (y₂ * z ^ 2 + y₁ * z + y₀)
    = polyFn N (fun i => C i b₀ b₁ y₀ y₁ y₂) z
  lead : ∀ (b₀ y₀ y₁ : ℂ) (a₀ T : ℝ), 0 ≤ T → T < a₀ ^ 2 → C N b₀ a₀ y₀ y₁ T ≠ 0
  rest : ∀ (b : ℂ) (k : ℝ), 0 < k → G b ((-k : ℝ) : ℂ) = 0 → b.re < 0
  null : ∀ β : ℝ, G (Complex.I * β) 0 = 0 → β = 0

variable {N : ℕ} {G : ℂ → ℂ → ℂ} {C : ℕ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ}

theorem DispForm.expand' (h : DispForm N G C) (a₀ q₀ : ℝ) (a q : Fin 3 → ℝ) (t : ℝ) (z : ℂ) :
    G (z * a₀ + Complex.I * q₀) (∑ j, (z * ((t * a j : ℝ) : ℂ) + Complex.I * q j) ^ 2)
      = polyFn N (fun i => C i (Complex.I * q₀) a₀ ((-∑ j, q j ^ 2 : ℝ) : ℂ)
          (2 * Complex.I * ((t * ∑ j, a j * q j : ℝ) : ℂ)) ((t ^ 2 * ∑ j, a j ^ 2 : ℝ) : ℂ)) z := by
  rw [sum_cov_sq, h.expand]

/-- No growing or neutral modes with nonzero wave vector. -/
theorem DispForm.boost_neg (h : DispForm N G C) {a₀ q₀ : ℝ} {a q : Fin 3 → ℝ} (ha0 : 0 < a₀)
    (ha : ∑ j, a j ^ 2 < a₀ ^ 2) (hq : a₀ * q₀ = ∑ j, a j * q j) (hqne : q ≠ 0) {Γ : ℂ}
    (hΓ : G (Γ * a₀ + Complex.I * q₀) (∑ j, (Γ * a j + Complex.I * q j) ^ 2) = 0) :
    Γ.re < 0 := by
  have hT : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQ := sum_sq_pos_of_ne hqne
  refine homotopy_roots (N := N) (c := fun i t => C i (Complex.I * q₀) a₀
    ((-∑ j, q j ^ 2 : ℝ) : ℂ) (2 * Complex.I * ((t * ∑ j, a j * q j : ℝ) : ℂ))
    ((t ^ 2 * ∑ j, a j ^ 2 : ℝ) : ℂ)) ?_ ?_ ?_ ?_ Γ ?_
  · intro i
    apply h.cont i
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))
    · exact Complex.continuous_ofReal.comp ((continuous_id.pow 2).mul continuous_const)
  · intro t ht
    apply h.lead
    · positivity
    · have : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
      nlinarith
  · intro z hz
    rw [← h.expand' a₀ q₀ a q 0 z] at hz
    have e : ∑ j, (z * ((0 * a j : ℝ) : ℂ) + Complex.I * q j) ^ 2 = ((-∑ j, q j ^ 2 : ℝ) : ℂ) := by
      rw [sum_cov_sq]; simp
    rw [e] at hz
    have := h.rest _ _ hQ hz
    simp at this
    nlinarith
  · intro t ht z hz hre
    rw [← h.expand' a₀ q₀ a q t z] at hz
    obtain ⟨x, m⟩ := z
    simp only at hre
    subst hre
    have e1 : (⟨0, m⟩ : ℂ) * a₀ + Complex.I * q₀ = Complex.I * ((m * a₀ + q₀ : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    have e2 : ∑ j, ((⟨0, m⟩ : ℂ) * ((t * a j : ℝ) : ℂ) + Complex.I * q j) ^ 2
        = ((-∑ j, (m * (t * a j) + q j) ^ 2 : ℝ) : ℂ) := by
      have : (⟨0, m⟩ : ℂ) = Complex.I * m := by apply Complex.ext <;> simp
      rw [this]
      simp only [Fin.sum_univ_three]
      push_cast
      linear_combination (((m : ℂ) * (t * a 0) + q 0) ^ 2 + ((m : ℂ) * (t * a 1) + q 1) ^ 2
        + ((m : ℂ) * (t * a 2) + q 2) ^ 2) * Complex.I_sq
    rw [e1, e2] at hz
    have hk0 : 0 ≤ ∑ j, (m * (t * a j) + q j) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hk0.eq_or_lt with hk | hk
    · rw [← hk] at hz
      have hβ := h.null (m * a₀ + q₀) (by simpa using hz)
      have hv : (fun j => m * (t * a j) + q j) = 0 := eq_zero_of_sum_sq hk.symm
      have hqj : ∀ j, q j = -(m * t * a j) := fun j => by
        have := congrFun hv j
        simp only [Pi.zero_apply] at this
        linarith
      have hsum : ∑ j, a j * q j = -(m * t) * ∑ j, a j ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hqj]; ring
      have hq0 : q₀ = -(m * a₀) := by linarith
      rw [hsum, hq0] at hq
      have hm : m * (a₀ ^ 2 - t * ∑ j, a j ^ 2) = 0 := by linear_combination -hq
      rcases mul_eq_zero.1 hm with hm | hm
      · apply hqne; funext j; rw [hqj, hm]; simp
      · have : t * ∑ j, a j ^ 2 ≤ ∑ j, a j ^ 2 := mul_le_of_le_one_left hT ht.2
        linarith
    · have := h.rest _ _ hk hz
      simp at this
  · rw [← h.expand' a₀ q₀ a q 1 Γ]
    simpa using hΓ

/-- No growing modes. -/
theorem DispForm.boost_nonpos (h : DispForm N G C) {a₀ q₀ : ℝ} {a q : Fin 3 → ℝ} (ha0 : 0 < a₀)
    (ha : ∑ j, a j ^ 2 < a₀ ^ 2) (hq : a₀ * q₀ = ∑ j, a j * q j) {Γ : ℂ}
    (hΓ : G (Γ * a₀ + Complex.I * q₀) (∑ j, (Γ * a j + Complex.I * q j) ^ 2) = 0) :
    Γ.re ≤ 0 := by
  by_cases hqne : q = 0
  swap
  · exact (h.boost_neg ha0 ha hq hqne hΓ).le
  have hT : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hq0 : q₀ = 0 := by
    rw [hqne] at hq; simp at hq
    rcases hq with hq | hq
    · linarith
    · exact hq
  subst hq0
  by_contra hcon
  push Not at hcon
  let p₀ : ℝ := a 0 / a₀
  let p : Fin 3 → ℝ := fun j => if j = 0 then 1 else 0
  have hpp : a₀ * p₀ = ∑ j, a j * p j := by
    simp [p, p₀]; field_simp
  have hcδ : ∀ i, Continuous fun δ : ℝ => C i (Complex.I * ((δ * p₀ : ℝ) : ℂ)) a₀
      ((-∑ j, (δ * p j) ^ 2 : ℝ) : ℂ) (2 * Complex.I * ((1 * ∑ j, a j * (δ * p j) : ℝ) : ℂ))
      (((1 : ℝ) ^ 2 * ∑ j, a j ^ 2 : ℝ) : ℂ) := by
    intro i
    apply h.cont i
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
    · fun_prop
  have hz : polyFn N (fun i => C i (Complex.I * (((0 : ℝ) * p₀ : ℝ) : ℂ)) a₀
      ((-∑ j, ((0 : ℝ) * p j) ^ 2 : ℝ) : ℂ)
      (2 * Complex.I * ((1 * ∑ j, a j * ((0 : ℝ) * p j) : ℝ) : ℂ))
      (((1 : ℝ) ^ 2 * ∑ j, a j ^ 2 : ℝ) : ℂ)) Γ = 0 := by
    rw [← h.expand' a₀ (0 * p₀) a (fun j => 0 * p j) 1 Γ]
    simpa [hqne] using hΓ
  have hev := root_continuity (l := 𝓝[>] (0 : ℝ)) (fun i _ =>
    ((hcδ i).tendsto 0).mono_left nhdsWithin_le_nhds)
    (h.lead _ _ _ _ _ (by positivity) (by simpa using ha)) hz hcon
  obtain ⟨δ, ⟨w, hw, hwz⟩, hδ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hδ' : 0 < δ := hδ
  rw [← h.expand' a₀ (δ * p₀) a (fun j => δ * p j) 1 w] at hw
  have hneg : w.re < 0 := by
    apply h.boost_neg (q₀ := δ * p₀) (q := fun j => δ * p j) ha0 ha _ _ (by simpa using hw)
    · calc a₀ * (δ * p₀) = δ * (a₀ * p₀) := by ring
        _ = _ := by rw [hpp, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    · intro h0
      have := congrFun h0 0
      simp [p] at this
      linarith
  have := (Complex.re_le_norm (Γ - w)).trans_lt hwz
  simp at this
  linarith

/-! ### The two channels -/

/-- The sound channel with its lower-order terms. -/
def Coef.sndForm (c : Coef) (b y : ℂ) : ℂ :=
  c.quadA * b ^ 4 - c.quadB * b ^ 2 * y + c.quadD * y ^ 2 + c.ρ * (c.τε + c.τQ) * b ^ 3
    - (c.visc + c.ρ * c.c2 * (c.τε + c.τQ)) * b * y + c.ρ * b ^ 2 - c.ρ * c.c2 * y

/-- The shear channel with its lower-order term. -/
def Coef.shrForm (c : Coef) (b y : ℂ) : ℂ := c.ρ * c.τQ * b ^ 2 - c.η * y + c.ρ * b

/-- Coefficients of `Coef.sndForm` along `b = Γ b₁ + b₀`, `y = y₂ Γ² + y₁ Γ + y₀`. -/
def Coef.sndCoeff (c : Coef) (i : ℕ) (b₀ b₁ y₀ y₁ y₂ : ℂ) : ℂ :=
  match i with
  | 0 => c.quadA * b₀ ^ 4 - c.quadB * (b₀ ^ 2 * y₀) + c.quadD * y₀ ^ 2
      + c.ρ * (c.τε + c.τQ) * b₀ ^ 3 - (c.visc + c.ρ * c.c2 * (c.τε + c.τQ)) * (b₀ * y₀)
      + c.ρ * b₀ ^ 2 - c.ρ * c.c2 * y₀
  | 1 => c.quadA * (4 * b₀ ^ 3 * b₁) - c.quadB * (b₀ ^ 2 * y₁ + 2 * b₀ * b₁ * y₀)
      + c.quadD * (2 * y₀ * y₁) + c.ρ * (c.τε + c.τQ) * (3 * b₀ ^ 2 * b₁)
      - (c.visc + c.ρ * c.c2 * (c.τε + c.τQ)) * (b₀ * y₁ + b₁ * y₀)
      + c.ρ * (2 * b₀ * b₁) - c.ρ * c.c2 * y₁
  | 2 => c.quadA * (6 * b₀ ^ 2 * b₁ ^ 2) - c.quadB * (b₀ ^ 2 * y₂ + 2 * b₀ * b₁ * y₁ + b₁ ^ 2 * y₀)
      + c.quadD * (y₁ ^ 2 + 2 * y₀ * y₂) + c.ρ * (c.τε + c.τQ) * (3 * b₀ * b₁ ^ 2)
      - (c.visc + c.ρ * c.c2 * (c.τε + c.τQ)) * (b₀ * y₂ + b₁ * y₁)
      + c.ρ * b₁ ^ 2 - c.ρ * c.c2 * y₂
  | 3 => c.quadA * (4 * b₀ * b₁ ^ 3) - c.quadB * (2 * b₀ * b₁ * y₂ + b₁ ^ 2 * y₁)
      + c.quadD * (2 * y₁ * y₂) + c.ρ * (c.τε + c.τQ) * b₁ ^ 3
      - (c.visc + c.ρ * c.c2 * (c.τε + c.τQ)) * (b₁ * y₂)
  | 4 => c.quadA * b₁ ^ 4 - c.quadB * (b₁ ^ 2 * y₂) + c.quadD * y₂ ^ 2
  | _ => 0

/-- Coefficients of `Coef.shrForm` along `b = Γ b₁ + b₀`, `y = y₂ Γ² + y₁ Γ + y₀`. -/
def Coef.shrCoeff (c : Coef) (i : ℕ) (b₀ b₁ y₀ y₁ y₂ : ℂ) : ℂ :=
  match i with
  | 0 => c.ρ * c.τQ * b₀ ^ 2 - c.η * y₀ + c.ρ * b₀
  | 1 => c.ρ * c.τQ * (2 * b₀ * b₁) - c.η * y₁ + c.ρ * b₁
  | 2 => c.ρ * c.τQ * b₁ ^ 2 - c.η * y₂
  | _ => 0

theorem Coef.visc_pos (c : Coef) (hs : c.StableIneq) : 0 < c.visc := by
  have := hs.η_pos; have := hs.ζ_nonneg; unfold Coef.visc; linarith

theorem Coef.quadA_pos (c : Coef) (hb : c.Basic) : 0 < c.quadA :=
  mul_pos (mul_pos hb.ρ_pos hb.τε_pos) hb.τQ_pos

/-- An imaginary root of `r b² + s b + 1` cannot exist when `s ≠ 0`. -/
theorem imag_quadratic_ne {r s : ℝ} (hs : s ≠ 0) (β : ℝ) :
    (r : ℂ) * (Complex.I * β) ^ 2 + s * (Complex.I * β) + 1 ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  have e : (r : ℂ) * (Complex.I * β) ^ 2 + s * (Complex.I * β) + 1
      = ((1 - r * β ^ 2 : ℝ) : ℂ) + ((s * β : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination (r : ℂ) * β ^ 2 * Complex.I_sq
  rw [e] at hi hr
  simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.zero_re,
    Complex.zero_im] at hi hr
  have hβ : β = 0 := by
    have : s * β = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hs
  rw [hβ] at hr
  norm_num at hr

theorem Coef.shr_dispForm (c : Coef) (hb : c.Basic) (hc : c.CausalIneq) (hs : c.StableIneq) :
    DispForm 2 c.shrForm c.shrCoeff where
  cont := by
    intro i f₀ f₁ f₂ f₃ f₄ h₀ h₁ h₂ h₃ h₄
    match i with
    | 0 => simp only [Coef.shrCoeff]; fun_prop
    | 1 => simp only [Coef.shrCoeff]; fun_prop
    | 2 => simp only [Coef.shrCoeff]; fun_prop
    | (n + 3) => simp only [Coef.shrCoeff]; fun_prop
  expand := by
    intro b₀ b₁ y₀ y₁ y₂ z
    simp only [polyFn, Finset.sum_range_succ, Finset.sum_range_zero, Coef.shrCoeff, Coef.shrForm]
    ring
  lead := by
    intro b₀ y₀ y₁ a₀ T hT hTa
    simp only [Coef.shrCoeff]
    have h1 := hc.shear
    have h2 := hs.η_pos
    have : 0 < c.ρ * c.τQ * a₀ ^ 2 - c.η * T := by nlinarith [mul_pos h2 (sub_pos.2 hTa)]
    exact_mod_cast this.ne'
  rest := by
    intro b k hk h
    have h2 := hs.η_pos
    have hρ := hb.ρ_pos
    have hq := hb.τQ_pos
    by_contra hx
    push Not at hx
    obtain ⟨x, y⟩ := b
    simp only at hx
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    have hrt : 0 < c.ρ * c.τQ := mul_pos hρ hq
    have e : c.shrForm ⟨x, y⟩ ((-k : ℝ) : ℂ)
        = ((c.ρ * c.τQ * (x ^ 2 - y ^ 2) + c.η * k + c.ρ * x : ℝ) : ℂ)
          + ((2 * (c.ρ * c.τQ) * x * y + c.ρ * y : ℝ) : ℂ) * Complex.I := by
      have : (⟨x, y⟩ : ℂ) = x + y * Complex.I := by apply Complex.ext <;> simp
      rw [this, Coef.shrForm]
      push_cast
      linear_combination (c.ρ * c.τQ * y ^ 2 : ℂ) * Complex.I_sq
    rw [e] at hr hi
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.zero_re,
      Complex.zero_im] at hi hr
    have hy : y = 0 := by
      have h3 : y * (2 * (c.ρ * c.τQ) * x + c.ρ) = 0 := by linarith
      have h4 : 0 < 2 * (c.ρ * c.τQ) * x + c.ρ := by positivity
      exact (mul_eq_zero.1 h3).resolve_right h4.ne'
    subst hy
    have : 0 < c.ρ * c.τQ * x ^ 2 + c.η * k + c.ρ * x := by positivity
    linarith
  null := by
    intro β h
    have hρ := hb.ρ_pos.ne'
    have h1 : (c.ρ : ℂ) * (Complex.I * β) * (((0 : ℝ) : ℂ) * (Complex.I * β) ^ 2
        + c.τQ * (Complex.I * β) + 1) = 0 := by
      rw [← h, Coef.shrForm]; push_cast; ring
    rcases mul_eq_zero.1 h1 with h2 | h2
    · simpa [hρ] using h2
    · exact absurd h2 (imag_quadratic_ne hb.τQ_pos.ne' β)

theorem Coef.snd_lead_pos (c : Coef) (hb : c.Basic) (hc : c.CausalIneq) {X T : ℝ} (hT : 0 ≤ T)
    (hX : T < X) : 0 < c.quadA * X ^ 2 - c.quadB * (X * T) + c.quadD * T ^ 2 := by
  have hA := c.quadA_pos hb
  have hXT : 0 ≤ X * T := by nlinarith
  have hd : 0 < X - T := by linarith
  rcases le_total c.quadA c.quadD with h | h
  · have h1 := mul_le_mul_of_nonneg_right hc.B_le hXT
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg T)
    have h3 := mul_pos hA (mul_pos hd hd)
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_right hc.B_le' hXT
    have h2 := mul_le_mul_of_nonneg_right h hT
    have h3 := mul_pos hd (mul_pos hA hd)
    have h4 := mul_le_mul_of_nonneg_left h2 hd.le
    nlinarith

theorem Coef.snd_dispForm (c : Coef) (hb : c.Basic) (hc : c.CausalIneq) (hs : c.StableIneq) :
    DispForm 4 c.sndForm c.sndCoeff where
  cont := by
    intro i f₀ f₁ f₂ f₃ f₄ h₀ h₁ h₂ h₃ h₄
    match i with
    | 0 => simp only [Coef.sndCoeff]; fun_prop
    | 1 => simp only [Coef.sndCoeff]; fun_prop
    | 2 => simp only [Coef.sndCoeff]; fun_prop
    | 3 => simp only [Coef.sndCoeff]; fun_prop
    | 4 => simp only [Coef.sndCoeff]; fun_prop
    | (n + 5) => simp only [Coef.sndCoeff]; fun_prop
  expand := by
    intro b₀ b₁ y₀ y₁ y₂ z
    simp only [polyFn, Finset.sum_range_succ, Finset.sum_range_zero, Coef.sndCoeff, Coef.sndForm]
    ring
  lead := by
    intro b₀ y₀ y₁ a₀ T hT hTa
    simp only [Coef.sndCoeff]
    have := c.snd_lead_pos hb hc hT hTa
    have h2 : c.quadA * a₀ ^ 4 - c.quadB * (a₀ ^ 2 * T) + c.quadD * T ^ 2 ≠ 0 := by
      have e : (a₀ ^ 2) ^ 2 = a₀ ^ 4 := by ring
      rw [e] at this; exact this.ne'
    exact_mod_cast h2
  rest := by
    intro b k hk h
    have hA := c.quadA_pos hb
    have hV := c.visc_pos hs
    have hρ := hb.ρ_pos
    have h2 := hs.c2_pos
    have hss : 0 < c.τε + c.τQ := add_pos hb.τε_pos hb.τQ_pos
    have hB := hc.B_nonneg
    have hD := hc.D_nonneg
    have hG : 0 < c.visc + c.ρ * c.c2 * (c.τε + c.τQ) := by positivity
    refine quartic_hurwitz (a₀ := k * (c.ρ * c.c2) + k ^ 2 * c.quadD)
      (a₁ := k * (c.visc + c.ρ * c.c2 * (c.τε + c.τQ))) (a₂ := c.ρ + k * c.quadB)
      (a₃ := c.ρ * (c.τε + c.τQ)) (a₄ := c.quadA) (by positivity) (by positivity) (by positivity)
      (by positivity) hA ?_ ?_
    · have h3 := mul_le_mul_of_nonneg_left hs.hurwitz (sq_nonneg k)
      have h4 : 0 < k * (c.ρ ^ 2 * (c.τε + c.τQ) * c.visc) := by positivity
      nlinarith
    · rw [← h, Coef.sndForm]; push_cast; ring
  null := by
    intro β h
    have hρ := hb.ρ_pos.ne'
    have hss : c.τε + c.τQ ≠ 0 := (add_pos hb.τε_pos hb.τQ_pos).ne'
    have h1 : (c.ρ : ℂ) * (Complex.I * β) ^ 2 * (((c.τε * c.τQ : ℝ) : ℂ) * (Complex.I * β) ^ 2
        + ((c.τε + c.τQ : ℝ) : ℂ) * (Complex.I * β) + 1) = 0 := by
      rw [← h, Coef.sndForm, Coef.quadA]; push_cast; ring
    rcases mul_eq_zero.1 h1 with h2 | h2
    · simpa [hρ] using h2
    · exact absurd h2 (imag_quadratic_ne hss β)

/-- Elimination: a nonzero amplitude makes the sound or the shear form vanish. -/
theorem Coef.disp_of_mode (c : Coef) {b : ℂ} {κ : Fin 3 → ℂ} {E : ℂ} {U : Fin 3 → ℂ}
    (hne : E ≠ 0 ∨ U ≠ 0) (hT : c.restT b κ E U + b * E + c.ρ * ∑ j, κ j * U j = 0)
    (hX : ∀ i, c.restX b κ E U i + c.c2 * E * κ i + c.ρ * b * U i = 0) :
    c.sndForm b (∑ j, κ j ^ 2) = 0 ∨ c.shrForm b (∑ j, κ j ^ 2) = 0 := by
  have hX' : (∑ j, κ j ^ 2) * ((c.τP + c.βε) * b + c.c2) * E
      + (c.ρ * c.τQ * b ^ 2 + (c.ρ * c.τP - c.visc) * (∑ j, κ j ^ 2) + c.ρ * b)
        * (∑ j, κ j * U j) = 0 := by
    have h0 := hX 0
    have h1 := hX 1
    have h2 := hX 2
    simp only [Coef.restX, Fin.sum_univ_three, Complex.coe_algebraMap] at h0 h1 h2
    simp only [Fin.sum_univ_three, Coef.visc]
    push_cast
    linear_combination κ 0 * h0 + κ 1 * h1 + κ 2 * h2
  simp only [Coef.restT, Complex.coe_algebraMap] at hT
  simp only [Coef.restX, Complex.coe_algebraMap] at hX
  generalize (∑ j, κ j ^ 2) = y at *
  generalize (∑ j, κ j * U j) = w at *
  by_cases hEw : E = 0 ∧ w = 0
  · obtain ⟨hE, hw⟩ := hEw
    right
    have hU : U ≠ 0 := hne.resolve_left (not_not.2 hE)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hU
    have hi' : U i ≠ 0 := hi
    have := hX i
    rw [hE, hw] at this
    have h3 : c.shrForm b y * U i = 0 := by rw [Coef.shrForm]; linear_combination this
    exact (mul_eq_zero.1 h3).resolve_right hi'
  · left
    have hdE : c.sndForm b y * E = 0 := by
      rw [Coef.sndForm, Coef.quadA, Coef.quadB, Coef.quadD]; push_cast
      linear_combination (c.ρ * c.τQ * b ^ 2 + (c.ρ * c.τP - c.visc) * y + c.ρ * b : ℂ) * hT
        - (c.ρ * ((c.τε + c.τQ) * b + 1) : ℂ) * hX'
    have hdw : c.sndForm b y * w = 0 := by
      rw [Coef.sndForm, Coef.quadA, Coef.quadB, Coef.quadD]; push_cast
      linear_combination (c.τε * b ^ 2 + c.βε * y + b : ℂ) * hX'
        - (y * ((c.τP + c.βε) * b + c.c2) : ℂ) * hT
    by_contra hS
    exact hEw ⟨(mul_eq_zero.1 hdE).resolve_left hS, (mul_eq_zero.1 hdw).resolve_left hS⟩

/-- Mode stability.  In the rest frame of the fluid an observer's time covector is
`(a₀, a)` with `-a₀² + |a|² = -1`, `a₀ > 0`, and a real wave covector is `(q₀, q)`, orthogonal to
it.  If the plane wave with covector `θ = Γ (a₀, a) + i (q₀, q)` solves the linearized equations
with a nonzero amplitude then `Re Γ ≤ 0`, and `Re Γ < 0` unless the wave covector vanishes. -/
theorem rest_mode_stable (c : Coef) (hb : c.Basic) (hc : c.CausalIneq) (hs : c.StableIneq)
    (a₀ : ℝ) (a : Fin 3 → ℝ) (ha : -a₀ ^ 2 + ∑ j, a j ^ 2 = -1) (ha0 : 0 < a₀)
    (q₀ : ℝ) (q : Fin 3 → ℝ) (hq : -(a₀ * q₀) + ∑ j, a j * q j = 0)
    (Γ : ℂ) (E : ℂ) (U : Fin 3 → ℂ) (hne : E ≠ 0 ∨ U ≠ 0)
    (b : ℂ) (κ : Fin 3 → ℂ) (hbdef : b = Γ * a₀ + Complex.I * q₀)
    (hκ : κ = fun j => Γ * a j + Complex.I * q j)
    (hT : c.restT b κ E U + b * E + c.ρ * ∑ j, κ j * U j = 0)
    (hX : ∀ i, c.restX b κ E U i + c.c2 * E * κ i + c.ρ * b * U i = 0) :
    Γ.re ≤ 0 ∧ ((q₀ ≠ 0 ∨ q ≠ 0) → Γ.re < 0) := by
  have ha' : ∑ j, a j ^ 2 < a₀ ^ 2 := by linarith
  have hq' : a₀ * q₀ = ∑ j, a j * q j := by linarith
  have hqne : (q₀ ≠ 0 ∨ q ≠ 0) → q ≠ 0 := by
    rintro h rfl
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hq'
    exact h.elim (fun h => h ((mul_eq_zero.1 hq').resolve_left ha0.ne')) (fun h => h rfl)
  have hdisp := c.disp_of_mode hne hT hX
  rw [hbdef, hκ] at hdisp
  rcases hdisp with h | h
  · exact ⟨(c.snd_dispForm hb hc hs).boost_nonpos ha0 ha' hq' h,
      fun hn => (c.snd_dispForm hb hc hs).boost_neg ha0 ha' hq' (hqne hn) h⟩
  · exact ⟨(c.shr_dispForm hb hc hs).boost_nonpos ha0 ha' hq' h,
      fun hn => (c.shr_dispForm hb hc hs).boost_neg ha0 ha' hq' (hqne hn) h⟩

end BDNK
