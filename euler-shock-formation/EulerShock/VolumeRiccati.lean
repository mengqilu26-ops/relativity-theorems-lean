import EulerShock.Defs

/-! # Volume of a spherical cap, and a Riccati-type differential inequality -/

open MeasureTheory Set

namespace RelEuler

lemma volRic_exists_basis {ω : E3} (hω : ‖ω‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = ω := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => ω)) := by
    constructor
    · intro i; exact hω
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 rfl⟩

lemma volRic_perp_bound {q r a c S : ℝ} (hq : -1 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r)
    (hS : a ^ 2 + c ^ 2 ≤ S ^ 2) (hS0 : 0 ≤ S) (hS1 : S ≤ 1 + r) (ha : q + r ≤ a) :
    |c| ≤ 2 * √(1 + r) := by
  have h4 : c ^ 2 ≤ 4 * (1 + r) := by
    have h1 : S ^ 2 ≤ (1 + r) ^ 2 := pow_le_pow_left₀ hS0 hS1 2
    rcases le_total 0 (q + r) with h | h
    · have h2 : (q + r) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h ha 2
      nlinarith [mul_nonneg (sub_nonneg.2 hq1.le) (by linarith : 0 ≤ q + r)]
    · nlinarith [sq_nonneg a]
  have h5 : c ^ 2 ≤ (2 * √(1 + r)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
  exact abs_le_of_sq_le_sq h5 (by positivity)

/-- The part of the ball of radius `1 + r` ahead of the plane `x·ω = q + r` has volume `O(1+r)`. -/
theorem cap_volume {ω : E3} (hω : ‖ω‖ = 1) {q r : ℝ} (hq : -1 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r) :
    volume.real {x : E3 | ‖x‖ ≤ 1 + r ∧ q + r ≤ inner ℝ x ω} ≤ 64 * (1 + r) := by
  obtain ⟨b, hb⟩ := volRic_exists_basis hω
  set M : ℝ := 2 * √(1 + r) with hM
  have hM0 : 0 ≤ M := by positivity
  set lo : Fin 3 → ℝ := ![q + r, -M, -M] with hlo
  set hi : Fin 3 → ℝ := ![1 + r, M, M] with hhi
  set f : E3 → (Fin 3 → ℝ) := fun x => WithLp.ofLp (b.repr x) with hf
  have hmp : MeasurePreserving f volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).comp
      b.measurePreserving_repr
  have hle : lo ≤ hi := by
    intro i; fin_cases i <;> simp [lo, hi] <;> linarith
  have hsub : {x : E3 | ‖x‖ ≤ 1 + r ∧ q + r ≤ inner ℝ x ω} ⊆ f ⁻¹' (Icc lo hi) := by
    rintro x ⟨hx, hx2⟩
    have hn : f x 0 ^ 2 + f x 1 ^ 2 + f x 2 ^ 2 = ‖x‖ ^ 2 := by
      rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [f]
    have h0 : f x 0 = inner ℝ x ω := by
      simp only [f, b.repr_apply_apply, hb, real_inner_comm]
    have hx0 : f x 0 ≤ 1 + r := by
      rw [h0]
      calc inner ℝ x ω ≤ ‖x‖ * ‖ω‖ := real_inner_le_norm _ _
        _ ≤ 1 + r := by rw [hω, mul_one]; exact hx
    rw [← h0] at hx2
    have h1 := abs_le.1 (volRic_perp_bound (c := f x 1) hq hq1 hr
      (by nlinarith [sq_nonneg (f x 2)]) (norm_nonneg x) hx hx2)
    have h2 := abs_le.1 (volRic_perp_bound (c := f x 2) hq hq1 hr
      (by nlinarith [sq_nonneg (f x 1)]) (norm_nonneg x) hx hx2)
    constructor
    · intro i; fin_cases i
      · exact hx2
      · exact h1.1
      · exact h2.1
    · intro i; fin_cases i
      · exact hx0
      · exact h1.2
      · exact h2.2
  have hbox : volume.real (Icc lo hi) = (1 - q) * (2 * M) * (2 * M) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle, Fin.prod_univ_three]
    simp [lo, hi]; ring
  have hfin : volume (f ⁻¹' (Icc lo hi)) ≠ ⊤ := by
    rw [hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top.ne
  have hMM : M * M = 4 * (1 + r) := by
    have := Real.mul_self_sqrt (by linarith : 0 ≤ 1 + r)
    rw [hM]; linear_combination 4 * this
  calc volume.real {x : E3 | ‖x‖ ≤ 1 + r ∧ q + r ≤ inner ℝ x ω}
      ≤ volume.real (f ⁻¹' (Icc lo hi)) := measureReal_mono hsub hfin
    _ = volume.real (Icc lo hi) := by
        rw [measureReal_def, measureReal_def,
          hmp.measure_preimage measurableSet_Icc.nullMeasurableSet]
    _ = 16 * (1 - q) * (1 + r) := by rw [hbox]; linear_combination 4 * (1 - q) * hMM
    _ ≤ 64 * (1 + r) := by nlinarith

lemma volRic_deriv_lower {A w z z0 z' : ℝ} (hA : 0 < A) (hw : 0 < w) (hz0 : 0 < z0) (hz : z0 ≤ z)
    (h : ∀ m : ℝ, 0 ≤ m → m * (z - z0 / 2) - A * m ^ 2 * w ≤ z') :
    z ^ 2 / (16 * A * w) ≤ z' := by
  have hzp : 0 < z := hz0.trans_le hz
  have hm : 0 ≤ z / (4 * A * w) := by positivity
  have h1 := h _ hm
  have h2 : z / (4 * A * w) * (z / 2) ≤ z / (4 * A * w) * (z - z0 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have h3 : z / (4 * A * w) * (z / 2) - A * (z / (4 * A * w)) ^ 2 * w = z ^ 2 / (16 * A * w) := by
    field_simp; ring
  linarith

theorem riccati {T σ A : ℝ} (hT : 0 < T) (hσ : 0 < σ) (hA : 0 < A) {Z Z' : ℝ → ℝ}
    (hZc : ContinuousOn Z (Ico 0 T)) (hZd : ∀ t ∈ Ioo 0 T, HasDerivAt Z (Z' t) t)
    (hZ0 : 0 < Z 0)
    (hineq : ∀ t ∈ Ioo 0 T, ∀ m : ℝ, 0 ≤ m →
      m * (Z t - Z 0 / 2) - A * m ^ 2 * (1 + σ * t) ≤ Z' t) :
    Real.log (1 + σ * T) ≤ 16 * A * σ / Z 0 := by
  have h0mem : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hint : interior (Ico 0 T) = Ioo 0 T := interior_Ico
  have hmono : MonotoneOn Z (Ico 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 T) hZc (f' := Z') ?_ ?_
    · intro t ht; rw [hint] at ht; exact (hZd t ht).hasDerivWithinAt
    · intro t ht; rw [hint] at ht
      simpa using hineq t ht 0 le_rfl
  have hZge : ∀ t ∈ Ico 0 T, Z 0 ≤ Z t := fun t ht => hmono h0mem ht ht.1
  have hZpos : ∀ t ∈ Ico 0 T, 0 < Z t := fun t ht => hZ0.trans_le (hZge t ht)
  have hw : ∀ t : ℝ, 0 ≤ t → 0 < 1 + σ * t := fun t ht => by positivity
  have hanti : AntitoneOn (fun t => (Z t)⁻¹ + Real.log (1 + σ * t) / (16 * A * σ)) (Ico 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 T)
      (f' := fun t => -Z' t / Z t ^ 2 + (σ / (1 + σ * t)) / (16 * A * σ)) ?_ ?_ ?_
    · refine (hZc.inv₀ fun t ht => (hZpos t ht).ne').add ?_
      refine ContinuousOn.div_const (ContinuousOn.log (by fun_prop) ?_) _
      exact fun t ht => (hw t ht.1).ne'
    · intro t ht; rw [hint] at ht
      have h1 := (hZd t ht).inv (hZpos t ⟨ht.1.le, ht.2⟩).ne'
      have h2 : HasDerivAt (fun t => 1 + σ * t) σ t := by
        simpa using ((hasDerivAt_id t).const_mul σ).const_add 1
      exact (h1.add ((h2.log (hw t ht.1.le).ne').div_const _)).hasDerivWithinAt
    · intro t ht; rw [hint] at ht
      have hz := hZpos t ⟨ht.1.le, ht.2⟩
      have hwt := hw t ht.1.le
      have h := volRic_deriv_lower hA hwt hZ0 (hZge t ⟨ht.1.le, ht.2⟩) (hineq t ht)
      have h1 : (σ / (1 + σ * t)) / (16 * A * σ) = Z t ^ 2 / (16 * A * (1 + σ * t)) / Z t ^ 2 := by
        field_simp
      have h2 := div_le_div_of_nonneg_right h (sq_nonneg (Z t))
      rw [h1, neg_div]; linarith
  have hlt : ∀ t ∈ Ico 0 T, Real.log (1 + σ * t) ≤ 16 * A * σ / Z 0 := by
    intro t ht
    have h := hanti h0mem ht ht.1
    simp only [mul_zero, add_zero, Real.log_one, zero_div] at h
    have h1 : 0 < (Z t)⁻¹ := inv_pos.2 (hZpos t ht)
    have h2 : Real.log (1 + σ * t) / (16 * A * σ) ≤ (Z 0)⁻¹ := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    calc _ ≤ _ := h2
      _ = _ := by ring
  have hcont : ContinuousWithinAt (fun t => Real.log (1 + σ * t)) (Ico 0 T) T :=
    ((by fun_prop : ContinuousAt (fun t => 1 + σ * t) T).log (hw T hT.le).ne').continuousWithinAt
  have hcl : T ∈ closure (Ico 0 T) := by
    rw [closure_Ico hT.ne]; exact ⟨hT.le, le_rfl⟩
  exact hcont.closure_le hcl continuousWithinAt_const hlt

end RelEuler
