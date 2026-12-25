import Hawking.Defs

/-! # Solutions with prescribed data on the null line `v = v₁`, vanishing for `u ≤ u₁` -/

open MeasureTheory Filter Topology Complex Set
open scoped BoundedContinuousFunction

noncomputable section

namespace Hawking

namespace GoursatAux

/-- Primitive of an exponentially bounded function. -/
theorem norm_integral_le_exp {f : ℝ → ℂ} {a M l : ℝ} (hl : 0 < l)
    (hf : ∀ s, ‖f s‖ ≤ M * Real.exp (l * |s - a|)) (u : ℝ) :
    ‖∫ s in a..u, f s‖ ≤ M / l * Real.exp (l * |u - a|) := by
  have hM : 0 ≤ M := by
    have := (norm_nonneg _).trans (hf a)
    simpa using this
  have hMl : 0 ≤ M / l := by positivity
  rcases le_total a u with h | h
  · have hd : ∀ s, HasDerivAt (fun s => M / l * Real.exp (l * (s - a)))
        (M * Real.exp (l * (s - a))) s := by
      intro s
      have := ((((hasDerivAt_id' s).sub_const a).const_mul l).exp).const_mul (M / l)
      refine this.congr_deriv ?_
      field_simp
    have hi : IntervalIntegrable (fun s => M * Real.exp (l * (s - a))) volume a u :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f) h
      (g := fun s => M * Real.exp (l * (s - a)))
      (Eventually.of_forall fun s hs => by
        have := hf s
        rwa [abs_of_nonneg (by linarith [hs.1])] at this) hi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi] at this
    rw [abs_of_nonneg (by linarith)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
    linarith
  · have hd : ∀ s, HasDerivAt (fun s => -(M / l * Real.exp (l * (a - s))))
        (M * Real.exp (l * (a - s))) s := by
      intro s
      have := (((((hasDerivAt_id' s).const_sub a).const_mul l).exp).const_mul (M / l)).neg
      refine this.congr_deriv ?_
      field_simp
    have hi : IntervalIntegrable (fun s => M * Real.exp (l * (a - s))) volume u a :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f) h
      (g := fun s => M * Real.exp (l * (a - s)))
      (Eventually.of_forall fun s hs => by
        have := hf s
        rwa [abs_of_nonpos (by linarith [hs.2]), neg_sub] at this) hi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi] at this
    rw [abs_of_nonpos (by linarith), neg_sub, intervalIntegral.integral_symm, norm_neg]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at this
    linarith

/-- The double primitive. -/
def J (a b : ℝ) (F : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ := ∫ s in a..z.1, ∫ t in b..z.2, F (s, t)

theorem continuous_inner {F : ℝ × ℝ → ℂ} (hF : Continuous F) (b : ℝ) :
    Continuous fun z : ℝ × ℝ => ∫ t in b..z.2, F (z.1, t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : ℝ × ℝ) t => F (z.1, t)) (by unfold Function.uncurry; fun_prop) continuous_snd

theorem continuous_inner' {F : ℝ × ℝ → ℂ} (hF : Continuous F) (a : ℝ) :
    Continuous fun z : ℝ × ℝ => ∫ s in a..z.1, F (s, z.2) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : ℝ × ℝ) t => F (t, z.2)) (by unfold Function.uncurry; fun_prop) continuous_fst

theorem continuous_J {F : ℝ × ℝ → ℂ} (hF : Continuous F) (a b : ℝ) : Continuous (J a b F) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (z : ℝ × ℝ) s => ∫ t in b..z.2, F (s, t)) ?_ continuous_fst
  exact (continuous_inner hF b).comp (f := fun x : (ℝ × ℝ) × ℝ => (x.2, x.1.2)) (by fun_prop)

theorem J_swap {F : ℝ × ℝ → ℂ} (hF : Continuous F) (a b : ℝ) (z : ℝ × ℝ) :
    J a b F z = ∫ t in b..z.2, ∫ s in a..z.1, F (s, t) := by
  unfold J
  refine intervalIntegral_intervalIntegral_swap (F := fun s t => F (s, t)) ?_
  have h : IntegrableOn F (uIcc a z.1 ×ˢ uIcc b z.2) (volume.prod volume) :=
    hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have h' := h.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  exact h'

theorem norm_J_le {F : ℝ × ℝ → ℂ} {a b M l : ℝ} (hl : 0 < l)
    (hF : ∀ s t, ‖F (s, t)‖ ≤ M * Real.exp (l * |s - a|) * Real.exp (l * |t - b|)) (z : ℝ × ℝ) :
    ‖J a b F z‖ ≤ M / l ^ 2 * (Real.exp (l * |z.1 - a|) * Real.exp (l * |z.2 - b|)) := by
  have h1 : ∀ s, ‖∫ t in b..z.2, F (s, t)‖
      ≤ (M / l * Real.exp (l * |z.2 - b|)) * Real.exp (l * |s - a|) := by
    intro s
    refine (norm_integral_le_exp hl (hF s) z.2).trans (le_of_eq ?_)
    ring
  refine (norm_integral_le_exp hl h1 z.1).trans (le_of_eq ?_)
  field_simp

theorem J_sub {F G : ℝ × ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) (a b : ℝ) (z : ℝ × ℝ) :
    J a b F z - J a b G z = J a b (fun x => F x - G x) z := by
  unfold J
  rw [← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    simp only
    rw [intervalIntegral.integral_sub] <;>
      exact (by fun_prop : Continuous _).intervalIntegrable _ _
  · exact ((continuous_inner hF b).comp (f := fun s : ℝ => (s, z.2)) (by fun_prop)).intervalIntegrable _ _
  · exact ((continuous_inner hG b).comp (f := fun s : ℝ => (s, z.2)) (by fun_prop)).intervalIntegrable _ _

theorem J_eq_zero {F : ℝ × ℝ → ℂ} {a b : ℝ} (hF : ∀ s t, s ≤ a → F (s, t) = 0) {z : ℝ × ℝ}
    (hz : z.1 ≤ a) : J a b F z = 0 := by
  unfold J
  rw [intervalIntegral.integral_congr (g := fun _ => 0)]
  · simp
  · intro s hs
    rw [uIcc_of_ge hz] at hs
    simp [hF s _ hs.2]

/-- The weight. -/
def wt (a b l : ℝ) (z : ℝ × ℝ) : ℝ := Real.exp (l * |z.1 - a|) * Real.exp (l * |z.2 - b|)

theorem wt_pos (a b l : ℝ) (z : ℝ × ℝ) : 0 < wt a b l z := by unfold wt; positivity

theorem one_le_wt {a b l : ℝ} (hl : 0 < l) (z : ℝ × ℝ) : 1 ≤ wt a b l z :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (Real.one_le_exp (by positivity))

theorem continuous_wt (a b l : ℝ) : Continuous (wt a b l) := by unfold wt; fun_prop

/-- The integral equation has a continuous solution, vanishing for `u ≤ a` if `g` does. -/
theorem exists_fixed {K : ℝ × ℝ → ℝ} (hK : Continuous K) {C : ℝ} (hC : ∀ z, |K z| ≤ C) (a b : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) {G : ℝ} (hG : ∀ u, ‖g u‖ ≤ G) (h0 : ∀ u ≤ a, g u = 0) :
    ∃ H : ℝ × ℝ → ℂ, Continuous H ∧ (∀ z, H z = g z.1 - J a b (fun x => K x * H x) z) ∧
      ∀ z, z.1 ≤ a → H z = 0 := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  set l : ℝ := 2 * C + 1 with hl
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hCl : C / l ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hwc : Continuous (wt a b l) := continuous_wt a b l
  -- the integrand
  have hI : ∀ k : ℝ × ℝ →ᵇ ℂ, Continuous fun x => (K x : ℂ) * ((wt a b l x : ℂ) * k x) := by
    intro k; fun_prop
  have hIb : ∀ (f : ℝ × ℝ → ℂ) (D : ℝ), (∀ x, ‖f x‖ ≤ D) → ∀ z,
      ‖J a b (fun x => (K x : ℂ) * ((wt a b l x : ℂ) * f x)) z‖ ≤ 1 / 2 * D * wt a b l z := by
    intro f D hD z
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    have := norm_J_le (a := a) (b := b) (M := C * D) (l := l)
      (F := fun x => (K x : ℂ) * ((wt a b l x : ℂ) * f x)) hl0 (by
        intro s t
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (wt_pos _ _ _ _).le]
        calc |K (s, t)| * (wt a b l (s, t) * ‖f (s, t)‖) ≤ C * (wt a b l (s, t) * D) := by
              have := (wt_pos a b l (s, t)).le
              gcongr
              · exact hC _
              · exact hD _
          _ = _ := by simp only [wt]; ring) z
    refine this.trans ?_
    change _ * wt a b l z ≤ _
    refine mul_le_mul_of_nonneg_right ?_ (wt_pos _ _ _ _).le
    calc C * D / l ^ 2 = C / l ^ 2 * D := by ring
      _ ≤ _ := by gcongr
  let T : (ℝ × ℝ →ᵇ ℂ) → (ℝ × ℝ →ᵇ ℂ) := fun k =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z => (wt a b l z : ℂ)⁻¹ * (g z.1 - J a b (fun x => (K x : ℂ) * ((wt a b l x : ℂ) * k x)) z))
      (by
        have h1 := continuous_J (hI k) a b
        have h2 : Continuous fun z => (wt a b l z : ℂ)⁻¹ :=
          Continuous.inv₀ (by fun_prop) fun z => by exact_mod_cast (wt_pos a b l z).ne'
        fun_prop) (G + 1 / 2 * ‖k‖) (by
        intro z
        have hw := wt_pos a b l z
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw]
        have h1 := hIb k ‖k‖ k.norm_coe_le_norm z
        have h2 := norm_sub_le (g z.1) (J a b (fun x => (K x : ℂ) * ((wt a b l x : ℂ) * k x)) z)
        have h3 := hG z.1
        have h4 : G * 1 ≤ G * wt a b l z := by gcongr; exact one_le_wt hl0 z
        linarith)
  have hT : ∀ k z, T k z =
      (wt a b l z : ℂ)⁻¹ * (g z.1 - J a b (fun x => (K x : ℂ) * ((wt a b l x : ℂ) * k x)) z) :=
    fun _ _ => rfl
  have hcon : ContractingWith (1 / 2) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun k₁ k₂ => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro z
    have hw := wt_pos a b l z
    rw [dist_eq_norm, hT, hT, ← mul_sub, sub_sub_sub_cancel_left, J_sub (hI _) (hI _),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw.le, inv_mul_le_iff₀ hw]
    have := hIb (fun x => k₂ x - k₁ x) (dist k₁ k₂) (fun x => by
      rw [← dist_eq_norm, dist_comm]; exact BoundedContinuousFunction.dist_coe_le_dist x) z
    simp only [mul_sub] at this ⊢
    refine this.trans (le_of_eq ?_)
    simp; ring
  let S : Set (ℝ × ℝ →ᵇ ℂ) := {k | ∀ z : ℝ × ℝ, z.1 ≤ a → k z = 0}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have hST : MapsTo T S S := by
    intro k hk z hz
    rw [hT, h0 _ hz, J_eq_zero (fun s t hs => by simp [hk (s, t) hs]) hz]
    simp
  obtain ⟨k, hkS, hk, -⟩ := ContractingWith.exists_fixedPoint' hS.isComplete hST
    (hcon.restrict hST) (x := 0) (fun _ _ => rfl) (edist_ne_top _ _)
  refine ⟨fun z => (wt a b l z : ℂ) * k z, by fun_prop, fun z => ?_, fun z hz => ?_⟩
  · have hw : (wt a b l z : ℂ) ≠ 0 := by exact_mod_cast (wt_pos a b l z).ne'
    have := hT k z
    rw [hk] at this
    change (wt a b l z : ℂ) * k z = _
    rw [this, mul_inv_cancel_left₀ hw]
  · simp [hkS z hz]

end GoursatAux
open GoursatAux in
/-- Characteristic initial value problem for the mode equation. -/
theorem exists_goursat {V : ℝ → ℝ} (hc : Continuous V) (hb : ∃ C, ∀ x, |V x| ≤ C) (vs u₁ v₁ : ℝ)
    {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g) (h3 : ∀ u ≤ u₁, g u = 0) :
    ∃ h p q : ℝ → ℝ → ℂ, IsModeSolution V vs h p q ∧ (∀ u, h u v₁ = g u) ∧
      ∀ u v, u ≤ u₁ → h u v = 0 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨G, hG⟩ := h1.continuous.bounded_above_of_compact_support h2
  have hK : Continuous fun z : ℝ × ℝ => V ((z.2 - z.1) / 2) / 4 := by fun_prop
  obtain ⟨H, hH, hfix, hzero⟩ := exists_fixed hK (C := C / 4) (fun z => by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    have := hC ((z.2 - z.1) / 2)
    linarith) u₁ v₁ h1.continuous hG h3
  set F : ℝ × ℝ → ℂ := fun x => ((V ((x.2 - x.1) / 2) / 4 : ℝ) : ℂ) * H x with hF
  have hFc : Continuous F := by fun_prop
  have hg' : Continuous (deriv g) := h1.continuous_deriv le_rfl
  have hgd : ∀ u, HasDerivAt g (deriv g u) u := fun u =>
    (h1.differentiable one_ne_zero u).hasDerivAt
  refine ⟨fun u v => H (u, v), fun u v => deriv g u - ∫ t in v₁..v, F (u, t),
    fun u v => - ∫ s in u₁..u, F (s, v), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hH.continuousOn
  · exact ((hg'.comp continuous_fst).sub (continuous_inner hFc v₁)).continuousOn
  · exact (continuous_inner' hFc u₁).neg.continuousOn
  · intro u v _
    have hi : Continuous fun s => ∫ t in v₁..v, F (s, t) :=
      (continuous_inner hFc v₁).comp (f := fun s : ℝ => (s, v)) (by fun_prop)
    have := (hgd u).sub (hi.integral_hasStrictDerivAt u₁ u).hasDerivAt
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun u' => ?_)
    exact hfix (u', v)
  · intro u v _
    have hi : Continuous fun t => ∫ s in u₁..u, F (s, t) :=
      (continuous_inner' hFc u₁).comp (f := fun t : ℝ => (u, t)) (by fun_prop)
    have := (hi.integral_hasStrictDerivAt v₁ v).hasDerivAt.const_sub (g u)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun v' => ?_)
    change H (u, v') = _
    rw [hfix (u, v'), J_swap hFc]
  · intro u v _
    have hi : Continuous fun t => F (u, t) := by fun_prop
    have := (hi.integral_hasStrictDerivAt v₁ v).hasDerivAt.const_sub (deriv g u)
    convert this using 1
    simp only [hF]; push_cast; ring
  · intro u v _
    have hi : Continuous fun s => F (s, v) := by fun_prop
    have := (hi.integral_hasStrictDerivAt u₁ u).hasDerivAt.neg
    convert this using 1
    simp only [hF]; push_cast; ring
  · intro u
    change H (u, v₁) = _
    rw [hfix (u, v₁)]
    simp [J]
  · intro u v hu
    exact hzero (u, v) hu

end Hawking
