import KerrModeStability.Defs

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

/-- Imaginary part of `ω̄ U`, `U` the potential of the spheroidal equation. -/
lemma angular_im_potential (a c q s : ℝ) (ω A : ℂ) :
    ((starRingEnd ℂ) ω * ((a : ℂ) ^ 2 * ω ^ 2 * (c : ℂ) ^ 2 - (q : ℂ)
        - 2 * (a : ℂ) * ω * (s : ℂ) * (c : ℂ) + A)).im
      = ω.im * (‖ω‖ ^ 2 * (a ^ 2 * c ^ 2) + q) + ((starRingEnd ℂ) ω * A).im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- The quantity controlling the hypothesis. -/
lemma angular_im_const (a s m : ℝ) (ω lam : ℂ) :
    ((starRingEnd ℂ) ω * ((s : ℂ) + (lam - (a : ℂ) ^ 2 * ω ^ 2 + 2 * (a : ℂ) * (m : ℂ) * ω))).im
      = ((starRingEnd ℂ) ω * (lam + s)).im - a ^ 2 * ‖ω‖ ^ 2 * ω.im := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

/-- Imaginary part of the derivative of the flux. -/
lemma angular_im_flux (σ : ℝ) (ω U S D : ℂ) :
    ((starRingEnd ℂ) ω * (-(σ : ℂ) * U * S * (starRingEnd ℂ) S
        + (σ : ℂ) * D * (starRingEnd ℂ) D)).im
      = -(σ * Complex.normSq S * ((starRingEnd ℂ) ω * U).im)
        - ω.im * (σ * Complex.normSq D) := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Solving the ODE for the second derivative. -/
lemma angular_ode_solve {σ c a s m : ℝ} (hσ : σ ≠ 0) {ω lam u S : ℂ}
    (h : 1 / (σ : ℂ) * u +
      ((a : ℂ) ^ 2 * ω ^ 2 * (c : ℂ) ^ 2 - (m : ℂ) ^ 2 / (σ : ℂ) ^ 2
          - 2 * (a : ℂ) * ω * (s : ℂ) * (c : ℂ)
          - 2 * (m : ℂ) * (s : ℂ) * (c : ℂ) / (σ : ℂ) ^ 2
          - (s : ℂ) ^ 2 * ((c : ℂ) / (σ : ℂ)) ^ 2 + (s : ℂ)
          + (lam - (a : ℂ) ^ 2 * ω ^ 2 + 2 * (a : ℂ) * (m : ℂ) * ω)) * S = 0) :
    u = -(σ : ℂ) * ((a : ℂ) ^ 2 * ω ^ 2 * (c : ℂ) ^ 2 - (((m + s * c) ^ 2 / σ ^ 2 : ℝ) : ℂ)
        - 2 * (a : ℂ) * ω * (s : ℂ) * (c : ℂ)
        + ((s : ℂ) + (lam - (a : ℂ) ^ 2 * ω ^ 2 + 2 * (a : ℂ) * (m : ℂ) * ω))) * S := by
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  have h1 : u = -(σ : ℂ) * (((a : ℂ) ^ 2 * ω ^ 2 * (c : ℂ) ^ 2 - (m : ℂ) ^ 2 / (σ : ℂ) ^ 2
          - 2 * (a : ℂ) * ω * (s : ℂ) * (c : ℂ)
          - 2 * (m : ℂ) * (s : ℂ) * (c : ℂ) / (σ : ℂ) ^ 2
          - (s : ℂ) ^ 2 * ((c : ℂ) / (σ : ℂ)) ^ 2 + (s : ℂ)
          + (lam - (a : ℂ) ^ 2 * ω ^ 2 + 2 * (a : ℂ) * (m : ℂ) * ω)) * S) := by
    have h2 : (σ : ℂ) * (1 / (σ : ℂ) * u) = u := by field_simp
    linear_combination (σ : ℂ) * h - h2
  rw [h1]
  push_cast
  ring

/-- A regular spheroidal harmonic agrees on `(0, π)` with a function smooth on all of `ℝ`. -/
lemma angular_smooth_ext {a : ℝ} {s m : ℤ} {ω lam : ℂ} {S : ℝ → ℂ}
    (hS : IsSpheroidalHarmonic a s ω m lam S) :
    ∃ T : ℝ → ℂ, ContDiff ℝ 2 T ∧ EqOn S T (Ioo 0 Real.pi) := by
  obtain ⟨h, hh, hE⟩ := hS.regular
  refine ⟨fun θ => (Real.sin (θ / 2) : ℂ) ^ (m + s).natAbs *
    (Real.cos (θ / 2) : ℂ) ^ (m - s).natAbs * h (Real.cos θ), ?_, hE⟩
  have h1 : ContDiff ℝ 2 (fun θ : ℝ => h (Real.cos θ)) := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_infty.1 hh 2).comp Real.contDiff_cos.contDiffOn
      (fun x _ => Real.cos_mem_Icc x)
  have h2 : ContDiff ℝ 2 (fun θ : ℝ => (Real.sin (θ / 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_id.div_const 2))
  have h3 : ContDiff ℝ 2 (fun θ : ℝ => (Real.cos (θ / 2) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_id.div_const 2))
  exact ((h2.pow _).mul (h3.pow _)).mul h1

/-- The equation only depends on the values on `(0, π)`. -/
lemma angular_ode_congr {a : ℝ} {s m : ℤ} {ω lam : ℂ} {S T : ℝ → ℂ}
    (h : SpheroidalEquation a s ω m lam S) (hE : EqOn S T (Ioo 0 Real.pi)) :
    SpheroidalEquation a s ω m lam T := by
  intro θ hθ
  have h0 := h θ hθ
  have hd : EqOn (deriv S) (deriv T) (Ioo 0 Real.pi) := fun x hx =>
    (hE.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx)).deriv_eq
  have hd2 : deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv S x) θ
      = deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv T x) θ := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with x hx
    rw [hd hx]
  rw [hd2, hE hθ] at h0
  exact h0

/-- Derivative of the flux `Im (ω̄ sin θ T' T̄)`. -/
lemma angular_flux_deriv {a : ℝ} {s m : ℤ} {ω lam : ℂ} {T : ℝ → ℂ} (hT : ContDiff ℝ 2 T)
    (h : SpheroidalEquation a s ω m lam T) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun x : ℝ => ((starRingEnd ℂ) ω *
        ((Real.sin x : ℂ) * deriv T x * (starRingEnd ℂ) (T x))).im)
      (-(Real.sin θ * Complex.normSq (T θ) *
          (ω.im * (‖ω‖ ^ 2 * (a ^ 2 * Real.cos θ ^ 2) +
              ((m : ℝ) + s * Real.cos θ) ^ 2 / Real.sin θ ^ 2) +
            (((starRingEnd ℂ) ω * (lam + s)).im - a ^ 2 * ‖ω‖ ^ 2 * ω.im)))
        - ω.im * (Real.sin θ * Complex.normSq (deriv T θ))) θ := by
  have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hT1 : ContDiff ℝ 1 (deriv T) := by
    have : ContDiff ℝ (1 + 1) T := by simpa [one_add_one_eq_two] using hT
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have d1 : HasDerivAt T (deriv T θ) θ :=
    (hT.differentiable (by norm_num) θ).hasDerivAt
  have d2 : HasDerivAt (fun x : ℝ => (Real.sin x : ℂ) * deriv T x)
      (deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv T x) θ) θ := by
    apply DifferentiableAt.hasDerivAt
    exact ((Real.hasDerivAt_sin θ).ofReal_comp.differentiableAt).mul
      (hT1.differentiable (by norm_num) θ)
  have hu := angular_ode_solve (σ := Real.sin θ) (c := Real.cos θ) (a := a) (s := (s : ℝ))
    (m := (m : ℝ)) (ω := ω) (lam := lam)
    (u := deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv T x) θ) (S := T θ) hsin (by
      simpa only [Complex.ofReal_intCast] using h θ hθ)
  rw [hu] at d2
  have d3 : HasDerivAt (fun x : ℝ => (starRingEnd ℂ) (T x)) ((starRingEnd ℂ) (deriv T θ)) θ :=
    d1.star
  have d4 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ ((d2.mul d3).const_mul ((starRingEnd ℂ) ω))
  refine d4.congr_deriv ?_
  rw [Complex.imCLM_apply, angular_im_flux, angular_im_potential, angular_im_const]
  push_cast
  ring

/-- The separation constant of a nontrivial regular spin-weighted spheroidal harmonic satisfies
`Im (ω̄ (λ + s)) ≤ a² |ω|² Im ω` in the upper half plane. -/
theorem angular_bound {a : ℝ} {s m : ℤ} {ω lam : ℂ} {S : ℝ → ℂ} (hω : 0 < ω.im)
    (hS : IsSpheroidalHarmonic a s ω m lam S) (hne : ∃ θ ∈ Ioo 0 Real.pi, S θ ≠ 0) :
    ((starRingEnd ℂ) ω * (lam + s)).im ≤ a ^ 2 * ‖ω‖ ^ 2 * ω.im := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hT, hE⟩ := angular_smooth_ext hS
  have hode := angular_ode_congr hS.ode hE
  obtain ⟨θ₀, hθ₀, hS₀⟩ := hne
  rw [hE hθ₀] at hS₀
  set J : ℝ → ℝ := fun x : ℝ => ((starRingEnd ℂ) ω *
        ((Real.sin x : ℂ) * deriv T x * (starRingEnd ℂ) (T x))).im with hJ
  have hD := fun θ (hθ : θ ∈ Ioo 0 Real.pi) => angular_flux_deriv hT hode hθ
  have hneg : ∀ θ ∈ Ioo 0 Real.pi, T θ ≠ 0 → deriv J θ < 0 := by
    intro θ hθ hθ0
    rw [(hD θ hθ).deriv]
    have hsin := Real.sin_pos_of_mem_Ioo hθ
    have h1 : 0 < Complex.normSq (T θ) := Complex.normSq_pos.2 hθ0
    have h2 : 0 ≤ Complex.normSq (deriv T θ) := Complex.normSq_nonneg _
    have h3 : 0 ≤ ω.im * (‖ω‖ ^ 2 * (a ^ 2 * Real.cos θ ^ 2) +
              ((m : ℝ) + s * Real.cos θ) ^ 2 / Real.sin θ ^ 2) := by positivity
    have h4 : 0 < Real.sin θ * Complex.normSq (T θ) *
          (ω.im * (‖ω‖ ^ 2 * (a ^ 2 * Real.cos θ ^ 2) +
              ((m : ℝ) + s * Real.cos θ) ^ 2 / Real.sin θ ^ 2) +
            (((starRingEnd ℂ) ω * (lam + s)).im - a ^ 2 * ‖ω‖ ^ 2 * ω.im)) :=
      mul_pos (mul_pos hsin h1) (by linarith)
    have h5 : 0 ≤ ω.im * (Real.sin θ * Complex.normSq (deriv T θ)) := by positivity
    linarith
  have hnonpos : ∀ θ ∈ Ioo 0 Real.pi, deriv J θ ≤ 0 := by
    intro θ hθ
    by_cases h0 : T θ = 0
    · rw [(hD θ hθ).deriv, h0]
      have hsin := Real.sin_pos_of_mem_Ioo hθ
      have h5 : 0 ≤ ω.im * (Real.sin θ * Complex.normSq (deriv T θ)) :=
        mul_nonneg hω.le (mul_nonneg hsin.le (Complex.normSq_nonneg _))
      simp only [map_zero, mul_zero, zero_mul, neg_zero]
      linarith
    · exact (hneg θ hθ h0).le
  have hcont : Continuous J := by
    have c1 : Continuous (deriv T) := hT.continuous_deriv (by norm_num)
    have c2 : Continuous T := hT.continuous
    exact Complex.continuous_im.comp (continuous_const.mul
      (((Complex.continuous_ofReal.comp Real.continuous_sin).mul c1).mul
        (Complex.continuous_conj.comp c2)))
  have hanti : AntitoneOn J (Icc 0 Real.pi) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
    · rw [interior_Icc]
      exact fun θ hθ => (hD θ hθ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact hnonpos
  have hJ0 : J 0 = 0 := by simp [hJ]
  have hJπ : J Real.pi = 0 := by simp [hJ]
  have hzero : ∀ θ ∈ Ioo 0 Real.pi, J θ = 0 := by
    intro θ hθ
    have h1 := hanti (left_mem_Icc.2 Real.pi_pos.le) (Ioo_subset_Icc_self hθ) hθ.1.le
    have h2 := hanti (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 Real.pi_pos.le) hθ.2.le
    rw [hJ0] at h1
    rw [hJπ] at h2
    exact le_antisymm h1 h2
  have hd0 : deriv J θ₀ = 0 := by
    have : J =ᶠ[𝓝 θ₀] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ₀] with x hx using hzero x hx
    rw [this.deriv_eq, deriv_const]
  exact absurd hd0 (hneg θ₀ hθ₀ hS₀).ne

end KerrModeStability
