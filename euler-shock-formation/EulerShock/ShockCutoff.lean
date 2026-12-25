import EulerShock.ShockDefs

/-! # Cutting off plane wave data to smooth irrotational data supported in the unit ball -/

open MeasureTheory Set Filter Topology ContDiff

namespace RelEuler

/-- The partial derivatives of `-χ(x) P(x₀)`. -/
theorem cutoff_fderiv_potential {χ : E3 → ℝ} {P : ℝ → ℝ} {p : ℝ} {x : E3}
    (hχ : DifferentiableAt ℝ χ x) (hP : HasDerivAt P p (x 0)) (i : Fin 3) :
    fderiv ℝ (fun y : E3 => -(χ y * P (y 0))) x (EuclideanSpace.single i 1) =
      -(χ x * (p * (EuclideanSpace.single i (1 : ℝ) : E3) 0) +
        P (x 0) * fderiv ℝ χ x (EuclideanSpace.single i 1)) := by
  have h0 : HasFDerivAt (fun y : E3 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E3 => P (y 0))
      (p • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ)) x :=
    hP.comp_hasFDerivAt x h0
  have h2 := (hχ.hasFDerivAt.mul h1).neg
  have h3 : HasFDerivAt (fun y : E3 => -(χ y * P (y 0))) _ x := h2
  rw [h3.fderiv]
  simp

/-- Elementary norm bound in `E3`. -/
theorem cutoff_norm_le {v : E3} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |v i| ≤ C) : ‖v‖ ≤ 2 * C := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  have h' : ∀ i, ‖v i‖ ^ 2 ≤ C ^ 2 := fun i => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
  nlinarith [h' 0, h' 1, h' 2, sq_nonneg C]

theorem cutoff_abs_apply_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ :=
  EuclideanSpace.norm_eq x ▸ Real.abs_le_sqrt (by
    have := Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    simpa using this)

/-- The cutoff function. -/
theorem cutoff_exists_bump : ∃ (χ : E3 → ℝ) (M : ℝ), 0 ≤ M ∧ ContDiff ℝ ∞ χ ∧
    (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x, ‖x‖ < 1 / 2 → χ x = 1) ∧
    (∀ x, 1 ≤ ‖x‖ → χ x = 0) ∧ (∀ x, 1 ≤ ‖x‖ → fderiv ℝ χ x = 0) ∧
    (∀ x, ‖fderiv ℝ χ x‖ ≤ M) := by
  let f : ContDiffBump (0 : E3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hz : ∀ x : E3, 1 ≤ ‖x‖ → f x = 0 := fun x hx =>
    f.zero_of_le_dist (by simpa using hx)
  have hc : ContDiff ℝ ∞ (f : E3 → ℝ) := f.contDiff
  have hz' : ∀ x : E3, 1 ≤ ‖x‖ → fderiv ℝ f x = 0 := fun x hx => by
    apply IsLocalMin.fderiv_eq_zero
    exact Filter.Eventually.of_forall fun y => by rw [hz x hx]; exact f.nonneg
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) 1).exists_bound_of_continuousOn
    (hc.continuous_fderiv (by simp)).continuousOn
  refine ⟨f, max M 0, le_max_right _ _, hc, fun x => f.nonneg, fun x => f.le_one, fun x hx => ?_, hz,
    hz', fun x => ?_⟩
  · exact f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx.le)
  · by_cases hx : ‖x‖ ≤ 1
    · exact (hM x (by simpa using hx)).trans (le_max_left _ _)
    · rw [hz' x (not_le.1 hx).le]; simp

/-- Smooth primitive of a smooth function. -/
theorem cutoff_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ P : ℝ → ℝ, ContDiff ℝ ∞ P ∧ (∀ x, HasDerivAt P (f x) x) ∧ P 0 = 0 := by
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  refine ⟨_, contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, ?_⟩, hd, by simp⟩
  rwa [show deriv (fun x => ∫ t in (0 : ℝ)..x, f t) = f from funext fun x => (hd x).deriv]

/-- Smooth irrotational data, constant outside the unit ball, that agree with the plane wave data on the
ball of radius `1/2`. -/
theorem exists_cutoff_data (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0)) {nb : ℝ}
    (hnb : 0 < nb) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∀ N : ℝ → ℝ, ContDiff ℝ ∞ N →
      (∀ ξ, 0 < N ξ ∧ |N ξ - nb| ≤ δ ∧ |Real.sinh (rapidity eos nb (N ξ))| ≤ δ) →
      ∃ (n₀ : E3 → ℝ) (U₀ : E3 → E3) (Φ₀ : E3 → ℝ),
        ContDiff ℝ ∞ n₀ ∧ ContDiff ℝ ∞ U₀ ∧ ContDiff ℝ ∞ Φ₀ ∧
        (∀ x, ∀ i : Fin 3, eos.h (n₀ x) * U₀ x i = -fderiv ℝ Φ₀ x (EuclideanSpace.single i 1)) ∧
        ConstantOutsideUnitBall nb n₀ U₀ ∧
        (∀ x, 0 < n₀ x ∧ |n₀ x - nb| ≤ ε ∧ ‖U₀ x‖ ≤ ε) ∧
        (∀ x, ‖x‖ < 1 / 2 → n₀ x = N (x 0) ∧
          U₀ x = EuclideanSpace.single 0 (Real.sinh (rapidity eos nb (N (x 0))))) := by
  obtain ⟨χ, M, hM0, hχ, hχ0, hχ1, hχin, hχout, hχout', hχM⟩ := cutoff_exists_bump
  have hhs := smooth_h eos hsm
  have hKs : Icc (nb / 2) (3 * nb / 2) ⊆ Ioi 0 := fun y hy => lt_of_lt_of_le (by positivity) hy.1
  have hne : (Icc (nb / 2) (3 * nb / 2)).Nonempty := ⟨nb, by constructor <;> linarith⟩
  have hcont : ContinuousOn eos.h (Icc (nb / 2) (3 * nb / 2)) := hhs.continuousOn.mono hKs
  obtain ⟨a, ha, hamin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨b, hb, hbmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hhpos : ∀ y, 0 < y → 0 < eos.h y := fun y hy => eos.enthalpy_pos y hy
  set m := eos.h a with hm
  set H := eos.h b with hH
  have hm0 : 0 < m := hhpos a (hKs ha)
  have hH0 : 0 < H := hhpos b (hKs hb)
  set K : ℝ := (M + 1) * H / m with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min ε (min (nb / 2) (ε / (2 * K))), by positivity, min_le_left _ _, ?_⟩
  set δ := min ε (min (nb / 2) (ε / (2 * K))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ ε := min_le_left _ _
  have hδ2 : δ ≤ nb / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : 2 * (K * δ) ≤ ε := by
    have h : δ ≤ ε / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  intro N hN hNb
  have hNs : ContDiff ℝ ∞ (fun ξ => eos.h (N ξ)) :=
    hhs.comp_contDiff hN (fun ξ => (hNb ξ).1)
  have hθs : ContDiff ℝ ∞ (fun ξ => Real.sinh (rapidity eos nb (N ξ))) :=
    Real.contDiff_sinh.comp ((smooth_rapidity eos hsm hnb).comp_contDiff hN (fun ξ => (hNb ξ).1))
  have hmem : ∀ y, |y - nb| ≤ δ → y ∈ Icc (nb / 2) (3 * nb / 2) := fun y hy => by
    have := abs_le.1 hy
    constructor <;> linarith [this.1, this.2]
  have hlow : ∀ y, |y - nb| ≤ δ → m ≤ eos.h y := fun y hy => hamin (hmem y hy)
  have hupp : ∀ y, |y - nb| ≤ δ → eos.h y ≤ H := fun y hy => hbmax (hmem y hy)
  have hpb : ∀ ξ, |eos.h (N ξ) * Real.sinh (rapidity eos nb (N ξ))| ≤ H * δ := fun ξ => by
    rw [abs_mul, abs_of_pos (hhpos _ (hNb ξ).1)]
    exact mul_le_mul (hupp _ (hNb ξ).2.1) (hNb ξ).2.2 (abs_nonneg _) hH0.le
  obtain ⟨P, hPs, hPd, hP0⟩ := cutoff_primitive (hNs.mul hθs)
  have hPd' : ∀ x, HasDerivAt P (eos.h (N x) * Real.sinh (rapidity eos nb (N x))) x := hPd
  have hPb : ∀ ξ, |ξ| ≤ 1 → |P ξ| ≤ H * δ := fun ξ hξ => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := 0) (y := ξ)
      (fun x _ => (hPd' x).hasDerivWithinAt) (fun x _ => hpb x) convex_univ (mem_univ _) (mem_univ _)
    rw [hP0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hξ)
  have hproj : ContDiff ℝ ∞ (fun x : E3 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  let n₀ : E3 → ℝ := fun x => nb + χ x * (N (x 0) - nb)
  let Φ₀ : E3 → ℝ := fun x => -(χ x * P (x 0))
  let U₀ : E3 → E3 := fun x =>
    WithLp.toLp 2 (fun i => -fderiv ℝ Φ₀ x (EuclideanSpace.single i 1) / eos.h (n₀ x))
  have hUi : ∀ x i, U₀ x i = -fderiv ℝ Φ₀ x (EuclideanSpace.single i 1) / eos.h (n₀ x) :=
    fun x i => rfl
  have hnδ : ∀ x, |n₀ x - nb| ≤ δ := fun x => by
    have e : n₀ x - nb = χ x * (N (x 0) - nb) := by simp [n₀]
    rw [e, abs_mul, abs_of_nonneg (hχ0 x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχ1 x)).trans (hNb _).2.1
  have hn0 : ∀ x, 0 < n₀ x := fun x => hKs (hmem _ (hnδ x))
  have hns : ContDiff ℝ ∞ n₀ := contDiff_const.add (hχ.mul ((hN.comp hproj).sub contDiff_const))
  have hΦs : ContDiff ℝ ∞ Φ₀ := (hχ.mul (hPs.comp hproj)).neg
  have hΦd : ∀ x i, fderiv ℝ Φ₀ x (EuclideanSpace.single i 1) =
      -(χ x * (eos.h (N (x 0)) * Real.sinh (rapidity eos nb (N (x 0))) *
        (EuclideanSpace.single i (1 : ℝ) : E3) 0) +
        P (x 0) * fderiv ℝ χ x (EuclideanSpace.single i 1)) := fun x i =>
    cutoff_fderiv_potential (hχ.differentiable (by simp) x) (hPd' (x 0)) i
  have hUout : ∀ x, 1 ≤ ‖x‖ → U₀ x = 0 := fun x hx => by
    ext i
    rw [hUi, hΦd, hχout x hx, hχout' x hx]
    simp
  refine ⟨n₀, U₀, Φ₀, hns, ?_, hΦs, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_euclidean]
    intro i
    have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ Φ₀ x (EuclideanSpace.single i 1)) :=
      (hΦs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact h1.neg.div (hhs.comp_contDiff hns hn0) (fun x => (hhpos _ (hn0 x)).ne')
  · intro x i
    rw [hUi]
    field_simp [(hhpos _ (hn0 x)).ne']
  · intro x hx
    exact ⟨by simp [n₀, hχout x hx], hUout x hx⟩
  · intro x
    refine ⟨hn0 x, (hnδ x).trans hδ1, ?_⟩
    by_cases hx : 1 ≤ ‖x‖
    · rw [hUout x hx, norm_zero]; exact hε.le
    · have hx' := not_le.1 hx
      refine (cutoff_norm_le (C := K * δ) (by positivity) fun i => ?_).trans hδ3
      have hh := hlow _ (hnδ x)
      have e1 : ‖(EuclideanSpace.single i (1 : ℝ) : E3)‖ = 1 := by simp
      have e2 : |(EuclideanSpace.single i (1 : ℝ) : E3) 0| ≤ 1 :=
        (cutoff_abs_apply_le _ _).trans e1.le
      have e3 : |fderiv ℝ χ x (EuclideanSpace.single i 1)| ≤ M := by
        have := (fderiv ℝ χ x).le_opNorm (EuclideanSpace.single i 1)
        rw [e1, mul_one, Real.norm_eq_abs] at this
        exact this.trans (hχM x)
      have e4 : |P (x 0)| ≤ H * δ := hPb _ ((cutoff_abs_apply_le x 0).trans hx'.le)
      have e5 : |fderiv ℝ Φ₀ x (EuclideanSpace.single i 1)| ≤ (M + 1) * H * δ := by
        rw [hΦd, abs_neg]
        refine (abs_add_le _ _).trans ?_
        have t1 : |χ x * (eos.h (N (x 0)) * Real.sinh (rapidity eos nb (N (x 0))) *
            (EuclideanSpace.single i (1 : ℝ) : E3) 0)| ≤ 1 * (H * δ * 1) := by
          rw [abs_mul, abs_mul (eos.h (N (x 0)) * _), abs_of_nonneg (hχ0 x)]
          exact mul_le_mul (hχ1 x) (mul_le_mul (hpb _) e2 (abs_nonneg _) (by positivity))
            (by positivity) zero_le_one
        have t2 : |P (x 0) * fderiv ℝ χ x (EuclideanSpace.single i 1)| ≤ H * δ * M := by
          rw [abs_mul]
          exact mul_le_mul e4 e3 (abs_nonneg _) (by positivity)
        linarith
      rw [hUi, abs_div, abs_neg, abs_of_pos (hhpos _ (hn0 x))]
      calc _ ≤ (M + 1) * H * δ / m := div_le_div₀ (by positivity) e5 hm0 hh
        _ = K * δ := by rw [hK]; ring
  · intro x hx
    have h1 := hχin x hx
    have hnx : n₀ x = N (x 0) := by simp [n₀, h1]
    refine ⟨hnx, ?_⟩
    have h2 : fderiv ℝ χ x = 0 := by
      apply IsLocalMax.fderiv_eq_zero
      exact Filter.Eventually.of_forall fun y => by rw [h1]; exact hχ1 y
    ext i
    have hp := (hhpos _ (hNb (x 0)).1).ne'
    rw [hUi, hΦd, h1, h2, hnx]
    fin_cases i <;> simp [hp]

end RelEuler
