import LP.Statement
/-!
# From the reduced profile to a smooth solution of the Euler–Poisson system on `ℝ³`
-/
open Set Filter Topology
open scoped InnerProductSpace Gradient ContDiff Laplacian
namespace LarsonPenston

private theorem pde_Y (t : ℝ) (x : E3) : (‖x‖ / (-t)) ^ 2 = ‖x‖ ^ 2 / t ^ 2 := by
  rw [div_pow, neg_sq]

theorem pde_density_eq (g : ℝ → ℝ) : ssDensity (fun y => g (y ^ 2) / (2 * Real.pi)) =
    fun t x => (2 * Real.pi * t ^ 2)⁻¹ * g (‖x‖ ^ 2 / t ^ 2) := by
  funext t x
  change ((-t) ^ 2)⁻¹ * (g ((‖x‖ / (-t)) ^ 2) / (2 * Real.pi)) = _
  rw [pde_Y, neg_sq, mul_inv]
  ring

theorem pde_velocity_eq (w : ℝ → ℝ) : ssVelocity (fun y => y * (w (y ^ 2) - 1)) =
    fun t x => ((1 - w (‖x‖ ^ 2 / t ^ 2)) / t) • x := by
  funext t x
  simp only [ssVelocity, pde_Y]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [smul_smul]
  congr 1
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  field_simp
  ring

/-- joint smoothness of `Y` -/
theorem pde_contDiffOn_comp {φ : ℝ → ℝ} (hφ : ∀ Y, 0 ≤ Y → ContDiffAt ℝ ∞ φ Y) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E3 => φ (‖z.2‖ ^ 2 / z.1 ^ 2)) (Iio 0 ×ˢ univ) := by
  intro z hz
  have ht : z.1 ≠ 0 := (hz.1 : z.1 < 0).ne
  apply ContDiffAt.contDiffWithinAt
  have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × E3 => ‖z.2‖ ^ 2 / z.1 ^ 2) z :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt.div (contDiff_fst.pow 2).contDiffAt
      (pow_ne_zero 2 ht)
  exact (hφ _ (by positivity)).comp z h1

theorem pde_hasFDerivAt_Y (t : ℝ) (x : E3) :
    HasFDerivAt (fun z : E3 => ‖z‖ ^ 2 / t ^ 2) ((2 / t ^ 2) • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const ((t ^ 2)⁻¹)
  simp only [← div_eq_mul_inv] at h
  convert h using 1
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  push_cast
  ring

theorem pde_hasFDerivAt_comp {φ : ℝ → ℝ} {φ' : ℝ} (t : ℝ) (x : E3)
    (h : HasDerivAt φ φ' (‖x‖ ^ 2 / t ^ 2)) :
    HasFDerivAt (fun z : E3 => φ (‖z‖ ^ 2 / t ^ 2)) ((2 * φ' / t ^ 2) • innerSL ℝ x) x := by
  have h := h.comp_hasFDerivAt x (pde_hasFDerivAt_Y t x)
  rw [smul_smul, show φ' * (2 / t ^ 2) = 2 * φ' / t ^ 2 by ring] at h
  exact h

theorem pde_hasDerivAt_t {φ : ℝ → ℝ} {φ' t : ℝ} (ht : t ≠ 0) (x : E3)
    (h : HasDerivAt φ φ' (‖x‖ ^ 2 / t ^ 2)) :
    HasDerivAt (fun s : ℝ => φ (‖x‖ ^ 2 / s ^ 2)) (φ' * (-2 * (‖x‖ ^ 2 / t ^ 2) / t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 / s ^ 2) (-2 * (‖x‖ ^ 2 / t ^ 2) / t) t := by
    have := (hasDerivAt_const t (‖x‖ ^ 2)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)
    convert this using 1
    push_cast
    field_simp
    ring
  exact h.comp t h1

theorem pde_gradient {φ : ℝ → ℝ} {φ' : ℝ} (c t : ℝ) (x : E3)
    (h : HasDerivAt φ φ' (‖x‖ ^ 2 / t ^ 2)) :
    ∇ (fun z : E3 => c * φ (‖z‖ ^ 2 / t ^ 2)) x = (c * (2 * φ' / t ^ 2)) • x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert (pde_hasFDerivAt_comp t x h).const_mul c using 1
  ext v
  simp [mul_assoc]

theorem pde_hasFDerivAt_smul {φ : ℝ → ℝ} {φ' : ℝ} (t : ℝ) (x : E3)
    (h : HasDerivAt φ φ' (‖x‖ ^ 2 / t ^ 2)) :
    HasFDerivAt (fun z : E3 => φ (‖z‖ ^ 2 / t ^ 2) • z)
      (φ (‖x‖ ^ 2 / t ^ 2) • ContinuousLinearMap.id ℝ E3 +
        ((2 * φ' / t ^ 2) • innerSL ℝ x).smulRight x) x :=
  (pde_hasFDerivAt_comp t x h).smul (hasFDerivAt_id x)

theorem pde_divergence {φ : ℝ → ℝ} {φ' : ℝ} (t : ℝ) (x : E3)
    (h : HasDerivAt φ φ' (‖x‖ ^ 2 / t ^ 2)) :
    divergence (fun z : E3 => φ (‖z‖ ^ 2 / t ^ 2) • z) x =
      3 * φ (‖x‖ ^ 2 / t ^ 2) + 2 * (‖x‖ ^ 2 / t ^ 2) * φ' := by
  unfold divergence
  rw [(pde_hasFDerivAt_smul t x h).fderiv, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_right]
  ring

theorem pde_laplacian {φ ψ : ℝ → ℝ} {ψ' : ℝ} (t : ℝ) (x : E3)
    (h : ∀ᶠ Y in 𝓝 (‖x‖ ^ 2 / t ^ 2), HasDerivAt φ (ψ Y) Y)
    (h2 : HasDerivAt ψ ψ' (‖x‖ ^ 2 / t ^ 2)) :
    (Δ (fun z : E3 => φ (‖z‖ ^ 2 / t ^ 2))) x =
      (6 * ψ (‖x‖ ^ 2 / t ^ 2) + 4 * (‖x‖ ^ 2 / t ^ 2) * ψ') / t ^ 2 := by
  have hc : ContinuousAt (fun z : E3 => ‖z‖ ^ 2 / t ^ 2) x := (pde_hasFDerivAt_Y t x).continuousAt
  have h1 : fderiv ℝ (fun z : E3 => φ (‖z‖ ^ 2 / t ^ 2)) =ᶠ[𝓝 x]
      fun z => (2 * ψ (‖z‖ ^ 2 / t ^ 2) / t ^ 2) • innerSL ℝ z := by
    filter_upwards [hc.eventually h] with z hz
    exact (pde_hasFDerivAt_comp t z hz).fderiv
  have h3 : HasFDerivAt (fun z : E3 => (2 * ψ (‖z‖ ^ 2 / t ^ 2) / t ^ 2))
      ((4 * ψ' / t ^ 4) • innerSL ℝ x) x := by
    convert ((pde_hasFDerivAt_comp t x h2).const_mul (2 / t ^ 2)) using 1
    · funext z; ring
    · rw [smul_smul]; congr 1; ring
  have h4 : ∀ v : E3, fderiv ℝ (fun z : E3 => (2 * ψ (‖z‖ ^ 2 / t ^ 2) / t ^ 2) • innerSL ℝ z) x v v
      = 2 * ψ (‖x‖ ^ 2 / t ^ 2) / t ^ 2 * ⟪v, v⟫_ℝ + 4 * ψ' / t ^ 4 * ⟪x, v⟫_ℝ * ⟪x, v⟫_ℝ := by
    intro v
    rw [show fderiv ℝ (fun z : E3 => (2 * ψ (‖z‖ ^ 2 / t ^ 2) / t ^ 2) • innerSL ℝ z) x = _ from
      (h3.smul (innerSL ℝ (E := E3)).hasFDerivAt).fderiv]
    rfl
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, h1.fderiv_eq, Matrix.cons_val_zero, Matrix.cons_val_one, h4]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_three, EuclideanSpace.inner_single_right]
  ring

theorem pde_primitive {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h (Ici 0)) :
    ∃ F : ℝ → ℝ, ∃ δ > 0, (∀ Y ∈ Ioi (-δ), HasDerivAt F (h Y) Y) ∧
      ∀ Y ∈ Ioi (-δ), ContDiffAt ℝ ∞ F Y := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hh 0 (mem_Ici.mpr le_rfl)).eventually_analyticAt)
  have han : ∀ Y ∈ Ioi (-δ), AnalyticAt ℝ h Y := by
    intro Y hY
    rcases le_or_gt 0 Y with h0 | h0
    · exact hh Y h0
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg h0]
      linarith [mem_Ioi.mp hY]
  have hcont : ContinuousOn h (Ioi (-δ)) := fun Y hY => (han Y hY).continuousAt.continuousWithinAt
  have hder : ∀ Y ∈ Ioi (-δ), HasDerivAt (fun Y => ∫ s in (0:ℝ)..Y, h s) (h Y) Y := by
    intro Y hY
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      apply hcont.mono
      intro s hs
      have := hs.1
      exact lt_of_lt_of_le (lt_min (by linarith : -δ < 0) hY) this
    · exact hcont.stronglyMeasurableAtFilter isOpen_Ioi Y hY
    · exact (han Y hY).continuousAt
  refine ⟨fun Y => ∫ s in (0:ℝ)..Y, h s, δ, hδ, hder, ?_⟩
  have : ContDiffOn ℝ ∞ (fun Y => ∫ s in (0:ℝ)..Y, h s) (Ioi (-δ)) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun Y hY => (hder Y hY).differentiableAt.differentiableWithinAt, ?_⟩
    apply ContDiffOn.congr (f := h) _ (fun Y hY => (hder Y hY).deriv)
    exact fun Y hY => (han Y hY).contDiffAt.contDiffWithinAt
  exact fun Y hY => this.contDiffAt (Ioi_mem_nhds hY)

theorem pde_ext_zero {f : ℝ → ℝ} (hc : ContinuousAt f 0) (h : ∀ Y, 0 < Y → f Y = 0) :
    ∀ Y, 0 ≤ Y → f Y = 0 := by
  intro Y hY
  rcases hY.eq_or_lt with rfl | hY
  · have h1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (h s hs).symm
    exact tendsto_nhds_unique h1 h2
  · exact h Y hY

theorem pde_mass {w g : ℝ → ℝ} {w' g' t : ℝ} (ht : t ≠ 0) (x : E3)
    (hw : HasDerivAt w w' (‖x‖ ^ 2 / t ^ 2)) (hg : HasDerivAt g g' (‖x‖ ^ 2 / t ^ 2))
    (h1 : 2 * (‖x‖ ^ 2 / t ^ 2) * (g' * w (‖x‖ ^ 2 / t ^ 2) + g (‖x‖ ^ 2 / t ^ 2) * w') =
      g (‖x‖ ^ 2 / t ^ 2) - 3 * g (‖x‖ ^ 2 / t ^ 2) * w (‖x‖ ^ 2 / t ^ 2)) :
    deriv (fun s : ℝ => (2 * Real.pi * s ^ 2)⁻¹ * g (‖x‖ ^ 2 / s ^ 2)) t +
      divergence (fun z : E3 => ((2 * Real.pi * t ^ 2)⁻¹ * g (‖z‖ ^ 2 / t ^ 2)) •
        (((1 - w (‖z‖ ^ 2 / t ^ 2)) / t) • z)) x = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e1 : (fun z : E3 => ((2 * Real.pi * t ^ 2)⁻¹ * g (‖z‖ ^ 2 / t ^ 2)) •
        (((1 - w (‖z‖ ^ 2 / t ^ 2)) / t) • z)) = fun z : E3 =>
        (fun Y => (2 * Real.pi * t ^ 2)⁻¹ * g Y * ((1 - w Y) / t)) (‖z‖ ^ 2 / t ^ 2) • z := by
    funext z; rw [smul_smul]
  have d1 : HasDerivAt (fun Y => (2 * Real.pi * t ^ 2)⁻¹ * g Y * ((1 - w Y) / t))
      ((2 * Real.pi * t ^ 2)⁻¹ * g' * ((1 - w (‖x‖ ^ 2 / t ^ 2)) / t) +
        (2 * Real.pi * t ^ 2)⁻¹ * g (‖x‖ ^ 2 / t ^ 2) * (-w' / t)) (‖x‖ ^ 2 / t ^ 2) :=
    (hg.const_mul _).fun_mul ((hw.const_sub 1).div_const t)
  have d2 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s ^ 2)⁻¹) (-(Real.pi * t ^ 3)⁻¹) t := by
    have := ((hasDerivAt_pow 2 t).const_mul (2 * Real.pi)).fun_inv (by positivity)
    convert this using 1
    push_cast
    field_simp
  have d3 := d2.fun_mul (pde_hasDerivAt_t ht x hg)
  rw [e1, pde_divergence t x d1, d3.deriv]
  generalize ‖x‖ ^ 2 / t ^ 2 = Y at *
  have key : g Y - 3 * g Y * w Y - 2 * Y * (g' * w Y + g Y * w') = 0 := by rw [h1]; ring
  have : (2 * Real.pi * t ^ 3)⁻¹ * (g Y - 3 * g Y * w Y - 2 * Y * (g' * w Y + g Y * w')) = 0 := by
    rw [key, mul_zero]
  rw [← this]
  field_simp
  ring

theorem pde_momentum {w g F : ℝ → ℝ} {w' g' t : ℝ} (ht : t ≠ 0) (x : E3)
    (hw : HasDerivAt w w' (‖x‖ ^ 2 / t ^ 2)) (hg : HasDerivAt g g' (‖x‖ ^ 2 / t ^ 2))
    (hF : HasDerivAt F (g (‖x‖ ^ 2 / t ^ 2) * w (‖x‖ ^ 2 / t ^ 2)) (‖x‖ ^ 2 / t ^ 2))
    (h2 : g (‖x‖ ^ 2 / t ^ 2) * w (‖x‖ ^ 2 / t ^ 2) *
      (w (‖x‖ ^ 2 / t ^ 2) + 2 * (‖x‖ ^ 2 / t ^ 2) * w' - 1) + 2 * g'
      + 2 * g (‖x‖ ^ 2 / t ^ 2) ^ 2 * w (‖x‖ ^ 2 / t ^ 2) = 0) :
    ((2 * Real.pi * t ^ 2)⁻¹ * g (‖x‖ ^ 2 / t ^ 2)) •
      (deriv (fun s : ℝ => ((1 - w (‖x‖ ^ 2 / s ^ 2)) / s) • x) t +
        fderiv ℝ (fun z : E3 => ((1 - w (‖z‖ ^ 2 / t ^ 2)) / t) • z) x
          (((1 - w (‖x‖ ^ 2 / t ^ 2)) / t) • x)) +
      ∇ (fun z : E3 => (2 * Real.pi * t ^ 2)⁻¹ * g (‖z‖ ^ 2 / t ^ 2)) x +
      ((2 * Real.pi * t ^ 2)⁻¹ * g (‖x‖ ^ 2 / t ^ 2)) •
        ∇ (fun z : E3 => F (‖z‖ ^ 2 / t ^ 2)) x = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have e1 := pde_gradient (2 * Real.pi * t ^ 2)⁻¹ t x hg
  have e2 := pde_gradient 1 t x hF
  simp only [one_mul] at e2
  have d1 : HasDerivAt (fun Y => (1 - w Y) / t) (-w' / t) (‖x‖ ^ 2 / t ^ 2) :=
    (hw.const_sub 1).div_const t
  have d2 := (((pde_hasDerivAt_t ht x hw).const_sub 1).fun_div (hasDerivAt_id' t) ht).smul_const x
  have e3 := (pde_hasFDerivAt_smul t x d1).fderiv
  have hY : ‖x‖ ^ 2 = (‖x‖ ^ 2 / t ^ 2) * t ^ 2 := by field_simp
  rw [e1, e2, d2.deriv, e3]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, smul_smul, smul_eq_mul, ← add_smul]
  rw [show ∀ a : ℝ, a = 0 → a • x = 0 from fun a ha => by rw [ha, zero_smul]]
  generalize hYY : ‖x‖ ^ 2 / t ^ 2 = Y at *
  rw [hY]
  have : (2 * Real.pi * t ^ 4)⁻¹ * (g Y * w Y * (w Y + 2 * Y * w' - 1) + 2 * g'
      + 2 * g Y ^ 2 * w Y) = 0 := by rw [h2, mul_zero]
  rw [← this]
  field_simp
  ring

/-- `w = (ũ+y)/y` and `g = 2πρ̃` as analytic functions of `Y = y²`. -/
theorem euler_poisson_of_profile {w g : ℝ → ℝ} (hw : AnalyticOnNhd ℝ w (Ici 0))
    (hg : AnalyticOnNhd ℝ g (Ici 0)) (hgpos : ∀ Y, 0 ≤ Y → 0 < g Y)
    (h1 : ∀ Y, 0 < Y → 2 * Y * (deriv g Y * w Y + g Y * deriv w Y) = g Y - 3 * g Y * w Y)
    (h2 : ∀ Y, 0 < Y → g Y * w Y * (w Y + 2 * Y * deriv w Y - 1) + 2 * deriv g Y
      + 2 * g Y ^ 2 * w Y = 0) :
    ∃ Φ : ℝ → E3 → ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × E3 => ssDensity (fun y => g (y ^ 2) / (2 * Real.pi)) z.1 z.2)
        (Iio 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E3 => ssVelocity (fun y => y * (w (y ^ 2) - 1)) z.1 z.2)
        (Iio 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × E3 => Φ z.1 z.2) (Iio 0 ×ˢ univ) ∧
      IsothermalEulerPoisson (Iio 0) (ssDensity (fun y => g (y ^ 2) / (2 * Real.pi)))
        (ssDensity (fun y => g (y ^ 2) / (2 * Real.pi))) Φ
        (ssVelocity (fun y => y * (w (y ^ 2) - 1))) := by
  have hwd : ∀ Y, 0 ≤ Y → HasDerivAt w (deriv w Y) Y := fun Y hY =>
    (hw Y hY).differentiableAt.hasDerivAt
  have hgd : ∀ Y, 0 ≤ Y → HasDerivAt g (deriv g Y) Y := fun Y hY =>
    (hg Y hY).differentiableAt.hasDerivAt
  have cw := (hw 0 self_mem_Ici).continuousAt
  have cg := (hg 0 self_mem_Ici).continuousAt
  have cw' := (hw 0 self_mem_Ici).deriv.continuousAt
  have cg' := (hg 0 self_mem_Ici).deriv.continuousAt
  have h1' : ∀ Y, 0 ≤ Y → 2 * Y * (deriv g Y * w Y + g Y * deriv w Y) = g Y - 3 * g Y * w Y := by
    intro Y hY
    refine sub_eq_zero.mp (pde_ext_zero (f := fun Y => 2 * Y * (deriv g Y * w Y + g Y * deriv w Y) -
      (g Y - 3 * g Y * w Y)) ?_ (fun Y hY => sub_eq_zero.mpr (h1 Y hY)) Y hY)
    fun_prop
  have h2' : ∀ Y, 0 ≤ Y → g Y * w Y * (w Y + 2 * Y * deriv w Y - 1) + 2 * deriv g Y
      + 2 * g Y ^ 2 * w Y = 0 := by
    apply pde_ext_zero _ h2
    fun_prop
  obtain ⟨F, δ, hδ, hF, hFs⟩ := pde_primitive (hg.mul hw)
  have hF0 : ∀ Y, 0 ≤ Y → Y ∈ Ioi (-δ) := fun Y hY => mem_Ioi.mpr (by linarith)
  have hYn : ∀ (t : ℝ) (x : E3), 0 ≤ ‖x‖ ^ 2 / t ^ 2 := fun t x => by positivity
  refine ⟨fun t x => F (‖x‖ ^ 2 / t ^ 2), ?_, ?_, ?_, ?_⟩
  · rw [pde_density_eq]
    refine ContDiffOn.mul (ContDiffOn.inv (by fun_prop) ?_)
      (pde_contDiffOn_comp fun Y hY => (hg Y hY).contDiffAt)
    rintro z ⟨hz, -⟩
    have : z.1 ≠ 0 := (hz : z.1 < 0).ne
    positivity
  · rw [pde_velocity_eq]
    refine ContDiffOn.smul (ContDiffOn.div (contDiffOn_const.sub
      (pde_contDiffOn_comp fun Y hY => (hw Y hY).contDiffAt)) contDiff_fst.contDiffOn ?_)
      contDiff_snd.contDiffOn
    rintro z ⟨hz, -⟩
    exact (hz : z.1 < 0).ne
  · exact pde_contDiffOn_comp fun Y hY => hFs Y (hF0 Y hY)
  · rw [pde_density_eq, pde_velocity_eq]
    refine ⟨?_, ?_, ?_, fun _ _ _ => rfl⟩
    · intro t ht x
      exact pde_mass (mem_Iio.mp ht).ne x (hwd _ (hYn t x)) (hgd _ (hYn t x)) (h1' _ (hYn t x))
    · intro t ht x
      exact pde_momentum (mem_Iio.mp ht).ne x (hwd _ (hYn t x)) (hgd _ (hYn t x))
        (hF _ (hF0 _ (hYn t x))) (h2' _ (hYn t x))
    · intro t ht x
      have ht' : t ≠ 0 := (mem_Iio.mp ht).ne
      have hd := (hgd _ (hYn t x)).fun_mul (hwd _ (hYn t x))
      have hev : ∀ᶠ Y in 𝓝 (‖x‖ ^ 2 / t ^ 2), HasDerivAt F (g Y * w Y) Y := by
        filter_upwards [Ioi_mem_nhds (hF0 _ (hYn t x))] with Y hY using hF Y hY
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have := h1' _ (hYn t x)
      rw [pde_laplacian t x hev hd]
      generalize ‖x‖ ^ 2 / t ^ 2 = Y at *
      field_simp
      linarith

end LarsonPenston
