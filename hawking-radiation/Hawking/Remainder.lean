import Hawking.WP

/-! # The state-dependent smooth remainder does not contribute at late times -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

/-- Mixed second difference of a `C²` kernel on the square. -/
private theorem rem_mixed {a : ℝ} (ha : a ≤ 0) {w : ℝ → ℝ → ℂ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hsub : Icc a 0 ×ˢ Icc a 0 ⊆ O)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) O) :
    ∃ C, 0 ≤ C ∧ ∀ U ∈ Icc a 0, ∀ U' ∈ Icc a 0,
      ‖w U U' - w U 0 - w 0 U' + w 0 0‖ ≤ C * |U| * |U'| := by
  set f := Function.uncurry w with hf
  set K : Set (ℝ × ℝ) := Icc a 0 ×ˢ Icc a 0 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKx : Convex ℝ K := (convex_Icc a 0).prod (convex_Icc a 0)
  have h0 : (0 : ℝ) ∈ Icc a 0 := ⟨ha, le_rfl⟩
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) O := hw.fderiv_of_isOpen hO (by norm_num)
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) O := hf1.continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ f)) (hf2.mono hsub)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (0, 0) ⟨h0, h0⟩)
  have hdf : ∀ z ∈ O, HasFDerivAt f (fderiv ℝ f z) z := fun z hz =>
    ((hw.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
  have hlip : ∀ x ∈ K, ∀ y ∈ K, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ C * ‖y - x‖ := fun x hx y hy =>
    hKx.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf1.differentiableOn (by norm_num)).differentiableAt (hO.mem_nhds (hsub hz)))
      hC hx hy
  refine ⟨C, hC0, fun U hU U' hU' => ?_⟩
  have hd : ∀ y ∈ Icc a 0, ∀ x ∈ Icc a 0,
      HasDerivAt (fun x => f (x, y)) (fderiv ℝ f (x, y) (1, 0)) x := by
    intro y hy x hx
    have := (hdf (x, y) (hsub ⟨hx, hy⟩)).comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    exact this
  have hφ : ∀ x ∈ Icc a 0, HasDerivWithinAt (fun x => f (x, U') - f (x, 0))
      (fderiv ℝ f (x, U') (1, 0) - fderiv ℝ f (x, 0) (1, 0)) (Icc a 0) x := fun x hx =>
    ((hd U' hU' x hx).sub (hd 0 h0 x hx)).hasDerivWithinAt
  have hb : ∀ x ∈ Icc a 0,
      ‖fderiv ℝ f (x, U') (1, 0) - fderiv ℝ f (x, 0) (1, 0)‖ ≤ C * |U'| := by
    intro x hx
    rw [← _root_.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    rw [h1, mul_one]
    refine (hlip (x, 0) ⟨hx, h0⟩ (x, U') ⟨hx, hU'⟩).trans (le_of_eq ?_)
    simp [Prod.norm_def]
  have := (convex_Icc a 0).norm_image_sub_le_of_norm_hasDerivWithin_le hφ hb h0 hU
  simp only [hf, Function.uncurry, sub_zero, Real.norm_eq_abs] at this
  calc _ = ‖w U U' - w U 0 - (w 0 U' - w 0 0)‖ := by congr 1; ring
    _ ≤ _ := this
    _ = _ := by ring

private theorem rem_deriv_zero {u₁ : ℝ} {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h3 : ∀ u ≤ u₁, g u = 0) : ∀ u ≤ u₁, deriv g u = 0 := by
  have hc : Continuous (deriv g) := h1.continuous_deriv le_rfl
  have hlt : EqOn (deriv g) 0 (Iio u₁) := by
    intro u hu
    have : g =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hu] with x hx using h3 x (le_of_lt hx)
    simpa using this.deriv_eq
  have := hlt.closure hc continuous_const
  rw [closure_Iio] at this
  exact fun u hu => this hu

private theorem rem_kruskal_mem {κ u₁ : ℝ} (hκ : 0 < κ) {u : ℝ} (hu : u₁ ≤ u) :
    kruskalU κ u ∈ Icc (kruskalU κ u₁) 0 := by
  constructor
  · unfold kruskalU
    have := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hu hκ.le))
    linarith
  · exact neg_nonpos.2 (Real.exp_pos _).le

private theorem rem_kruskal_cont (κ : ℝ) : Continuous (kruskalU κ) := by
  unfold kruskalU; fun_prop

/-- Product integrability against anything bounded and continuous on the quadrant. -/
private theorem rem_integrable {u₁ : ℝ} {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) (h3 : ∀ u ≤ u₁, g u = 0) {ψ : ℝ × ℝ → ℂ}
    (hψ : ContinuousOn ψ (Ici u₁ ×ˢ Ici u₁)) {C : ℝ}
    (hC : ∀ z ∈ Ici u₁ ×ˢ Ici u₁, ‖ψ z‖ ≤ C) :
    Integrable (fun z : ℝ × ℝ => deriv g z.1 * starRingEnd ℂ (deriv g z.2) * ψ z) := by
  have hS : MeasurableSet (Ici u₁ ×ˢ Ici u₁) := measurableSet_Ici.prod measurableSet_Ici
  have hd := rem_deriv_zero h1 h3
  have hc : Continuous (deriv g) := h1.continuous_deriv le_rfl
  have hi : Integrable (deriv g) := hc.integrable_of_hasCompactSupport h2.deriv
  have hi' : Integrable (fun u => starRingEnd ℂ (deriv g u)) :=
    (Complex.continuous_conj.comp hc).integrable_of_hasCompactSupport
      (h2.deriv.comp_left (map_zero _))
  have hp : Integrable (fun z : ℝ × ℝ => deriv g z.1 * starRingEnd ℂ (deriv g z.2)) :=
    hi.mul_prod hi'
  have hon : IntegrableOn (fun z : ℝ × ℝ => deriv g z.1 * starRingEnd ℂ (deriv g z.2) * ψ z)
      (Ici u₁ ×ˢ Ici u₁) := by
    refine Integrable.mul_bdd (c := C) hp.integrableOn (hψ.aestronglyMeasurable hS) ?_
    exact (ae_restrict_iff' hS).2 (Eventually.of_forall hC)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hon
  intro z hz
  constructor
  · by_contra h
    exact hz (by simp [hd z.1 (le_of_lt (not_le.1 h))])
  · by_contra h
    exact hz (by simp [hd z.2 (le_of_lt (not_le.1 h))])

private theorem rem_w_cont {κ u₁ : ℝ} {w : ℝ → ℝ → ℂ} {O : Set (ℝ × ℝ)}
    (hsub : Icc (kruskalU κ u₁) 0 ×ˢ Icc (kruskalU κ u₁) 0 ⊆ O)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) O) {p q : ℝ × ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hpm : ∀ z ∈ Ici u₁ ×ˢ Ici u₁, p z ∈ Icc (kruskalU κ u₁) 0)
    (hqm : ∀ z ∈ Ici u₁ ×ˢ Ici u₁, q z ∈ Icc (kruskalU κ u₁) 0) :
    ContinuousOn (fun z => w (p z) (q z)) (Ici u₁ ×ˢ Ici u₁) ∧
      ∃ C, ∀ z ∈ Ici u₁ ×ˢ Ici u₁, ‖w (p z) (q z)‖ ≤ C := by
  have hwc := hw.continuousOn.mono hsub
  constructor
  · exact hwc.comp (f := fun z => (p z, q z)) (hp.prodMk hq).continuousOn
      (fun z hz => ⟨hpm z hz, hqm z hz⟩)
  · obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hwc
    exact ⟨C, fun z hz => hC (p z, q z) ⟨hpm z hz, hqm z hz⟩⟩

/-- For compactly supported data on `u ≥ u₁` the `C²` remainder kernel is absolutely integrable. -/
theorem integrable_remainder {κ u₁ : ℝ} (hκ : 0 < κ) {w : ℝ → ℝ → ℂ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hsub : Icc (kruskalU κ u₁) 0 ×ˢ Icc (kruskalU κ u₁) 0 ⊆ O)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) O) {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) (h3 : ∀ u ≤ u₁, g u = 0) :
    Integrable (fun z : ℝ × ℝ => deriv g z.1 * starRingEnd ℂ (deriv g z.2) *
      w (kruskalU κ z.1) (kruskalU κ z.2)) := by
  obtain ⟨hc, C, hC⟩ := rem_w_cont hsub hw ((rem_kruskal_cont κ).comp continuous_fst)
    ((rem_kruskal_cont κ).comp continuous_snd) (fun z hz => rem_kruskal_mem hκ hz.1)
    (fun z hz => rem_kruskal_mem hκ hz.2)
  exact rem_integrable h1 h2 h3 hc hC

private theorem rem_integral_deriv {g : ℝ → ℂ} (h1 : ContDiff ℝ 1 g)
    (h2 : HasCompactSupport g) : ∫ u, deriv g u = 0 := by
  have hc : Continuous (deriv g) := h1.continuous_deriv le_rfl
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun u => ((h1.differentiable (by norm_num)) u).hasDerivAt)
    (hc.integrable_of_hasCompactSupport h2.deriv)
    (h1.continuous.integrable_of_hasCompactSupport h2)

private theorem rem_bound {κ u₁ : ℝ} (hκ : 0 < κ) {w : ℝ → ℝ → ℂ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hsub : Icc (kruskalU κ u₁) 0 ×ˢ Icc (kruskalU κ u₁) 0 ⊆ O)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) O) :
    ∃ C, 0 ≤ C ∧ ∀ g : ℝ → ℂ, ContDiff ℝ 1 g → HasCompactSupport g → (∀ u ≤ u₁, g u = 0) →
      ‖∫ u, ∫ u', deriv g u * starRingEnd ℂ (deriv g u') *
        w (kruskalU κ u) (kruskalU κ u')‖ ≤ C * (∫ u, ‖deriv g u‖ * Real.exp (-(κ * u))) ^ 2 := by
  have ha : kruskalU κ u₁ ≤ 0 := neg_nonpos.2 (Real.exp_pos _).le
  have h0 : (0 : ℝ) ∈ Icc (kruskalU κ u₁) 0 := ⟨ha, le_rfl⟩
  obtain ⟨C, hC0, hC⟩ := rem_mixed ha hO hsub hw
  refine ⟨C, hC0, fun g h1 h2 h3 => ?_⟩
  have hd := rem_deriv_zero h1 h3
  have hI := rem_integral_deriv h1 h2
  have hI' : ∫ u, starRingEnd ℂ (deriv g u) = 0 := by rw [integral_conj, hI, map_zero]
  have k1 : Continuous fun z : ℝ × ℝ => kruskalU κ z.1 := (rem_kruskal_cont κ).comp continuous_fst
  have k2 : Continuous fun z : ℝ × ℝ => kruskalU κ z.2 := (rem_kruskal_cont κ).comp continuous_snd
  have m1 : ∀ z ∈ Ici u₁ ×ˢ Ici u₁, kruskalU κ z.1 ∈ Icc (kruskalU κ u₁) 0 :=
    fun z hz => rem_kruskal_mem hκ hz.1
  have m2 : ∀ z ∈ Ici u₁ ×ˢ Ici u₁, kruskalU κ z.2 ∈ Icc (kruskalU κ u₁) 0 :=
    fun z hz => rem_kruskal_mem hκ hz.2
  have i1 := integrable_remainder hκ hO hsub hw h1 h2 h3
  obtain ⟨c2, C2, b2⟩ := rem_w_cont hsub hw k1 (continuous_const (y := (0 : ℝ))) m1
    (fun _ _ => h0)
  have i2 := rem_integrable h1 h2 h3 c2 b2
  obtain ⟨c3, C3, b3⟩ := rem_w_cont hsub hw (continuous_const (y := (0 : ℝ))) k2
    (fun _ _ => h0) m2
  have i3 := rem_integrable h1 h2 h3 c3 b3
  obtain ⟨c4, C4, b4⟩ := rem_w_cont hsub hw (continuous_const (y := (0 : ℝ)))
    (continuous_const (y := (0 : ℝ))) (fun _ _ => h0) (fun _ _ => h0)
  have i4 := rem_integrable h1 h2 h3 c4 b4
  have z2 : ∫ z : ℝ × ℝ, deriv g z.1 * starRingEnd ℂ (deriv g z.2) * w (kruskalU κ z.1) 0 = 0 := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun u => deriv g u * w (kruskalU κ u) 0) (fun u => starRingEnd ℂ (deriv g u))
    rw [hI', mul_zero] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have z3 : ∫ z : ℝ × ℝ, deriv g z.1 * starRingEnd ℂ (deriv g z.2) * w 0 (kruskalU κ z.2) = 0 := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun u => deriv g u) (fun u => starRingEnd ℂ (deriv g u) * w 0 (kruskalU κ u))
    rw [hI, zero_mul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have z4 : ∫ z : ℝ × ℝ, deriv g z.1 * starRingEnd ℂ (deriv g z.2) * w 0 0 = 0 := by
    have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun u => deriv g u) (fun u => starRingEnd ℂ (deriv g u) * w 0 0)
    rw [hI, zero_mul] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have hprod : ∫ u, ∫ u', deriv g u * starRingEnd ℂ (deriv g u') *
        w (kruskalU κ u) (kruskalU κ u') = ∫ z : ℝ × ℝ,
        deriv g z.1 * starRingEnd ℂ (deriv g z.2) * w (kruskalU κ z.1) (kruskalU κ z.2) :=
    (integral_prod _ i1).symm
  have hsplit : ∫ z : ℝ × ℝ,
        deriv g z.1 * starRingEnd ℂ (deriv g z.2) * w (kruskalU κ z.1) (kruskalU κ z.2) =
      ∫ z : ℝ × ℝ, deriv g z.1 * starRingEnd ℂ (deriv g z.2) *
        (w (kruskalU κ z.1) (kruskalU κ z.2) - w (kruskalU κ z.1) 0 - w 0 (kruskalU κ z.2)
          + w 0 0) := by
    have e := integral_add ((i1.sub i2).sub i3) i4
    have e' := integral_sub (i1.sub i2) i3
    have e'' := integral_sub i1 i2
    simp only [Pi.sub_apply] at e e' e''
    rw [e', e'', z2, z3, z4, sub_zero, sub_zero, add_zero] at e
    rw [← e]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have hc : Continuous (deriv g) := h1.continuous_deriv le_rfl
  have hE : Integrable fun u => ‖deriv g u‖ * Real.exp (-(κ * u)) :=
    (by fun_prop : Continuous fun u => ‖deriv g u‖ * Real.exp (-(κ * u)))
      |>.integrable_of_hasCompactSupport (h2.deriv.norm.mul_right)
  rw [hprod, hsplit]
  have hr : C * (∫ u, ‖deriv g u‖ * Real.exp (-(κ * u))) ^ 2 =
      ∫ z : ℝ × ℝ, C * ((‖deriv g z.1‖ * Real.exp (-(κ * z.1))) *
        (‖deriv g z.2‖ * Real.exp (-(κ * z.2)))) := by
    rw [integral_const_mul, sq]
    congr 1
    exact (integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun u => ‖deriv g u‖ * Real.exp (-(κ * u)))
      (fun u => ‖deriv g u‖ * Real.exp (-(κ * u)))).symm
  rw [hr]
  refine norm_integral_le_of_norm_le ((hE.mul_prod hE).const_mul C)
    (Eventually.of_forall fun z => ?_)
  by_cases hz1 : z.1 ≤ u₁
  · simp [hd _ hz1]
  by_cases hz2 : z.2 ≤ u₁
  · simp [hd _ hz2]
  have hb := hC _ (rem_kruskal_mem hκ (not_le.1 hz1).le) _ (rem_kruskal_mem hκ (not_le.1 hz2).le)
  have ab : ∀ u, |kruskalU κ u| = Real.exp (-(κ * u)) := fun u => by
    simp [kruskalU, abs_neg, abs_of_pos (Real.exp_pos _)]
  rw [ab, ab] at hb
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc _ ≤ ‖deriv g z.1‖ * ‖deriv g z.2‖ *
        (C * Real.exp (-(κ * z.1)) * Real.exp (-(κ * z.2))) := by gcongr
    _ = _ := by ring

/-- The weighted `L¹` norm of the derivative tends to zero along the family. -/
private theorem rem_weight_tendsto {κ u₁ : ℝ} (hκ : 0 < κ) {b : ℝ → ℂ} (hb : Continuous b)
    (hb' : HasCompactSupport b) {g : ℝ → ℝ → ℂ} (h1 : ∀ u₀, ContDiff ℝ 1 (g u₀))
    (h2 : ∀ u₀, HasCompactSupport (g u₀)) (h3 : ∀ u₀, ∀ u ≤ u₁, g u₀ u = 0)
    (h4 : Tendsto (fun u₀ => ∫ u, ‖deriv (g u₀) u - wp b (u - u₀)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun u₀ => ∫ u, ‖deriv (g u₀) u‖ * Real.exp (-(κ * u))) atTop (𝓝 0) := by
  have hbi : Integrable b := hb.integrable_of_hasCompactSupport hb'
  have hwc : Continuous (wp b) := continuous_wp hbi
  have hwL : MemLp (wp b) 2 := (wp_plancherel hbi (hb.memLp_of_hasCompactSupport hb')).1
  have hexp : ∀ a : ℝ, 0 < a → IntegrableOn (fun u => Real.exp (-(a * u))) (Ioi u₁) := by
    intro a ha
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.2 ha) u₁
  -- the bound of the packet
  have hwb : ∀ s, ‖wp b s‖ ≤ ∫ ω, ‖b ω‖ := by
    intro s
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have : -(I * ω * s) = ((-(ω * s) : ℝ) : ℂ) * I := by push_cast; ring
    simp only [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hB : Tendsto (fun u₀ => ∫ u in Ioi u₁, ‖wp b (u - u₀)‖ * Real.exp (-(κ * u)))
      atTop (𝓝 0) := by
    have : Tendsto (fun u₀ => ∫ u in Ioi u₁, ‖wp b (u - u₀)‖ * Real.exp (-(κ * u)))
        atTop (𝓝 (∫ _ in Ioi u₁, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun u => (∫ ω, ‖b ω‖) * Real.exp (-(κ * u))) ?_ ?_ ((hexp κ hκ).const_mul _) ?_
      · exact Eventually.of_forall fun u₀ => by
          have : Continuous fun u => ‖wp b (u - u₀)‖ * Real.exp (-(κ * u)) := by fun_prop
          exact this.aestronglyMeasurable
      · refine Eventually.of_forall fun u₀ => Eventually.of_forall fun u => ?_
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (hwb _) (Real.exp_pos _).le
      · refine Eventually.of_forall fun u => ?_
        have h : Tendsto (fun u₀ : ℝ => u - u₀) atTop atBot :=
          tendsto_atBot_add_const_left _ u tendsto_neg_atTop_atBot
        simpa using (((wp_tendsto_atBot b).comp h).norm).mul_const (Real.exp (-(κ * u)))
    simpa using this
  set E : ℝ := ∫ u in Ioi u₁, Real.exp (-(κ * u)) ^ (2 : ℝ) with hE
  have hA : Tendsto (fun u₀ => (∫ u, ‖deriv (g u₀) u - wp b (u - u₀)‖ ^ 2) ^ (1 / 2 : ℝ) *
      E ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have := (h4.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))).mul_const (E ^ (1 / 2 : ℝ))
    simpa using this
  have hAB := hA.add hB
  rw [add_zero] at hAB
  refine squeeze_zero (fun u₀ => integral_nonneg fun u => by positivity) (fun u₀ => ?_) hAB
  have hc : Continuous (deriv (g u₀)) := (h1 u₀).continuous_deriv le_rfl
  have hd := rem_deriv_zero (h1 u₀) (h3 u₀)
  have hL : MemLp (fun u => deriv (g u₀) u - wp b (u - u₀)) 2 :=
    (hc.memLp_of_hasCompactSupport (h2 u₀).deriv).sub
      (hwL.comp_measurePreserving (measurePreserving_sub_right volume u₀))
  have heq : MemLp (fun u => Real.exp (-(κ * u))) 2 (volume.restrict (Ioi u₁)) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (hexp (2 * κ) (by positivity)).congr (Eventually.of_forall fun u => ?_)
    simp only [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hset : ∫ u, ‖deriv (g u₀) u‖ * Real.exp (-(κ * u)) =
      ∫ u in Ioi u₁, ‖deriv (g u₀) u‖ * Real.exp (-(κ * u)) := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    simp [hd u (not_lt.1 hu)]
  have iw : IntegrableOn (fun u => ‖wp b (u - u₀)‖ * Real.exp (-(κ * u))) (Ioi u₁) := by
    refine ((hexp κ hκ).const_mul (∫ ω, ‖b ω‖)).mono' ?_ (Eventually.of_forall fun u => ?_)
    · have : Continuous fun u => ‖wp b (u - u₀)‖ * Real.exp (-(κ * u)) := by fun_prop
      exact this.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hwb _) (Real.exp_pos _).le
  have idf : IntegrableOn (fun u => ‖deriv (g u₀) u - wp b (u - u₀)‖ * Real.exp (-(κ * u)))
      (Ioi u₁) := (hL.norm.restrict (Ioi u₁)).integrable_mul heq
  have ig : IntegrableOn (fun u => ‖deriv (g u₀) u‖ * Real.exp (-(κ * u))) (Ioi u₁) :=
    ((by fun_prop : Continuous fun u => ‖deriv (g u₀) u‖ * Real.exp (-(κ * u)))
      |>.integrable_of_hasCompactSupport ((h2 u₀).deriv.norm.mul_right)).integrableOn
  rw [hset]
  calc ∫ u in Ioi u₁, ‖deriv (g u₀) u‖ * Real.exp (-(κ * u))
      ≤ ∫ u in Ioi u₁, (‖deriv (g u₀) u - wp b (u - u₀)‖ * Real.exp (-(κ * u)) +
          ‖wp b (u - u₀)‖ * Real.exp (-(κ * u))) := by
        refine integral_mono ig (idf.add iw) fun u => ?_
        simp only
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        simpa using norm_add_le (deriv (g u₀) u - wp b (u - u₀)) (wp b (u - u₀))
    _ = (∫ u in Ioi u₁, ‖deriv (g u₀) u - wp b (u - u₀)‖ * Real.exp (-(κ * u))) +
          ∫ u in Ioi u₁, ‖wp b (u - u₀)‖ * Real.exp (-(κ * u)) := integral_add idf iw
    _ ≤ _ := by
        gcongr
        have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Ioi u₁))
          Real.HolderConjugate.two_two
          (f := fun u => ‖deriv (g u₀) u - wp b (u - u₀)‖) (g := fun u => Real.exp (-(κ * u)))
          (Eventually.of_forall fun u => norm_nonneg _)
          (Eventually.of_forall fun u => (Real.exp_pos _).le)
          (by simpa using hL.norm.restrict (Ioi u₁)) (by simpa using heq)
        refine hH.trans ?_
        refine mul_le_mul_of_nonneg_right ?_
          (Real.rpow_nonneg (integral_nonneg fun u => by positivity) _)
        refine Real.rpow_le_rpow (integral_nonneg fun u => by positivity) ?_ (by norm_num)
        simp only [Real.rpow_two]
        exact setIntegral_le_integral ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL)
          (Eventually.of_forall fun u => by positivity)

/-- The remainder tends to zero along late-time families. -/
theorem remainder_tendsto {κ u₁ : ℝ} (hκ : 0 < κ) {w : ℝ → ℝ → ℂ} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hsub : Icc (kruskalU κ u₁) 0 ×ˢ Icc (kruskalU κ u₁) 0 ⊆ O)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) O) {b : ℝ → ℂ} (hb : Continuous b)
    (hb' : HasCompactSupport b) {g : ℝ → ℝ → ℂ} (h1 : ∀ u₀, ContDiff ℝ 1 (g u₀))
    (h2 : ∀ u₀, HasCompactSupport (g u₀)) (h3 : ∀ u₀, ∀ u ≤ u₁, g u₀ u = 0)
    (h4 : Tendsto (fun u₀ => ∫ u, ‖deriv (g u₀) u - wp b (u - u₀)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun u₀ => ∫ u, ∫ u', deriv (g u₀) u * starRingEnd ℂ (deriv (g u₀) u') *
      w (kruskalU κ u) (kruskalU κ u')) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := rem_bound hκ hO hsub hw
  refine squeeze_zero_norm (fun u₀ => hC (g u₀) (h1 u₀) (h2 u₀) (h3 u₀)) ?_
  simpa using ((rem_weight_tendsto hκ hb hb' h1 h2 h3 h4).pow 2).const_mul C

end Hawking
