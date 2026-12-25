/- Velocity moments: parametric integrals, rotation symmetry, elementary bounds, integration by parts in v. -/
import EV.Red

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-! ### Parametric integrals over velocity space -/

private theorem continuousOn_vint {X F : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : X → E3 → F) (U : Set X)
    (hH : ContinuousOn (fun q : X × E3 => H q.1 q.2) (U ×ˢ univ)) (P : ℝ)
    (hP : ∀ q ∈ U, ∀ v, P < ‖v‖ → H q v = 0) : ContinuousOn (fun q => ∫ v, H q v) U := by
  refine continuousOn_integral_of_compact_support (k := Metric.closedBall (0 : E3) P)
    (isCompact_closedBall _ _) hH ?_
  intro q v hq hv
  exact hP q hq v (by simpa using hv)

theorem continuous_vint {X F : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : X → E3 → F) (hH : Continuous (fun q : X × E3 => H q.1 q.2)) (P : ℝ)
    (hP : ∀ q v, P < ‖v‖ → H q v = 0) : Continuous (fun q => ∫ v, H q v) := by
  rw [← continuousOn_univ]
  exact continuousOn_vint H univ hH.continuousOn P fun q _ => hP q

/-- a continuous function vanishing outside a ball is integrable -/
private theorem integrable_of_ball {F : Type*} [NormedAddCommGroup F]
    {φ : E3 → F} (hφ : Continuous φ) (P : ℝ) (hP : ∀ v, P < ‖v‖ → φ v = 0) : Integrable φ := by
  refine hφ.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) P) ?_
  intro v hv
  exact hP v (by simpa using hv)

private theorem slice_continuous {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    {H : X → E3 → F} {U : Set X}
    (hH : ContinuousOn (fun q : X × E3 => H q.1 q.2) (U ×ˢ univ)) {q : X} (hq : q ∈ U) :
    Continuous (H q) := by
  have h1 : ContinuousOn (fun v : E3 => ((q, v) : X × E3)) univ := by fun_prop
  have := hH.comp h1 (fun v _ => ⟨hq, mem_univ _⟩)
  exact continuousOn_univ.1 this

private theorem deriv_vanish {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : X → E3 → F} {H' : X → E3 → X →L[ℝ] F} {U : Set X} (hU : IsOpen U)
    (hd : ∀ q ∈ U, ∀ v, HasFDerivAt (fun q => H q v) (H' q v) q) {P : ℝ}
    (hP : ∀ q ∈ U, ∀ v, P < ‖v‖ → H q v = 0) : ∀ q ∈ U, ∀ v, P < ‖v‖ → H' q v = 0 := by
  intro q hq v hv
  refine (hd q hq v).unique ?_
  refine (hasFDerivAt_const (0 : F) q).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hq] with q' hq'
  exact hP q' hq' v hv

theorem hasFDerivAt_vint {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : X → E3 → F) (H' : X → E3 → X →L[ℝ] F) (U : Set X) (hU : IsOpen U)
    (hH : ContinuousOn (fun q : X × E3 => H q.1 q.2) (U ×ˢ univ))
    (hH' : ContinuousOn (fun q : X × E3 => H' q.1 q.2) (U ×ˢ univ))
    (hd : ∀ q ∈ U, ∀ v, HasFDerivAt (fun q => H q v) (H' q v) q) (P : ℝ)
    (hP : ∀ q ∈ U, ∀ v, P < ‖v‖ → H q v = 0) (q : X) (hq : q ∈ U) :
    HasFDerivAt (fun q => ∫ v, H q v) (∫ v, H' q v) q := by
  have hP' := deriv_vanish hU hd hP
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) P).exists_bound_of_continuousOn
    (slice_continuous hH' hq).continuousOn
  have hopen : IsOpen ((U ×ˢ (univ : Set E3)) ∩
      (fun q : X × E3 => ‖H' q.1 q.2‖) ⁻¹' Iio (|C| + 1)) :=
    hH'.norm.isOpen_inter_preimage (hU.prod isOpen_univ) isOpen_Iio
  obtain ⟨V, W, hV, hW, hqV, hKW, hVW⟩ := generalized_tube_lemma (isCompact_singleton (x := q))
    (isCompact_closedBall (0 : E3) P) hopen (by
      rintro ⟨q', v⟩ ⟨h1, h2⟩
      obtain rfl : q' = q := h1
      refine ⟨⟨hq, mem_univ _⟩, ?_⟩
      have := hC v h2
      have h3 := le_abs_self C
      simp only [mem_preimage, mem_Iio]
      linarith)
  have hs : V ∩ U ∈ 𝓝 q := inter_mem (hV.mem_nhds (hqV rfl)) (hU.mem_nhds hq)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := V ∩ U)
    (bound := (Metric.closedBall (0 : E3) P).indicator fun _ => |C| + 1) hs ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hs] with q' hq'
    exact (slice_continuous hH hq'.2).aestronglyMeasurable
  · exact integrable_of_ball (slice_continuous hH hq) P (hP q hq)
  · exact (slice_continuous hH' hq).aestronglyMeasurable
  · refine Eventually.of_forall fun v q' hq' => ?_
    by_cases hv : v ∈ Metric.closedBall (0 : E3) P
    · rw [indicator_of_mem hv]
      have : (q', v) ∈ V ×ˢ W := ⟨hq'.1, hKW hv⟩
      exact le_of_lt (hVW this).2
    · rw [indicator_of_notMem hv, hP' q' hq'.2 v (by simpa using hv), norm_zero]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  · exact Eventually.of_forall fun v q' hq' => hd q' hq'.2 v

theorem contDiffOn_vint {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : X → E3 → F) (U : Set X) (hU : IsOpen U)
    (hH : ContDiffOn ℝ 1 (fun q : X × E3 => H q.1 q.2) (U ×ˢ univ)) (P : ℝ)
    (hP : ∀ q ∈ U, ∀ v, P < ‖v‖ → H q v = 0) :
    ContDiffOn ℝ 1 (fun q => ∫ v, H q v) U := by
  have hUo : IsOpen (U ×ˢ (univ : Set E3)) := hU.prod isOpen_univ
  set H' : X → E3 → X →L[ℝ] F := fun q v =>
    (fderiv ℝ (fun q : X × E3 => H q.1 q.2) (q, v)).comp (ContinuousLinearMap.inl ℝ X E3) with hH'def
  have hH' : ContinuousOn (fun q : X × E3 => H' q.1 q.2) (U ×ˢ univ) := by
    have h1 := hH.continuousOn_fderiv_of_isOpen hUo le_rfl
    exact h1.clm_comp continuousOn_const
  have hd : ∀ q ∈ U, ∀ v, HasFDerivAt (fun q => H q v) (H' q v) q := by
    intro q hq v
    have h1 : HasFDerivAt (fun q : X × E3 => H q.1 q.2)
        (fderiv ℝ (fun q : X × E3 => H q.1 q.2) (q, v)) (q, v) :=
      ((hH.contDiffAt (hUo.mem_nhds ⟨hq, mem_univ _⟩)).differentiableAt one_ne_zero).hasFDerivAt
    exact HasFDerivAt.comp (g := fun q : X × E3 => H q.1 q.2) (f := fun e => (e, v)) q h1
      (hasFDerivAt_prodMk_left q v)
  have hD := hasFDerivAt_vint H H' U hU hH.continuousOn hH' hd P hP
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun q hq => (hD q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine (continuousOn_vint H' U hH' P (deriv_vanish hU hd hP)).congr ?_
  intro q hq
  exact (hD q hq).fderiv

/-! ### Energy -/

theorem en_pos (v : E3) : 0 < en v := Real.sqrt_pos.2 (by positivity)
theorem en_sq (v : E3) : en v ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
theorem one_le_en (v : E3) : 1 ≤ en v := by
  have h1 := en_pos v
  have h2 := en_sq v
  nlinarith [sq_nonneg ‖v‖]
theorem norm_lt_en (v : E3) : ‖v‖ < en v := by
  refine lt_of_pow_lt_pow_left₀ 2 (en_pos v).le ?_
  rw [en_sq]; linarith
theorem en_le (v : E3) : en v ≤ 1 + ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [en_sq]; nlinarith [norm_nonneg v]
theorem contDiff_en {n : WithTop ℕ∞} : ContDiff ℝ n en := by
  unfold en
  refine ContDiff.sqrt (contDiff_const.add (contDiff_norm_sq ℝ)) ?_
  intro v; positivity
theorem hasFDerivAt_en (v : E3) : HasFDerivAt en ((1 / en v) • innerSL ℝ v) v := by
  have h1 : HasFDerivAt (fun v : E3 => 1 + ‖v‖ ^ 2) ((2 : ℕ) • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1
  have h2 := h1.sqrt (by positivity)
  refine h2.congr_fderiv ?_
  ext u
  have := (en_pos v).ne'
  change (1 / (2 * en v)) • ((2 : ℕ) • innerSL ℝ v) u = _
  simp
  field_simp
private theorem continuous_en : Continuous en := (contDiff_en (n := 0)).continuous
/-- `D(v/E)u = u/E - (v·u) v/E³` -/
theorem velD_apply (v u : E3) : velD v u = (1 / en v) • u - (⟪v, u⟫ / en v ^ 3) • v := by
  have hne := (en_pos v).ne'
  have h1 : HasFDerivAt (fun w : E3 => 1 / en w)
      (-(1 / en v ^ 2) • ((1 / en v) • innerSL ℝ v)) v := by
    have := (hasDerivAt_inv hne).comp_hasFDerivAt v (hasFDerivAt_en v)
    simpa [Function.comp_def, one_div] using this
  have h2 := h1.smul (hasFDerivAt_id v)
  have h3 : velD v = _ := h2.fderiv
  rw [h3]
  simp [sub_eq_add_neg, ← neg_smul]
  congr 1
  field_simp
private theorem velD_aux (a e n s : ℝ) (he : 1 ≤ e) (hn : 0 ≤ n) (hne : n < e) :
    (1 / e * a) ^ 2 - 2 * (1 / e * (s / e ^ 3 * s)) + (s / e ^ 3 * n) ^ 2 ≤ a ^ 2 := by
  have he0 : 0 < e := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = 1 / e := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one he0]; exact he
  have hbn : b * n ≤ 1 := by rw [hb, one_div_mul_eq_div, div_le_one he0]; exact hne.le
  have hbn0 : 0 ≤ b * n := by positivity
  have h1 : s / e ^ 3 = s * b ^ 3 := by rw [hb]; field_simp
  rw [h1, ← hb]
  have h2 : (b * a) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 (pow_le_one₀ (n := 2) hb0.le hb1))]
  have h3 : (s * b ^ 3 * n) ^ 2 ≤ s ^ 2 * b ^ 4 := by
    have : (s * b ^ 3 * n) ^ 2 = s ^ 2 * b ^ 4 * (b * n) ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hbn0 hbn)
  have h4 : 0 ≤ s ^ 2 * b ^ 4 := by positivity
  have h5 : b * (s * b ^ 3 * s) = s ^ 2 * b ^ 4 := by ring
  rw [h5]; linarith
theorem velD_norm_le (v : E3) : ‖velD v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul, velD_apply]
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow,
    real_inner_comm v u]
  have := velD_aux ‖u‖ (en v) ‖v‖ ⟪v, u⟫ (one_le_en v) (norm_nonneg v) (norm_lt_en v)
  simp only [conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs] at this ⊢
  exact this
theorem inner_velD_ge (v u : E3) : ‖u‖ ^ 2 / en v ^ 3 ≤ ⟪velD v u, u⟫ := by
  have he := en_pos v
  have h1 := en_sq v
  have h2 := real_inner_mul_inner_self_le v u
  rw [velD_apply, inner_sub_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  have h3 : 1 / en v * ‖u‖ ^ 2 - ⟪v, u⟫ / en v ^ 3 * ⟪v, u⟫
      = (‖u‖ ^ 2 * (1 + ‖v‖ ^ 2) - ⟪v, u⟫ * ⟪v, u⟫) / en v ^ 3 := by
    rw [← h1]; field_simp
  rw [h3]
  gcongr
  simp only [real_inner_self_eq_norm_sq] at h2
  nlinarith

/-! ### Symmetry and bounds for a slice -/
section slice
variable {F R P : ℝ} {g : E3 → E3 → ℝ}

private theorem Slice.cont_v (h : Slice F R P g) (x : E3) : Continuous (g x) :=
  h.cont.comp (Continuous.prodMk_right x)
private theorem Slice.zero_v (h : Slice F R P g) (x v : E3) (hv : P < ‖v‖) : g x v = 0 := by
  by_contra hne
  exact absurd (h.supp x v hne).2 (not_le.2 hv)
private theorem Slice.zero_x (h : Slice F R P g) (x v : E3) (hx : R < ‖x‖) : g x v = 0 := by
  by_contra hne
  exact absurd (h.supp x v hne).1 (not_le.2 hx)
private theorem Slice.rho_int (h : Slice F R P g) (x : E3) : Integrable (fun v => en v * g x v) :=
  integrable_of_ball (continuous_en.mul (h.cont_v x)) P fun v hv => by simp [h.zero_v x v hv]
private theorem Slice.JJ_int (h : Slice F R P g) (x : E3) : Integrable (fun v => g x v • v) :=
  integrable_of_ball ((h.cont_v x).smul continuous_id) P fun v hv => by simp [h.zero_v x v hv]
private theorem Slice.PP_int (h : Slice F R P g) (x : E3) :
    Integrable (fun v => (g x v * ⟪x, v⟫ / en v) • v) := by
  refine integrable_of_ball ?_ P fun v hv => by simp [h.zero_v x v hv]
  exact ((((h.cont_v x).mul (by fun_prop)).div continuous_en fun v => (en_pos v).ne')).smul
    continuous_id
private theorem Slice.prs_int (h : Slice F R P g) (x : E3) :
    Integrable (fun v => (⟪x, v⟫ / ‖x‖) ^ 2 * g x v / en v) := by
  refine integrable_of_ball ?_ P fun v hv => by simp [h.zero_v x v hv]
  exact ((((continuous_const.inner continuous_id).div_const _).pow 2).mul (h.cont_v x)).div
    continuous_en fun v => (en_pos v).ne'

private theorem integral_comp_iso {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E3 ≃ₗᵢ[ℝ] E3) (φ : E3 → G) : ∫ v, φ (A v) = ∫ v, φ v :=
  A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding φ
private theorem en_iso (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : en (A v) = en v := by simp [en]

theorem Slice.rho_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : rho g (A x) = rho g x := by
  unfold rho
  rw [← integral_comp_iso A]
  simp only [en_iso, h.symm]
theorem Slice.prs_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : prs g (A x) = prs g x := by
  unfold prs
  rw [← integral_comp_iso A]
  simp only [en_iso, h.symm, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]
theorem Slice.JJ_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : JJ g (A x) = A (JJ g x) := by
  unfold JJ
  rw [← integral_comp_iso A]
  have := A.toContinuousLinearEquiv.integral_comp_comm (μ := volume) (fun v => g x v • v)
  simp only [h.symm]
  simpa using this
theorem Slice.PP_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : PP g (A x) = A (PP g x) := by
  unfold PP
  rw [← integral_comp_iso A]
  have := A.toContinuousLinearEquiv.integral_comp_comm (μ := volume)
    (fun v => (g x v * ⟪x, v⟫ / en v) • v)
  simp only [h.symm, en_iso, LinearIsometryEquiv.inner_map_map]
  simpa using this
theorem Slice.mm_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : mm g (A x) = mm g x := by
  unfold mm
  simp only [← map_smul, h.rho_symm]
private theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]
theorem exists_rotation (x y : E3) (h : ‖x‖ = ‖y‖) : ∃ A : E3 ≃ₗᵢ[ℝ] E3, A x = y :=
  ⟨(ℝ ∙ (x - y))ᗮ.reflection, Submodule.reflection_sub h⟩
/-- any function invariant under rotations only depends on the norm -/
theorem radial_eq {α : Type*} (φ : E3 → α) (h : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) x, φ (A x) = φ x) (x : E3) :
    φ x = φ (‖x‖ • e0) := by
  obtain ⟨A, hA⟩ := exists_rotation x (‖x‖ • e0) (by simp [norm_smul, norm_e0])
  rw [← hA, h]
/-- a rotation equivariant vector field is radial -/
theorem equivariant_eq (J : E3 → E3) (h : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) x, J (A x) = A (J x)) (x : E3) :
    J x = (⟪x, J x⟫ / ‖x‖ ^ 2) • x := by
  have h1 := h (ℝ ∙ x).reflection x
  rw [Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self x)] at h1
  have h2 := (Submodule.reflection_eq_self_iff (J x)).1 h1.symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
  by_cases hx : x = 0
  · rw [← hc, hx]; simp
  · have : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, mul_div_cancel_right₀ _ this]
theorem Slice.JJ_eq (h : Slice F R P g) (x : E3) : JJ g x = (⟪x, JJ g x⟫ / ‖x‖ ^ 2) • x :=
  equivariant_eq _ h.JJ_symm x
private theorem Slice.inner_PP (h : Slice F R P g) (x : E3) (hx : x ≠ 0) :
    prs g x = ⟪x, PP g x⟫ / ‖x‖ ^ 2 := by
  have hn : ‖x‖ ≠ 0 := by simpa using hx
  unfold PP prs
  rw [← integral_inner (h.PP_int x), ← integral_div]
  congr 1
  ext v
  rw [inner_smul_right]
  field_simp
theorem Slice.PP_eq (h : Slice F R P g) (x : E3) : PP g x = prs g x • x := by
  by_cases hx : x = 0
  · subst hx; simp [PP]
  · rw [h.inner_PP x hx]
    exact equivariant_eq _ h.PP_symm x

theorem Slice.rho_nonneg (h : Slice F R P g) (x : E3) : 0 ≤ rho g x :=
  integral_nonneg fun v => mul_nonneg (en_pos v).le (h.nonneg x v)
theorem Slice.prs_nonneg (h : Slice F R P g) (x : E3) : 0 ≤ prs g x :=
  integral_nonneg fun v => div_nonneg (mul_nonneg (sq_nonneg _) (h.nonneg x v)) (en_pos v).le
theorem Slice.prs_le_rho (h : Slice F R P g) (x : E3) : prs g x ≤ rho g x := by
  refine integral_mono (h.prs_int x) (h.rho_int x) fun v => ?_
  have h1 := en_pos v
  have h2 := h.nonneg x v
  have h3 : (⟪x, v⟫ / ‖x‖) ^ 2 ≤ en v ^ 2 := by
    rw [sq_le_sq, abs_of_pos h1, abs_div, abs_norm]
    refine (div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) ?_).trans (norm_lt_en v).le
    rw [mul_comm]; exact abs_real_inner_le_norm x v
  change (⟪x, v⟫ / ‖x‖) ^ 2 * g x v / en v ≤ en v * g x v
  rw [div_le_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_right h3 h2]
theorem Slice.norm_JJ_le (h : Slice F R P g) (x : E3) : ‖JJ g x‖ ≤ rho g x := by
  refine norm_integral_le_of_norm_le (h.rho_int x) (Eventually.of_forall fun v => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h.nonneg x v), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_lt_en v).le (h.nonneg x v)
theorem Slice.norm_PP_le (h : Slice F R P g) (x : E3) : ‖PP g x‖ ≤ ‖x‖ * rho g x := by
  rw [h.PP_eq, norm_smul, Real.norm_of_nonneg (h.prs_nonneg x), mul_comm]
  exact mul_le_mul_of_nonneg_left (h.prs_le_rho x) (norm_nonneg x)
private theorem Slice.F_nonneg (h : Slice F R P g) : 0 ≤ F := (h.nonneg 0 0).trans (h.le_F 0 0)
private theorem Slice.rho_le_ball (h : Slice F R P g) (x v0 : E3) (d : ℝ)
    (hd : ∀ v, g x v ≠ 0 → v ∈ Metric.closedBall v0 d) :
    rho g x ≤ (1 + |P|) * F * volume.real (Metric.closedBall v0 d) := by
  have hF := h.F_nonneg
  have h1 : rho g x ≤ ∫ v, (Metric.closedBall v0 d).indicator (fun _ => (1 + |P|) * F) v := by
    refine integral_mono (h.rho_int x) ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)) fun v => ?_
    change en v * g x v ≤ _
    by_cases hv : g x v = 0
    · rw [hv, mul_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
    · rw [indicator_of_mem (hd v hv)]
      have h2 := (h.supp x v hv).2
      have h3 := le_abs_self P
      exact mul_le_mul ((en_le v).trans (by linarith)) (h.le_F x v) (h.nonneg x v) (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]
/-- energy density bounded by sup of `g` and the volume of the momentum support -/
theorem exists_rho_le (P : ℝ) : ∃ C, 0 ≤ C ∧ ∀ F R g, Slice F R P g → ∀ x, rho g x ≤ C * F := by
  refine ⟨(1 + |P|) * volume.real (Metric.closedBall (0 : E3) |P|), by positivity, ?_⟩
  intro F R g h x
  refine (h.rho_le_ball x 0 |P| fun v hv => ?_).trans (le_of_eq (by ring))
  rw [mem_closedBall_zero_iff]
  exact (h.supp x v hv).2.trans (le_abs_self P)
/-- if the momentum support at `x` has diameter `≤ d` then `ρ(x) ≤ C(P) F d³` -/
theorem exists_rho_le_diam (P : ℝ) : ∃ C, 0 ≤ C ∧ ∀ F R g, Slice F R P g → 0 ≤ F → ∀ x d, 0 ≤ d →
    (∀ v v', g x v ≠ 0 → g x v' ≠ 0 → ‖v - v'‖ ≤ d) → rho g x ≤ C * F * d ^ 3 := by
  refine ⟨(1 + |P|) * volume.real (Metric.ball (0 : E3) 1), by positivity, ?_⟩
  intro F R g h hF x d hd hdiam
  by_cases hv : ∃ v0, g x v0 ≠ 0
  · obtain ⟨v0, hv0⟩ := hv
    refine (h.rho_le_ball x v0 d fun v hv => ?_).trans (le_of_eq ?_)
    · rw [mem_closedBall_iff_norm]; exact hdiam v v0 hv hv0
    · rw [Measure.addHaar_real_closedBall _ _ hd]
      simp only [finrank_euclideanSpace, Fintype.card_fin]
      ring
  · push Not at hv
    have : rho g x = 0 := by simp [rho, hv]
    rw [this]; positivity
theorem Slice.rho_supp (h : Slice F R P g) (x : E3) (hx : R < ‖x‖) : rho g x = 0 := by
  simp [rho, h.zero_x x _ hx]
theorem Slice.prs_supp (h : Slice F R P g) (x : E3) (hx : R < ‖x‖) : prs g x = 0 := by
  simp [prs, h.zero_x x _ hx]
theorem Slice.JJ_supp (h : Slice F R P g) (x : E3) (hx : R < ‖x‖) : JJ g x = 0 := by
  simp [JJ, h.zero_x x _ hx]
theorem Slice.PP_supp (h : Slice F R P g) (x : E3) (hx : R < ‖x‖) : PP g x = 0 := by
  simp [PP, h.zero_x x _ hx]
theorem Slice.rho_cont (h : Slice F R P g) : Continuous (rho g) := by
  refine continuous_vint (fun x v => en v * g x v) ?_ P fun x v hv => by simp [h.zero_v x v hv]
  exact (continuous_en.comp continuous_snd).mul h.cont
theorem Slice.JJ_cont (h : Slice F R P g) : Continuous (JJ g) := by
  refine continuous_vint (fun x v => g x v • v) ?_ P fun x v hv => by simp [h.zero_v x v hv]
  exact h.cont.smul continuous_snd
theorem Slice.PP_cont (h : Slice F R P g) : Continuous (PP g) := by
  refine continuous_vint (fun x v => (g x v * ⟪x, v⟫ / en v) • v) ?_ P
    fun x v hv => by simp [h.zero_v x v hv]
  exact ((h.cont.mul (continuous_fst.inner continuous_snd)).div
    (continuous_en.comp continuous_snd) fun _ => (en_pos _).ne').smul continuous_snd
theorem Slice.prs_contOn (h : Slice F R P g) : ContinuousOn (prs g) {0}ᶜ := by
  refine ContinuousOn.congr (f := fun x => ⟪x, PP g x⟫ / ‖x‖ ^ 2) ?_ fun x hx => h.inner_PP x hx
  refine ContinuousOn.div (continuous_id.inner h.PP_cont).continuousOn
    (continuous_norm.pow 2).continuousOn fun x hx => ?_
  have : x ≠ 0 := hx
  simpa using this
private theorem contDiff_vint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : E3 → E3 → G) (hH : ContDiff ℝ 1 (fun q : E3 × E3 => H q.1 q.2)) (P : ℝ)
    (hP : ∀ q v, P < ‖v‖ → H q v = 0) : ContDiff ℝ 1 (fun q => ∫ v, H q v) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_vint H univ isOpen_univ hH.contDiffOn P fun q _ => hP q
private theorem hasFDerivAt_left {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E3 → E3 → G} (hH : ContDiff ℝ 1 (fun q : E3 × E3 => H q.1 q.2)) (x v : E3) :
    HasFDerivAt (fun q => H q v)
      ((fderiv ℝ (fun q : E3 × E3 => H q.1 q.2) (x, v)).comp (ContinuousLinearMap.inl ℝ E3 E3)) x :=
  HasFDerivAt.comp (g := fun q : E3 × E3 => H q.1 q.2) (f := fun e => (e, v)) x
    ((hH.differentiable one_ne_zero) (x, v)).hasFDerivAt (hasFDerivAt_prodMk_left x v)
private theorem hasFDerivAt_right {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E3 → E3 → G} (hH : ContDiff ℝ 1 (fun q : E3 × E3 => H q.1 q.2)) (x v : E3) :
    HasFDerivAt (fun w => H x w)
      ((fderiv ℝ (fun q : E3 × E3 => H q.1 q.2) (x, v)).comp (ContinuousLinearMap.inr ℝ E3 E3)) v :=
  HasFDerivAt.comp (g := fun q : E3 × E3 => H q.1 q.2) (f := fun e => (x, e)) v
    ((hH.differentiable one_ne_zero) (x, v)).hasFDerivAt (hasFDerivAt_prodMk_right x v)
private theorem fderiv_vint_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (H : E3 → E3 → G) (hH : ContDiff ℝ 1 (fun q : E3 × E3 => H q.1 q.2)) (P : ℝ)
    (hP : ∀ q v, P < ‖v‖ → H q v = 0) (x y : E3) :
    fderiv ℝ (fun q => ∫ v, H q v) x y = ∫ v, fderiv ℝ (fun q => H q v) x y := by
  set H' : E3 → E3 → E3 →L[ℝ] G := fun q v =>
    (fderiv ℝ (fun q : E3 × E3 => H q.1 q.2) (q, v)).comp (ContinuousLinearMap.inl ℝ E3 E3)
  have hH' : Continuous (fun q : E3 × E3 => H' q.1 q.2) :=
    (hH.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hd : ∀ q ∈ (univ : Set E3), ∀ v, HasFDerivAt (fun q => H q v) (H' q v) q :=
    fun q _ v => hasFDerivAt_left hH q v
  have h1 := hasFDerivAt_vint H H' univ isOpen_univ hH.continuous.continuousOn hH'.continuousOn
    hd P (fun q _ => hP q) x (mem_univ _)
  have h2 := deriv_vanish isOpen_univ hd (fun q _ => hP q)
  rw [h1.fderiv, ContinuousLinearMap.integral_apply]
  · congr 1; ext v; rw [(hd x (mem_univ _) v).fderiv]
  · exact integrable_of_ball (hH'.comp (Continuous.prodMk_right x)) P (h2 x (mem_univ _))
private theorem Slice.rho_c1' (hc : ContDiff ℝ 1 (unc g)) :
    ContDiff ℝ 1 (fun q : E3 × E3 => en q.2 * g q.1 q.2) :=
  (contDiff_en.comp contDiff_snd).mul hc
private theorem Slice.JJ_c1' (hc : ContDiff ℝ 1 (unc g)) :
    ContDiff ℝ 1 (fun q : E3 × E3 => g q.1 q.2 • q.2) :=
  ContDiff.smul (f := unc g) hc contDiff_snd
private theorem Slice.PP_c1' (hc : ContDiff ℝ 1 (unc g)) :
    ContDiff ℝ 1 (fun q : E3 × E3 => (g q.1 q.2 * ⟪q.1, q.2⟫ / en q.2) • q.2) :=
  ((ContDiff.mul (f := unc g) hc (contDiff_fst.inner ℝ contDiff_snd)).div
    (contDiff_en.comp contDiff_snd) fun _ => (en_pos _).ne').smul contDiff_snd
theorem Slice.rho_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) : ContDiff ℝ 1 (rho g) :=
  contDiff_vint (fun x v => en v * g x v) (Slice.rho_c1' hc) P
    fun x v hv => by simp [h.zero_v x v hv]
theorem Slice.JJ_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) : ContDiff ℝ 1 (JJ g) :=
  contDiff_vint (fun x v => g x v • v) (Slice.JJ_c1' hc) P
    fun x v hv => by simp [h.zero_v x v hv]
theorem Slice.PP_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) : ContDiff ℝ 1 (PP g) :=
  contDiff_vint (fun x v => (g x v * ⟪x, v⟫ / en v) • v) (Slice.PP_c1' hc) P
    fun x v hv => by simp [h.zero_v x v hv]
theorem Slice.fderiv_rho (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x y : E3) :
    fderiv ℝ (rho g) x y = ∫ v, en v * fderiv ℝ (unc g) (x, v) (y, 0) := by
  refine (fderiv_vint_apply (fun x v => en v * g x v) (Slice.rho_c1' hc) P
    (fun x v hv => by simp [h.zero_v x v hv]) x y).trans ?_
  congr 1; ext v
  rw [((hasFDerivAt_left (H := g) hc x v).const_mul (en v)).fderiv]
  simp
theorem Slice.fderiv_JJ (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x y : E3) :
    fderiv ℝ (JJ g) x y = ∫ v, fderiv ℝ (unc g) (x, v) (y, 0) • v := by
  refine (fderiv_vint_apply (fun x v => g x v • v) (Slice.JJ_c1' hc) P
    (fun x v hv => by simp [h.zero_v x v hv]) x y).trans ?_
  congr 1; ext1 v
  rw [((hasFDerivAt_left (H := g) hc x v).smul_const v).fderiv]
  simp
theorem Slice.fderiv_PP (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x y : E3) :
    fderiv ℝ (PP g) x y
      = ∫ v, ((fderiv ℝ (unc g) (x, v) (y, 0) * ⟪x, v⟫ + g x v * ⟪y, v⟫) / en v) • v := by
  refine (fderiv_vint_apply (fun x v => (g x v * ⟪x, v⟫ / en v) • v) (Slice.PP_c1' hc) P
    (fun x v hv => by simp [h.zero_v x v hv]) x y).trans ?_
  congr 1; ext1 v
  have h1 : HasFDerivAt (fun q : E3 => ⟪q, v⟫) (innerSL ℝ v) x := by
    simpa [real_inner_comm] using (innerSL ℝ v).hasFDerivAt (x := x)
  have h2 := ((((hasFDerivAt_left (H := g) hc x v).mul h1).mul_const (en v)⁻¹).smul_const v)
  simp only [div_eq_mul_inv]
  refine (congrArg (fun L : E3 →L[ℝ] E3 => L y) (HasFDerivAt.fderiv h2)).trans ?_
  simp [real_inner_comm v y]
  ring_nf

/-! ### Integration by parts in `v` -/
/-- `∫ φ(v) ∂_v g(x,v)·X(v) dv = -∫ g (∂φ·X + φ div X) dv`, coordinate form -/
theorem Slice.ibp (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3)
    (φ : E3 → ℝ) (hφ : ContDiff ℝ 1 φ) (u : E3) :
    ∫ v, φ v * fderiv ℝ (unc g) (x, v) (0, u) = - ∫ v, g x v * fderiv ℝ φ v u := by
  have hd : ∀ v, HasFDerivAt (g x) _ v := hasFDerivAt_right (H := g) hc x
  have h1 : ∀ v, fderiv ℝ (g x) v u = fderiv ℝ (unc g) (x, v) (0, u) := by
    intro v; rw [(hd v).fderiv]; simp
  have hc1 : Continuous fun v => fderiv ℝ (unc g) (x, v) (0, u) :=
    ((hc.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right x)).clm_apply continuous_const
  have hz : ∀ v, P < ‖v‖ → fderiv ℝ (unc g) (x, v) (0, u) = 0 := by
    intro v hv
    rw [← h1]
    have : g x =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hv] with w hw
      exact h.zero_v x w hw
    rw [this.fderiv_eq]; simp
  have hcφ : Continuous fun v => fderiv ℝ φ v u :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := φ) (g := g x)
    (v := u)
    (integrable_of_ball (hcφ.mul (h.cont_v x)) P fun v hv => by simp [h.zero_v x v hv])
    (by simp only [h1]
        exact integrable_of_ball (hφ.continuous.mul hc1) P fun v hv => by simp [hz v hv])
    (integrable_of_ball (hφ.continuous.mul (h.cont_v x)) P fun v hv => by simp [h.zero_v x v hv])
    (fun v _ => hφ.differentiable one_ne_zero v) (fun v _ => (hd v).differentiableAt)
  simp only [h1] at this
  rw [this]
  simp only [mul_comm]
end slice

end EV
