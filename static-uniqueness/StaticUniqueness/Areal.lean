import StaticUniqueness.Defs

/-!
# From isotropic to areal coordinates

`IsSchwarzschildSlice` is stated in isotropic coordinates, which are smooth up to the horizon.  Here
we pass to the areal radius `r = ρ (1 + m/(2ρ))²`, which gives the familiar form
`γ = (1 - 2m/r)⁻¹ dr² + r² dΩ²`, `V = √(1 - 2m/r)` on `[2m, ∞) × S²`.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The differential of a real function, as a linear form on the tangent space. -/
def dReal (f : M → ℝ) (p : M) : TangentSpace (𝓡∂ 3) p →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p

/-- `(M, γ, V)` is the exterior Schwarzschild slice of mass `m` in areal form: `M` is homeomorphic
to `[2m, ∞) × S²` through smooth functions `r : M → ℝ` and `n : M → S² ⊂ ℝ³`, with
`V = √(1 - 2m/r)`, and `γ = (1 - 2m/r)⁻¹ dr² + r² dΩ²` where `r > 2m`, that is on the interior. -/
def IsSchwarzschildAreal (γ : Metric M) (V : M → ℝ) (m : ℝ) : Prop :=
  ∃ (Ψ : M ≃ₜ Ici (2 * m) × Metric.sphere (0 : E3) 1) (r : M → ℝ) (n : M → E3),
    (∀ p, ((Ψ p).1 : ℝ) = r p ∧ ((Ψ p).2 : E3) = n p) ∧
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ r ∧ ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ n ∧
    (∀ p, V p = Real.sqrt (1 - 2 * m / r p)) ∧
    ∀ p ∈ (𝓡∂ 3).interior M, 2 * m < r p ∧ ∀ v w : TangentSpace (𝓡∂ 3) p,
      γ.inner p v w = (1 - 2 * m / r p)⁻¹ *
          (dReal r p v * dReal r p w)
        + r p ^ 2 *
          inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) n p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) n p w : E3)

/-- The areal radius as a function of the isotropic radius. -/
def arealRadius (m ρ : ℝ) : ℝ := ρ + m + m ^ 2 / (4 * ρ)

lemma arealRadius_eq {m ρ : ℝ} (hρ : 0 < ρ) : arealRadius m ρ = ρ * (1 + m / (2 * ρ)) ^ 2 := by
  unfold arealRadius; field_simp; ring

/-- inverse of the areal radius -/
def isoRadius (m r : ℝ) : ℝ := (r - m + Real.sqrt (r * (r - 2 * m))) / 2

lemma isoRadius_arealRadius {m ρ : ℝ} (hm : 0 < m) (hρ : m / 2 ≤ ρ) :
    isoRadius m (arealRadius m ρ) = ρ := by
  have h0 : 0 < ρ := by linarith
  have h1 : arealRadius m ρ * (arealRadius m ρ - 2 * m) = (ρ - m ^ 2 / (4 * ρ)) ^ 2 := by
    unfold arealRadius; field_simp; ring
  have h2 : 0 ≤ ρ - m ^ 2 / (4 * ρ) := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]; nlinarith
  unfold isoRadius
  rw [h1, Real.sqrt_sq h2]; unfold arealRadius; ring

lemma isoRadius_ge {m r : ℝ} (hr : 2 * m ≤ r) : m / 2 ≤ isoRadius m r := by
  unfold isoRadius; have := Real.sqrt_nonneg (r * (r - 2 * m)); linarith

lemma arealRadius_isoRadius {m r : ℝ} (hm : 0 < m) (hr : 2 * m ≤ r) :
    arealRadius m (isoRadius m r) = r := by
  have h0 : 0 < isoRadius m r := by have := isoRadius_ge hr; linarith
  have hs := Real.sq_sqrt (show 0 ≤ r * (r - 2 * m) from mul_nonneg (by linarith) (by linarith))
  have h1 : 4 * isoRadius m r ^ 2 - 4 * (r - m) * isoRadius m r + m ^ 2 = 0 := by
    unfold isoRadius; nlinarith
  unfold arealRadius
  field_simp
  linarith

lemma arealRadius_ge {m ρ : ℝ} (hm : 0 < m) (hρ : m / 2 ≤ ρ) : 2 * m ≤ arealRadius m ρ := by
  have h0 : 0 < ρ := by linarith
  have : arealRadius m ρ - 2 * m = (ρ - m / 2) ^ 2 / ρ := by unfold arealRadius; field_simp; ring
  have := div_nonneg (sq_nonneg (ρ - m / 2)) h0.le
  linarith

/-- the exterior region is `[2m, ∞) × S²` -/
def exteriorHomeo (m : ℝ) (hm : 0 < m) :
    {x : E3 | m / 2 ≤ ‖x‖} ≃ₜ Ici (2 * m) × Metric.sphere (0 : E3) 1 where
  toFun x := (⟨arealRadius m ‖(x : E3)‖, arealRadius_ge hm x.2⟩,
    ⟨‖(x : E3)‖⁻¹ • (x : E3), by
      have h : 0 < ‖(x : E3)‖ := lt_of_lt_of_le (by linarith) x.2
      simp [norm_smul, h.ne']⟩)
  invFun y := ⟨isoRadius m y.1 • (y.2 : E3), by
      have h := isoRadius_ge y.1.2
      have h2 : ‖(y.2 : E3)‖ = 1 := by simp
      simp only [mem_ofPred_eq, norm_smul, h2, mul_one, Real.norm_eq_abs]
      exact h.trans (le_abs_self _)⟩
  left_inv x := by
    have h : 0 < ‖(x : E3)‖ := lt_of_lt_of_le (by linarith) x.2
    ext1
    simp only [isoRadius_arealRadius hm x.2, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
  right_inv y := by
    have h := isoRadius_ge y.1.2
    have h0 : 0 < isoRadius m y.1 := by linarith
    have h2 : ‖(y.2 : E3)‖ = 1 := by simp
    have h3 : ‖isoRadius m y.1 • (y.2 : E3)‖ = isoRadius m y.1 := by
      rw [norm_smul, h2, mul_one, Real.norm_eq_abs, abs_of_pos h0]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [h3]; exact arealRadius_isoRadius hm y.1.2
    · simp only [h3, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  continuous_toFun := by
    have hne : ∀ x : {x : E3 | m / 2 ≤ ‖x‖}, ‖(x : E3)‖ ≠ 0 := fun x =>
      (lt_of_lt_of_le (by linarith) x.2).ne'
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · have hc : Continuous fun x : {x : E3 | m / 2 ≤ ‖x‖} => ‖(x : E3)‖ := by fun_prop
      unfold arealRadius
      exact (hc.add continuous_const).add (continuous_const.div (continuous_const.mul hc)
        fun x => mul_ne_zero (by norm_num) (hne x))
    · have hc : Continuous fun x : {x : E3 | m / 2 ≤ ‖x‖} => ‖(x : E3)‖ := by fun_prop
      have hc2 : Continuous fun x : {x : E3 | m / 2 ≤ ‖x‖} => (x : E3) := by fun_prop
      exact (hc.inv₀ hne).smul hc2
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hc2 : Continuous fun y : Ici (2 * m) × Metric.sphere (0 : E3) 1 => (y.2 : E3) := by
      fun_prop
    have hc1 : Continuous fun y : Ici (2 * m) × Metric.sphere (0 : E3) 1 =>
        isoRadius m (y.1 : ℝ) := by
      unfold isoRadius
      fun_prop
    exact hc1.smul hc2

lemma areal_hasFDerivAt_radius {m : ℝ} {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => arealRadius m ‖y‖)
      (((1 - m ^ 2 / (4 * ‖x‖ ^ 2)) / ‖x‖) • (innerSL ℝ x)) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖) ((1 / ‖x‖) • (innerSL ℝ x)) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
    have h2 : (fun y : E3 => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg _)
    rw [h2, Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    ext v
    simp
    field_simp
  have h3 : HasDerivAt (arealRadius m) (1 - m ^ 2 / (4 * ‖x‖ ^ 2)) ‖x‖ := by
    unfold arealRadius
    have h := (((hasDerivAt_id ‖x‖).add_const m).add
      ((hasDerivAt_const ‖x‖ (m ^ 2)).div ((hasDerivAt_id ‖x‖).const_mul 4)
        (mul_ne_zero (by norm_num) hn)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    · simp only [id]
      field_simp
      ring
    · simp
  have h := h3.comp_hasFDerivAt x h1
  refine h.congr_fderiv ?_
  rw [smul_smul]; congr 1; field_simp

lemma areal_hasFDerivAt_dir {x : E3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E3 => ‖y‖⁻¹ • y)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ E3
        - (‖x‖⁻¹ ^ 3) • (innerSL ℝ x).smulRight x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : HasFDerivAt (fun y : E3 => ‖y‖) ((1 / ‖x‖) • (innerSL ℝ x)) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
    have h2 : (fun y : E3 => Real.sqrt (‖y‖ ^ 2)) = fun y => ‖y‖ := by
      ext y; exact Real.sqrt_sq (norm_nonneg _)
    rw [h2, Real.sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    ext v
    simp
    field_simp
  have h2 := (hasDerivAt_inv hn).comp_hasFDerivAt x h1
  have h := h2.smul (hasFDerivAt_id x)
  refine h.congr_fderiv ?_
  ext v i
  simp
  field_simp
  ring

/-- the algebra behind the change of radius -/
lemma areal_metric_identity {m : ℝ} (hm : 0 < m) {x : E3} (hx : m / 2 < ‖x‖) (a b : E3) :
    (1 + m / (2 * ‖x‖)) ^ 4 * inner ℝ a b
      = (1 - 2 * m / arealRadius m ‖x‖)⁻¹ *
          ((((1 - m ^ 2 / (4 * ‖x‖ ^ 2)) / ‖x‖) • (innerSL ℝ x)) a *
           (((1 - m ^ 2 / (4 * ‖x‖ ^ 2)) / ‖x‖) • (innerSL ℝ x)) b)
        + arealRadius m ‖x‖ ^ 2 *
          inner ℝ ((‖x‖⁻¹ • ContinuousLinearMap.id ℝ E3
              - (‖x‖⁻¹ ^ 3) • (innerSL ℝ x).smulRight x) a)
            ((‖x‖⁻¹ • ContinuousLinearMap.id ℝ E3
              - (‖x‖⁻¹ ^ 3) • (innerSL ℝ x).smulRight x) b) := by
  have h0 : 0 < ‖x‖ := by linarith
  have hxx : inner ℝ x x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have e1 : inner ℝ ((‖x‖⁻¹ • ContinuousLinearMap.id ℝ E3
              - (‖x‖⁻¹ ^ 3) • (innerSL ℝ x).smulRight x) a)
            ((‖x‖⁻¹ • ContinuousLinearMap.id ℝ E3
              - (‖x‖⁻¹ ^ 3) • (innerSL ℝ x).smulRight x) b)
      = (inner ℝ a b - inner ℝ x a * inner ℝ x b / ‖x‖ ^ 2) / ‖x‖ ^ 2 := by
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hxx,
      real_inner_comm a x]
    field_simp
    ring
  have e2 : (1 - 2 * m / arealRadius m ‖x‖)⁻¹
      = ((1 + m / (2 * ‖x‖)) / (1 - m / (2 * ‖x‖))) ^ 2 := by
    have h1 : 1 - m / (2 * ‖x‖) ≠ 0 := by
      have : m / (2 * ‖x‖) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have h2 : (0:ℝ) < 1 + m / (2 * ‖x‖) := by positivity
    rw [arealRadius_eq h0, ← inv_inj, inv_inv, div_pow, inv_div]
    field_simp
    ring
  rw [e1, e2]
  have h1 : 1 - m / (2 * ‖x‖) ≠ 0 := by
    have : m / (2 * ‖x‖) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have e3 : 1 - m ^ 2 / (4 * ‖x‖ ^ 2) = (1 - m / (2 * ‖x‖)) * (1 + m / (2 * ‖x‖)) := by
    field_simp; ring
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, e3,
    arealRadius_eq h0]
  generalize 1 - m / (2 * ‖x‖) = A at h1
  generalize 1 + m / (2 * ‖x‖) = B
  field_simp
  ring

/-- The isotropic form implies the areal form. -/
theorem IsSchwarzschildSlice.areal {γ : Metric M} {V : M → ℝ} {m : ℝ} (hm : 0 < m)
    (hV : ∀ p ∈ (𝓡∂ 3).interior M, 0 < V p) (h : IsSchwarzschildSlice γ V m) :
    IsSchwarzschildAreal γ V m := by
  obtain ⟨Φ, hΦ, hemb, hrange, hVΦ, hγ⟩ := h
  have hge : ∀ p, m / 2 ≤ ‖Φ p‖ := fun p => by
    have : Φ p ∈ range Φ := mem_range_self p
    rwa [hrange] at this
  have hpos : ∀ p, 0 < ‖Φ p‖ := fun p => by have := hge p; linarith
  have hne : ∀ p, Φ p ≠ 0 := fun p => norm_pos_iff.1 (hpos p)
  have hd : ∀ p, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E3) Φ p := fun p =>
    (hΦ p).mdifferentiableAt (by simp)
  refine ⟨(hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans (exteriorHomeo m hm),
    fun p => arealRadius m ‖Φ p‖, fun p => ‖Φ p‖⁻¹ • Φ p, fun p => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro p
    have h1 : ContDiffAt ℝ ∞ (fun y : E3 => arealRadius m ‖y‖) (Φ p) := by
      unfold arealRadius
      have := contDiffAt_norm ℝ (n := ∞) (hne p)
      exact (this.add contDiffAt_const).add
        (contDiffAt_const.div (contDiffAt_const.mul this)
          (mul_ne_zero (by norm_num) (hpos p).ne'))
    exact h1.contMDiffAt.comp p (hΦ p)
  · intro p
    have h1 : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖⁻¹ • y) (Φ p) :=
      ((contDiffAt_norm ℝ (hne p)).inv (hpos p).ne').smul contDiffAt_id
    exact h1.contMDiffAt.comp p (hΦ p)
  · intro p
    have h0 := hpos p
    have hμ : m / (2 * ‖Φ p‖) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [hge p]
    have h2 : (0:ℝ) < 1 + m / (2 * ‖Φ p‖) := by positivity
    have : 1 - 2 * m / arealRadius m ‖Φ p‖
        = ((1 - m / (2 * ‖Φ p‖)) / (1 + m / (2 * ‖Φ p‖))) ^ 2 := by
      rw [arealRadius_eq h0, div_pow]; field_simp; ring
    simp only
    rw [this, Real.sqrt_sq (div_nonneg (by linarith) h2.le), hVΦ p]
  · intro p hp
    have h0 := hpos p
    have hlt : m / 2 < ‖Φ p‖ := by
      have h1 := hV p hp
      rw [hVΦ p] at h1
      have h2 : (0:ℝ) < 1 + m / (2 * ‖Φ p‖) := by positivity
      have h3 : 0 < 1 - m / (2 * ‖Φ p‖) := by
        by_contra hcon
        exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) h2.le))
      have h4 : m / (2 * ‖Φ p‖) < 1 := by linarith
      rw [div_lt_one (by positivity)] at h4; linarith
    refine ⟨?_, ?_⟩
    · have : arealRadius m ‖Φ p‖ - 2 * m = (‖Φ p‖ - m / 2) ^ 2 / ‖Φ p‖ := by
        unfold arealRadius; field_simp; ring
      have h5 : 0 < (‖Φ p‖ - m / 2) ^ 2 / ‖Φ p‖ := by
        have : 0 < ‖Φ p‖ - m / 2 := by linarith
        positivity
      linarith
    · intro v w
      have hr : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => arealRadius m ‖Φ q‖) p
          (((((1 - m ^ 2 / (4 * ‖Φ p‖ ^ 2)) / ‖Φ p‖) • (innerSL ℝ (Φ p))) : E3 →L[ℝ] ℝ).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p)) :=
        (areal_hasFDerivAt_radius (hne p)).hasMFDerivAt.comp p (hd p).hasMFDerivAt
      have hn : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, E3) (fun q => ‖Φ q‖⁻¹ • Φ q) p
          ((‖Φ p‖⁻¹ • ContinuousLinearMap.id ℝ E3
            - (‖Φ p‖⁻¹ ^ 3) • (innerSL ℝ (Φ p)).smulRight (Φ p) : E3 →L[ℝ] E3).comp
            (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p)) :=
        (areal_hasFDerivAt_dir (hne p)).hasMFDerivAt.comp p (hd p).hasMFDerivAt
      rw [dReal, hr.mfderiv, hn.mfderiv, hγ p v w]
      exact areal_metric_identity hm hlt _ _

end StaticUniqueness
