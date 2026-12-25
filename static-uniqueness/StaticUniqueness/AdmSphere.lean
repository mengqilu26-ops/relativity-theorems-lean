import StaticUniqueness.Defs

/-!
# Rotation fields integrate to zero over spheres
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix Pointwise

noncomputable section

namespace StaticUniqueness

/-- The linear map rotating the `(b,c)`-plane by the angle `t`. -/
def admRotLin (b c : Fin 3) (t : ℝ) : E3 →ₗ[ℝ] E3 where
  toFun x := x + ((Real.cos t - 1) * x b - Real.sin t * x c) • bv b
    + (Real.sin t * x b + (Real.cos t - 1) * x c) • bv c
  map_add' x y := by
    simp only [PiLp.add_apply]
    module
  map_smul' a x := by
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    module

theorem admRotLin_apply (b c : Fin 3) (t : ℝ) (x : E3) :
    admRotLin b c t x = x + ((Real.cos t - 1) * x b - Real.sin t * x c) • bv b
    + (Real.sin t * x b + (Real.cos t - 1) * x c) • bv c := rfl

theorem admRotLin_norm {b c : Fin 3} (hbc : b ≠ c) (t : ℝ) (x : E3) :
    ‖admRotLin b c t x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h := Real.sin_sq_add_cos_sq t
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, admRotLin_apply]
  fin_cases b <;> fin_cases c <;>
    first
    | exact absurd rfl hbc
    | (simp
       first
       | linear_combination (x 0 ^ 2 + x 1 ^ 2) * h
       | linear_combination (x 0 ^ 2 + x 2 ^ 2) * h
       | linear_combination (x 1 ^ 2 + x 2 ^ 2) * h)

def admRot {b c : Fin 3} (hbc : b ≠ c) (t : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometry.toLinearIsometryEquiv ⟨admRotLin b c t, admRotLin_norm hbc t⟩ rfl

theorem admRot_apply {b c : Fin 3} (hbc : b ≠ c) (t : ℝ) (x : E3) :
    admRot hbc t x = x + ((Real.cos t - 1) * x b - Real.sin t * x c) • bv b
    + (Real.sin t * x b + (Real.cos t - 1) * x c) • bv c := rfl

/-- The action of a linear isometry on the unit sphere. -/
def admSphereMap (L : E3 ≃ₗᵢ[ℝ] E3) (x : Metric.sphere (0 : E3) 1) : Metric.sphere (0 : E3) 1 :=
  ⟨L x, by simp⟩

theorem admSphereMap_continuous (L : E3 ≃ₗᵢ[ℝ] E3) : Continuous (admSphereMap L) := by
  unfold admSphereMap
  fun_prop

theorem admSphereMap_measurePreserving (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (admSphereMap L) ((volume : Measure E3).toSphere)
      ((volume : Measure E3).toSphere) := by
  refine ⟨(admSphereMap_continuous L).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (admSphereMap_continuous L).measurable hs,
    Measure.toSphere_apply' _ ((admSphereMap_continuous L).measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (admSphereMap L ⁻¹' s) : Set E3)
      = L ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set E3)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨a, ha, _, ⟨_, hy, rfl⟩, by simp [admSphereMap]⟩
    · rintro ⟨a, ha, _, ⟨y, hy, rfl⟩, hx⟩
      refine ⟨a, ha, _, ⟨admSphereMap L.symm y, ?_, rfl⟩, ?_⟩
      · have : admSphereMap L (admSphereMap L.symm y) = y := by
          ext1; simp [admSphereMap]
        simpa [this] using hy
      · apply L.injective
        rw [← hx]
        simp [admSphereMap]
  rw [hset]
  exact L.measurePreserving.measure_preimage_equiv (f := L.toMeasurableEquiv) _

theorem admSphere_integral_comp (L : E3 ≃ₗᵢ[ℝ] E3) {f : E3 → ℝ} {r : ℝ}
    (hf : Continuous fun ν : Metric.sphere (0 : E3) 1 => f (r • (ν : E3))) :
    ∫ ν : Metric.sphere (0 : E3) 1, f (r • L (ν : E3)) ∂((volume : Measure E3).toSphere)
      = ∫ ν : Metric.sphere (0 : E3) 1, f (r • (ν : E3)) ∂((volume : Measure E3).toSphere) := by
  have h := admSphereMap_measurePreserving L
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  rfl

theorem adm_continuous_integrable {f : Metric.sphere (0 : E3) 1 → ℝ} (hf : Continuous f) :
    Integrable f ((volume : Measure E3).toSphere) := by
  rw [← integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

theorem admSphere_continuous {f : E3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, ‖x‖ = r → ContinuousAt f x) :
    Continuous fun ν : Metric.sphere (0 : E3) 1 => f (r • (ν : E3)) := by
  rw [continuous_iff_continuousAt]
  intro ν
  have h1 : ContinuousAt (fun ν : Metric.sphere (0 : E3) 1 => r • (ν : E3)) ν := by fun_prop
  exact ContinuousAt.comp (f := fun ν : Metric.sphere (0 : E3) 1 => r • (ν : E3)) (g := f)
    (hf _ (by simp [norm_smul, abs_of_pos hr])) h1

theorem admRot_hasDerivAt {b c : Fin 3} (hbc : b ≠ c) (r t : ℝ) (x : E3) :
    HasDerivAt (fun t => r • admRot hbc t x)
      (r • ((-Real.sin t * x b - Real.cos t * x c) • bv b
        + (Real.cos t * x b - Real.sin t * x c) • bv c)) t := by
  simp only [admRot_apply]
  refine HasDerivAt.const_smul r ?_
  have h1 : HasDerivAt (fun t => (Real.cos t - 1) * x b - Real.sin t * x c)
      (-Real.sin t * x b - Real.cos t * x c) t :=
    (((Real.hasDerivAt_cos t).sub_const 1).mul_const _).sub ((Real.hasDerivAt_sin t).mul_const _)
  have h2 : HasDerivAt (fun t => Real.sin t * x b + (Real.cos t - 1) * x c)
      (Real.cos t * x b - Real.sin t * x c) t := by
    have := ((Real.hasDerivAt_sin t).mul_const (x b)).add
      (((Real.hasDerivAt_cos t).sub_const 1).mul_const (x c))
    exact this.congr_deriv (by ring)
  exact ((h1.smul_const (bv b)).const_add x).add (h2.smul_const (bv c))

/-- The generator of rotations in the `(b,c)`-plane integrates to zero over spheres. -/
theorem admSphere_rot_integral {f : E3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, ‖x‖ = r → ContDiffAt ℝ 1 f x) (b c : Fin 3) :
    ∫ ν : Metric.sphere (0 : E3) 1, ((ν : E3) b * pd univ c f (r • (ν : E3))
      - (ν : E3) c * pd univ b f (r • (ν : E3))) ∂((volume : Measure E3).toSphere) = 0 := by
  rcases eq_or_ne b c with rfl | hbc
  · simp
  have hnorm : ∀ (t : ℝ) (ν : Metric.sphere (0 : E3) 1), ‖r • admRot hbc t (ν : E3)‖ = r := by
    intro t ν
    simp [norm_smul, abs_of_pos hr]
  have hfc : Continuous fun ν : Metric.sphere (0 : E3) 1 => f (r • (ν : E3)) :=
    admSphere_continuous hr fun x hx => (hf x hx).continuousAt
  have hdf : ∀ x, ‖x‖ = r → ContinuousAt (fderiv ℝ f) x := fun x hx =>
    (hf x hx).continuousAt_fderiv one_ne_zero
  -- bound for the derivative on the sphere
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ Metric.sphere (0 : E3) r, ‖fderiv ℝ f x‖ ≤ K :=
    (isCompact_sphere (0 : E3) r).exists_bound_of_continuousOn
      fun x hx => (hdf x (by simpa using hx)).continuousWithinAt
  let μ : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  let F : ℝ → Metric.sphere (0 : E3) 1 → ℝ := fun t ν => f (r • admRot hbc t (ν : E3))
  let F' : ℝ → Metric.sphere (0 : E3) 1 → ℝ := fun t ν =>
    fderiv ℝ f (r • admRot hbc t (ν : E3))
      (r • ((-Real.sin t * (ν : E3) b - Real.cos t * (ν : E3) c) • bv b
        + (Real.cos t * (ν : E3) b - Real.sin t * (ν : E3) c) • bv c))
  have hFc : ∀ t, Continuous (F t) := fun t =>
    hfc.comp (admSphereMap_continuous (admRot hbc t))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (r • bv 0) (by simp [norm_smul, abs_of_pos hr]))
  have hco : ∀ (ν : Metric.sphere (0 : E3) 1) (i : Fin 3), |(ν : E3) i| ≤ 1 := by
    intro ν i
    have h := PiLp.norm_apply_le (ν : E3) i
    simpa using h
  have hbound : ∀ (ν : Metric.sphere (0 : E3) 1) (t : ℝ), ‖F' t ν‖ ≤ K * (r * 4) := by
    intro ν t
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul (hK _ (by simp [norm_smul, abs_of_pos hr])) ?_ (norm_nonneg _) hK0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have hs := Real.abs_sin_le_one t
    have hc := Real.abs_cos_le_one t
    have key : ∀ p q u v : ℝ, |p| ≤ 1 → |q| ≤ 1 → |u| ≤ 1 → |v| ≤ 1 → |p * u - q * v| ≤ 2 := by
      intro p q u v hp hq hu hv
      calc |p * u - q * v| ≤ |p * u| + |q * v| := abs_sub _ _
        _ ≤ 1 * 1 + 1 * 1 := by
          rw [abs_mul, abs_mul]
          gcongr
        _ = 2 := by norm_num
    calc _ ≤ ‖(-Real.sin t * (ν : E3) b - Real.cos t * (ν : E3) c) • bv b‖
          + ‖(Real.cos t * (ν : E3) b - Real.sin t * (ν : E3) c) • bv c‖ := norm_add_le _ _
      _ ≤ 2 + 2 := by
        rw [norm_smul, norm_smul]
        have hbv : ∀ i : Fin 3, ‖bv i‖ = 1 := fun i => by simp
        simp only [hbv, mul_one, Real.norm_eq_abs]
        exact add_le_add (key _ _ _ _ (by simpa using hs) hc (hco ν b) (hco ν c))
          (key _ _ _ _ hc hs (hco ν b) (hco ν c))
      _ = 4 := by norm_num
  have hF'c : Continuous (F' 0) := by
    have h1 : Continuous fun ν : Metric.sphere (0 : E3) 1 =>
        fderiv ℝ f (r • admRot hbc 0 (ν : E3)) := by
      rw [continuous_iff_continuousAt]
      intro ν
      have h1 : ContinuousAt (fun ν : Metric.sphere (0 : E3) 1 =>
        r • admRot hbc 0 (ν : E3)) ν := by fun_prop
      exact ContinuousAt.comp (f := fun ν : Metric.sphere (0 : E3) 1 => r • admRot hbc 0 (ν : E3))
        (g := fderiv ℝ f) (hdf _ (hnorm 0 ν)) h1
    refine h1.clm_apply ?_
    fun_prop
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := (0 : ℝ)) (s := univ) (bound := fun _ => K * (r * 4)) univ_mem
    (Eventually.of_forall fun t => (hFc t).aestronglyMeasurable)
    (adm_continuous_integrable (hFc 0)) hF'c.aestronglyMeasurable
    (Eventually.of_forall fun ν t _ => hbound ν t) (integrable_const _)
    (Eventually.of_forall fun ν t _ => by
      have h := (hf _ (hnorm t ν)).differentiableAt one_ne_zero
      exact h.hasFDerivAt.comp_hasDerivAt t (admRot_hasDerivAt hbc r t (ν : E3)))
  have hconst : (fun t => ∫ ν, F t ν ∂μ) = fun _ => ∫ ν : Metric.sphere (0 : E3) 1,
      f (r • (ν : E3)) ∂μ := by
    funext t
    exact admSphere_integral_comp (admRot hbc t) hfc
  have h0 : ∫ ν, F' 0 ν ∂μ = 0 := by
    have h2 := hd.2
    rw [hconst] at h2
    exact h2.unique (hasDerivAt_const _ _)
  have h1 : ∫ ν : Metric.sphere (0 : E3) 1, ((ν : E3) b * pd univ c f (r • (ν : E3))
      - (ν : E3) c * pd univ b f (r • (ν : E3))) ∂μ = r⁻¹ * ∫ ν, F' 0 ν ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ν => ?_)
    simp only [F', admRot_apply, pd, fderivWithin_univ, Real.sin_zero, Real.cos_zero]
    simp only [sub_self, zero_mul, zero_smul, add_zero, map_smul, map_add, smul_eq_mul, neg_zero,
      zero_sub, one_mul, sub_zero]
    field_simp
    ring
  rw [h0, mul_zero] at h1
  exact h1

end StaticUniqueness
