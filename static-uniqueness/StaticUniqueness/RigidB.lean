import StaticUniqueness.RigidA

/-! Asymptotics of `|∇V|²/(1-V²)⁴` for `Rigid.lean`. -/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem rigid_norm_ray {r : ℝ} (hr : 0 < r) : ‖r • bv 0‖ = r := by
  rw [norm_smul, bv, PiLp.norm_single]
  simp [abs_of_pos hr]

/-- A quantity which is `O(r⁻¹)` tends to zero. -/
theorem rigid_tendsto_zero {g : ℝ → ℝ} {C : ℝ} (h : ∀ᶠ r in atTop, |g r| ≤ C / r) :
    Tendsto g atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id (a := C))
  filter_upwards [h] with r hr using by simpa using hr

theorem rigid_tendsto_inv {G : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ i j, Tendsto (fun r => G r i j) atTop (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)))
    (i j : Fin 3) :
    Tendsto (fun r => (G r)⁻¹ i j) atTop (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) := by
  have hG : Tendsto G atTop (𝓝 1) := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have hc : ContinuousAt (fun A : Matrix (Fin 3) (Fin 3) ℝ => (A.det)⁻¹ * A.adjugate i j) 1 := by
    refine ContinuousAt.mul (ContinuousAt.inv₀ (Continuous.matrix_det continuous_id).continuousAt
      (by simp)) ?_
    exact ((Continuous.matrix_adjugate continuous_id).matrix_elem i j).continuousAt
  have h2 := hc.tendsto.comp hG
  simp only [Matrix.det_one, inv_one, Matrix.adjugate_one, one_mul] at h2
  refine h2.congr fun r => ?_
  simp [Matrix.inv_def, Ring.inverse_eq_inv']

theorem rigid_ray_metric {G : MetricField} (hG : AsymptoticTo 1 G) (i j : Fin 3) :
    Tendsto (fun r : ℝ => G (r • bv 0) i j) atTop (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) := by
  obtain ⟨C, R, h⟩ := hG i j
  have h0 : Tendsto (fun r : ℝ => G (r • bv 0) i j - 1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) atTop
      (𝓝 0) := by
    refine rigid_tendsto_zero (C := C) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop R] with r hr hR
    have := (h (r • bv 0) (by rwa [rigid_norm_ray hr])).1
    rwa [rigid_norm_ray hr, pow_one] at this
  simpa using h0.add_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)

theorem rigid_pd_schw {x : E3} (hx : x ≠ 0) (m : ℝ) (i : Fin 3) :
    pd univ i (fun y : E3 => 1 - m / ‖y‖) x = m / ‖x‖ ^ 3 * x i := by
  have h := (rigid_hasFDerivAt_div_norm hx m).const_sub 1
  simp only [sub_zero] at h
  rw [rigid_pd_of_hasFDerivAt h i]
  simp [bv, EuclideanSpace.inner_single_right]
  ring

theorem rigid_pd_split {f : E3 → ℝ} {x : E3} (hx : x ≠ 0) (hf : DifferentiableAt ℝ f x) (m : ℝ)
    (i : Fin 3) : pd univ i f x = m / ‖x‖ ^ 3 * x i
      + pd univ i (fun y => f y - (1 - m / ‖y‖)) x := by
  have h := (rigid_hasFDerivAt_div_norm hx m).const_sub 1
  simp only [sub_zero] at h
  have h2 := hf.hasFDerivAt.fun_sub h
  rw [← rigid_pd_schw hx, rigid_pd_of_hasFDerivAt h2 i, rigid_pd_of_hasFDerivAt h i,
    rigid_pd_of_hasFDerivAt hf.hasFDerivAt i]
  simp

theorem rigid_ray_pd {f : E3 → ℝ} {m R₀ : ℝ} (hf : ∀ x, R₀ < ‖x‖ → DifferentiableAt ℝ f x)
    (hd : DecayO2 2 (fun x => f x - (1 - m / ‖x‖))) (i : Fin 3) :
    Tendsto (fun r : ℝ => r ^ 2 * pd univ i f (r • bv 0)) atTop (𝓝 (m * bv 0 i)) := by
  obtain ⟨C, R, h⟩ := hd
  have h0 : Tendsto (fun r : ℝ => r ^ 2 * pd univ i f (r • bv 0) - m * bv 0 i) atTop (𝓝 0) := by
    refine rigid_tendsto_zero (C := C) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop R, eventually_gt_atTop R₀]
      with r hr hR hR0
    have hn := rigid_norm_ray hr
    have h1 := (h (r • bv 0) (by rwa [hn])).2.1 i
    have hne : r • bv 0 ≠ 0 := norm_pos_iff.mp (by rwa [hn])
    rw [rigid_pd_split hne (hf _ (by rwa [hn])) m i, hn]
    rw [hn] at h1
    set t := pd univ i (fun y => f y - (1 - m / ‖y‖)) (r • bv 0)
    have h2 : r ^ 2 * (m / r ^ 3 * (r • bv 0) i + t) - m * bv 0 i = r ^ 2 * t := by
      rw [PiLp.smul_apply, smul_eq_mul]
      field_simp; ring
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)]
    calc r ^ 2 * |t| ≤ r ^ 2 * (C / r ^ (2 + 1)) := by gcongr
      _ = C / r := by field_simp; ring
  simpa using h0.add_const (m * bv 0 i)

theorem rigid_ray_val {f : E3 → ℝ} {m : ℝ}
    (hd : DecayO2 2 (fun x => f x - (1 - m / ‖x‖))) :
    Tendsto (fun r : ℝ => r * (1 - f (r • bv 0))) atTop (𝓝 m) := by
  obtain ⟨C, R, h⟩ := hd
  have h0 : Tendsto (fun r : ℝ => r * (1 - f (r • bv 0)) - m) atTop (𝓝 0) := by
    refine rigid_tendsto_zero (C := C) ?_
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop R] with r hr hR
    have hn := rigid_norm_ray hr
    have h1 : |f (r • bv 0) - (1 - m / ‖r • bv 0‖)| ≤ C / ‖r • bv 0‖ ^ 2 :=
      (h (r • bv 0) (by rwa [hn])).1
    rw [hn] at h1
    have h2 : r * (1 - f (r • bv 0)) - m = -(r * (f (r • bv 0) - (1 - m / r))) := by
      field_simp; ring
    rw [h2, abs_neg, abs_mul, abs_of_pos hr]
    calc r * |f (r • bv 0) - (1 - m / r)| ≤ r * (C / r ^ 2) := by gcongr
      _ = C / r := by field_simp
  simpa using h0.add_const m

theorem rigid_ray_gradSq {G : MetricField} {f : E3 → ℝ} {m R₀ : ℝ} (hG : AsymptoticTo 1 G)
    (hf : ∀ x, R₀ < ‖x‖ → DifferentiableAt ℝ f x)
    (hd : DecayO2 2 (fun x => f x - (1 - m / ‖x‖))) :
    Tendsto (fun r : ℝ => r ^ 4 * gradSq univ G f (r • bv 0)) atTop (𝓝 (m ^ 2)) := by
  have h1 := fun i j => rigid_tendsto_inv (G := fun r : ℝ => G (r • bv 0)) (rigid_ray_metric hG) i j
  have h2 := fun i => rigid_ray_pd hf hd i
  have h3 : Tendsto (fun r : ℝ => ∑ i, ∑ j, (G (r • bv 0))⁻¹ i j
      * (r ^ 2 * pd univ i f (r • bv 0)) * (r ^ 2 * pd univ j f (r • bv 0))) atTop
      (𝓝 (∑ i, ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (m * bv 0 i) * (m * bv 0 j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((h1 i j).mul (h2 i)).mul (h2 j)
  have h4 : ∑ i, ∑ j, (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (m * bv 0 i) * (m * bv 0 j) = m ^ 2 := by
    simp [Matrix.one_apply, bv]
    ring
  rw [h4] at h3
  refine h3.congr fun r => ?_
  unfold gradSq
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem rigid_ray_Q {G : MetricField} {f : E3 → ℝ} {m R₀ : ℝ} (hm : 0 < m) (hG : AsymptoticTo 1 G)
    (hf : ∀ x, R₀ < ‖x‖ → DifferentiableAt ℝ f x)
    (hd : DecayO2 2 (fun x => f x - (1 - m / ‖x‖))) :
    Tendsto (fun r : ℝ => gradSq univ G f (r • bv 0) / (1 - f (r • bv 0) ^ 2) ^ 4) atTop
      (𝓝 (1 / (16 * m ^ 2))) := by
  have h1 := rigid_ray_gradSq hG hf hd
  have h2 := rigid_ray_val hd
  have h3 : Tendsto (fun r : ℝ => 2 - r⁻¹ * (r * (1 - f (r • bv 0)))) atTop (𝓝 (2 - 0 * m)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.mul h2)
  have h4 := h1.div ((h2.mul h3).pow 4) (by simp; positivity)
  have h5 : m ^ 2 / (m * (2 - 0 * m)) ^ 4 = 1 / (16 * m ^ 2) := by
    field_simp; norm_num
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  set t := f (r • bv 0)
  set g := gradSq univ G f (r • bv 0)
  have h6 : r * (1 - t) * (2 - r⁻¹ * (r * (1 - t))) = r * (1 - t ^ 2) := by
    field_simp; ring
  rw [Pi.div_apply, h6, mul_pow, mul_div_mul_left _ _ (by positivity)]

end StaticUniqueness
