import StaticUniqueness.Conformal
import StaticUniqueness.AdmSphere
import StaticUniqueness.AdmLin

/-!
# Vanishing of the ADM mass when the Ricci tensor is `O(|x|⁻⁴)`
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- The ADM integrand `Uᵢ = ∂ⱼGᵢⱼ - ∂ᵢGⱼⱼ`. -/
def admU (G : MetricField) (i : Fin 3) (x : E3) : ℝ :=
  ∑ j, (admg1 G j i j x - admg1 G i j j x)

/-- The superpotential of the linearised Einstein tensor. -/
def admQ (G : MetricField) (k i j : Fin 3) (x : E3) : ℝ :=
  (admg1 G i j k x - admg1 G k i j x)
    + ((if j = k then (1 : ℝ) else 0) * admU G i x - (if i = j then (1 : ℝ) else 0) * admU G k x)

/-- The antisymmetric matrix `A_{ki} = xⱼ Q_{kij}`. -/
def admA (G : MetricField) (k i : Fin 3) (x : E3) : ℝ := ∑ j, x j * admQ G k i j x

/-- Twice the linearised Einstein tensor. -/
def admE (G : MetricField) (i j : Fin 3) (x : E3) : ℝ :=
  2 * admL G i j x - (if i = j then (1 : ℝ) else 0) * ∑ k, admL G k k x

section
variable {G : MetricField}

theorem admU_contDiffAt {x : E3} (hx : SmoothMetricAt G x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (admU G i) x :=
  ContDiffAt.sum fun _ _ => (adm_g1_contDiffAt hx _ _ _).sub (adm_g1_contDiffAt hx _ _ _)

theorem admQ_contDiffAt {x : E3} (hx : SmoothMetricAt G x) (k i j : Fin 3) :
    ContDiffAt ℝ ∞ (admQ G k i j) x :=
  ((adm_g1_contDiffAt hx _ _ _).sub (adm_g1_contDiffAt hx _ _ _)).add
    ((contDiffAt_const.mul (admU_contDiffAt hx _)).sub
      (contDiffAt_const.mul (admU_contDiffAt hx _)))

theorem adm_coord_contDiffAt {x : E3} (j : Fin 3) : ContDiffAt ℝ ∞ (fun y : E3 => y j) x :=
  (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contDiffAt

theorem admA_contDiffAt {x : E3} (hx : SmoothMetricAt G x) (k i : Fin 3) :
    ContDiffAt ℝ ∞ (admA G k i) x :=
  ContDiffAt.sum fun j _ => (adm_coord_contDiffAt j).mul (admQ_contDiffAt hx k i j)

theorem adm_pd_U {x : E3} (hx : SmoothMetricAt G x) (m i : Fin 3) :
    pd univ m (admU G i) x = ∑ j, (admg2 G m j i j x - admg2 G m i j j x) := by
  have h := adm_pd_sum (f := fun j y => admg1 G j i j y - admg1 G i j j y) (x := x) m
    fun l => (adm_g1_diff hx _ _ _).fun_sub (adm_g1_diff hx _ _ _)
  refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact adm_pd_sub m (adm_g1_diff hx _ _ _) (adm_g1_diff hx _ _ _)

theorem adm_pd_Q {x : E3} (hx : SmoothMetricAt G x) (m k i j : Fin 3) :
    pd univ m (admQ G k i j) x = (admg2 G m i j k x - admg2 G m k i j x)
      + ((if j = k then (1 : ℝ) else 0) * pd univ m (admU G i) x
        - (if i = j then (1 : ℝ) else 0) * pd univ m (admU G k) x) := by
  have hU : ∀ i, DifferentiableAt ℝ (admU G i) x := fun i =>
    (admU_contDiffAt hx i).differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fun y => admg1 G i j k y - admg1 G k i j y) x :=
    (adm_g1_diff hx _ _ _).fun_sub (adm_g1_diff hx _ _ _)
  have h2 : ∀ (c : ℝ) i, DifferentiableAt ℝ (fun y => c * admU G i y) x := fun c i =>
    (hU i).const_mul c
  unfold admQ
  rw [adm_pd_add m h1 ((h2 _ _).fun_sub (h2 _ _)), adm_pd_sub m (h2 _ _) (h2 _ _),
    adm_pd_const_mul m _ (hU _), adm_pd_const_mul m _ (hU _),
    adm_pd_sub m (adm_g1_diff hx _ _ _) (adm_g1_diff hx _ _ _)]
  rfl

theorem adm_pd_A {x : E3} (hx : SmoothMetricAt G x) (m k i : Fin 3) :
    pd univ m (admA G k i) x = admQ G k i m x + ∑ j, x j * pd univ m (admQ G k i j) x := by
  have hc : ∀ j, DifferentiableAt ℝ (fun y : E3 => y j) x := fun j =>
    (adm_coord_contDiffAt j).differentiableAt (by simp)
  have hQ : ∀ j, DifferentiableAt ℝ (admQ G k i j) x := fun j =>
    (admQ_contDiffAt hx k i j).differentiableAt (by simp)
  unfold admA
  rw [adm_pd_sum m fun l => (hc l).fun_mul (hQ l)]
  simp only [adm_pd_mul m (hc _) (hQ _), adm_pd_coord, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem adm_sum_Q (G : MetricField) (i : Fin 3) (x : E3) : ∑ k, admQ G k i k x = admU G i x := by
  have h : ∑ k, (admg1 G i k k x - admg1 G k i k x) = - admU G i x := by
    rw [admU, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [admQ, Finset.sum_add_distrib, h]
  simp only [Finset.sum_sub_distrib, ite_true, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem adm_sum_dU {x : E3} (hx : ∀ᶠ y in 𝓝 x, SmoothMetricAt G y) :
    ∑ k, pd univ k (admU G k) x = ∑ k, admL G k k x := by
  have hx0 := hx.self_of_nhds
  have hs : ∑ k, ∑ l, admg2 G l l k k x = ∑ k, ∑ l, admg2 G k k l l x := Finset.sum_comm
  have hc : ∀ k l, admg2 G k l k l x = admg2 G l k l k x := fun k l => by
    rw [adm_g2_comm hx0, adm_g2_symm hx]
  simp only [adm_pd_U hx0, admL, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hs, hc]
  ring

theorem adm_sum_dQ {x : E3} (hx : ∀ᶠ y in 𝓝 x, SmoothMetricAt G y) (i j : Fin 3) :
    ∑ k, pd univ k (admQ G k i j) x = admE G i j x := by
  have hx0 := hx.self_of_nhds
  have h1 : ∀ k, admg2 G k i j k x = admg2 G k i k j x := fun k => adm_g2_symm hx k i j k
  have h2 : ∀ k, admg2 G j k i k x = admg2 G k j k i x := fun k => by
    rw [adm_g2_comm hx0, adm_g2_symm hx]
  have h3 : ∑ k, (if i = j then (1 : ℝ) else 0) * pd univ k (admU G k) x
      = (if i = j then (1 : ℝ) else 0) * ∑ k, admL G k k x := by
    rw [← Finset.mul_sum, adm_sum_dU hx]
  simp only [adm_pd_Q hx0, Finset.sum_add_distrib, Finset.sum_sub_distrib, h3, admE]
  generalize (if i = j then (1 : ℝ) else 0) * ∑ k, admL G k k x = c
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    adm_pd_U hx0, admL, h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem admU_eq {x : E3} (hx : ∀ᶠ y in 𝓝 x, SmoothMetricAt G y) (i : Fin 3) :
    admU G i x = ∑ k, pd univ k (admA G k i) x - ∑ j, x j * admE G i j x := by
  have hx0 := hx.self_of_nhds
  simp only [adm_pd_A hx0, Finset.sum_add_distrib, adm_sum_Q, ← adm_sum_dQ hx, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j => x j * pd univ k (admQ G k i j) x)]
  ring

theorem admQ_antisymm {x : E3} (hx : SmoothMetricAt G x) (k i j : Fin 3) :
    admQ G k i j x = - admQ G i k j x := by
  unfold admQ
  rw [adm_g1_symm hx i j k, adm_g1_symm hx k j i]
  simp only [eq_comm (a := j)]
  ring

theorem admA_antisymm {x : E3} (hx : SmoothMetricAt G x) (k i : Fin 3) :
    admA G k i x = - admA G i k x := by
  unfold admA
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [admQ_antisymm hx]; ring

theorem adm_pd_A_antisymm {x : E3} (hx : ∀ᶠ y in 𝓝 x, SmoothMetricAt G y) (m k i : Fin 3) :
    pd univ m (admA G k i) x = - pd univ m (admA G i k) x := by
  have h : admA G k i =ᶠ[𝓝 x] fun y => (-1) * admA G i k y := by
    filter_upwards [hx] with y hy
    rw [admA_antisymm hy]; ring
  rw [adm_pd_congr m h, adm_pd_const_mul m _
    ((admA_contDiffAt hx.self_of_nhds i k).differentiableAt (by simp))]
  ring

/-- Pointwise form of the integration by parts. -/
theorem adm_integrand_eq {x : E3} (hx : ∀ᶠ y in 𝓝 x, SmoothMetricAt G y) (ν : Fin 3 → ℝ) :
    ∑ i, ∑ j, (pd univ j (fun y => G y i j) x - pd univ i (fun y => G y j j) x) * ν i
      = (1 / 2) * ∑ i, ∑ k, (ν i * pd univ k (admA G k i) x - ν k * pd univ i (admA G k i) x)
        - ∑ i, ∑ j, ν i * (x j * admE G i j x) := by
  have h1 : ∀ i, ∑ j, (pd univ j (fun y => G y i j) x - pd univ i (fun y => G y j j) x) * ν i
      = ν i * admU G i x := fun i => by
    rw [← Finset.sum_mul, mul_comm]; rfl
  have h2 : ∑ i, ∑ k, ν k * pd univ i (admA G k i) x
      = - ∑ i, ∑ k, ν i * pd univ k (admA G k i) x := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [adm_pd_A_antisymm hx k i k]; ring
  simp only [h1, admU_eq hx, mul_sub, Finset.sum_sub_distrib, h2, Finset.mul_sum]
  simp only [← Finset.mul_sum]
  ring

end

theorem hasADMMass_zero_of_ricci_decay {G : MetricField} {R : ℝ}
    (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (hRic : ∃ C R' : ℝ, ∀ x, R' < ‖x‖ → ∀ i j, |ricci univ G i j x| ≤ C / ‖x‖ ^ 4) :
    HasADMMass G 0 := by
  have hG' : ∀ x, R < ‖x‖ → ∀ᶠ y in 𝓝 x, SmoothMetricAt G y := fun x hx =>
    ((isOpen_lt continuous_const continuous_norm).eventually_mem hx).mono hG
  obtain ⟨C₀, R₀, hR₀⟩ := hRic
  have hL : ∀ i j, AdmO 4 (admL G i j) := fun i j =>
    adm_L (adm_eventually hG) (adm_eventually hG') hAF i j
      (admO_iff.2 ⟨C₀, R₀, fun x hx => hR₀ x hx i j⟩)
  have hE : ∀ i j, AdmO 4 (admE G i j) := fun i j =>
    ((hL i j).const_mul 2).sub ((AdmO.sum fun k => hL k k).const_mul _)
  have hS : AdmO 4 (fun x => ∑ i, ∑ j, |admE G i j x|) :=
    AdmO.sum fun i => AdmO.sum fun j => (hE i j).abs_left
  obtain ⟨C, R₁, hC⟩ := admO_iff.1 hS
  let μ : Measure (Metric.sphere (0 : E3) 1) := (volume : Measure E3).toSphere
  have key : ∀ r : ℝ, max (max R R₁) 0 < r →
      ‖admFlux G r‖ ≤ (1 / (16 * Real.pi) * (C * μ.real univ)) * r⁻¹ := by
    intro r hr
    obtain ⟨⟨hrR, hrR₁⟩, hr0⟩ : (R < r ∧ R₁ < r) ∧ 0 < r := by simpa using hr
    have hn : ∀ ν : Metric.sphere (0 : E3) 1, ‖r • (ν : E3)‖ = r := fun ν => by
      simp [norm_smul, abs_of_pos hr0]
    have hsm : ∀ x : E3, ‖x‖ = r → SmoothMetricAt G x := fun x hx => hG x (hx ▸ hrR)
    let P : Metric.sphere (0 : E3) 1 → ℝ := fun ν =>
      ∑ i, ∑ k, ((ν : E3) i * pd univ k (admA G k i) (r • (ν : E3))
        - (ν : E3) k * pd univ i (admA G k i) (r • (ν : E3)))
    let W : Metric.sphere (0 : E3) 1 → ℝ := fun ν =>
      ∑ i, ∑ j, (ν : E3) i * ((r • (ν : E3)) j * admE G i j (r • (ν : E3)))
    have hcA : ∀ m k i, Continuous fun ν : Metric.sphere (0 : E3) 1 =>
        pd univ m (admA G k i) (r • (ν : E3)) := fun m k i =>
      admSphere_continuous hr0 fun x hx =>
        (adm_pd_contDiffAt m (admA_contDiffAt (hsm x hx) k i)).continuousAt
    have hcP : ∀ i k, Continuous fun ν : Metric.sphere (0 : E3) 1 =>
        ((ν : E3) i * pd univ k (admA G k i) (r • (ν : E3))
          - (ν : E3) k * pd univ i (admA G k i) (r • (ν : E3))) := fun i k => by
      have h1 := hcA k k i
      have h2 := hcA i k i
      fun_prop
    have hP : ∫ ν, P ν ∂μ = 0 := by
      simp only [P]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        adm_continuous_integrable (hcP i k)]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun k _ => adm_continuous_integrable (hcP i k)]
      refine Finset.sum_eq_zero fun k _ => ?_
      exact admSphere_rot_integral hr0
        (fun x hx => (admA_contDiffAt (hsm x hx) k i).of_le (by simp)) i k
    have hPi : Integrable P μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
        adm_continuous_integrable (hcP i k)
    have hcE : ∀ i j, Continuous fun ν : Metric.sphere (0 : E3) 1 =>
        admE G i j (r • (ν : E3)) := fun i j =>
      admSphere_continuous hr0 fun x hx => by
        have h2 : ∀ m k i j, ContinuousAt (admg2 G m k i j) x := fun m k i j =>
          (adm_g2_contDiffAt (hsm x hx) m k i j).continuousAt
        have hLc : ∀ i j, ContinuousAt (admL G i j) x := fun i j => by
          unfold admL
          fun_prop
        unfold admE
        fun_prop
    have hWc : Continuous W := by
      simp only [W]
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have := hcE i j
      fun_prop
    have hWi : Integrable W μ := adm_continuous_integrable hWc
    have hflux : admFlux G r = (1 / (16 * Real.pi)) * -((∫ ν, W ν ∂μ) * r ^ 2) := by
      unfold admFlux
      congr 1
      have h1 : ∀ ν : Metric.sphere (0 : E3) 1,
          (∑ i, ∑ j, (pd univ j (fun y => G y i j) (r • (ν : E3))
            - pd univ i (fun y => G y j j) (r • (ν : E3))) * (ν : E3) i) * r ^ 2
          = ((1 / 2) * P ν - W ν) * r ^ 2 := fun ν => by
        rw [adm_integrand_eq (hG' _ (by rw [hn]; exact hrR)) (fun i => (ν : E3) i)]
      simp only [h1]
      rw [integral_mul_const, integral_sub (hPi.const_mul _) hWi, integral_const_mul]
      change ((1 / 2) * (∫ ν, P ν ∂μ) - ∫ ν, W ν ∂μ) * r ^ 2 = _
      rw [hP]; ring
    have hco : ∀ (ν : Metric.sphere (0 : E3) 1) (i : Fin 3), |(ν : E3) i| ≤ 1 := by
      intro ν i
      have h := PiLp.norm_apply_le (ν : E3) i
      simpa using h
    have hWb : ∀ ν, ‖W ν‖ ≤ C / r ^ 3 := fun ν => by
      have h1 : |(∑ i, ∑ j, |admE G i j (r • (ν : E3))|)| ≤ C / r ^ 4 := by
        have := hC (r • (ν : E3)) (by rw [hn]; exact hrR₁)
        rwa [hn] at this
      calc ‖W ν‖ ≤ ∑ i, ∑ j, r * |admE G i j (r • (ν : E3))| := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, PiLp.smul_apply, smul_eq_mul, abs_mul,
              abs_of_pos hr0]
            calc _ ≤ 1 * (r * 1 * |admE G i j (r • (ν : E3))|) := by
                  gcongr
                  · exact hco ν i
                  · exact hco ν j
              _ = _ := by ring
        _ = r * ∑ i, ∑ j, |admE G i j (r • (ν : E3))| := by simp only [Finset.mul_sum]
        _ ≤ r * (C / r ^ 4) := by
            gcongr
            exact (le_abs_self _).trans h1
        _ = C / r ^ 3 := by field_simp
    have hI : ‖∫ ν, W ν ∂μ‖ ≤ C / r ^ 3 * μ.real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hWb)
    rw [hflux, norm_mul, norm_neg, norm_mul, Real.norm_eq_abs (1 / (16 * Real.pi)),
      abs_of_pos (by positivity), Real.norm_eq_abs (r ^ 2), abs_of_pos (by positivity)]
    calc _ ≤ 1 / (16 * Real.pi) * (C / r ^ 3 * μ.real univ * r ^ 2) := by gcongr
      _ = _ := by field_simp
  unfold HasADMMass
  refine squeeze_zero_norm' (Filter.eventually_atTop.2 ⟨max (max R R₁) 0 + 1, fun r hr =>
    key r (by linarith)⟩) ?_
  simpa using tendsto_inv_atTop_zero.const_mul (1 / (16 * Real.pi) * (C * μ.real univ))

end StaticUniqueness
