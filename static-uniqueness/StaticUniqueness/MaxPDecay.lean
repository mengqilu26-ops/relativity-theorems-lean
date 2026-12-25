import StaticUniqueness.MaxPExt

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- Uniform constants for the asymptotics of the metric. -/
theorem maxp_AF {G : MetricField} (hAF : AsymptoticTo 1 G) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ x : E3, R < ‖x‖ → ∀ i j,
      |G x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C * ‖x‖⁻¹ ∧
      ∀ k, |pd univ k (fun y => G y i j) x| ≤ C * ‖x‖⁻¹ ^ 2 := by
  unfold AsymptoticTo DecayO2 at hAF
  choose C R h using hAF
  have hle : ∀ (f : Fin 3 → Fin 3 → ℝ) i j, f i j ≤ ∑ i, ∑ j, |f i j| := fun f i j => by
    refine (le_abs_self _).trans ?_
    refine (Finset.single_le_sum (f := fun j => |f i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans ?_
    exact Finset.single_le_sum (f := fun i => ∑ j, |f i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨∑ i, ∑ j, |C i j|, ∑ i, ∑ j, |R i j|,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x hx i j => ?_⟩
  obtain ⟨h1, h2, -⟩ := h i j x (lt_of_le_of_lt (hle R i j) hx)
  have ht : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
  constructor
  · rw [one_mul, pow_one, div_eq_mul_inv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hle C i j) ht)
  · intro k
    have h3 := h2 k
    have e : pd univ k (fun y => G y i j - 1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) x
        = pd univ k (fun y => G y i j) x := by
      rw [maxp_pd_eq, maxp_pd_eq, fderiv_sub_const]
    rw [e, div_eq_mul_inv, ← inv_pow] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (hle C i j) (pow_nonneg ht 2))

theorem maxp_christoffel_le {G : MetricField} {x : E3} {d : ℝ}
    (hH : ∀ i j, |(G x)⁻¹ i j| ≤ 4) (hd : ∀ i j k, |pd univ k (fun y => G y i j) x| ≤ d)
    (k i j : Fin 3) : |christoffel univ G k i j x| ≤ 18 * d := by
  have h1 : ∀ l, |(G x)⁻¹ k l * (pd univ i (fun y => G y l j) x + pd univ j (fun y => G y l i) x
      - pd univ l (fun y => G y i j) x)| ≤ 4 * (3 * d) := fun l => by
    rw [abs_mul]
    refine mul_le_mul (hH k l) ?_ (abs_nonneg _) (by norm_num)
    have a1 := abs_le.mp (hd l j i)
    have a2 := abs_le.mp (hd l i j)
    have a3 := abs_le.mp (hd i j l)
    exact abs_le.mpr ⟨by linarith [a1.1, a2.1, a3.2], by linarith [a1.2, a2.2, a3.1]⟩
  have h2 := (Finset.abs_sum_le_sum_abs (fun l => (G x)⁻¹ k l * (pd univ i (fun y => G y l j) x
    + pd univ j (fun y => G y l i) x - pd univ l (fun y => G y i j) x)) Finset.univ).trans
    (Finset.sum_le_sum fun l _ => h1 l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  unfold christoffel
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  push_cast at h2
  linarith

theorem maxp_beta_le {H : Matrix (Fin 3) (Fin 3) ℝ} {g : Fin 3 → Fin 3 → ℝ} {d : ℝ}
    (hH : ∀ i j, |H i j| ≤ 4) (hg : ∀ i j, |g i j| ≤ 18 * d) :
    |-∑ i, ∑ j, H i j * g i j| ≤ 648 * d := by
  rw [abs_neg]
  have h1 : ∀ i j, |H i j * g i j| ≤ 72 * d := fun i j => by
    rw [abs_mul]
    refine (mul_le_mul (hH i j) (hg i j) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h2 : ∀ i, |∑ j, H i j * g i j| ≤ 3 * (72 * d) := fun i =>
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => h1 i j).trans_eq (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_)
  simp
  ring

/-- Final arithmetic for the barrier. -/
theorem maxp_arith {C K t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (hK : K = 2592 * C + 1)
    (h : t * (5508 * C) ≤ 1) :
    0 < 2 * K * t ^ 4 - 9 * ((18 * (C * t)) * (4 * t ^ 3 + 10 * K * t ^ 4))
      - 3 * ((648 * (C * t ^ 2)) * (t ^ 2 + 2 * K * t ^ 3)) := by
  have hK0 : 0 < K := by rw [hK]; positivity
  have e : 2 * K * t ^ 4 - 9 * ((18 * (C * t)) * (4 * t ^ 3 + 10 * K * t ^ 4))
      - 3 * ((648 * (C * t ^ 2)) * (t ^ 2 + 2 * K * t ^ 3))
      = t ^ 4 * (2 * K - 2592 * C - K * (t * (5508 * C))) := by ring
  rw [e]
  have h1 : K * (t * (5508 * C)) ≤ K * 1 := mul_le_mul_of_nonneg_left h hK0.le
  exact mul_pos (pow_pos ht 4) (by linarith)

/-- The barrier is a strict subsolution near infinity. -/
theorem maxp_barrier {G : MetricField} {R : ℝ} (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x)
    (hAF : AsymptoticTo 1 G) :
    ∃ K R₁ : ℝ, 0 < K ∧ 0 < R₁ ∧ R < R₁ ∧
      ∀ x, R₁ ≤ ‖x‖ → 0 < laplacian univ G (maxpP K) x := by
  obtain ⟨C, R₀, hC, h⟩ := maxp_AF hAF
  refine ⟨2592 * C + 1, |R| + |R₀| + 5508 * C + 1, by positivity, by positivity, ?_, ?_⟩
  · linarith [le_abs_self R, abs_nonneg R₀]
  intro x hx
  set K := 2592 * C + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hR := le_abs_self R
  have hR0 := le_abs_self R₀
  have hRn := abs_nonneg R
  have hR0n := abs_nonneg R₀
  have hxpos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hx1 : R < ‖x‖ := by linarith
  have hx2 : R₀ < ‖x‖ := by linarith
  have ht : 0 < ‖x‖⁻¹ := inv_pos.mpr hxpos
  have htC : ‖x‖⁻¹ * (5508 * C) ≤ 1 := by
    rw [inv_mul_eq_div, div_le_one hxpos]; linarith
  have hCt : 0 ≤ C * ‖x‖⁻¹ := mul_nonneg hC ht.le
  have hCt6 : 6 * (C * ‖x‖⁻¹) ≤ 1 := by nlinarith
  obtain ⟨hpd, hdet, -⟩ := maxp_metric_facts (hG x hx1)
  have hH := maxp_inv_close hdet hCt hCt6 (fun i j => (h x hx2 i j).1)
  have hH4 : ∀ i j, |(G x)⁻¹ i j| ≤ 4 := fun i j => by
    have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have h2 := abs_add_le ((G x)⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    rw [sub_add_cancel] at h2
    linarith [hH i j]
  have hΓ := maxp_christoffel_le hH4 (fun i j k => (h x hx2 i j).2 k)
  have hβ : ∀ k, |-∑ i, ∑ j, (G x)⁻¹ i j * christoffel univ G k i j x|
      ≤ 648 * (C * ‖x‖⁻¹ ^ 2) := fun k => maxp_beta_le hH4 (fun i j => hΓ k i j)
  have hmain := maxp_alg (G x)⁻¹ (Matrix.of fun i j => pd univ i (pd univ j (maxpP K)) x)
    (fun k => -∑ i, ∑ j, (G x)⁻¹ i j * christoffel univ G k i j x)
    (fun k => pd univ k (maxpP K) x) hH (fun i j => maxp_P_pd2_le hK0 hx0 i j) hβ
    (fun k => maxp_P_pd_le hK0 hx0 k)
  simp only [Matrix.of_apply] at hmain
  rw [maxp_P_trace K hx0] at hmain
  rw [maxp_laplacian_eq]
  exact lt_of_lt_of_le (maxp_arith hC ht hK htC) hmain

theorem maxp_P_tendsto (K : ℝ) : Tendsto (maxpP K) (cocompact E3) (𝓝 0) := by
  have h1 : Tendsto (fun x : E3 => ‖x‖⁻¹) (cocompact E3) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := E3))
  have h2 := h1.add ((h1.pow 2).const_mul K)
  have e : (0 : ℝ) + K * 0 ^ 2 = 0 := by simp
  rw [e] at h2
  exact h2

theorem maxp_exterior {G : MetricField} {v : E3 → ℝ} {R : ℝ}
    (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (hv : ∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ v x) (hL : ∀ x, R < ‖x‖ → laplacian univ G v x = 0)
    (hpos : ∀ x, R < ‖x‖ → 0 < v x) (hlim : Tendsto v (cocompact E3) (𝓝 0)) :
    ∃ c R' : ℝ, 0 < c ∧ ∀ x, R' < ‖x‖ → c / ‖x‖ ≤ v x := by
  obtain ⟨K, R₁, hK, hR₁, hRR, hsub⟩ := maxp_barrier hG hAF
  have hvc : ∀ x, R₁ ≤ ‖x‖ → ContinuousAt v x := fun x hx =>
    (hv x (hRR.trans_le hx)).continuousAt
  have hne0 : ∀ x : E3, R₁ ≤ ‖x‖ → x ≠ 0 := fun x hx => norm_pos_iff.mp (hR₁.trans_le hx)
  -- lower bound on the inner sphere
  obtain ⟨m, hm, hmv⟩ := maxp_lower (isCompact_sphere (0 : E3) R₁) (q := v)
    (fun x hx => (hvc x (mem_sphere_zero_iff_norm.mp hx).ge).continuousWithinAt)
    (fun x hx => hpos x (hRR.trans_le (mem_sphere_zero_iff_norm.mp hx).ge))
  set s₀ := R₁⁻¹ + K * R₁⁻¹ ^ 2 with hs₀
  have hs0 : 0 < s₀ := by positivity
  set c := m / s₀ with hc
  have hc0 : 0 < c := div_pos hm hs0
  let h : E3 → ℝ := fun x => c * maxpP K x + (-1) * v x
  have hsph : ∀ x, ‖x‖ = R₁ → h x ≤ 0 := fun x hx => by
    have h1 := hmv x (mem_sphere_zero_iff_norm.mpr hx)
    have h2 : maxpP K x = s₀ := by rw [maxpP, hx]
    have h3 : c * s₀ = m := by rw [hc]; field_simp
    simp only [h, h2, h3]
    linarith
  have hhc2 : ∀ x, R₁ ≤ ‖x‖ → ContDiffAt ℝ 2 h x := fun x hx =>
    (contDiffAt_const.mul (maxp_P_contDiffAt K (hne0 x hx))).add
      (contDiffAt_const.mul ((hv x (hRR.trans_le hx)).of_le maxp_two_le))
  have hhlim : Tendsto h (cocompact E3) (𝓝 0) := by
    have h1 := ((maxp_P_tendsto K).const_mul c).add (hlim.const_mul (-1))
    have e : c * 0 + (-1) * 0 = (0 : ℝ) := by simp
    rw [e] at h1
    exact h1
  have hle : ∀ x, R₁ < ‖x‖ → h x ≤ 0 := by
    intro x₂ hx₂
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, hTsub⟩ := mem_cocompact.mp (hhlim.eventually (gt_mem_nhds hcon))
    have hTs : ∀ z, z ∉ T → h z < h x₂ := fun z hz => hTsub hz
    have hcl : IsClosed {x : E3 | R₁ ≤ ‖x‖} := isClosed_le continuous_const continuous_norm
    have hx₂T : x₂ ∈ T := by_contra fun hn => lt_irrefl _ (hTs x₂ hn)
    obtain ⟨p, hp, hpmax⟩ := (hT.inter_right hcl).exists_isMaxOn
      ⟨x₂, hx₂T, hx₂.le⟩
      (fun x hx => (hhc2 x hx.2).continuousAt.continuousWithinAt)
    have hp2 : h x₂ ≤ h p := hpmax ⟨hx₂T, hx₂.le⟩
    have hp1 : R₁ ≤ ‖p‖ := hp.2
    have hp3 : R₁ < ‖p‖ := lt_of_le_of_ne hp1 fun he => by
      linarith [hsph p he.symm]
    have hloc : IsLocalMax h p := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hp3] with z hz
      by_cases hzT : z ∈ T
      · exact hpmax ⟨hzT, le_of_lt hz⟩
      · exact (hTs z hzT).le.trans hp2
    have hRp := hRR.trans_le hp1
    have hbasic := maxp_basic (maxp_metric_facts (hG p hRp)).1.inv
      (fun k => -∑ i, ∑ j, (G p)⁻¹ i j * christoffel univ G k i j p) (hhc2 p hp1) hloc
    have hlin := maxp_L_lin (maxp_P_contDiffAt K (hne0 p hp1)) ((hv p hRp).of_le maxp_two_le)
      (G p)⁻¹ (fun k => -∑ i, ∑ j, (G p)⁻¹ i j * christoffel univ G k i j p) c (-1)
    have hv0 := hL p hRp
    rw [maxp_laplacian_eq] at hv0
    rw [← maxp_laplacian_eq G (maxpP K), hv0] at hlin
    have h9 := mul_pos hc0 (hsub p hp1)
    have h10 : maxpL (G p)⁻¹ (fun k => -∑ i, ∑ j, (G p)⁻¹ i j * christoffel univ G k i j p) h p
        = c * laplacian univ G (maxpP K) p + -1 * 0 := hlin
    linarith
  refine ⟨c, R₁, hc0, fun x hx => ?_⟩
  have h1 := hle x hx
  have h2 : 0 ≤ c * (K * ‖x‖⁻¹ ^ 2) := by positivity
  simp only [h, maxpP] at h1
  rw [div_eq_mul_inv]
  linarith

end StaticUniqueness
