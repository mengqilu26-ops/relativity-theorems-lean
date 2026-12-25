import EulerShock.ShockDefs

/-! # The plane simple wave forms a shock -/

open MeasureTheory Set Filter Topology ContDiff

namespace RelEuler

theorem shockPlane_mu_pos {d t : ℝ} (hd : -16 ≤ d) (ht : t ∈ Ico (0 : ℝ) (1 / 16)) :
    0 < 1 + t * d := by
  have h1 := mul_le_mul_of_nonneg_left hd ht.1
  have h2 := ht.2
  linarith

theorem shockPlane_hasDerivAt {L : ℝ → ℝ} (hL : ContDiff ℝ 1 L) (t ξ : ℝ) :
    HasDerivAt (fun ξ => ξ + t * L ξ) (1 + t * deriv L ξ) ξ :=
  (hasDerivAt_id ξ).add (((hL.differentiable (by norm_num)) ξ).hasDerivAt.const_mul t)

theorem shockPlane_strictMono {L : ℝ → ℝ} (hL : ContDiff ℝ 1 L) (hd : ∀ ξ, -16 ≤ deriv L ξ)
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 16)) : StrictMono (fun ξ => ξ + t * L ξ) := by
  apply strictMono_of_deriv_pos
  intro ξ
  rw [(shockPlane_hasDerivAt hL t ξ).deriv]
  exact shockPlane_mu_pos (hd ξ) ht

/-- At the singular time the map `ξ ↦ ξ + Λ(ξ)/16` is still injective at `0`. -/
theorem shockPlane_strict_at {L : ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    (hd : ∀ ξ, ξ ≠ 0 → -16 < deriv L ξ) {e : ℝ} (he : 0 < e) :
    1 / 16 * L 0 < e + 1 / 16 * L e ∧ -e + 1 / 16 * L (-e) < 1 / 16 * L 0 := by
  have hc : Continuous (fun ξ => ξ + 1 / 16 * L ξ) :=
    continuous_id.add (continuous_const.mul hL.continuous)
  have h1 : StrictMonoOn (fun ξ => ξ + 1 / 16 * L ξ) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn
    intro ξ hξ
    rw [interior_Ici] at hξ
    rw [(shockPlane_hasDerivAt hL _ ξ).deriv]
    have := hd ξ (ne_of_gt hξ)
    linarith
  have h2 : StrictMonoOn (fun ξ => ξ + 1 / 16 * L ξ) (Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic 0) hc.continuousOn
    intro ξ hξ
    rw [interior_Iic] at hξ
    rw [(shockPlane_hasDerivAt hL _ ξ).deriv]
    have := hd ξ (ne_of_lt hξ)
    linarith
  have h3 := h1 (mem_Ici.2 le_rfl) (mem_Ici.2 he.le) he
  have h4 := h2 (mem_Iic.2 (by linarith : -e ≤ 0)) (mem_Iic.2 le_rfl) (by linarith : -e < 0)
  simp only [zero_add] at h3 h4
  exact ⟨h3, h4⟩

/-- The label of the characteristics is continuous at the singular point. -/
theorem shockPlane_label_tendsto {L : ℝ → ℝ} (hL : ContDiff ℝ 1 L)
    (h16 : ∀ ξ, -16 ≤ deriv L ξ) (hd : ∀ ξ, ξ ≠ 0 → -16 < deriv L ξ) {w : ℝ × E3 → ℝ}
    (hw : ∀ t ∈ Ico (0 : ℝ) (1 / 16), ∀ (x : E3) (ξ : ℝ), w (t, x) = ξ ↔ x 0 = ξ + t * L ξ)
    {y : E3} (hy : y 0 = 1 / 16 * L 0) :
    Tendsto w (𝓝[slab (1 / 16)] (1 / 16, y)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  obtain ⟨h1, h2⟩ := shockPlane_strict_at hL hd he
  have hx : Continuous (fun z : ℝ × E3 => z.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_snd
  have ha : ∀ c : ℝ, Continuous (fun z : ℝ × E3 => c + z.1 * L c) := fun c =>
    continuous_const.add (continuous_fst.mul continuous_const)
  have e1 : ∀ᶠ z in 𝓝 ((1 / 16, y) : ℝ × E3), z.2 0 < e + z.1 * L e :=
    (hx.tendsto _).eventually_lt ((ha e).tendsto _) (by simpa only [hy] using h1)
  have e2 : ∀ᶠ z in 𝓝 ((1 / 16, y) : ℝ × E3), -e + z.1 * L (-e) < z.2 0 :=
    ((ha (-e)).tendsto _).eventually_lt (hx.tendsto _) (by simpa only [hy] using h2)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin]
    with z k1 k2 hz
  obtain ⟨t, x⟩ := z
  have hm := shockPlane_strictMono hL h16 hz.1
  have hξ := (hw t hz.1 x _).1 rfl
  simp only at k1 k2
  rw [hξ] at k1 k2
  have l1 := hm.lt_iff_lt.1 k1
  have l2 := hm.lt_iff_lt.1 k2
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨l2, l1⟩

theorem shockPlane_pd_comp {f : ℝ → ℝ} {d : ℝ} {w : ℝ × E3 → ℝ} {z : ℝ × E3}
    (hw : DifferentiableAt ℝ w z) (hf : HasDerivAt f d (w z)) (μ : Fin 4) :
    pd μ (fun z => f (w z)) z = d * pd μ w z := by
  unfold pd
  have h : fderiv ℝ (fun z => f (w z)) z = _ := (hf.comp_hasFDerivAt z hw.hasFDerivAt).fderiv
  rw [h]
  simp

theorem shockPlane_factor_tendsto :
    Tendsto (fun t : ℝ => 1 + t * (-16)) (𝓝[<] (1 / 16)) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    have h : Continuous (fun t : ℝ => 1 + t * (-16)) := by fun_prop
    have := h.tendsto (1 / 16)
    norm_num at this ⊢
    exact this
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : t < 1 / 16 := ht
    simp only [mem_Ioi]
    linarith

/-- The plane simple wave with the profile of `exists_profile` forms a shock at time `1/16`. -/
theorem plane_formsShock (eos : EOS) {nb : ℝ} (hnb : 0 < nb) {ε : ℝ} {N : ℝ → ℝ}
    (hN : ContDiff ℝ 1 N)
    (hNb : ∀ ξ, 0 < N ξ ∧ |N ξ - nb| ≤ ε ∧ |Real.sinh (rapidity eos nb (N ξ))| ≤ ε)
    (h16 : deriv (fun ξ => charSpeed eos nb (N ξ)) 0 = -16)
    (h16' : ∀ ξ, ξ ≠ 0 → -16 < deriv (fun ξ => charSpeed eos nb (N ξ)) ξ) (hN0 : deriv N 0 ≠ 0) :
    ∃ (γ : ℝ → E3) (u n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), Continuous γ ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 16), ‖γ t‖ + t < 1 / 2) ∧
      IsC1Solution eos (1 / 16) n U ∧ FormsShock eos nb ε (1 / 16) γ u n U ∧
      (∀ x : E3, n (0, x) = N (x 0) ∧
        U (0, x) = EuclideanSpace.single 0 (Real.sinh (rapidity eos nb (N (x 0))))) := by
  have hL : ContDiff ℝ 1 (fun ξ => charSpeed eos nb (N ξ)) :=
    (contDiffOn_charSpeed eos hnb).comp_contDiff hN (fun ξ => (hNb ξ).1)
  have hge : ∀ ξ, -16 ≤ deriv (fun ξ => charSpeed eos nb (N ξ)) ξ := fun ξ => by
    by_cases h : ξ = 0
    · rw [h, h16]
    · exact (h16' ξ h).le
  obtain ⟨n, U, w, sol, hwc, hnU, hw, hpd⟩ := simple_wave eos hnb hN (fun ξ => (hNb ξ).1)
    (Ts := 1 / 16) (by norm_num) (fun ξ => by linarith [hge ξ])
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ → ℝ, L = fun ξ => charSpeed eos nb (N ξ) := ⟨_, rfl⟩
  have hLe : ∀ ξ, charSpeed eos nb (N ξ) = L ξ := fun ξ => by rw [hLdef]
  rw [← hLdef] at hL h16
  simp only [← hLdef] at hge h16' hpd
  have hw' : ∀ t ∈ Ico (0 : ℝ) (1 / 16), ∀ (x : E3) (ξ : ℝ),
      w (t, x) = ξ ↔ x 0 = ξ + t * L ξ := fun t ht x ξ => by rw [hw t ht x ξ, hLe]
  have hL0 : |L 0| < 1 := by
    rw [← hLe]
    exact charSpeed_abs_lt_one eos hnb (hNb 0).1
  let γ : ℝ → E3 := fun t => (t * L 0) • EuclideanSpace.single 0 1
  have hγ0 : ∀ t, γ t 0 = t * L 0 := fun t => by simp [γ]
  have hwγ : ∀ t ∈ Ico (0 : ℝ) (1 / 16), w (t, γ t) = 0 := fun t ht => by
    rw [hw' t ht, hγ0, zero_add]
  have hγT : Tendsto w (𝓝[slab (1 / 16)] (1 / 16, γ (1 / 16))) (𝓝 0) :=
    shockPlane_label_tendsto hL hge h16' hw' (hγ0 _)
  have hwd : ∀ t ∈ Ioo (0 : ℝ) (1 / 16), ∀ x : E3, DifferentiableAt ℝ w (t, x) := fun t ht x =>
    (hwc.differentiableOn (by norm_num)).differentiableAt
      (prod_mem_nhds (Ico_mem_nhds ht.1 ht.2) Filter.univ_mem)
  have hnf : n = fun z => N (w z) := funext fun z => (hnU z).1
  have hUf : U = fun z => EuclideanSpace.single 0 (Real.sinh (rapidity eos nb (N (w z)))) :=
    funext fun z => (hnU z).2
  have hposN := fun ξ => (hNb ξ).1
  have key : ∀ t ∈ Ioo (0 : ℝ) (1 / 16), ∀ x : E3,
      IsEikonalAt eos n U (fun z => -w z) (t, x) ∧
      inverseDensity eos n U (fun z => -w z) (t, x)
        = eos.cs (N (w (t, x))) * (1 + t * deriv L (w (t, x))) := fun t ht x => by
    obtain ⟨p1, p0, p2, p3⟩ := hpd t ht x
    exact plane_eikonal eos hnb (hposN (w (t, x)))
      (shockPlane_mu_pos (hge _) (Ioo_subset_Ico_self ht)) (hnU _).1 (hnU _).2 p1 p0 p2 p3
  have hIoo : ∀ᶠ t in 𝓝[<] (1 / 16 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 16) :=
    Ioo_mem_nhdsLT (by norm_num)
  refine ⟨γ, fun z => -w z, n, U, ?_, ?_, sol, ?_, ?_⟩
  · exact (continuous_id.mul continuous_const).smul continuous_const
  · intro t ht
    have h1 : ‖γ t‖ = |t * L 0| := by
      simp only [γ, norm_smul, Real.norm_eq_abs, PiLp.norm_single]
      simp
    have h2 : |t * L 0| ≤ t := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right ht.1 hL0.le
    have h3 := ht.2
    rw [h1]
    linarith
  · refine ⟨?_, ⟨N 0, ?_⟩, ⟨EuclideanSpace.single 0 (Real.sinh (rapidity eos nb (N 0))), ?_⟩,
      ?_, ?_, ?_, ?_⟩
    · intro t _ x _
      rw [(hnU _).1, (hnU _).2, PiLp.norm_single, Real.norm_eq_abs]
      exact (hNb _).2
    · rw [hnf]
      exact (hN.continuous.tendsto 0).comp hγT
    · have hr : ContinuousAt (rapidity eos nb) (N 0) := by
        have hi : ContinuousOn (fun m => eos.cs m / m) (Ioi 0) := by
          have hcs : ContinuousOn eos.cs (Ioi 0) := by
            have := eos.contDiffOn_cs2.continuousOn
            exact this.sqrt
          exact hcs.div continuousOn_id (fun x hx => ne_of_gt hx)
        have hd : HasDerivAt (rapidity eos nb) (eos.cs (N 0) / N 0) (N 0) := by
          apply intervalIntegral.integral_hasDerivAt_right
          · apply ContinuousOn.intervalIntegrable
            apply hi.mono
            intro x hx
            exact lt_of_lt_of_le (lt_min hnb (hposN 0)) hx.1
          · exact hi.stronglyMeasurableAtFilter isOpen_Ioi _ (hposN 0)
          · exact hi.continuousAt (Ioi_mem_nhds (hposN 0))
        exact hd.continuousAt
      have hs : ContinuousAt (fun ξ => Real.sinh (rapidity eos nb (N ξ)) •
          (EuclideanSpace.single 0 1 : E3)) 0 :=
        (Real.continuous_sinh.continuousAt.comp
          (ContinuousAt.comp (f := N) hr hN.continuous.continuousAt)).smul continuousAt_const
      have e : ∀ r : ℝ, (EuclideanSpace.single 0 r : E3) = r • EuclideanSpace.single 0 1 :=
        fun r => by ext i; simp
      rw [hUf]
      simp only [e (Real.sinh _)]
      have hs' := Tendsto.comp (ContinuousAt.tendsto hs) hγT
      exact hs'
    · intro t ht x _
      exact (key t ht x).1
    · intro t ht x _
      rw [(key t ht x).2]
      exact mul_pos (eos.cs_pos (hposN _)) (shockPlane_mu_pos (hge _) (Ioo_subset_Ico_self ht))
    · have h0 : Tendsto (fun t : ℝ => eos.cs (N 0) * (1 + t * (-16))) (𝓝[<] (1 / 16)) (𝓝 0) := by
        have := (shockPlane_factor_tendsto.mono_right nhdsWithin_le_nhds).const_mul (eos.cs (N 0))
        rwa [mul_zero] at this
      refine h0.congr' ?_
      filter_upwards [hIoo] with t ht
      rw [(key t ht _).2, hwγ t (Ioo_subset_Ico_self ht), h16]
    · have h1 : Tendsto (fun t : ℝ => |deriv N 0| * (1 + t * (-16))⁻¹) (𝓝[<] (1 / 16)) atTop :=
        (tendsto_inv_nhdsGT_zero.comp shockPlane_factor_tendsto).const_mul_atTop
          (abs_pos.2 hN0)
      refine h1.congr' ?_
      filter_upwards [hIoo] with t ht
      have hwt := hwγ t (Ioo_subset_Ico_self ht)
      have hNd : HasDerivAt N (deriv N (w (t, γ t))) (w (t, γ t)) :=
        ((hN.differentiable (by norm_num)) _).hasDerivAt
      have hp : 0 < 1 + t * (-16 : ℝ) := shockPlane_mu_pos le_rfl (Ioo_subset_Ico_self ht)
      rw [hnf, shockPlane_pd_comp (hwd t ht _) hNd 1, (hpd t ht _).1, hwt, h16, abs_mul,
        one_div, abs_of_pos (inv_pos.2 hp)]
  · intro x
    have h0 : w (0, x) = x 0 := (hw' 0 ⟨le_rfl, by norm_num⟩ x _).2 (by simp)
    exact ⟨by rw [(hnU _).1, h0], by rw [(hnU _).2, h0]⟩

end RelEuler
