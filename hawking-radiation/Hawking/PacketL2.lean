import Hawking.Packet

/-! # Splitting of the late packet on the null line `v = v₁` -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

variable {V : ℝ → ℝ} {c : ℝ → ℂ}

/-! ### Families that tend to zero in `L²(S)` -/

/-- `f u₀` is in `L²(S)` for every `u₀` and tends to zero there as `u₀ → ∞`. -/
structure PkNull (S : Set ℝ) (f : ℝ → ℝ → ℂ) : Prop where
  meas : ∀ u₀, AEStronglyMeasurable (f u₀) (volume.restrict S)
  int : ∀ u₀, IntegrableOn (fun u => ‖f u₀ u‖ ^ 2) S
  lim : Tendsto (fun u₀ => ∫ u in S, ‖f u₀ u‖ ^ 2) atTop (𝓝 0)

theorem pk_norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

theorem PkNull.add {S : Set ℝ} {f g : ℝ → ℝ → ℂ} (hf : PkNull S f) (hg : PkNull S g) :
    PkNull S (fun u₀ u => f u₀ u + g u₀ u) := by
  have hb : ∀ u₀, IntegrableOn (fun u => 2 * ‖f u₀ u‖ ^ 2 + 2 * ‖g u₀ u‖ ^ 2) S := fun u₀ =>
    ((hf.int u₀).const_mul 2).add ((hg.int u₀).const_mul 2)
  have hi : ∀ u₀, IntegrableOn (fun u => ‖f u₀ u + g u₀ u‖ ^ 2) S := fun u₀ => by
    refine (hb u₀).mono' (((hf.meas u₀).add (hg.meas u₀)).norm.pow 2)
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pk_norm_add_sq_le _ _
  refine ⟨fun u₀ => (hf.meas u₀).add (hg.meas u₀), hi, ?_⟩
  have hl : Tendsto (fun u₀ => 2 * (∫ u in S, ‖f u₀ u‖ ^ 2) + 2 * ∫ u in S, ‖g u₀ u‖ ^ 2) atTop
      (𝓝 0) := by simpa using (hf.lim.const_mul 2).add (hg.lim.const_mul 2)
  refine squeeze_zero (fun u₀ => integral_nonneg fun u => by positivity) (fun u₀ => ?_) hl
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hf.int u₀).const_mul 2) ((hg.int u₀).const_mul 2)]
  exact integral_mono (hi u₀) (hb u₀) fun u => pk_norm_add_sq_le _ _

/-- The generic remainder: Riemann–Lebesgue at fixed `u`, dominated convergence in `u`. -/
theorem IsPacket.pkNull_kernel (hc : IsPacket c) {G : ℝ → ℝ → ℂ} {e x s : ℝ → ℝ} {S : Set ℝ}
    (hGc : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ))
    (hG : ∀ ω, c ω ≠ 0 → ∀ x, ‖G ω x‖ ≤ e x) (hx : Continuous x) (hs : Continuous s)
    (he : IntegrableOn (fun u => e (x u) ^ 2) S) :
    PkNull S (fun u₀ u => ∫ ω : ℝ, c ω * (cexp (-(I * ω * (s u - u₀))) * G ω (x u))) := by
  have hcont : ∀ u₀ : ℝ, Continuous
      (fun u => ∫ ω : ℝ, c ω * (cexp (-(I * ω * (s u - u₀))) * G ω (x u))) := fun u₀ => by
    refine hc.pk_continuous_integral (X := ℝ)
      (g := fun ω u => cexp (-(I * ω * (s u - u₀))) * G ω (x u)) ?_
    have h1 : ContinuousOn (fun z : ℝ × ℝ => G z.1 (x z.2)) (Ioi 0 ×ˢ univ) :=
      ContinuousOn.comp (g := Function.uncurry G) (f := fun z : ℝ × ℝ => (z.1, x z.2)) hGc
        (by fun_prop) fun z hz => ⟨hz.1, mem_univ _⟩
    have h2 : ContinuousOn (fun z : ℝ × ℝ => cexp (-(I * z.1 * (s z.2 - u₀))) * G z.1 (x z.2))
        (Ioi 0 ×ˢ univ) := ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) h1
    exact h2
  have hbd : ∀ u₀ u : ℝ, ‖‖∫ ω : ℝ, c ω * (cexp (-(I * ω * (s u - u₀))) * G ω (x u))‖ ^ 2‖
      ≤ (∫ ω, ‖c ω‖) ^ 2 * e (x u) ^ 2 := fun u₀ u => by
    rw [Real.norm_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hc.pk_norm_kernel_le (fun ω hω => hG ω hω (x u)) (s u) u₀) 2
  have hbi := he.const_mul ((∫ ω, ‖c ω‖) ^ 2)
  refine ⟨fun u₀ => (hcont u₀).aestronglyMeasurable, fun u₀ => ?_, ?_⟩
  · exact Integrable.mono' hbi ((hcont u₀).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall (hbd u₀))
  · have hz : (0 : ℝ) = ∫ u in S, (0 : ℝ) := by simp
    rw [hz]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun u₀ => ((hcont u₀).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun u₀ => Eventually.of_forall (hbd u₀)) hbi
      (Eventually.of_forall fun u => ?_)
    have h1 : Tendsto (fun u₀ : ℝ => wp (fun ω : ℝ => c ω * (cexp (-(I * ω * s u)) * G ω (x u)))
        (-u₀)) atTop (𝓝 0) := (wp_tendsto_atBot _).comp tendsto_neg_atTop_atBot
    have h2 := h1.norm.pow 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    refine h2.congr fun u₀ => ?_
    congr 2
    unfold wp
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have h3 : cexp (-(I * ω * (s u - u₀))) = cexp (-(I * ω * s u)) * cexp (-(I * ω * (-u₀ : ℝ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [h3]
    ring

/-- A packet leaves every left half-line. -/
theorem IsPacket.pkNull_wp (hc : IsPacket c) (u₂ : ℝ) :
    PkNull (Iic u₂) (fun u₀ u => wp c (u - u₀)) := by
  have hcont := continuous_wp hc.pk_integrable
  have hi : Integrable (fun s => ‖wp c s‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).1
      (wp_plancherel hc.pk_integrable hc.pk_memLp).1
  refine ⟨fun u₀ => (hcont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable,
    fun u₀ => (hi.comp_sub_right u₀).integrableOn, ?_⟩
  have h1 : Tendsto (fun u₀ : ℝ => u₂ - u₀) atTop atBot :=
    tendsto_atBot_add_const_left atTop u₂ tendsto_neg_atTop_atBot
  refine (tendsto_integral_Iic_zero (μ := volume) (f := fun s => ‖wp c s‖ ^ 2) h1).congr
    fun u₀ => ?_
  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
    ← integral_sub_right_eq_self _ u₀]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [indicator, mem_Iic, sub_le_sub_iff_right]

/-! ### Square integrability of the tails of the potential -/

theorem pk_integrableOn_comp_Ici {g : ℝ → ℝ} (v₁ u₁ : ℝ)
    (hg : IntegrableOn g (Iic ((v₁ - u₁) / 2))) :
    IntegrableOn (fun u => g ((v₁ - u) / 2)) (Ici u₁) := by
  rw [← integrable_indicator_iff measurableSet_Iic] at hg
  rw [← integrable_indicator_iff measurableSet_Ici]
  refine ((hg.comp_div two_ne_zero).comp_sub_left v₁).congr (Eventually.of_forall fun u => ?_)
  have h : (v₁ - u) / 2 ≤ (v₁ - u₁) / 2 ↔ u₁ ≤ u := by constructor <;> intro h <;> linarith
  simp only [indicator, mem_Iic, mem_Ici, h]

theorem pk_integrableOn_comp_Iic {g : ℝ → ℝ} (v₁ u₂ : ℝ)
    (hg : IntegrableOn g (Ici ((v₁ - u₂) / 2))) :
    IntegrableOn (fun u => g ((v₁ - u) / 2)) (Iic u₂) := by
  rw [← integrable_indicator_iff measurableSet_Ici] at hg
  rw [← integrable_indicator_iff measurableSet_Iic]
  refine ((hg.comp_div two_ne_zero).comp_sub_left v₁).congr (Eventually.of_forall fun u => ?_)
  have h : (v₁ - u₂) / 2 ≤ (v₁ - u) / 2 ↔ u ≤ u₂ := by constructor <;> intro h <;> linarith
  simp only [indicator, mem_Iic, mem_Ici, h]

theorem pk_left_tail (hV : ShortRange V) (x₁ : ℝ) :
    IntegrableOn (fun x => (∫ y in Iic x, V y) ^ 2) (Iic x₁) := by
  have hmono : Monotone fun x => ∫ y in Iic x, V y := fun x y hxy =>
    setIntegral_mono_set hV.integrable.integrableOn (Eventually.of_forall hV.nonneg)
      (Iic_subset_Iic.2 hxy).eventuallyLE
  have hc : IntegrableOn (fun x => (∫ y in Iic x, V y) ^ 2) (Icc 0 x₁) := by
    refine Measure.integrableOn_of_bounded (M := (∫ y, V y) ^ 2) isCompact_Icc.measure_lt_top.ne
      (hmono.measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (integral_nonneg hV.nonneg)
      (setIntegral_le_integral hV.integrable (Eventually.of_forall hV.nonneg)) 2
  refine (hV.left_tail.union hc).mono_set fun x hx => ?_
  rcases le_total x 0 with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hx⟩

theorem pk_right_tail (hV : ShortRange V) (x₁ : ℝ) :
    IntegrableOn (fun x => (∫ y in Ioi x, V y) ^ 2) (Ici x₁) := by
  have hmono : Antitone fun x => ∫ y in Ioi x, V y := fun x y hxy =>
    setIntegral_mono_set hV.integrable.integrableOn (Eventually.of_forall hV.nonneg)
      (Ioi_subset_Ioi hxy).eventuallyLE
  have hc : IntegrableOn (fun x => (∫ y in Ioi x, V y) ^ 2) (Icc x₁ 0) := by
    refine Measure.integrableOn_of_bounded (M := (∫ y, V y) ^ 2) isCompact_Icc.measure_lt_top.ne
      (hmono.measurable.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (integral_nonneg hV.nonneg)
      (setIntegral_le_integral hV.integrable (Eventually.of_forall hV.nonneg)) 2
  refine (hV.right_tail.union hc).mono_set fun x hx => ?_
  rcases le_total 0 x with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

theorem pk_left_bound (hV : ShortRange V) (C v₁ u₁ : ℝ) :
    IntegrableOn (fun u => (C * ∫ y in Iic ((v₁ - u) / 2), V y) ^ 2) (Ici u₁) := by
  have h := (pk_integrableOn_comp_Ici v₁ u₁ (pk_left_tail hV _)).const_mul (C ^ 2)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [mul_pow]

theorem pk_right_bound (hV : ShortRange V) (C v₁ u₂ : ℝ) :
    IntegrableOn (fun u => (C * ∫ y in Ioi ((v₁ - u) / 2), V y) ^ 2) (Iic u₂) := by
  have h := (pk_integrableOn_comp_Iic v₁ u₂ (pk_right_tail hV _)).const_mul (C ^ 2)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [mul_pow]

/-! ### The main statements -/

/-- Near the horizon the late packet is the transmitted packet, in `L²`. -/
theorem outPacket_near_horizon (hV : ShortRange V) (hc : IsPacket c) (v₁ u₁ : ℝ) :
    (∀ u₀, IntegrableOn (fun u => ‖outPacket V c u₀ u v₁
      - wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) (Ici u₁)) ∧
    Tendsto (fun u₀ => ∫ u in Ici u₁, ‖outPacket V c u₀ u v₁
      - wp (fun ω => c ω * transT V ω) (u - u₀)‖ ^ 2) atTop (𝓝 0) := by
  have hT := hc.mul_transT hV
  obtain ⟨C, -, hb⟩ := hT.pk_coef_bounds hV
  have h1 := hT.pkNull_kernel (S := Ici u₁) (x := fun u => (v₁ - u) / 2) (s := fun u => u)
    (pk_continuousOn_A1 hV) (fun ω hω x => (hb ω hω x).1) (by fun_prop) (by fun_prop)
    (pk_left_bound hV C v₁ u₁)
  have h2 := hT.pkNull_kernel (S := Ici u₁) (x := fun u => (v₁ - u) / 2) (s := fun _ => v₁)
    (pk_continuousOn_B0 hV) (fun ω hω x => (hb ω hω x).2.1) (by fun_prop) (by fun_prop)
    (pk_left_bound hV C v₁ u₁)
  have h := h1.add h2
  simp only [outPacket_split_near hV hc]
  exact ⟨h.int, h.lim⟩

theorem outPacketDu_near_horizon (hV : ShortRange V) (hc : IsPacket c) (v₁ u₁ : ℝ) :
    (∀ u₀, IntegrableOn (fun u => ‖outPacketDu V c u₀ u v₁
      - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) (Ici u₁)) ∧
    Tendsto (fun u₀ => ∫ u in Ici u₁, ‖outPacketDu V c u₀ u v₁
      - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀)‖ ^ 2) atTop (𝓝 0) := by
  have hT := (hc.mul_transT hV).pk_mul_freq
  obtain ⟨C, -, hb⟩ := hT.pk_coef_bounds hV
  have h := hT.pkNull_kernel (S := Ici u₁) (x := fun u => (v₁ - u) / 2) (s := fun u => u)
    (pk_continuousOn_A1 hV) (fun ω hω x => (hb ω hω x).1) (by fun_prop) (by fun_prop)
    (pk_left_bound hV C v₁ u₁)
  simp only [outPacketDu_split_near hV hc]
  exact ⟨h.int, h.lim⟩

/-- Away from the horizon, on `v = v₁`, only the corner value of the reflected packet is left. -/
theorem outPacket_far (hV : ShortRange V) (hc : IsPacket c) (v₁ u₂ : ℝ) :
    (∀ u₀, IntegrableOn (fun u => ‖outPacket V c u₀ u v₁
      - wp (fun ω => c ω * reflR V ω) (v₁ - u₀)‖ ^ 2) (Iic u₂)) ∧
    Tendsto (fun u₀ => ∫ u in Iic u₂, ‖outPacket V c u₀ u v₁
      - wp (fun ω => c ω * reflR V ω) (v₁ - u₀)‖ ^ 2) atTop (𝓝 0) := by
  have hT := hc.mul_transT hV
  obtain ⟨C, -, hb⟩ := hT.pk_coef_bounds hV
  have h1 := hT.pkNull_kernel (S := Iic u₂) (x := fun u => (v₁ - u) / 2) (s := fun u => u)
    (pk_continuousOn_Aα hV) (fun ω hω x => (hb ω hω x).2.2.1) (by fun_prop) (by fun_prop)
    (pk_right_bound hV C v₁ u₂)
  have h2 := hT.pkNull_kernel (S := Iic u₂) (x := fun u => (v₁ - u) / 2) (s := fun _ => v₁)
    (pk_continuousOn_Bβ hV) (fun ω hω x => (hb ω hω x).2.2.2) (by fun_prop) (by fun_prop)
    (pk_right_bound hV C v₁ u₂)
  have h := (h1.add h2).add (hc.pkNull_wp u₂)
  simp only [outPacket_split_far hV hc]
  exact ⟨h.int, h.lim⟩

theorem outPacketDu_far (hV : ShortRange V) (hc : IsPacket c) (v₁ u₂ : ℝ) :
    (∀ u₀, IntegrableOn (fun u => ‖outPacketDu V c u₀ u v₁‖ ^ 2) (Iic u₂)) ∧
    Tendsto (fun u₀ => ∫ u in Iic u₂, ‖outPacketDu V c u₀ u v₁‖ ^ 2) atTop (𝓝 0) := by
  have hT := (hc.mul_transT hV).pk_mul_freq
  obtain ⟨C, -, hb⟩ := hT.pk_coef_bounds hV
  have h1 := hT.pkNull_kernel (S := Iic u₂) (x := fun u => (v₁ - u) / 2) (s := fun u => u)
    (pk_continuousOn_Aα hV) (fun ω hω x => (hb ω hω x).2.2.1) (by fun_prop) (by fun_prop)
    (pk_right_bound hV C v₁ u₂)
  have h := h1.add (hc.pk_mul_freq.pkNull_wp u₂)
  simp only [outPacketDu_split_far hV hc]
  exact ⟨h.int, h.lim⟩

end Hawking
