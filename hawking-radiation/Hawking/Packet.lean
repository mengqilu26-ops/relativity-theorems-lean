import Hawking.Jost
import Hawking.WP

/-! # Late-time outgoing wave packets, traced backward -/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

variable {V : ℝ → ℝ} {c : ℝ → ℂ}

/-! ### Integrals of a packet against a kernel that is continuous for `ω > 0` -/

theorem IsPacket.pk_eq_zero (hc : IsPacket c) {ω : ℝ} (hω : ¬ 0 < ω) : c ω = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hω (hc.pos h)

theorem IsPacket.pk_continuous_mul {X : Type*} [TopologicalSpace X] (hc : IsPacket c) {g : ℝ × X → ℂ}
    (hg : ContinuousOn g (Ioi 0 ×ˢ univ)) : Continuous (fun z : ℝ × X => c z.1 * g z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.1 ∈ tsupport c
  · have hz' : (Ioi (0 : ℝ) ×ˢ (univ : Set X)) ∈ 𝓝 z :=
      (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hc.pos hz, mem_univ _⟩
    exact (hc.cont.comp continuous_fst).continuousAt.mul (hg.continuousAt hz')
  · have h0 : c =ᶠ[𝓝 z.1] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    have h1 : (fun z : ℝ × X => c z.1 * g z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [continuous_fst.continuousAt.eventually h0] with w hw
      simp only [Pi.zero_apply] at hw
      simp [hw]
    exact (continuousAt_const).congr h1.symm

theorem IsPacket.pk_mul (hc : IsPacket c) {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) :
    IsPacket (fun ω => c ω * g ω) := by
  have hsupp : tsupport (fun ω => c ω * g ω) ⊆ tsupport c := tsupport_mul_subset_left
  refine ⟨?_, hc.compact.mul_right, hsupp.trans hc.pos⟩
  have h := hc.pk_continuous_mul (X := Unit) (g := fun z => g z.1)
    (hg.comp continuous_fst.continuousOn fun z hz => hz.1)
  exact h.comp (continuous_id.prodMk (continuous_const (y := ())))

theorem IsPacket.pk_integrable_mul (hc : IsPacket c) {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) :
    Integrable (fun ω => c ω * g ω) :=
  (hc.pk_mul hg).cont.integrable_of_hasCompactSupport (hc.pk_mul hg).compact

theorem IsPacket.pk_integrable (hc : IsPacket c) : Integrable c :=
  hc.cont.integrable_of_hasCompactSupport hc.compact

theorem IsPacket.pk_memLp (hc : IsPacket c) : MemLp c 2 :=
  hc.cont.memLp_of_hasCompactSupport hc.compact

theorem IsPacket.pk_continuous_integral {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X] (hc : IsPacket c) {g : ℝ → X → ℂ}
    (hg : ContinuousOn (Function.uncurry g) (Ioi 0 ×ˢ univ)) :
    Continuous (fun x => ∫ ω, c ω * g ω x) := by
  have h1 := hc.pk_continuous_mul hg
  have h2 := continuous_parametric_integral_of_continuous (μ := volume)
    (f := fun (x : X) (ω : ℝ) => c ω * g ω x) (h1.comp continuous_swap) hc.compact
  refine h2.congr fun x => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω => ?_
  simp [image_eq_zero_of_notMem_tsupport hω]

theorem IsPacket.pk_hasDerivAt_integral (hc : IsPacket c) {g g' : ℝ → ℝ → ℂ}
    (hg : ContinuousOn (Function.uncurry g) (Ioi 0 ×ˢ univ))
    (hg' : ContinuousOn (Function.uncurry g') (Ioi 0 ×ˢ univ))
    (hd : ∀ ω, 0 < ω → ∀ x, HasDerivAt (g ω) (g' ω x) x) (x : ℝ) :
    HasDerivAt (fun x => ∫ ω, c ω * g ω x) (∫ ω, c ω * g' ω x) x := by
  have h1 := hc.pk_continuous_mul hg
  have h2 := hc.pk_continuous_mul hg'
  obtain ⟨M, hM⟩ := (hc.compact.prod (isCompact_closedBall x 1)).bddAbove_image
    h2.norm.continuousOn
  have hsl : ∀ x : ℝ, Continuous (fun ω : ℝ => (ω, x)) := fun x => by fun_prop
  have hint : ∀ x, Integrable (fun ω => c ω * g ω x) := fun x =>
    hc.pk_integrable_mul (g := fun ω => g ω x)
      (hg.comp (hsl x).continuousOn fun ω hω => ⟨hω, mem_univ _⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun x ω => c ω * g ω x) (F' := fun x ω => c ω * g' ω x)
    (bound := (tsupport c).indicator fun _ => M)
    (Metric.closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hint y).aestronglyMeasurable) (hint x)
    (h2.comp (hsl x)).aestronglyMeasurable ?_ ?_ ?_).2
  · refine Eventually.of_forall fun ω y hy => ?_
    by_cases hω : ω ∈ tsupport c
    · rw [indicator_of_mem hω]
      exact hM ⟨(ω, y), ⟨hω, hy⟩, rfl⟩
    · rw [indicator_of_notMem hω, image_eq_zero_of_notMem_tsupport hω]; simp
  · exact (integrable_indicator_iff hc.compact.measurableSet).2
      (integrableOn_const hc.compact.measure_lt_top.ne)
  · refine Eventually.of_forall fun ω y _ => ?_
    by_cases hω : 0 < ω
    · exact (hd ω hω y).const_mul _
    · simpa [hc.pk_eq_zero hω] using hasDerivAt_const y (0 : ℂ)

/-- Positive lower bound of the frequencies in a packet. -/
theorem IsPacket.pk_exists_lower (hc : IsPacket c) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω, ω < ω₀ → c ω = 0 := by
  rcases (tsupport c).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun ω _ => image_eq_zero_of_notMem_tsupport (by simp [h])⟩
  · obtain ⟨a, ha, hmin⟩ := hc.compact.exists_isLeast h
    exact ⟨a, hc.pos ha, fun ω hω => image_eq_zero_of_notMem_tsupport fun h' =>
      absurd (hmin h') (not_le.2 hω)⟩

/-- A packet integrated against a kernel which is uniformly small is small. -/
theorem IsPacket.pk_norm_integral_le (hc : IsPacket c) {g : ℝ → ℂ} {e : ℝ}
    (hge : ∀ ω, c ω ≠ 0 → ‖g ω‖ ≤ e) :
    ‖∫ ω, c ω * g ω‖ ≤ (∫ ω, ‖c ω‖) * e := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hc.pk_integrable.norm.mul_const e)
    (Eventually.of_forall fun ω => ?_)
  rw [norm_mul]
  by_cases h : c ω = 0
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hge ω h) (norm_nonneg _)

theorem IsPacket.mul_reflR (hV : ShortRange V) (hc : IsPacket c) :
    IsPacket (fun ω => c ω * reflR V ω) :=
  hc.pk_mul ((continuousOn_beta hV).div (continuousOn_alpha hV) fun _ hω => alpha_ne_zero hV hω)

theorem pk_continuousOn_transT (hV : ShortRange V) : ContinuousOn (transT V) (Ioi 0) :=
  continuousOn_const.div (continuousOn_alpha hV) fun _ hω => alpha_ne_zero hV hω

theorem IsPacket.mul_transT (hV : ShortRange V) (hc : IsPacket c) :
    IsPacket (fun ω => c ω * transT V ω) :=
  hc.pk_mul (pk_continuousOn_transT hV)

/-! ### The packet in terms of `A` and `B` -/

theorem outPacket_eq (hV : ShortRange V) (hc : IsPacket c) (u₀ u v : ℝ) :
    outPacket V c u₀ u v = ∫ ω : ℝ, (c ω * transT V ω) *
      (cexp (-(I * ω * (u - u₀))) * coefA V ω ((v - u) / 2)
        + cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2)) := by
  unfold outPacket
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases hω : 0 < ω
  · simp only
    rw [jost_eq hV hω]
    have e1 : cexp (-(I * ω * (u - u₀))) = cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))
        * cexp (I * ω * ((v - u) / 2 : ℝ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : cexp (-(I * ω * (v - u₀))) = cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))
        * cexp (-(I * ω * ((v - u) / 2 : ℝ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2]; ring
  · simp [hc.pk_eq_zero hω]

theorem outPacketDu_eq (u₀ u v : ℝ) :
    outPacketDu V c u₀ u v = ∫ ω : ℝ, (c ω * transT V ω) *
      (-(I * ω) * cexp (-(I * ω * (u - u₀))) * coefA V ω ((v - u) / 2)) := by
  unfold outPacketDu
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only; ring

theorem outPacketDv_eq (u₀ u v : ℝ) :
    outPacketDv V c u₀ u v = ∫ ω : ℝ, (c ω * transT V ω) *
      (-(I * ω) * cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2)) := by
  unfold outPacketDv
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only; ring

theorem pk_continuousOn_coefA_comp (hV : ShortRange V) {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun z : ℝ × X => coefA V z.1 (f z.2)) (Ioi 0 ×ˢ univ) :=
  ContinuousOn.comp (g := fun z : ℝ × ℝ => coefA V z.1 z.2) (f := fun z : ℝ × X => (z.1, f z.2))
    (t := Ioi 0 ×ˢ univ) (continuousOn_coefA hV)
    (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn fun _ hz => ⟨hz.1, mem_univ _⟩

theorem pk_continuousOn_coefB_comp (hV : ShortRange V) {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun z : ℝ × X => coefB V z.1 (f z.2)) (Ioi 0 ×ˢ univ) :=
  ContinuousOn.comp (g := fun z : ℝ × ℝ => coefB V z.1 z.2) (f := fun z : ℝ × X => (z.1, f z.2))
    (t := Ioi 0 ×ˢ univ) (continuousOn_coefB hV)
    (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn fun _ hz => ⟨hz.1, mem_univ _⟩

theorem pk_continuousOn_jost_comp (hV : ShortRange V) {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    ContinuousOn (fun z : ℝ × X => jost V z.1 (f z.2)) (Ioi 0 ×ˢ univ) :=
  ContinuousOn.comp (g := fun z : ℝ × ℝ => jost V z.1 z.2) (f := fun z : ℝ × X => (z.1, f z.2))
    (t := Ioi 0 ×ˢ univ) (continuousOn_jost hV)
    (continuous_fst.prodMk (hf.comp continuous_snd)).continuousOn fun _ hz => ⟨hz.1, mem_univ _⟩

theorem pk_continuousOn_kernelA (hV : ShortRange V) {X : Type*} [TopologicalSpace X]
    {e : ℝ → X → ℂ} {f : X → ℝ} (he : Continuous fun z : ℝ × X => e z.1 z.2) (hf : Continuous f) :
    ContinuousOn (Function.uncurry fun ω x => e ω x * coefA V ω (f x)) (Ioi 0 ×ˢ univ) := by
  have h : ContinuousOn (fun z : ℝ × X => e z.1 z.2 * coefA V z.1 (f z.2)) (Ioi 0 ×ˢ univ) :=
    he.continuousOn.mul (pk_continuousOn_coefA_comp hV hf)
  exact h

theorem pk_continuousOn_kernelB (hV : ShortRange V) {X : Type*} [TopologicalSpace X]
    {e : ℝ → X → ℂ} {f : X → ℝ} (he : Continuous fun z : ℝ × X => e z.1 z.2) (hf : Continuous f) :
    ContinuousOn (Function.uncurry fun ω x => e ω x * coefB V ω (f x)) (Ioi 0 ×ˢ univ) := by
  have h : ContinuousOn (fun z : ℝ × X => e z.1 z.2 * coefB V z.1 (f z.2)) (Ioi 0 ×ˢ univ) :=
    he.continuousOn.mul (pk_continuousOn_coefB_comp hV hf)
  exact h

theorem pk_continuousOn_kernelJ (hV : ShortRange V) {X : Type*} [TopologicalSpace X]
    {e : ℝ → X → ℂ} {f : X → ℝ} (he : Continuous fun z : ℝ × X => e z.1 z.2) (hf : Continuous f) :
    ContinuousOn (Function.uncurry fun ω x => e ω x * jost V ω (f x)) (Ioi 0 ×ˢ univ) := by
  have h : ContinuousOn (fun z : ℝ × X => e z.1 z.2 * jost V z.1 (f z.2)) (Ioi 0 ×ˢ univ) :=
    he.continuousOn.mul (pk_continuousOn_jost_comp hV hf)
  exact h

theorem pk_continuousOn_kernelAB (hV : ShortRange V) {X : Type*} [TopologicalSpace X]
    {e₁ e₂ : ℝ → X → ℂ} {f : X → ℝ} (he₁ : Continuous fun z : ℝ × X => e₁ z.1 z.2)
    (he₂ : Continuous fun z : ℝ × X => e₂ z.1 z.2) (hf : Continuous f) :
    ContinuousOn (Function.uncurry fun ω x => e₁ ω x * coefA V ω (f x) + e₂ ω x * coefB V ω (f x))
      (Ioi 0 ×ˢ univ) := by
  have h : ContinuousOn (fun z : ℝ × X => e₁ z.1 z.2 * coefA V z.1 (f z.2)
      + e₂ z.1 z.2 * coefB V z.1 (f z.2)) (Ioi 0 ×ˢ univ) :=
    (he₁.continuousOn.mul (pk_continuousOn_coefA_comp hV hf)).add
      (he₂.continuousOn.mul (pk_continuousOn_coefB_comp hV hf))
  exact h

theorem continuous_outPacket (hV : ShortRange V) (hc : IsPacket c) (u₀ : ℝ) :
    Continuous (Function.uncurry (outPacket V c u₀)) := by
  have h := (hc.mul_transT hV).pk_continuous_integral (X := ℝ × ℝ)
    (pk_continuousOn_kernelAB hV (X := ℝ × ℝ) (e₁ := fun ω z => cexp (-(I * ω * (z.1 - u₀))))
      (e₂ := fun ω z => cexp (-(I * ω * (z.2 - u₀)))) (f := fun z => (z.2 - z.1) / 2)
      (by fun_prop) (by fun_prop) (by fun_prop))
  refine h.congr fun z => ?_
  exact (outPacket_eq hV hc u₀ z.1 z.2).symm

theorem continuous_outPacketDu (hV : ShortRange V) (hc : IsPacket c) (u₀ : ℝ) :
    Continuous (Function.uncurry (outPacketDu V c u₀)) := by
  have h := (hc.mul_transT hV).pk_continuous_integral (X := ℝ × ℝ)
    (pk_continuousOn_kernelA hV (X := ℝ × ℝ)
      (e := fun ω z => -(I * ω) * cexp (-(I * ω * (z.1 - u₀)))) (f := fun z => (z.2 - z.1) / 2)
      (by fun_prop) (by fun_prop))
  refine h.congr fun z => ?_
  exact (outPacketDu_eq u₀ z.1 z.2).symm

theorem continuous_outPacketDv (hV : ShortRange V) (hc : IsPacket c) (u₀ : ℝ) :
    Continuous (Function.uncurry (outPacketDv V c u₀)) := by
  have h := (hc.mul_transT hV).pk_continuous_integral (X := ℝ × ℝ)
    (pk_continuousOn_kernelB hV (X := ℝ × ℝ)
      (e := fun ω z => -(I * ω) * cexp (-(I * ω * (z.2 - u₀)))) (f := fun z => (z.2 - z.1) / 2)
      (by fun_prop) (by fun_prop))
  refine h.congr fun z => ?_
  exact (outPacketDv_eq u₀ z.1 z.2).symm

/-! ### Derivatives -/

theorem pk_hasDerivAt_phase (ω u₀ u : ℝ) :
    HasDerivAt (fun u : ℝ => cexp (-(I * ω * (u - u₀))))
      (-(I * ω) * cexp (-(I * ω * (u - u₀)))) u := by
  have h1 : HasDerivAt (fun u : ℝ => -(I * ω * ((u : ℂ) - u₀))) (-(I * ω)) u := by
    have := (((hasDerivAt_id' u).ofReal_comp.sub_const (u₀ : ℂ)).const_mul (I * ω)).neg
    exact this.congr_deriv (by simp)
  exact h1.cexp.congr_deriv (by ring)

theorem pk_hasDerivAt_coefA_u (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u v : ℝ) :
    HasDerivAt (fun u : ℝ => coefA V ω ((v - u) / 2))
      (-(1 / 2) * (1 / (2 * I * ω) * (cexp (-(I * ω * ((v - u) / 2 : ℝ))) * V ((v - u) / 2)
        * jost V ω ((v - u) / 2)))) u := by
  have h1 : HasDerivAt (fun u : ℝ => (v - u) / 2) (-(1 / 2)) u :=
    (((hasDerivAt_id' u).const_sub v).div_const 2).congr_deriv (by ring)
  refine (HasDerivAt.scomp u (hasDerivAt_coefA hV hω ((v - u) / 2)) h1).congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

theorem pk_hasDerivAt_coefB_u (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u v : ℝ) :
    HasDerivAt (fun u : ℝ => coefB V ω ((v - u) / 2))
      (-(1 / 2) * (-(1 / (2 * I * ω)) * (cexp (I * ω * ((v - u) / 2 : ℝ)) * V ((v - u) / 2)
        * jost V ω ((v - u) / 2)))) u := by
  have h1 : HasDerivAt (fun u : ℝ => (v - u) / 2) (-(1 / 2)) u :=
    (((hasDerivAt_id' u).const_sub v).div_const 2).congr_deriv (by ring)
  refine (HasDerivAt.scomp u (hasDerivAt_coefB hV hω ((v - u) / 2)) h1).congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

theorem pk_hasDerivAt_coefA_v (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u v : ℝ) :
    HasDerivAt (fun v : ℝ => coefA V ω ((v - u) / 2))
      ((1 / 2) * (1 / (2 * I * ω) * (cexp (-(I * ω * ((v - u) / 2 : ℝ))) * V ((v - u) / 2)
        * jost V ω ((v - u) / 2)))) v := by
  have h1 : HasDerivAt (fun v : ℝ => (v - u) / 2) (1 / 2) v :=
    ((hasDerivAt_id' v).sub_const u).div_const 2
  refine (HasDerivAt.scomp v (hasDerivAt_coefA hV hω ((v - u) / 2)) h1).congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

theorem pk_hasDerivAt_coefB_v (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u v : ℝ) :
    HasDerivAt (fun v : ℝ => coefB V ω ((v - u) / 2))
      ((1 / 2) * (-(1 / (2 * I * ω)) * (cexp (I * ω * ((v - u) / 2 : ℝ)) * V ((v - u) / 2)
        * jost V ω ((v - u) / 2)))) v := by
  have h1 : HasDerivAt (fun v : ℝ => (v - u) / 2) (1 / 2) v :=
    ((hasDerivAt_id' v).sub_const u).div_const 2
  refine (HasDerivAt.scomp v (hasDerivAt_coefB hV hω ((v - u) / 2)) h1).congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

theorem pk_phase_u (ω u₀ u v : ℝ) :
    cexp (-(I * ω * (u - u₀))) * cexp (-(I * ω * ((v - u) / 2 : ℝ)))
      = cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2))) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

theorem pk_phase_v (ω u₀ u v : ℝ) :
    cexp (-(I * ω * (v - u₀))) * cexp (I * ω * ((v - u) / 2 : ℝ))
      = cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2))) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring

theorem pk_hasDerivAt_kernel_du (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u₀ u v : ℝ) :
    HasDerivAt (fun u : ℝ => cexp (-(I * ω * (u - u₀))) * coefA V ω ((v - u) / 2)
        + cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2))
      (-(I * ω) * cexp (-(I * ω * (u - u₀))) * coefA V ω ((v - u) / 2)) u := by
  convert ((pk_hasDerivAt_phase ω u₀ u).mul (pk_hasDerivAt_coefA_u hV hω u v)).add
    ((pk_hasDerivAt_coefB_u hV hω u v).const_mul (cexp (-(I * ω * (v - u₀))))) using 1
  linear_combination (1 / 2 * (1 / (2 * I * ω)) * V ((v - u) / 2) * jost V ω ((v - u) / 2))
    * (pk_phase_u ω u₀ u v) - (1 / 2 * (1 / (2 * I * ω)) * V ((v - u) / 2) * jost V ω ((v - u) / 2))
    * (pk_phase_v ω u₀ u v)

theorem pk_hasDerivAt_kernel_dv (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u₀ u v : ℝ) :
    HasDerivAt (fun v : ℝ => cexp (-(I * ω * (u - u₀))) * coefA V ω ((v - u) / 2)
        + cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2))
      (-(I * ω) * cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2)) v := by
  convert ((pk_hasDerivAt_coefA_v hV hω u v).const_mul (cexp (-(I * ω * (u - u₀))))).add
    ((pk_hasDerivAt_phase ω u₀ v).mul (pk_hasDerivAt_coefB_v hV hω u v)) using 1
  linear_combination -(1 / 2 * (1 / (2 * I * ω)) * V ((v - u) / 2) * jost V ω ((v - u) / 2))
    * (pk_phase_u ω u₀ u v) + (1 / 2 * (1 / (2 * I * ω)) * V ((v - u) / 2) * jost V ω ((v - u) / 2))
    * (pk_phase_v ω u₀ u v)

theorem pk_hasDerivAt_kernel_dvdu (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u₀ u v : ℝ) :
    HasDerivAt (fun v : ℝ => -(I * ω) * cexp (-(I * ω * (u - u₀))) * coefA V ω ((v - u) / 2))
      ((-(V ((v - u) / 2) / 4 : ℝ) * (cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))))
        * jost V ω ((v - u) / 2)) v := by
  convert (pk_hasDerivAt_coefA_v hV hω u v).const_mul (-(I * ω) * cexp (-(I * ω * (u - u₀)))) using 1
  rw [← pk_phase_u ω u₀ u v]
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  push_cast
  field_simp
  ring

theorem pk_hasDerivAt_kernel_dudv (hV : ShortRange V) {ω : ℝ} (hω : 0 < ω) (u₀ u v : ℝ) :
    HasDerivAt (fun u : ℝ => -(I * ω) * cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2))
      ((-(V ((v - u) / 2) / 4 : ℝ) * (cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))))
        * jost V ω ((v - u) / 2)) u := by
  convert (pk_hasDerivAt_coefB_u hV hω u v).const_mul (-(I * ω) * cexp (-(I * ω * (v - u₀)))) using 1
  rw [← pk_phase_v ω u₀ u v]
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  push_cast
  field_simp
  ring

theorem outPacket_potential (u₀ u v : ℝ) :
    ∫ ω : ℝ, (c ω * transT V ω) *
      ((-(V ((v - u) / 2) / 4 : ℝ) * (cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))))
        * jost V ω ((v - u) / 2)) = (-(V ((v - u) / 2) / 4 : ℝ) : ℂ) * outPacket V c u₀ u v := by
  unfold outPacket
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only; ring

/-- The packet solves the mode equation on the whole exterior. -/
theorem isModeSolution_outPacket (hV : ShortRange V) (hc : IsPacket c) (vs u₀ : ℝ) :
    IsModeSolution V vs (outPacket V c u₀) (outPacketDu V c u₀) (outPacketDv V c u₀) := by
  have hT := hc.mul_transT hV
  have hVc := hV.cont
  refine ⟨(continuous_outPacket hV hc u₀).continuousOn, (continuous_outPacketDu hV hc u₀).continuousOn,
    (continuous_outPacketDv hV hc u₀).continuousOn, fun u v _ => ?_, fun u v _ => ?_,
    fun u v _ => ?_, fun u v _ => ?_⟩
  · have h := hT.pk_hasDerivAt_integral
      (pk_continuousOn_kernelAB hV (X := ℝ) (e₁ := fun ω u => cexp (-(I * ω * (u - u₀))))
        (e₂ := fun ω _ => cexp (-(I * ω * (v - u₀)))) (f := fun u => (v - u) / 2)
        (by fun_prop) (by fun_prop) (by fun_prop))
      (pk_continuousOn_kernelA hV (X := ℝ)
        (e := fun ω u => -(I * ω) * cexp (-(I * ω * (u - u₀)))) (f := fun u => (v - u) / 2)
        (by fun_prop) (by fun_prop))
      (fun ω hω u => pk_hasDerivAt_kernel_du hV hω u₀ u v) u
    rw [outPacketDu_eq]
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    exact outPacket_eq hV hc u₀ u v
  · have h := hT.pk_hasDerivAt_integral
      (pk_continuousOn_kernelAB hV (X := ℝ) (e₁ := fun ω _ => cexp (-(I * ω * (u - u₀))))
        (e₂ := fun ω v => cexp (-(I * ω * (v - u₀)))) (f := fun v => (v - u) / 2)
        (by fun_prop) (by fun_prop) (by fun_prop))
      (pk_continuousOn_kernelB hV (X := ℝ)
        (e := fun ω v => -(I * ω) * cexp (-(I * ω * (v - u₀)))) (f := fun v => (v - u) / 2)
        (by fun_prop) (by fun_prop))
      (fun ω hω v => pk_hasDerivAt_kernel_dv hV hω u₀ u v) v
    rw [outPacketDv_eq]
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    exact outPacket_eq hV hc u₀ u v
  · have h := hT.pk_hasDerivAt_integral
      (pk_continuousOn_kernelA hV (X := ℝ)
        (e := fun ω _ => -(I * ω) * cexp (-(I * ω * (u - u₀)))) (f := fun v => (v - u) / 2)
        (by fun_prop) (by fun_prop))
      (pk_continuousOn_kernelJ hV (X := ℝ)
        (e := fun ω v => (-(V ((v - u) / 2) / 4 : ℝ)
          * (cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))))) (f := fun v => (v - u) / 2)
        (by fun_prop) (by fun_prop))
      (fun ω hω v => pk_hasDerivAt_kernel_dvdu hV hω u₀ u v) v
    rw [← outPacket_potential]
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    exact outPacketDu_eq u₀ u v
  · have h := hT.pk_hasDerivAt_integral
      (pk_continuousOn_kernelB hV (X := ℝ)
        (e := fun ω _ => -(I * ω) * cexp (-(I * ω * (v - u₀)))) (f := fun u => (v - u) / 2)
        (by fun_prop) (by fun_prop))
      (pk_continuousOn_kernelJ hV (X := ℝ)
        (e := fun ω u => (-(V ((v - u) / 2) / 4 : ℝ)
          * (cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))))) (f := fun u => (v - u) / 2)
        (by fun_prop) (by fun_prop))
      (fun ω hω u => pk_hasDerivAt_kernel_dudv hV hω u₀ u v) u
    rw [← outPacket_potential]
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    exact outPacketDv_eq u₀ u v

/-! ### Splitting off the asymptotic packets -/

theorem pk_norm_phase (ω s u₀ : ℝ) : ‖cexp (-(I * ω * (s - u₀)))‖ = 1 := by
  rw [Complex.norm_exp]; simp

theorem IsPacket.pk_integrable_kernel (hc : IsPacket c) {G : ℝ → ℝ → ℂ}
    (hG : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ univ)) (s u₀ x : ℝ) :
    Integrable (fun ω : ℝ => c ω * (cexp (-(I * ω * (s - u₀))) * G ω x)) := by
  refine hc.pk_integrable_mul (g := fun ω : ℝ => cexp (-(I * ω * (s - u₀))) * G ω x) ?_
  have h1 : ContinuousOn (fun ω : ℝ => G ω x) (Ioi 0) :=
    ContinuousOn.comp (g := Function.uncurry G) (f := fun ω : ℝ => (ω, x)) hG
      (by fun_prop) fun ω hω => ⟨hω, mem_univ _⟩
  exact ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) h1

theorem IsPacket.pk_norm_kernel_le (hc : IsPacket c) {G : ℝ → ℝ → ℂ} {x e : ℝ}
    (hG : ∀ ω, c ω ≠ 0 → ‖G ω x‖ ≤ e) (s u₀ : ℝ) :
    ‖∫ ω : ℝ, c ω * (cexp (-(I * ω * (s - u₀))) * G ω x)‖ ≤ (∫ ω, ‖c ω‖) * e := by
  refine hc.pk_norm_integral_le (g := fun ω : ℝ => cexp (-(I * ω * (s - u₀))) * G ω x)
    fun ω hω => ?_
  rw [norm_mul, pk_norm_phase, one_mul]
  exact hG ω hω

theorem pk_continuousOn_A1 (hV : ShortRange V) :
    ContinuousOn (Function.uncurry fun ω x => coefA V ω x - 1) (Ioi 0 ×ˢ univ) :=
  (continuousOn_coefA hV).sub continuousOn_const

theorem pk_continuousOn_B0 (hV : ShortRange V) :
    ContinuousOn (Function.uncurry fun ω x => coefB V ω x) (Ioi 0 ×ˢ univ) :=
  continuousOn_coefB hV

theorem pk_continuousOn_Aα (hV : ShortRange V) :
    ContinuousOn (Function.uncurry fun ω x => coefA V ω x - alpha V ω) (Ioi 0 ×ˢ univ) := by
  have h : ContinuousOn (fun z : ℝ × ℝ => alpha V z.1) (Ioi 0 ×ˢ univ) :=
    (continuousOn_alpha hV).comp continuous_fst.continuousOn fun z hz => hz.1
  exact (continuousOn_coefA hV).sub h

theorem pk_continuousOn_Bβ (hV : ShortRange V) :
    ContinuousOn (Function.uncurry fun ω x => coefB V ω x - beta V ω) (Ioi 0 ×ˢ univ) := by
  have h : ContinuousOn (fun z : ℝ × ℝ => beta V z.1) (Ioi 0 ×ˢ univ) :=
    (continuousOn_beta hV).comp continuous_fst.continuousOn fun z hz => hz.1
  exact (continuousOn_coefB hV).sub h

/-- The frequency weight of `∂_u`. -/
theorem IsPacket.pk_mul_freq (hc : IsPacket c) : IsPacket (fun ω => -(I * ω) * c ω) := by
  have h := hc.pk_mul (g := fun ω : ℝ => -(I * ω)) (Continuous.continuousOn (by fun_prop))
  convert h using 2
  ring

theorem IsPacket.pk_integrable_wp (hc : IsPacket c) (s : ℝ) :
    Integrable (fun ω : ℝ => c ω * cexp (-(I * ω * s))) :=
  hc.pk_integrable_mul (g := fun ω : ℝ => cexp (-(I * ω * s)))
    (Continuous.continuousOn (by fun_prop))

theorem outPacket_split_near (hV : ShortRange V) (hc : IsPacket c) (u₀ u v : ℝ) :
    outPacket V c u₀ u v - wp (fun ω => c ω * transT V ω) (u - u₀) =
      (∫ ω : ℝ, (c ω * transT V ω) *
        (cexp (-(I * ω * (u - u₀))) * (coefA V ω ((v - u) / 2) - 1))) +
      ∫ ω : ℝ, (c ω * transT V ω) *
        (cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2)) := by
  have hT := hc.mul_transT hV
  have i1 := hT.pk_integrable_kernel (pk_continuousOn_A1 hV) u u₀ ((v - u) / 2)
  have i2 := hT.pk_integrable_kernel (pk_continuousOn_B0 hV) v u₀ ((v - u) / 2)
  have i3 := hT.pk_integrable_wp (u - u₀)
  rw [sub_eq_iff_eq_add, outPacket_eq hV hc, wp, ← integral_add i1 i2]
  erw [← integral_add (i1.add i2) i3]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]
  push_cast
  ring

theorem outPacketDu_split_near (hV : ShortRange V) (hc : IsPacket c) (u₀ u v : ℝ) :
    outPacketDu V c u₀ u v - wp (fun ω => -(I * ω) * (c ω * transT V ω)) (u - u₀) =
      ∫ ω : ℝ, (-(I * ω) * (c ω * transT V ω)) *
        (cexp (-(I * ω * (u - u₀))) * (coefA V ω ((v - u) / 2) - 1)) := by
  have hT := (hc.mul_transT hV).pk_mul_freq
  have i1 := hT.pk_integrable_kernel (pk_continuousOn_A1 hV) u u₀ ((v - u) / 2)
  have i3 := hT.pk_integrable_wp (u - u₀)
  rw [sub_eq_iff_eq_add, outPacketDu_eq, wp]
  erw [← integral_add i1 i3]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  push_cast
  ring

theorem outPacket_split_far (hV : ShortRange V) (hc : IsPacket c) (u₀ u v : ℝ) :
    outPacket V c u₀ u v - wp (fun ω => c ω * reflR V ω) (v - u₀) =
      ((∫ ω : ℝ, (c ω * transT V ω) *
        (cexp (-(I * ω * (u - u₀))) * (coefA V ω ((v - u) / 2) - alpha V ω))) +
      ∫ ω : ℝ, (c ω * transT V ω) *
        (cexp (-(I * ω * (v - u₀))) * (coefB V ω ((v - u) / 2) - beta V ω)))
      + wp c (u - u₀) := by
  have hT := hc.mul_transT hV
  have i1 := hT.pk_integrable_kernel (pk_continuousOn_Aα hV) u u₀ ((v - u) / 2)
  have i2 := hT.pk_integrable_kernel (pk_continuousOn_Bβ hV) v u₀ ((v - u) / 2)
  have i3 := hc.pk_integrable_wp (u - u₀)
  have i4 := (hc.mul_reflR hV).pk_integrable_wp (v - u₀)
  rw [sub_eq_iff_eq_add, outPacket_eq hV hc, wp, wp, ← integral_add i1 i2]
  erw [← integral_add (i1.add i2) i3, ← integral_add ((i1.add i2).add i3) i4]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]
  by_cases hω : 0 < ω
  · have hα := alpha_ne_zero hV hω
    simp only [transT, reflR]
    push_cast
    field_simp
    ring
  · simp [hc.pk_eq_zero hω]

theorem outPacketDu_split_far (hV : ShortRange V) (hc : IsPacket c) (u₀ u v : ℝ) :
    outPacketDu V c u₀ u v =
      (∫ ω : ℝ, (-(I * ω) * (c ω * transT V ω)) *
        (cexp (-(I * ω * (u - u₀))) * (coefA V ω ((v - u) / 2) - alpha V ω)))
      + wp (fun ω => -(I * ω) * c ω) (u - u₀) := by
  have hT := (hc.mul_transT hV).pk_mul_freq
  have i1 := hT.pk_integrable_kernel (pk_continuousOn_Aα hV) u u₀ ((v - u) / 2)
  have i3 := hc.pk_mul_freq.pk_integrable_wp (u - u₀)
  rw [outPacketDu_eq, wp]
  erw [← integral_add i1 i3]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  by_cases hω : 0 < ω
  · have hα := alpha_ne_zero hV hω
    simp only [transT]
    push_cast
    field_simp
    ring
  · simp [hc.pk_eq_zero hω]

/-- Uniform bounds of the scattering coefficients on the support of a packet. -/
theorem IsPacket.pk_coef_bounds (hV : ShortRange V) (hc : IsPacket c) :
    ∃ C, 0 ≤ C ∧ ∀ ω, c ω ≠ 0 → ∀ x,
      ‖coefA V ω x - 1‖ ≤ C * ∫ y in Iic x, V y ∧
      ‖coefB V ω x‖ ≤ C * ∫ y in Iic x, V y ∧
      ‖coefA V ω x - alpha V ω‖ ≤ C * ∫ y in Ioi x, V y ∧
      ‖coefB V ω x - beta V ω‖ ≤ C * ∫ y in Ioi x, V y := by
  obtain ⟨ω₀, h0, hω₀⟩ := hc.pk_exists_lower
  obtain ⟨C, hC, h⟩ := exists_coef_bounds hV h0
  refine ⟨C, hC, fun ω hω x => (h ω ?_ x).2⟩
  by_contra hlt
  exact hω (hω₀ ω (not_le.1 hlt))

theorem IsPacket.pk_tendsto_kernel (hc : IsPacket c) {G : ℝ → ℝ → ℂ} {e : ℝ → ℝ} {l : Filter ℝ}
    {x s : ℝ → ℝ} (hG : ∀ ω, c ω ≠ 0 → ∀ x, ‖G ω x‖ ≤ e x)
    (he : Tendsto (fun t => e (x t)) l (𝓝 0)) (u₀ : ℝ) :
    Tendsto (fun t => ∫ ω : ℝ, c ω * (cexp (-(I * ω * (s t - u₀))) * G ω (x t))) l (𝓝 0) := by
  refine squeeze_zero_norm (fun t => hc.pk_norm_kernel_le (fun ω hω => hG ω hω (x t)) (s t) u₀) ?_
  simpa using he.const_mul (∫ ω, ‖c ω‖)

/-- At future null infinity the packet is `wp c (u - u₀)`. -/
theorem outPacket_scri_plus (hV : ShortRange V) (hc : IsPacket c) (u₀ u : ℝ) :
    Tendsto (fun v => outPacket V c u₀ u v) atTop (𝓝 (wp c (u - u₀))) := by
  have hT := hc.mul_transT hV
  obtain ⟨C, hC, hb⟩ := hT.pk_coef_bounds hV
  have hx : Tendsto (fun v : ℝ => (v - u) / 2) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-u) tendsto_id).atTop_div_const two_pos
  have he : Tendsto (fun v : ℝ => C * ∫ y in Ioi ((v - u) / 2), V y) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (μ := volume) (f := V) hx).const_mul C
  have h1 := hT.pk_tendsto_kernel (s := fun _ => u) (fun ω hω x => (hb ω hω x).2.2.1) he u₀
  have h2 := hT.pk_tendsto_kernel (s := fun v => v) (fun ω hω x => (hb ω hω x).2.2.2) he u₀
  have h3 : Tendsto (fun v => wp (fun ω => c ω * reflR V ω) (v - u₀)) atTop (𝓝 0) :=
    (wp_tendsto_atTop _).comp (tendsto_atTop_add_const_right atTop (-u₀) tendsto_id)
  have h := ((h1.add h2).add_const (wp c (u - u₀))).add h3
  simp only [add_zero, zero_add] at h
  refine h.congr fun v => ?_
  rw [← outPacket_split_far hV hc]
  ring

/-- Nothing falls through the future horizon. -/
theorem outPacket_horizon (hV : ShortRange V) (hc : IsPacket c) (u₀ v : ℝ) :
    Tendsto (fun u => outPacket V c u₀ u v) atTop (𝓝 0) := by
  have hT := hc.mul_transT hV
  obtain ⟨C, hC, hb⟩ := hT.pk_coef_bounds hV
  have hx : Tendsto (fun u : ℝ => (v - u) / 2) atTop atBot :=
    (tendsto_atBot_add_const_left atTop v tendsto_neg_atTop_atBot).atBot_div_const two_pos
  have he : Tendsto (fun u : ℝ => C * ∫ y in Iic ((v - u) / 2), V y) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Iic_zero (μ := volume) (f := V) hx).const_mul C
  have h1 := hT.pk_tendsto_kernel (s := fun u => u) (fun ω hω x => (hb ω hω x).1) he u₀
  have h2 := hT.pk_tendsto_kernel (s := fun _ => v) (fun ω hω x => (hb ω hω x).2.1) he u₀
  have h3 : Tendsto (fun u => wp (fun ω => c ω * transT V ω) (u - u₀)) atTop (𝓝 0) :=
    (wp_tendsto_atTop _).comp (tendsto_atTop_add_const_right atTop (-u₀) tendsto_id)
  have h := (h1.add h2).add h3
  simp only [add_zero] at h
  refine h.congr fun u => ?_
  rw [← outPacket_split_near hV hc]
  ring

/-- At past null infinity the packet is the reflected one. -/
theorem outPacket_scri_minus (hV : ShortRange V) (hc : IsPacket c) (u₀ v : ℝ) :
    Tendsto (fun u => outPacket V c u₀ u v) atBot
      (𝓝 (wp (fun ω => c ω * reflR V ω) (v - u₀))) := by
  have hT := hc.mul_transT hV
  obtain ⟨C, hC, hb⟩ := hT.pk_coef_bounds hV
  have hx : Tendsto (fun u : ℝ => (v - u) / 2) atBot atTop :=
    (tendsto_atTop_add_const_left atBot v tendsto_neg_atBot_atTop).atTop_div_const two_pos
  have he : Tendsto (fun u : ℝ => C * ∫ y in Ioi ((v - u) / 2), V y) atBot (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (μ := volume) (f := V) hx).const_mul C
  have h1 := hT.pk_tendsto_kernel (s := fun u => u) (fun ω hω x => (hb ω hω x).2.2.1) he u₀
  have h2 := hT.pk_tendsto_kernel (s := fun _ => v) (fun ω hω x => (hb ω hω x).2.2.2) he u₀
  have h3 : Tendsto (fun u => wp c (u - u₀)) atBot (𝓝 0) :=
    (wp_tendsto_atBot _).comp (tendsto_atBot_add_const_right atBot (-u₀) tendsto_id)
  have h := ((h1.add h2).add h3).add_const (wp (fun ω => c ω * reflR V ω) (v - u₀))
  simp only [add_zero, zero_add] at h
  refine h.congr fun u => ?_
  rw [← outPacket_split_far hV hc]
  ring

end Hawking
