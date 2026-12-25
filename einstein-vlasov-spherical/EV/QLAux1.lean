/- Auxiliary lemmas for EV.QL: ODE estimate on small intervals, moduli of continuity, uniformity in time. -/
import EV.Flow

open MeasureTheory Set Filter Topology Real

noncomputable section
namespace EV

/-- A linear differential inequality on a short interval, integrated backwards from `t`. -/
theorem small_ode {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u u' : ℝ → F} {t c δ : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hct : c * t ≤ 1 / 2)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (u' s) s)
    (hb : ∀ s ∈ Icc 0 t, ‖u' s‖ ≤ c * ‖u s‖ + δ) :
    ∀ s ∈ Icc 0 t, ‖u s‖ ≤ 2 * ‖u t‖ + 2 * t * δ := by
  have hcont : ContinuousOn (fun s => ‖u s‖) (Icc 0 t) :=
    fun s hs => (hu s hs).continuousAt.norm.continuousWithinAt
  obtain ⟨s0, hs0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht) hcont
  have key : ‖u s0 - u t‖ ≤ (c * ‖u s0‖ + δ) * ‖s0 - t‖ := by
    refine (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hu s hs).hasDerivWithinAt) (fun s hs => ?_) (right_mem_Icc.2 ht) hs0
    refine (hb s hs).trans ?_
    have := hmax hs
    simp only [mem_ofPred_eq] at this
    gcongr
  have h1 : ‖s0 - t‖ ≤ t := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hs0.1, hs0.2]
  have h2 : ‖u s0‖ ≤ ‖u t‖ + (c * ‖u s0‖ + δ) * t := by
    have a1 : ‖u s0‖ ≤ ‖u t‖ + ‖u s0 - u t‖ := by
      have := norm_add_le (u t) (u s0 - u t); simpa using this
    have a2 : (c * ‖u s0‖ + δ) * ‖s0 - t‖ ≤ (c * ‖u s0‖ + δ) * t := by gcongr
    linarith
  have h3 : c * t * ‖u s0‖ ≤ 1 / 2 * ‖u s0‖ := by gcongr
  intro s hs
  have h4 : ‖u s‖ ≤ ‖u s0‖ := hmax hs
  nlinarith

/-- A bounded uniformly continuous function has a linear modulus up to any error. -/
theorem exists_modulus {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {F : X → Y} (hF : UniformContinuous F) {B : ℝ} (hB : ∀ z, ‖F z‖ ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, 0 ≤ N ∧ ∀ z z', ‖F z - F z'‖ ≤ ε + N * ‖z - z'‖ := by
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuous_iff.1 hF ε hε
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  refine ⟨2 * max B 0 / δ, by positivity, fun z z' => ?_⟩
  by_cases h : ‖z - z'‖ < δ
  · have h1 := H (by rwa [dist_eq_norm] : dist z z' < δ)
    rw [dist_eq_norm] at h1
    have : 0 ≤ 2 * max B 0 / δ * ‖z - z'‖ := by positivity
    linarith
  · push Not at h
    have h1 : ‖F z - F z'‖ ≤ 2 * max B 0 := by
      have := norm_sub_le (F z) (F z')
      have h2 := (hB z).trans (le_max_left B 0)
      have h3 := (hB z').trans (le_max_left B 0)
      linarith
    have h2 : 2 * max B 0 ≤ 2 * max B 0 / δ * ‖z - z'‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; gcongr
    linarith

theorem fderiv_eq_zero_of_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {Q : ℝ} (h : ∀ z, Q < ‖z‖ → g z = 0) : ∀ z, Q < ‖z‖ → fderiv ℝ g z = 0 := by
  intro z hz
  have : g =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy using h y hy
  rw [this.fderiv_eq]; simp

/-- Functions vanishing outside a fixed ball: joint continuity gives uniform continuity in time. -/
theorem eventually_unif {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [SeminormedAddCommGroup Y] {F : ℝ → E → Y} {Q : ℝ}
    (hF : Continuous (fun q : ℝ × E => F q.1 q.2)) (h0 : ∀ t z, Q < ‖z‖ → F t z = 0)
    (t0 : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝 t0, ∀ z, ‖F t z - F t0 z‖ ≤ ε := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨v, hv, H⟩ := (isCompact_closedBall (0:E) Q).mem_uniformity_of_prod (f := F) (s := univ)
    (q := t0) (u := {p | dist p.1 p.2 < ε}) (by exact hF.continuousOn) (mem_univ _)
    (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with t ht z
  by_cases hz : Q < ‖z‖
  · simp [h0 _ z hz, hε.le]
  · have := H t ht z (by simpa using hz)
    simp only [mem_ofPred_eq, dist_eq_norm] at this
    exact this.le

theorem uniformContinuous_of_vanish {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] {F : E → Y} {Q : ℝ}
    (hF : Continuous F) (h0 : ∀ z, Q < ‖z‖ → F z = 0) : UniformContinuous F := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine HasCompactSupport.uniformContinuous_of_continuous ?_ hF
  refine HasCompactSupport.intro (isCompact_closedBall (0:E) Q) fun z hz => h0 z ?_
  simpa using hz

theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

theorem clamp_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp T t = t := by
  simp [clamp, min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_clamp (T : ℝ) : Continuous (clamp T) := by
  unfold clamp; fun_prop

end EV
