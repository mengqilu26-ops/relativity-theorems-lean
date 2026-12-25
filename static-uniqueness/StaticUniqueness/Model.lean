import StaticUniqueness.Covariance
import StaticUniqueness.Charts
import StaticUniqueness.ModelB
import StaticUniqueness.ModelC
import StaticUniqueness.ModelF

/-!
# The Schwarzschild exterior satisfies the definition of a static vacuum black hole

This shows that the structure `StaticVacuumBlackHole` is not vacuous.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

namespace ModelM

variable {a : ℝ}

/-- the Euclidean metric on `{a ≤ |x|}` -/
def flatMetric (a : ℝ) [Fact (0 < a)] : Metric (ModelM a) :=
  modelMetric val val_contMDiff mfderiv_val_injective

/-- the conformal factor `1 + a/|x|` -/
def factor (p : ModelM a) : ℝ := 1 + a / ‖p.val‖

theorem comp_val_contMDiff [Fact (0 < a)] {f : E3 → ℝ} (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun p : ModelM a => f p.val) := fun p =>
  (hf p.val p.val_ne).contMDiffAt.comp p (val_contMDiff p)

theorem factor_contMDiff [Fact (0 < a)] :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (factor : ModelM a → ℝ) :=
  comp_val_contMDiff (f := fun x => 1 + a / ‖x‖) fun _ hx =>
    contDiffAt_const.add (model_w_contDiffAt a hx)

theorem factor_pos [h : Fact (0 < a)] (p : ModelM a) : 0 < factor p := by
  have := h.out
  unfold factor
  positivity

/-- the Schwarzschild metric on `{a ≤ |x|}` -/
def metric (a : ℝ) [Fact (0 < a)] : Metric (ModelM a) :=
  conformalMetric (flatMetric a) factor factor_contMDiff factor_pos

theorem metric_inner [Fact (0 < a)] (p : ModelM a) (v w : TangentSpace (𝓡∂ 3) p) :
    (metric a).inner p v w = (1 + a / ‖p.val‖) ^ 4 *
      inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p v : E3)
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p w : E3) := rfl

/-- the Schwarzschild lapse on `{a ≤ |x|}` -/
def lapse (p : ModelM a) : ℝ := modelF a p.val

theorem lapse_contMDiff [h : Fact (0 < a)] :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (lapse : ModelM a → ℝ) :=
  comp_val_contMDiff fun _ hx => modelF_contDiffAt h.out hx

/-- radial derivative of the lapse -/
theorem modelF_fderiv {a : ℝ} (ha : 0 < a) {x : E3} (hx : x ≠ 0) :
    fderiv ℝ (modelF a) x x ≠ 0 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasFDerivAt (modelF a) (fderiv ℝ (modelF a) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((modelF_contDiffAt ha hx).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (1 : ℝ) h1
  have h4 : (modelF a ∘ fun t : ℝ => t • x) =ᶠ[𝓝 1] fun t => (t * ‖x‖ - a) / (t * ‖x‖ + a) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with t ht
    have ht' : 0 < t * ‖x‖ := by positivity
    show (1 - a / ‖t • x‖) / (1 + a / ‖t • x‖) = _
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    field_simp
  have h5 : HasDerivAt (fun t : ℝ => t * ‖x‖ - a) ‖x‖ 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const ‖x‖).sub_const a
  have h6 : HasDerivAt (fun t : ℝ => t * ‖x‖ + a) ‖x‖ 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).mul_const ‖x‖).add_const a
  have h7 := h5.div h6 (by positivity)
  rw [(h3.congr_of_eventuallyEq h4.symm).unique h7]
  have h8 : (‖x‖ * (1 * ‖x‖ + a) - (1 * ‖x‖ - a) * ‖x‖) = 2 * a * ‖x‖ := by ring
  rw [h8]
  positivity

theorem lapse_mfderiv [h : Fact (0 < a)] (p : ModelM a) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (lapse : ModelM a → ℝ) p ≠ 0 := by
  obtain ⟨v, hv⟩ := mfderiv_val_surjective p p.val
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (modelF a) p.val :=
    ((modelF_contDiffAt h.out p.val_ne).contMDiffAt).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp p h1 (mdifferentiableAt_val p)
  rw [mfderiv_eq_fderiv] at h2
  intro h0
  have h3 := DFunLike.congr_fun (h2.symm.trans h0) v
  have h4 : fderiv ℝ (modelF a) p.val (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) (val : ModelM a → E3) p v) = 0 := h3
  rw [hv] at h4
  exact modelF_fderiv h.out p.val_ne h4

theorem lapse_pos [h : Fact (0 < a)] {p : ModelM a} (hp : a < ‖p.val‖) : 0 < lapse p := by
  have h0 := h.out
  have h1 : a / ‖p.val‖ < 1 := (div_lt_one (h0.trans hp)).2 hp
  have h2 : 0 ≤ a / ‖p.val‖ := by positivity
  exact div_pos (by linarith) (by linarith)

theorem lapse_boundary [h : Fact (0 < a)] {p : ModelM a} (hp : ‖p.val‖ = a) : lapse p = 0 := by
  rw [lapse, modelF, hp, div_self h.out.ne', sub_self, zero_div]

/-- the Euclidean coordinates on the interior -/
theorem exists_coord (a : ℝ) [Fact (0 < a)] : ∃ e : OpenPartialHomeomorph (ModelM a) E3,
    IsEnd e ∧ e.target = {x | a < ‖x‖} ∧ (∀ x ∈ e.target, (e.symm x).val = x) ∧
      ∀ x ∈ e.target, metricIn (metric a) e x = modelG a x := by
  obtain ⟨e, he, hsrc, heq, hflat⟩ := exists_coord_of_isometry (flatMetric a) val_contMDiff
    val_injective (fun _ _ _ => rfl)
  have hsymm : ∀ x ∈ e.target, (e.symm x).val = x := fun x hx => by
    rw [← heq, e.right_inv hx]
  have htgt : e.target = {x | a < ‖x‖} := by
    ext x
    constructor
    · intro hx
      have h1 := e.map_target hx
      rw [hsrc, mem_interior_iff, hsymm x hx] at h1
      exact h1
    · intro hx
      have hx' : a < ‖x‖ := hx
      obtain ⟨p, hp⟩ : ∃ p : ModelM a, p.val = x := ⟨⟨x, hx'.le⟩, rfl⟩
      have h1 : p ∈ e.source := by
        rw [hsrc]
        exact (mem_interior_iff _).2 (hp ▸ hx')
      have h2 := e.map_source h1
      rw [heq, hp] at h2
      exact h2
  refine ⟨e, ⟨he, ⟨a, Fact.out, htgt⟩, fun R => ?_⟩, htgt, hsymm, fun x hx => ?_⟩
  · convert isCompact_le (a := a) (max a R) using 1
    ext p
    simp only [mem_compl_iff, mem_inter_iff, mem_preimage, mem_ofPred_eq, hsrc, mem_interior_iff,
      heq, le_max_iff, not_and_or, not_lt]
  · rw [metric, metricIn_conformal]
    show (1 + a / ‖(e.symm x).val‖) ^ 4 • metricIn (flatMetric a) e x = _
    rw [hflat x hx, hsymm x hx]
    rfl

/-- the exterior Schwarzschild slice of mass `2a` -/
def schwarzschild (a : ℝ) [h : Fact (0 < a)] : StaticVacuumBlackHole (ModelM a) where
  γ := metric a
  V := lapse
  m := 2 * a
  e := (exists_coord a).choose
  V_smooth := lapse_contMDiff
  compact_boundary := isCompact_boundary
  nonempty_boundary := nonempty_boundary
  V_pos p hp := lapse_pos ((mem_interior_iff p).1 hp)
  V_boundary p hp := lapse_boundary ((mem_boundary_iff p).1 hp)
  nondegenerate p _ := lapse_mfderiv p
  harmonic c hc hs x hx := (model_coord_equations val_contMDiff hc hx h.out mfderiv_val_injective
    metric_inner ((mem_interior_iff _).1 (hs (c.map_target hx)))).1
  static c hc hs x hx := (model_coord_equations val_contMDiff hc hx h.out mfderiv_val_injective
    metric_inner ((mem_interior_iff _).1 (hs (c.map_target hx)))).2
  isEnd := (exists_coord a).choose_spec.1
  metric_asymptotic i j := by
    obtain ⟨-, h1, -, h2⟩ := (exists_coord a).choose_spec
    refine ((model_decay_G a i j).congr ?_).decayO2 (by norm_num)
    filter_upwards [decay_eventually_gt a] with x hx
    rw [h2 x (by rw [h1]; exact hx)]
  V_asymptotic := by
    obtain ⟨-, h1, h2, -⟩ := (exists_coord a).choose_spec
    refine ((model_decay_F h.out).congr ?_).decayO2 (by norm_num)
    filter_upwards [decay_eventually_gt a] with x hx
    rw [lapse, h2 x (by rw [h1]; exact hx)]

end ModelM

/-- For every `m > 0` there is a static vacuum black hole exterior of mass `m` which is the
exterior Schwarzschild slice. -/
theorem exists_schwarzschild (m : ℝ) (hm : 0 < m) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (S : StaticVacuumBlackHole M),
      S.m = m ∧ IsSchwarzschildSlice S.γ S.V m := by
  have : Fact (0 < m / 2) := ⟨half_pos hm⟩
  have h2 : ∀ r : ℝ, m / (2 * r) = m / 2 / r := fun r => by rw [div_div]
  refine ⟨ModelM (m / 2), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ModelM.schwarzschild (m / 2), ?_, ModelM.val,
    ModelM.val_contMDiff, ModelM.val_isClosedEmbedding.isEmbedding, ModelM.range_val,
    fun p => ?_, fun p v w => ?_⟩
  · show 2 * (m / 2) = m
    ring
  · rw [h2]
    rfl
  · rw [h2]
    exact ModelM.metric_inner p v w

end StaticUniqueness

