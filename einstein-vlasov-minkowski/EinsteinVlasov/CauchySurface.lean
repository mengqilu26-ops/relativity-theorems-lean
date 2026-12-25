import EinsteinVlasov.Kinematics

/-! # The slices `{t = const}` are Cauchy surfaces -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

/-- A differentiable future directed causal curve on the parameter interval `(a, b)`. -/
def IsFutureCausalCurve (g : Spacetime → Bil Spacetime) (γ γ' : ℝ → Spacetime) (a b : ℝ) : Prop :=
  ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s ∧ FutureCausal g (γ s) (γ' s)

private theorem hasDerivAt_time {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime} {a b : ℝ}
    (hγ : IsFutureCausalCurve g γ γ' a b) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun s => (γ s).1) (γ' s).1 s :=
  (hγ s hs).1.fst

/-- The time function is strictly increasing along future causal curves. -/
theorem time_strictMonoOn {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime} {a b : ℝ}
    (hγ : IsFutureCausalCurve g γ γ' a b) : StrictMonoOn (fun s => (γ s).1) (Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b)
    (fun s hs => (hasDerivAt_time hγ hs).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [interior_Ioo] at hs
  rw [(hasDerivAt_time hγ hs).deriv]
  exact (hγ s hs).2.2

/-- Along a causal curve the coordinate displacement is controlled by the elapsed time. -/
private theorem norm_sub_le_time {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime} {a b : ℝ}
    (hg : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100)
    (hγ : IsFutureCausalCurve g γ γ' a b) (hpos : ∀ s ∈ Ioo a b, 0 < (γ s).1)
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) (hss : s ≤ s') :
    ‖γ s' - γ s‖ ≤ 2 * ((γ s').1 - (γ s).1) := by
  have hsub : Icc s s' ⊆ Ioo a b := fun u hu => ⟨hs.1.trans_le hu.1, hu.2.trans_lt hs'.2⟩
  have hf : ∀ u ∈ Icc s s', HasDerivAt (fun u => γ u - γ s) (γ' u) u := fun u hu =>
    (hγ u (hsub hu)).1.sub_const _
  have hB : ∀ u ∈ Icc s s',
      HasDerivAt (fun u => 2 * ((γ u).1 - (γ s).1)) (2 * (γ' u).1) u := fun u hu =>
    ((hasDerivAt_time hγ (hsub hu)).sub_const _).const_mul 2
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun u => γ u - γ s)
    (B := fun u => 2 * ((γ u).1 - (γ s).1)) (f' := γ') (B' := fun u => 2 * (γ' u).1)
    (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simp)
    (fun u hu => (hB u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hB u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    (fun u hu => ?_) (right_mem_Icc.2 hss)
  have hu' := hsub (Ico_subset_Icc_self hu)
  exact norm_le_of_causal (hg _ (hpos u hu').le) (hγ u hu').2.1 (hγ u hu').2.2.le

private theorem dist_le_time {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime} {a b : ℝ}
    (hg : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100)
    (hγ : IsFutureCausalCurve g γ γ' a b) (hpos : ∀ s ∈ Ioo a b, 0 < (γ s).1)
    {s s' : ℝ} (hs : s ∈ Ioo a b) (hs' : s' ∈ Ioo a b) :
    dist (γ s) (γ s') ≤ 2 * dist (γ s).1 (γ s').1 := by
  wlog hss : s ≤ s' generalizing s s'
  · rw [dist_comm, dist_comm (γ s).1]
    exact this hs' hs (le_of_not_ge hss)
  rw [dist_comm, dist_comm (γ s).1, dist_eq_norm, Real.dist_eq]
  exact (norm_sub_le_time hg hγ hpos hs hs' hss).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two)

/-- If the time function converges along a filter on the parameter interval, so does the curve. -/
private theorem exists_tendsto_of_time {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime}
    {a b : ℝ} (hg : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100)
    (hγ : IsFutureCausalCurve g γ γ' a b) (hpos : ∀ s ∈ Ioo a b, 0 < (γ s).1)
    {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ s in l, s ∈ Ioo a b) {T : ℝ}
    (hT : Tendsto (fun s => (γ s).1) l (𝓝 T)) : ∃ z : Spacetime, z.1 = T ∧ Tendsto γ l (𝓝 z) := by
  have hc : Cauchy (map γ l) := by
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun p : ℝ × ℝ => 2 * dist (γ p.1).1 (γ p.2).1) (l ×ˢ l) (𝓝 0) := by
      have := ((hT.comp tendsto_fst).dist (hT.comp tendsto_snd)).const_mul 2 (x := l ×ˢ l)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun p => dist_nonneg) ?_ h0
    filter_upwards [hl.prod_mk hl] with p hp using dist_le_time hg hγ hpos hp.1 hp.2
  obtain ⟨z, hz⟩ := cauchy_map_iff_exists_tendsto.1 hc
  exact ⟨z, tendsto_nhds_unique ((continuous_fst.tendsto z).comp hz) hT, hz⟩

/-- A causal curve in `{t > 0}` without past endpoint in `{t > 0}` has a past endpoint on the
initial slice `{t = 0}`. -/
theorem past_endpoint_on_initial_slice {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime}
    {a b : ℝ} (hab : a < b) (hg : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100)
    (hγ : IsFutureCausalCurve g γ γ' a b) (hpos : ∀ s ∈ Ioo a b, 0 < (γ s).1)
    (hinext : ¬∃ z : Spacetime, 0 < z.1 ∧ Tendsto γ (𝓝[>] a) (𝓝 z)) :
    ∃ x : Space, Tendsto γ (𝓝[>] a) (𝓝 (0, x)) := by
  have hl : ∀ᶠ s in 𝓝[>] a, s ∈ Ioo a b := Ioo_mem_nhdsGT hab
  have hT : Tendsto (fun s => (γ s).1) (𝓝[>] a) (𝓝 (sInf ((fun s => (γ s).1) '' Ioo a b))) :=
    (time_strictMonoOn hγ).monotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 hab)
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (hpos s hs).le⟩
  obtain ⟨z, -, hz⟩ := exists_tendsto_of_time hg hγ hpos hl hT
  have hz0 : 0 ≤ z.1 := ge_of_tendsto ((continuous_fst.tendsto z).comp hz)
    (hl.mono fun s hs => (hpos s hs).le)
  rcases hz0.eq_or_lt with h | h
  · refine ⟨z.2, ?_⟩
    rw [show ((0 : ℝ), z.2) = z from Prod.ext h rfl]
    exact hz
  · exact absurd ⟨z, h, hz⟩ hinext

/-- Along a causal curve in `{t > 0}` without future endpoint, `t → ∞`. -/
theorem time_tendsto_atTop {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime}
    {a b : ℝ} (hab : a < b) (hg : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100)
    (hγ : IsFutureCausalCurve g γ γ' a b) (hpos : ∀ s ∈ Ioo a b, 0 < (γ s).1)
    (hinext : ¬∃ z : Spacetime, Tendsto γ (𝓝[<] b) (𝓝 z)) :
    Tendsto (fun s => (γ s).1) (𝓝[<] b) atTop := by
  have hl : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo a b := Ioo_mem_nhdsLT hab
  have hmono := time_strictMonoOn hγ
  have hunb : ¬BddAbove ((fun s => (γ s).1) '' Ioo a b) := fun hbdd => by
    have hT := hmono.monotoneOn.tendsto_nhdsWithin_Ioo_left (nonempty_Ioo.2 hab) hbdd
    obtain ⟨z, -, hz⟩ := exists_tendsto_of_time hg hγ hpos hl hT
    exact hinext ⟨z, hz⟩
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hC⟩ := not_bddAbove_iff.1 hunb C
  filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
  exact hC.le.trans (hmono hs₀ ⟨hs₀.1.trans hs.1, hs.2⟩ hs.1).le

/-- Every inextendible causal curve in `{t > 0}` meets every slice `{t = τ}`, `τ > 0`, exactly
once. -/
theorem existsUnique_slice {g : Spacetime → Bil Spacetime} {γ γ' : ℝ → Spacetime}
    {a b : ℝ} (hab : a < b) (hg : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100)
    (hγ : IsFutureCausalCurve g γ γ' a b) (hpos : ∀ s ∈ Ioo a b, 0 < (γ s).1)
    (hpast : ¬∃ z : Spacetime, 0 < z.1 ∧ Tendsto γ (𝓝[>] a) (𝓝 z))
    (hfut : ¬∃ z : Spacetime, Tendsto γ (𝓝[<] b) (𝓝 z)) {τ : ℝ} (hτ : 0 < τ) :
    ∃! s, s ∈ Ioo a b ∧ (γ s).1 = τ := by
  obtain ⟨x, hx⟩ := past_endpoint_on_initial_slice hab hg hγ hpos hpast
  have h1 : Tendsto (fun s => (γ s).1) (𝓝[>] a) (𝓝 0) := (continuous_fst.tendsto (0, x)).comp hx
  have h2 := time_tendsto_atTop hab hg hγ hpos hfut
  obtain ⟨s₁, hs₁, hs₁'⟩ := ((h1.eventually_lt_const hτ).and (Ioo_mem_nhdsGT hab)).exists
  obtain ⟨s₂, hs₂, hs₂'⟩ := ((h2.eventually_ge_atTop τ).and (Ioo_mem_nhdsLT hab)).exists
  have hcont : ContinuousOn (fun s => (γ s).1) (Ioo a b) := fun s hs =>
    (hasDerivAt_time hγ hs).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsτ⟩ := isPreconnected_Ioo.intermediate_value hs₁' hs₂' hcont ⟨hs₁.le, hs₂⟩
  exact ⟨s, ⟨hs, hsτ⟩, fun s' hs' =>
    (time_strictMonoOn hγ).injOn hs'.1 hs (hs'.2.trans hsτ.symm)⟩

end EinsteinVlasov
