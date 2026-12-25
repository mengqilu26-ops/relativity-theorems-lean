import StaticUniqueness.MaxPrinciple
import StaticUniqueness.Charts

/-!
# The lapse of a static vacuum black hole: `0 ≤ V < 1` and `m > 0`
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace StaticVacuumBlackHole

variable (S : StaticVacuumBlackHole M)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem lapse_int_or_bdry (p : M) : p ∈ (𝓡∂ 3).interior M ∨ p ∈ (𝓡∂ 3).boundary M := by
  have h := ModelWithCorners.interior_union_boundary_eq_univ (I := 𝓡∂ 3) (M := M)
  have : p ∈ (𝓡∂ 3).interior M ∪ (𝓡∂ 3).boundary M := by rw [h]; trivial
  exact this

theorem V_nonneg (p : M) : 0 ≤ S.V p := by
  rcases lapse_int_or_bdry p with h | h
  · exact (S.V_pos p h).le
  · exact (S.V_boundary p h).ge

theorem mem_interior_iff (p : M) : p ∈ (𝓡∂ 3).interior M ↔ 0 < S.V p := by
  refine ⟨S.V_pos p, fun hp => ?_⟩
  rcases lapse_int_or_bdry p with h | h
  · exact h
  · rw [S.V_boundary p h] at hp; exact absurd hp (lt_irrefl _)

theorem mem_boundary_iff (p : M) : p ∈ (𝓡∂ 3).boundary M ↔ S.V p = 0 := by
  refine ⟨S.V_boundary p, fun hp => ?_⟩
  rcases lapse_int_or_bdry p with h | h
  · exact absurd hp (S.V_pos p h).ne'
  · exact h

/-- The lapse tends to `1` at infinity in the asymptotically flat chart. -/
theorem tendsto_V : Tendsto (fun x => S.V (S.e.symm x)) (cocompact E3) (𝓝 1) := by
  obtain ⟨C, R, h⟩ := S.V_asymptotic
  have hn : Tendsto (fun x : E3 => ‖x‖) (cocompact E3) atTop := tendsto_norm_cocompact_atTop
  have h1 : Tendsto (fun x : E3 => 1 - S.m / ‖x‖) (cocompact E3) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hn.const_div_atTop S.m)
  have h2 : Tendsto (fun x : E3 => C / ‖x‖ ^ 2) (cocompact E3) (𝓝 0) :=
    ((tendsto_pow_atTop (two_ne_zero)).comp hn).const_div_atTop C
  have h3 : Tendsto (fun x => S.V (S.e.symm x) - (1 - S.m / ‖x‖)) (cocompact E3) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hn.eventually_gt_atTop R] with x hx
    exact (h x hx).1
  simpa using h3.add h1

theorem lapse_exists_norm_gt {P : E3 → Prop} (h : ∀ᶠ x in cocompact E3, P x) :
    ∃ R : ℝ, ∀ x, R < ‖x‖ → P x := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at h
  obtain ⟨R, hR⟩ := eventually_atTop.1 h
  exact ⟨R, fun x hx => hR _ hx.le x rfl⟩

theorem lapse_isOpen_norm (R : ℝ) : IsOpen {x : E3 | R < ‖x‖} :=
  isOpen_lt continuous_const continuous_norm

/-- Far out, the end lies in the interior; the restricted chart is an interior coordinate system. -/
theorem exists_radius : ∃ R : ℝ, 0 < R ∧ S.e.target ⊇ {x | R < ‖x‖} ∧
    (∀ x, R < ‖x‖ → S.e.symm x ∈ (𝓡∂ 3).interior M) ∧
    (∀ x, R < ‖x‖ → SmoothMetricAt (metricIn S.γ S.e) x) ∧
    (∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ (fun y => S.V (S.e.symm y)) x) ∧
    (∀ x, R < ‖x‖ → laplacian univ (metricIn S.γ S.e) (fun y => S.V (S.e.symm y)) x = 0) ∧
    (∀ x, R < ‖x‖ → ∀ i j, ricci univ (metricIn S.γ S.e) i j x
      = (S.V (S.e.symm x))⁻¹ * hessian univ (metricIn S.γ S.e)
          (fun y => S.V (S.e.symm y)) i j x) := by
  obtain ⟨R₀, hR₀, hT⟩ := S.isEnd.target_eq
  obtain ⟨R₁, hR₁⟩ := lapse_exists_norm_gt
    (S.tendsto_V.eventually (lt_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)))
  set R := max R₀ R₁ with hR
  have hsub : {x : E3 | R < ‖x‖} ⊆ S.e.target := by
    rw [hT]; intro x hx; exact lt_of_le_of_lt (le_max_left R₀ R₁) (show R < ‖x‖ from hx)
  have hint : ∀ x : E3, R < ‖x‖ → S.e.symm x ∈ (𝓡∂ 3).interior M := fun x hx => by
    rw [S.mem_interior_iff]
    have := hR₁ x (lt_of_le_of_lt (le_max_right _ _) hx)
    linarith
  -- the restricted chart
  set U : Set M := S.e.source ∩ S.e ⁻¹' {x | R < ‖x‖} with hU
  have hUo : IsOpen U := S.e.isOpen_inter_preimage (lapse_isOpen_norm R)
  have hc : IsCoord (S.e.restr U) := S.isEnd.isCoord.restr U
  have hcs : (S.e.restr U).source ⊆ (𝓡∂ 3).interior M := by
    intro p hp
    rw [OpenPartialHomeomorph.restr_source, hUo.interior_eq] at hp
    have := hint (S.e p) hp.2.2
    rwa [S.e.left_inv hp.1] at this
  have hct : ∀ x : E3, R < ‖x‖ → x ∈ (S.e.restr U).target := by
    intro x hx
    have hxt := hsub hx
    rw [OpenPartialHomeomorph.restr_target, hUo.interior_eq]
    refine ⟨hxt, S.e.map_target hxt, ?_⟩
    simpa [S.e.right_inv hxt] using hx
  refine ⟨R, lt_of_lt_of_le hR₀ (le_max_left _ _), hsub, hint, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => smoothMetricAt_metricIn _ S.isEnd.isCoord (hsub hx)
  · exact fun x hx => (S.isEnd.isCoord.contDiffOn_comp S.V_smooth).contDiffAt
      (S.e.open_target.mem_nhds (hsub hx))
  · exact fun x hx => S.harmonic _ hc hcs x (hct x hx)
  · exact fun x hx => S.static _ hc hcs x (hct x hx)

theorem isCompact_sublevel {δ : ℝ} (hδ : 0 < δ) : IsCompact {p | S.V p ≤ 1 - δ} := by
  obtain ⟨R, hR⟩ := lapse_exists_norm_gt
    (S.tendsto_V.eventually (lt_mem_nhds (show (1 - δ : ℝ) < 1 by linarith)))
  refine (S.isEnd.compact_compl R).of_isClosed_subset
    (isClosed_le S.V_smooth.continuous continuous_const) ?_
  intro p hp hp'
  have := hR (S.e p) hp'.2
  rw [S.e.left_inv hp'.1] at this
  exact absurd hp (not_le.2 this)

theorem isCompact_superlevel {δ : ℝ} (hδ : 0 < δ) : IsCompact {p | 1 + δ ≤ S.V p} := by
  obtain ⟨R, hR⟩ := lapse_exists_norm_gt
    (S.tendsto_V.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith)))
  refine (S.isEnd.compact_compl R).of_isClosed_subset
    (isClosed_le continuous_const S.V_smooth.continuous) ?_
  intro p hp hp'
  have := hR (S.e p) hp'.2
  rw [S.e.left_inv hp'.1] at this
  exact absurd hp (not_le.2 this)

/-- The set where `V` attains a positive global maximum is open. -/
theorem lapse_isOpen_max {A : ℝ} (hA : 0 < A) (hmax : ∀ p, S.V p ≤ A) :
    IsOpen {p | S.V p = A} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hp : S.V p = A := hp
  obtain ⟨e, he, hpe, hes⟩ := exists_coord_at ((S.mem_interior_iff p).2 (hp ▸ hA))
  have h := harmonic_strong_max (f := S.V ∘ e.symm) (A := A) e.open_target
    (fun x hx => smoothMetricAt_metricIn S.γ he hx) (he.contDiffOn_comp S.V_smooth)
    (S.harmonic e he hes) (fun x _ => hmax _) (e.map_source hpe)
    (by simp [e.left_inv hpe, hp])
  have h2 := (e.continuousAt hpe).eventually h
  filter_upwards [h2, e.open_source.mem_nhds hpe] with q hq hqs
  simpa [e.left_inv hqs] using hq

theorem V_lt_one [ConnectedSpace M] (p : M) : S.V p < 1 := by
  by_contra hcon
  push Not at hcon
  have key : ∃ q, 1 ≤ S.V q ∧ ∀ r, S.V r ≤ S.V q := by
    by_cases h : ∃ q, 1 < S.V q
    · obtain ⟨q, hq⟩ := h
      have hK := S.isCompact_superlevel (δ := S.V q - 1) (by linarith)
      obtain ⟨r, hr, hrm⟩ := hK.exists_isMaxOn ⟨q, by simp⟩ S.V_smooth.continuous.continuousOn
      have hr : 1 + (S.V q - 1) ≤ S.V r := hr
      refine ⟨r, by linarith, fun s => ?_⟩
      by_cases hs : 1 + (S.V q - 1) ≤ S.V s
      · exact hrm hs
      · linarith
    · push Not at h
      exact ⟨p, hcon, fun r => (h r).trans hcon⟩
  obtain ⟨q, hq1, hq⟩ := key
  have hcl : IsClopen {r | S.V r = S.V q} :=
    ⟨isClosed_eq S.V_smooth.continuous continuous_const,
      S.lapse_isOpen_max (by linarith) hq⟩
  have huniv := hcl.eq_univ ⟨q, rfl⟩
  obtain ⟨b, hb⟩ := S.nonempty_boundary
  have h1 : b ∈ {r | S.V r = S.V q} := by rw [huniv]; trivial
  have h1 : S.V b = S.V q := h1
  rw [S.V_boundary b hb] at h1
  linarith

theorem mass_pos [ConnectedSpace M] : 0 < S.m := by
  obtain ⟨R, hR, -, hint, hG, hV, hL, -⟩ := S.exists_radius
  have hlim : Tendsto (fun x => 1 + (-1) * S.V (S.e.symm x)) (cocompact E3) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add (S.tendsto_V.const_mul (-1))
  obtain ⟨c, R', hc, hlow⟩ := exterior_lower_bound (R := R) hG S.metric_asymptotic
    (v := fun x => 1 + (-1) * S.V (S.e.symm x))
    (fun x hx => contDiffAt_const.add (contDiffAt_const.mul (hV x hx)))
    (fun x hx => by rw [laplacian_affine (hV x hx), hL x hx, mul_zero])
    (fun x hx => by have := S.V_lt_one (S.e.symm x); linarith) hlim
  obtain ⟨C, R'', h⟩ := S.V_asymptotic
  have key : ∀ᶠ r : ℝ in atTop, c ≤ S.m + C / r := by
    filter_upwards [eventually_gt_atTop (max R' (max R'' 0))] with r hr
    have h0 : 0 < r := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hr
    have h1 : R' < r := lt_of_le_of_lt (le_max_left _ _) hr
    have h2 : R'' < r := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hr
    set x : E3 := EuclideanSpace.single 0 r with hx
    have hxn : ‖x‖ = r := by simp [hx, abs_of_pos h0]
    have e1 := hlow x (by rwa [hxn])
    have e2 := (abs_le.1 (h x (by rwa [hxn])).1).1
    simp only [hxn] at e1 e2
    have e3 : c / r ≤ S.m / r + C / r ^ 2 := by linarith
    have e4 := mul_le_mul_of_nonneg_left e3 h0.le
    have e5 : r * (c / r) = c := by field_simp
    have e6 : r * (S.m / r + C / r ^ 2) = S.m + C / r := by field_simp
    rwa [e5, e6] at e4
  have hl : Tendsto (fun r : ℝ => S.m + C / r) atTop (𝓝 (S.m + 0)) :=
    tendsto_const_nhds.add (tendsto_id.const_div_atTop C)
  have := ge_of_tendsto hl key
  linarith

theorem contMDiff_plus : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun p => (1 + S.V p) / 2) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (1 + t) / 2) := by fun_prop
  exact h.contMDiff.comp S.V_smooth

theorem contMDiff_minus : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun p => (1 - S.V p) / 2) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (1 - t) / 2) := by fun_prop
  exact h.contMDiff.comp S.V_smooth

/-- The conformal metric `γ₊ = ((1+V)/2)⁴ γ`. -/
def gPlus : Metric M :=
  conformalMetric S.γ (fun p => (1 + S.V p) / 2) S.contMDiff_plus
    (fun p => by have := S.V_nonneg p; linarith)

/-- The conformal metric `γ₋ = ((1-V)/2)⁴ γ`. -/
def gMinus [ConnectedSpace M] : Metric M :=
  conformalMetric S.γ (fun p => (1 - S.V p) / 2) S.contMDiff_minus
    (fun p => by have := S.V_lt_one p; linarith)

end StaticVacuumBlackHole

end StaticUniqueness
