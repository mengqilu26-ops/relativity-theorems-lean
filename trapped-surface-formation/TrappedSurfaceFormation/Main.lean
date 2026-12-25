import TrappedSurfaceFormation.DataComparison
import TrappedSurfaceFormation.ShearEstimate
import TrappedSurfaceFormation.Trapped
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Formation of trapped surfaces from semi-global existence

The main results:

* `expansion_out_le`: in a vacuum development with the a priori bounds `SlabBounds`, an explicit upper
  bound for the outgoing expansion of `S_{a,δ}` in terms of the accumulated shear;
* `isClosedTrappedSurface_of_slabBounds`: in such a development, if the accumulated shear exceeds
  `2 (r₀ - a) / r₀²` along every generator and `δ` is small, `S_{a,δ}` is a closed trapped surface;
* `not_trapped_initially`: if the accumulated shear is less than `2 / r₀` and `δ` is small, no sphere
  of the initial foliation is trapped (no a priori bounds are assumed);
* `trappedSurfaceFormation_of_semiglobalExistence`: `SemiglobalExistence → TrappedSurfaceFormation`.
-/

open Bundle Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Matrix

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl} {r₀ δ a : ℝ} {D : CharDatum r₀ δ} {N : DoubleNull S}

/-- **The outgoing expansion of `S_{a,δ}`** in a development with the bounds `SlabBounds`:
integrate Raychaudhuri's equation along the generators of the last outgoing cone and transport the
shear to it from the initial cone. Here `K' = transportConst K`. -/
theorem expansion_out_le (ha : 0 < a) (har : a < r₀) (hδ : 0 < δ) {K M : ℝ}
    (hdev : IsDevelopment D a S N) (hb : SlabBounds r₀ a δ K S N) (θ : S2)
    (hM : M ≤ ∫ v in (0 : ℝ)..δ, D.shearSq v θ) :
    expansion S dv (a, δ, θ) ≤ 2 / (r₀ - a) + (2 * K) ^ 2 / 2 * δ
      - (r₀ ^ 2 * M - a * r₀ ^ 2 * transportConst K * δ ^ (1 / 2 : ℝ)) / (r₀ - a) ^ 2 := by
  set K' := transportConst K with hK'
  have hρ : 0 < r₀ - a := by linarith
  have haI : a ∈ Icc 0 a := ⟨ha.le, le_rfl⟩
  have h0I : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  -- Raychaudhuri's equation on the last outgoing cone
  have hup := expansion_upper_bound (x := fun v ↦ expansion S dv (a, v, θ))
    (κ := fun v ↦ 2 * deriv (fun s ↦ Real.log (N.Ω (a, s, θ))) v)
    (s := fun v ↦ shearSq S dv (a, v, θ)) (k := 2 * K) hδ.le
    (fun v hv ↦ raychaudhuri N a v θ (hdev.vacuum a haI v hv θ _ _))
    (fun v hv ↦ by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hb.lapse a haI v hv θ) zero_le_two)
    (continuous_shearSq_v N a θ).continuousOn
  rw [expansion_incoming hdev har haI θ] at hup
  -- transport of the shear from the initial cone to the last outgoing cone
  have hlow : ∀ v ∈ Icc 0 δ, r₀ ^ 2 * shearSq S dv (0, v, θ) - a * r₀ ^ 2 * (K' * δ ^ (-(1 / 2) : ℝ))
      ≤ (r₀ - a) ^ 2 * shearSq S dv (a, v, θ) := fun v hv ↦
    shear_lower_bound (e := fun u ↦ shearSq S dv (u, v, θ)) ha.le har
      (fun u _ ↦ (differentiable_shearSq_u N v θ u).hasDerivAt)
      (fun u hu ↦ shear_transport hδ hb hu hv θ (hdev.vacuum u hu v hv θ))
  have hint : r₀ ^ 2 * (∫ v in (0 : ℝ)..δ, shearSq S dv (0, v, θ))
      - a * r₀ ^ 2 * (K' * δ ^ (-(1 / 2) : ℝ)) * δ
      ≤ (r₀ - a) ^ 2 * ∫ v in (0 : ℝ)..δ, shearSq S dv (a, v, θ) := by
    have hc0 := continuous_shearSq_v N 0 θ
    have hca := continuous_shearSq_v N a θ
    have hc2 : Continuous fun v ↦
        r₀ ^ 2 * shearSq S dv (0, v, θ) - a * r₀ ^ 2 * (K' * δ ^ (-(1 / 2) : ℝ)) :=
      (hc0.const_mul (r₀ ^ 2)).sub continuous_const
    have h := intervalIntegral.integral_mono_on (μ := volume) hδ.le (hc2.intervalIntegrable 0 δ)
      ((hca.const_mul ((r₀ - a) ^ 2)).intervalIntegrable 0 δ) hlow
    rw [intervalIntegral.integral_sub ((hc0.const_mul (r₀ ^ 2)).intervalIntegrable 0 δ)
      (continuous_const.intervalIntegrable 0 δ)] at h
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at h
    linarith
  rw [integral_shearSq_eq hδ hdev θ] at hint
  have hpow : δ ^ (-(1 / 2) : ℝ) * δ = δ ^ (1 / 2 : ℝ) := by
    nth_rewrite 2 [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ]
    norm_num
  have hint' : r₀ ^ 2 * M - a * r₀ ^ 2 * K' * δ ^ (1 / 2 : ℝ)
      ≤ (r₀ - a) ^ 2 * ∫ v in (0 : ℝ)..δ, shearSq S dv (a, v, θ) := by
    have h1 : r₀ ^ 2 * M ≤ r₀ ^ 2 * ∫ v in (0 : ℝ)..δ, D.shearSq v θ :=
      mul_le_mul_of_nonneg_left hM (sq_nonneg _)
    have h2 : a * r₀ ^ 2 * (K' * δ ^ (-(1 / 2) : ℝ)) * δ = a * r₀ ^ 2 * K' * δ ^ (1 / 2 : ℝ) := by
      rw [← hpow]; ring
    linarith
  have hfin : (r₀ ^ 2 * M - a * r₀ ^ 2 * K' * δ ^ (1 / 2 : ℝ)) / (r₀ - a) ^ 2
      ≤ ∫ v in (0 : ℝ)..δ, shearSq S dv (a, v, θ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The quantities which must be small, as functions of the length `δ` of the pulse. -/
theorem exists_delta (ha : 0 < a) (har : a < r₀) (K K' : ℝ) {M : ℝ}
    (hM : 2 * (r₀ - a) / r₀ ^ 2 < M) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      2 / (r₀ - a) + (2 * K) ^ 2 / 2 * δ
        - (r₀ ^ 2 * M - a * r₀ ^ 2 * K' * δ ^ (1 / 2 : ℝ)) / (r₀ - a) ^ 2 < 0 ∧
      -(2 / (r₀ - a)) + K * δ ^ (1 / 2 : ℝ) < 0 := by
  have hρ : 0 < r₀ - a := by linarith
  have hr : 0 < r₀ := by linarith
  have hgap : 2 / (r₀ - a) < r₀ ^ 2 * M / (r₀ - a) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)] at hM
    rw [div_lt_div_iff₀ hρ (by positivity)]
    nlinarith [mul_pos hρ (sub_pos.mpr hM)]
  have hcont : Continuous fun δ : ℝ ↦ δ ^ (1 / 2 : ℝ) :=
    Real.continuous_rpow_const (by norm_num)
  have h1 : Tendsto (fun δ : ℝ ↦ 2 / (r₀ - a) + (2 * K) ^ 2 / 2 * δ
        - (r₀ ^ 2 * M - a * r₀ ^ 2 * K' * δ ^ (1 / 2 : ℝ)) / (r₀ - a) ^ 2) (𝓝 0)
      (𝓝 (2 / (r₀ - a) - r₀ ^ 2 * M / (r₀ - a) ^ 2)) := by
    have hc : Continuous (fun δ : ℝ ↦ 2 / (r₀ - a) + (2 * K) ^ 2 / 2 * δ
        - (r₀ ^ 2 * M - a * r₀ ^ 2 * K' * δ ^ (1 / 2 : ℝ)) / (r₀ - a) ^ 2) := by
      exact (continuous_const.add (continuous_const.mul continuous_id)).sub
        ((continuous_const.sub (continuous_const.mul hcont)).div_const _)
    have := hc.tendsto 0
    simpa [Real.zero_rpow] using this
  have h2 : Tendsto (fun δ : ℝ ↦ -(2 / (r₀ - a)) + K * δ ^ (1 / 2 : ℝ)) (𝓝 0)
      (𝓝 (-(2 / (r₀ - a)))) := by
    have hc : Continuous (fun δ : ℝ ↦ -(2 / (r₀ - a)) + K * δ ^ (1 / 2 : ℝ)) :=
      continuous_const.add (continuous_const.mul hcont)
    have := hc.tendsto 0
    simpa [Real.zero_rpow] using this
  have he := (h1.eventually_lt_const (sub_neg.mpr hgap)).and
    (h2.eventually_lt_const (neg_lt_zero.mpr (by positivity : 0 < 2 / (r₀ - a))))
  obtain ⟨δ₀, hδ₀, h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ₀, hδ₀, fun δ hδ hlt ↦ h ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
  exact hlt

/-- **Formation of a trapped surface in a given development.** For every bound `K` and every
`M > 2 (r₀ - a) / r₀²` there is `δ₀ > 0` such that in every vacuum development, with the bounds
`SlabBounds` of constant `K`, of a datum with `δ < δ₀` and accumulated shear at least `M` along
every generator, the sphere `S_{a,δ}` is a closed trapped surface. -/
theorem isClosedTrappedSurface_of_slabBounds (ha : 0 < a) (har : a < r₀) (K : ℝ) {M : ℝ}
    (hM : 2 * (r₀ - a) / r₀ ^ 2 < M) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ D : CharDatum r₀ δ,
      (∀ θ : S2, M ≤ ∫ v in (0 : ℝ)..δ, D.shearSq v θ) →
      ∀ (S : Spacetime IC Cyl) (N : DoubleNull S), IsDevelopment D a S N →
        SlabBounds r₀ a δ K S N → S.IsClosedTrappedSurface (𝓡 2) (sphereAt a δ) := by
  obtain ⟨δ₀, hδ₀, h⟩ := exists_delta ha har K (transportConst K) hM
  refine ⟨δ₀, hδ₀, fun δ hδ hlt D hD S N hdev hb ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h δ hδ hlt
  rw [isClosedTrappedSurface_sphereAt_iff N]
  intro θ
  refine ⟨(expansion_out_le ha har hδ hdev hb θ (hD θ)).trans_lt h1, ?_⟩
  have h3 := (abs_le.mp (hb.incoming_expansion a ⟨ha.le, le_rfl⟩ δ ⟨hδ.le, le_rfl⟩ θ)).2
  linarith

/-- **No trapped surface initially.** If `M' < 2 / r₀`, then for `δ` small no sphere of the initial
foliation is trapped, in any vacuum development of a datum whose accumulated shear is at most `M'`
along every generator. -/
theorem not_trapped_initially (ha : 0 < a) (har : a < r₀) {M' : ℝ} (hM' : M' < 2 / r₀) :
    ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₁ → ∀ D : CharDatum r₀ δ,
      (∀ θ : S2, ∫ v in (0 : ℝ)..δ, D.shearSq v θ ≤ M') →
      ∀ (S : Spacetime IC Cyl) (N : DoubleNull S), IsDevelopment D a S N →
        ∀ v ∈ Icc 0 δ, ¬ S.IsClosedTrappedSurface (𝓡 2) (sphereAt 0 v) := by
  have hr : 0 < r₀ := by linarith
  have h1 : Tendsto (fun δ : ℝ ↦ (1 + δ / r₀) * M') (𝓝 0) (𝓝 M') := by
    have hc : Continuous (fun δ : ℝ ↦ (1 + δ / r₀) * M') := by fun_prop
    have := hc.tendsto 0
    simpa using this
  obtain ⟨δ₁, hδ₁, h⟩ := Metric.eventually_nhds_iff.mp (h1.eventually_lt_const hM')
  refine ⟨δ₁, hδ₁, fun δ hδ hlt D hD S N hdev v hv htr ↦ ?_⟩
  have hsmall : (1 + δ / r₀) * M' < 2 / r₀ := by
    apply h
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hlt
  rw [isClosedTrappedSurface_sphereAt_iff N] at htr
  let θ : S2 := toS2 0
  have h0I : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  -- the lapse is constant on the initial cone
  have hlapse : ∀ s ∈ Icc 0 δ, deriv (fun t ↦ Real.log (N.Ω (0, t, θ))) s = 0 := by
    intro s hs
    have hd : DifferentiableAt ℝ (fun t ↦ Real.log (N.Ω (0, t, θ))) s := by
      refine DifferentiableAt.log ?_ (N.Ω_pos _).ne'
      exact (mfderiv_dv (p := (0, s, θ))
        ((N.Ω_smooth.mdifferentiable (by simp)) (0, s, θ))).differentiableAt
    have h3 := hd.hasDerivAt.hasDerivWithinAt (s := Icc 0 δ)
    have h4 : HasDerivWithinAt (fun t ↦ Real.log (N.Ω (0, t, θ))) 0 (Icc 0 δ) s :=
      (hasDerivWithinAt_const s (Icc 0 δ) (0 : ℝ)).congr
        (fun t ht ↦ by rw [hdev.outgoing_lapse t ht θ, Real.log_one])
        (by rw [hdev.outgoing_lapse s hs θ, Real.log_one])
    exact (uniqueDiffOn_Icc hδ s hs).eq_deriv _ h3 h4
  have hpos := expansion_pos (x := fun v ↦ expansion S dv (0, v, θ))
    (s := fun v ↦ shearSq S dv (0, v, θ)) hδ.le hr
    (fun s hs ↦ by
      have h := raychaudhuri N 0 s θ (hdev.vacuum 0 h0I s hs θ _ _)
      rw [hlapse s hs] at h
      refine h.congr_deriv ?_
      ring)
    (continuous_shearSq_v N 0 θ).continuousOn (fun s _ ↦ shearSq_nonneg N _)
    (by simpa using expansion_incoming hdev har h0I θ)
    ((integral_shearSq_eq hδ hdev θ).trans_le (hD θ)) hsmall v hv
  exact absurd (htr θ).1 (not_lt.mpr hpos.le)

/-- **Christodoulou's trapped surface formation theorem, conditional on semi-global existence.**

Assumed, as the hypothesis `SemiglobalExistence`: the solution exists on the whole slab, and every
development of the data in this gauge satisfies the pointwise bounds `SlabBounds`. (The second part is
true because the solution is unique in this gauge; uniqueness itself is not stated.) The bounds are on
the lapse, the shift, the connection coefficients and one angular derivative of the torsion and of the
shear, with a constant that depends only on `r₀`, `a` and `C`. Among them is the bound on `Ω tr χ̲`,
which gives `tr χ̲ < 0` for small `δ`.

Proved, from the definitions, `Ric = 0` and, for `S_{a,δ}`, these bounds: Raychaudhuri's equation,
the transport equation of the shear along the incoming direction, the resulting lower bound for the shear on the last outgoing cone,
the threshold `2 (r₀ - a) / r₀²` and `tr χ < 0` on `S_{a,δ}`, the closed trapped surface property of
`S_{a,δ}`, and (without the bounds) that no sphere of the initial foliation is trapped. -/
theorem trappedSurfaceFormation_of_semiglobalExistence (H : SemiglobalExistence) :
    TrappedSurfaceFormation := by
  obtain ⟨m, H⟩ := H
  refine ⟨m, fun r₀ a ↦ 2 * (r₀ - a) / r₀ ^ 2, fun r₀ a ha har ↦ ⟨?_, ?_, ?_⟩⟩
  · have hr : 0 < r₀ := by linarith
    rw [div_lt_div_iff₀ (by positivity) hr]
    nlinarith [mul_pos ha hr]
  · intro C M hC hM
    obtain ⟨K, δ₁, hδ₁, hex⟩ := H r₀ a ha har C hC
    obtain ⟨δ₀, hδ₀, htr⟩ := isClosedTrappedSurface_of_slabBounds ha har K hM
    refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ hlt D hD hsh ↦ ?_⟩
    obtain ⟨hdev, hb⟩ := hex δ hδ (hlt.trans_le (min_le_right _ _)) D hD
    exact ⟨hdev, fun S N h ↦ htr δ hδ (hlt.trans_le (min_le_left _ _)) D hsh S N h (hb S N h)⟩
  · intro M' hM'
    exact not_trapped_initially ha har hM'

end ShortPulse
