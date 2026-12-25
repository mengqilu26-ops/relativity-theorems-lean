import ZerothLaw.Horizon
import ZerothLaw.Ricci

/-!
# The zeroth law of black hole mechanics (Bardeen, Carter, Hawking 1973)

The surface gravity of a connected Killing horizon is constant when Einstein's equation holds
with a stress-energy tensor obeying the dominant energy condition.

Main statements:
* `IsKillingHorizon.d_surfaceGravity_eq_neg_ricci`: `dκ(w) = - Ric(K, w)` for `w` tangent to a Killing horizon.
* `IsKillingHorizon.surfaceGravity_along_generator`: `K(κ) = 0`, no field equation needed.
* `IsKillingHorizon.ricci_null_null`: `Ric(K, K) = 0` on a Killing horizon, no field equation needed.
* `zeroth_law_of_ricci`: `κ` is constant on connected subsets of `𝓗` if `Ric(K, w) = 0` for `w`
  tangent to `𝓗`.
* `zeroth_law`, `zeroth_law_exists`: the theorem of Bardeen, Carter and Hawking.
* `zeroth_law_with_lambda`: the same with a cosmological constant.
* `zeroth_law_vacuum`: the case `Ric = 0`.
-/

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

open Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {S : Spacetime I M} {K : Π x : M, TangentSpace I x} {𝓗 : Set M}

/-- `Ric(K, w) = g(∇²_{w,n} K, K)` on a Killing horizon, for `w` tangent to it and
`g(K, n) = 1`. -/
theorem IsKillingHorizon.ricci_eq (h : IsKillingHorizon S K 𝓗) {p : M} (hpH : p ∈ 𝓗)
    {n w : TangentSpace I p} (hn : S.g p (K p) n = 1) (hw : S.g p (K p) w = 0) :
    S.ricci p (K p) w = S.g p (nabla2 S K p w n) (K p) := by
  have hKk := h.killing
  have hnull := (h.null p hpH).2
  rw [ricci_eq_trace, trace_eq_of_hyperplane (RmLin S p (K p) w)
    (S.g p (K p) : TangentSpace I p →ₗ[ℝ] ℝ) ((gForm S p).flip n) (k := K p) (n := n) hn hnull]
  · change S.g p (K p) (Rm S p n (K p) w) = _
    rw [S.symm p, Rm_pair S n (K p) w (K p), nabla2_eq hKk]
  · exact Rm_self S p (K p) w
  · intro v hv
    change Rm S p v (K p) w = S.g p (Rm S p v (K p) w) n • K p
    refine eq_smul_of_orthogonal hn fun z hz ↦ ?_
    rw [← nabla2_eq hKk]
    exact h.nabla2_tangent hpH hv hw hz

/-- **`dκ = - Ric(K, ·)` along a Killing horizon**: `w^μ ∇_μ κ = - R_{μν} K^μ w^ν` for `w` tangent
to `𝓗`, where `κ` is any function smooth near `p` which is the surface gravity on `𝓗`. -/
theorem IsKillingHorizon.d_surfaceGravity_eq_neg_ricci (h : IsKillingHorizon S K 𝓗) {p : M}
    (hpH : p ∈ 𝓗) {κ : M → ℝ} (hκr : FReg I p κ)
    (hκ : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → IsSurfaceGravityAt S K q (κ q))
    {w : TangentSpace I p} (hw : S.g p (K p) w = 0) :
    d% κ p w = - S.ricci p (K p) w := by
  obtain ⟨n, hn⟩ := exists_pair_one (S := S) (h.null p hpH).1
  rw [h.ricci_eq hpH hn hw, h.d_surfaceGravity hpH hκr hκ hn hw]

/-- Near each point of a Killing horizon the surface gravity is the restriction of a smooth
function on spacetime. -/
theorem IsKillingHorizon.exists_smooth_surfaceGravity (h : IsKillingHorizon S K 𝓗) {p : M}
    (hpH : p ∈ 𝓗) : ∃ κ : M → ℝ, FReg I p κ ∧
      ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → IsSurfaceGravityAt S K q (κ q) := by
  obtain ⟨n, hn⟩ := exists_pair_one (S := S) (h.null p hpH).1
  have hKr := h.killing.vreg p
  have h1 := (hKr.cov S hKr).g S (vreg_extend n)
  have h2 := hKr.g S (vreg_extend n)
  have h3 : ∀ᶠ q in 𝓝 p, S.g q (K q) (extend E n q) ≠ 0 :=
    h2.mdiffAt.continuousAt.eventually_ne (by simp [hn])
  refine ⟨fun q ↦ S.g q (S.connection K q (K q)) (extend E n q) / S.g q (K q) (extend E n q),
    ?_, ?_⟩
  · filter_upwards [h1, h2, h3] with q hq1 hq2 hq3
    exact hq1.div₀ hq2 hq3
  · filter_upwards [h3] with q hq3 hqH
    have h4 := h.surfaceGravity_spec hqH
    have h5 : S.g q (S.connection K q (K q)) (extend E n q) / S.g q (K q) (extend E n q)
        = surfaceGravity S K q := by
      rw [h4, map_smul, smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hq3]
    rw [h5]; exact h4

/-- `R_{μν} K^μ K^ν = 0` on a Killing horizon, without any field equation. (In the usual proof this
is Raychaudhuri's equation for the generators, which have no expansion and no shear.) -/
theorem IsKillingHorizon.ricci_null_null (h : IsKillingHorizon S K 𝓗) {p : M} (hpH : p ∈ 𝓗) :
    S.ricci p (K p) (K p) = 0 := by
  obtain ⟨n, hn⟩ := exists_pair_one (S := S) (h.null p hpH).1
  have hnull := (h.null p hpH).2
  rw [h.ricci_eq hpH hn hnull, nabla2_eq h.killing]
  rw [Rm_self]; simp

/-- The surface gravity is constant along the null generators, `K^μ ∇_μ κ = 0`, without any
field equation. -/
theorem IsKillingHorizon.surfaceGravity_along_generator (h : IsKillingHorizon S K 𝓗) {p : M}
    (hpH : p ∈ 𝓗) {κ : M → ℝ} (hκr : FReg I p κ)
    (hκ : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → IsSurfaceGravityAt S K q (κ q)) : d% κ p (K p) = 0 := by
  rw [h.d_surfaceGravity_eq_neg_ricci hpH hκr hκ (h.null p hpH).2, h.ricci_null_null hpH, neg_zero]

/-- If `R_{μν} K^μ w^ν = 0` for all `w` tangent to the Killing horizon `𝓗`, the surface gravity is
locally constant on `𝓗`. -/
theorem IsKillingHorizon.locallyConst_of_ricci (h : IsKillingHorizon S K 𝓗)
    (hR : ∀ p ∈ 𝓗, ∀ w : TangentSpace I p, S.g p (K p) w = 0 → S.ricci p (K p) w = 0)
    {p : M} (hpH : p ∈ 𝓗) :
    ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → surfaceGravity S K q = surfaceGravity S K p := by
  obtain ⟨κ, hκr, hκ⟩ := h.exists_smooth_surfaceGravity hpH
  obtain ⟨U, f, hpU, hf⟩ := h.hypersurface p hpH
  have h1 := locallyConst_of_tangent_deriv hf hpU hpH hκr (by
    filter_upwards [hκr.eventually, eventually_eventually_nhds.2 hκ, hf.isOpen.mem_nhds hpU]
      with q h1 h2 hqU hqH w hw
    have hw' := (h.tangent_iff hf hqU hqH w).1 hw
    rw [h.d_surfaceGravity_eq_neg_ricci hqH h1 h2 hw', hR q hqH w hw', neg_zero])
  filter_upwards [h1, hκ] with q hq1 hq2 hqH
  rw [h.surfaceGravity_eq hqH (hq2 hqH), h.surfaceGravity_eq hpH (hκ.self_of_nhds hpH), hq1 hqH]

/-- If `R_{μν} K^μ w^ν = 0` for all `w` tangent to the Killing horizon `𝓗`, the surface gravity is
constant on every connected subset of `𝓗`. -/
theorem zeroth_law_of_ricci (h : IsKillingHorizon S K 𝓗)
    (hR : ∀ p ∈ 𝓗, ∀ w : TangentSpace I p, S.g p (K p) w = 0 → S.ricci p (K p) w = 0)
    {C : Set M} (hC : IsPreconnected C) (hCH : C ⊆ 𝓗) :
    ∀ p ∈ C, ∀ q ∈ C, surfaceGravity S K p = surfaceGravity S K q := by
  intro p hp q hq
  refine hC.induction₂ (fun x y ↦ surfaceGravity S K x = surfaceGravity S K y) (fun x hx ↦ ?_)
    (fun x y z _ _ _ hxy hyz ↦ hxy.trans hyz) (fun x y _ _ hxy ↦ hxy.symm) hp hq
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h.locallyConst_of_ricci hR (hCH hx)] with y hy hyC using (hy (hCH hyC)).symm

/-- Einstein's equation (with any cosmological constant) and the dominant energy condition force
`R_{μν} K^μ w^ν = 0` for `w` tangent to a Killing horizon of `K`. -/
theorem IsKillingHorizon.ricci_tangent_eq_zero (h : IsKillingHorizon S K 𝓗) {Λ : ℝ}
    {T : StressEnergy I M} (hE : EinsteinEquationWithLambda S Λ T)
    (hT : DominantEnergyCondition S T) :
    ∀ p ∈ 𝓗, ∀ w : TangentSpace I p, S.g p (K p) w = 0 → S.ricci p (K p) w = 0 := by
  intro p hpH w hw
  have hnull := h.null p hpH
  have hpi : (8 * Real.pi) ≠ 0 := by positivity
  -- `T(z, K) = Ric(z, K) / 8π` for `z ⟂ K`
  have hRT : ∀ z : TangentSpace I p, S.g p (K p) z = 0 →
      S.ricci p (K p) z = 8 * Real.pi * T p z (K p) := by
    intro z hz
    have h1 := hE p z (K p)
    rw [S.symm p z, hz] at h1
    rw [ricci_symm]
    linarith
  have hTKK : T p (K p) (K p) = 0 := by
    have h1 := hRT (K p) hnull.2
    rw [h.ricci_null_null hpH] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hpi
  -- `Y = ± K` is future-directed
  obtain ⟨ε, hε, hY⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ S.IsFutureCausal p (ε • K p) := by
    rcases lt_or_gt_of_ne (null_time_ne_zero S hnull) with hlt | hgt
    · exact ⟨1, one_ne_zero, by simpa using ⟨⟨hnull.1, hnull.2.le⟩, hlt⟩⟩
    · refine ⟨-1, by norm_num, ⟨⟨by simpa using hnull.1, ?_⟩, ?_⟩⟩
      · simp [hnull.2]
      · simpa using hgt
  obtain ⟨W, hW, hWc⟩ := hT p _ hY
  -- `W` is orthogonal to `K`, hence proportional to it
  have hWK : S.g p W (K p) = 0 := by rw [hW]; simp [hTKK]
  have hWw : S.g p W w = 0 := by
    rcases hWc with h0 | hWc
    · simp [h0]
    · obtain ⟨c, hc⟩ := causal_eq_smul_null S hWc.1.2 hnull hWK
      rw [hc, map_smul, smul_apply, hw, smul_zero]
  have hTw : T p w (K p) = 0 := by
    rw [hW, map_smul, smul_eq_mul, neg_eq_zero] at hWw
    exact (mul_eq_zero.1 hWw).resolve_left hε
  rw [hRT w hw, hTw, mul_zero]

/-- **Zeroth law of black hole mechanics, with a cosmological constant.** -/
theorem zeroth_law_with_lambda {Λ : ℝ} {T : StressEnergy I M}
    (hE : EinsteinEquationWithLambda S Λ T) (hT : DominantEnergyCondition S T)
    (h : IsKillingHorizon S K 𝓗) {C : Set M} (hC : IsPreconnected C) (hCH : C ⊆ 𝓗) :
    ∀ p ∈ C, ∀ q ∈ C, surfaceGravity S K p = surfaceGravity S K q :=
  zeroth_law_of_ricci h (h.ricci_tangent_eq_zero hE hT) hC hCH

/-- **Zeroth law of black hole mechanics (Bardeen, Carter, Hawking 1973).** Let `(M, g)` be a
spacetime satisfying Einstein's equation `G_{μν} = 8π T_{μν}` with `T` obeying the dominant energy
condition. If `𝓗` is a connected Killing horizon of a Killing field `K`, then the surface gravity
`κ`, defined by `K^ν ∇_ν K^μ = κ K^μ` on `𝓗`, is constant on `𝓗`.

The dimension of `M` is arbitrary. In particular this applies to the event horizon of a
stationary black hole whenever that horizon is a connected Killing horizon: take it for `𝓗`. -/
theorem zeroth_law {T : StressEnergy I M} (hE : EinsteinEquation S T)
    (hT : DominantEnergyCondition S T) (h : IsKillingHorizon S K 𝓗) (hc : IsConnected 𝓗) :
    ∀ p ∈ 𝓗, ∀ q ∈ 𝓗, surfaceGravity S K p = surfaceGravity S K q :=
  zeroth_law_with_lambda (Λ := 0) (fun x v w ↦ by simpa using hE x v w) hT h
    hc.isPreconnected Subset.rfl

/-- **Zeroth law, explicit form.** Under the hypotheses of `zeroth_law` there is one real number
`κ` such that at every point of `𝓗` both `K^ν ∇_ν K^μ = κ K^μ` and
`∇_μ (K^ν K_ν) = -2 κ K_μ`. -/
theorem zeroth_law_exists {T : StressEnergy I M} (hE : EinsteinEquation S T)
    (hT : DominantEnergyCondition S T) (h : IsKillingHorizon S K 𝓗) (hc : IsConnected 𝓗) :
    ∃! κ : ℝ, ∀ p ∈ 𝓗, S.connection K p (K p) = κ • K p ∧
      ∀ v : TangentSpace I p, d% (fun q ↦ S.g q (K q) (K q)) p v = -2 * κ * S.g p (K p) v := by
  obtain ⟨p₀, hp₀⟩ := hc.nonempty
  refine ⟨surfaceGravity S K p₀, fun p hp ↦ ?_, fun κ hκ ↦ ?_⟩
  · have h1 : IsSurfaceGravityAt S K p (surfaceGravity S K p₀) := by
      rw [zeroth_law hE hT h hc p₀ hp₀ p hp]; exact h.surfaceGravity_spec hp
    exact ⟨h1, (h.killing.isSurfaceGravityAt_iff p _).1 h1⟩
  · exact (h.surfaceGravity_eq hp₀ (hκ p₀ hp₀).1).symm

/-- The vacuum case of the zeroth law. -/
theorem zeroth_law_vacuum (hE : ∀ (x : M) (v w : TangentSpace I x), S.ricci x v w = 0)
    (h : IsKillingHorizon S K 𝓗) (hc : IsConnected 𝓗) :
    ∀ p ∈ 𝓗, ∀ q ∈ 𝓗, surfaceGravity S K p = surfaceGravity S K q :=
  zeroth_law_of_ricci h (fun p _ w _ ↦ hE p (K p) w) hc.isPreconnected Subset.rfl

end ZerothLaw

#print axioms ZerothLaw.zeroth_law
#print axioms ZerothLaw.zeroth_law_exists
#print axioms ZerothLaw.zeroth_law_with_lambda
#print axioms ZerothLaw.zeroth_law_vacuum
#print axioms ZerothLaw.scalarCurvature_eq_of_basis
