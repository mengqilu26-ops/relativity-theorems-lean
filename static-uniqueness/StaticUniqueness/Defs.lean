import Mathlib

/-!
# Static vacuum black hole uniqueness: definitions

Everything that enters the *statement* of the Israel–Bunting–Masood-ul-Alam theorem lives in this
file.  Curvature is defined by the classical index formulas in local coordinates; an equation "on
the manifold" means that it holds in every smooth local coordinate system.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector `∂ᵢ` of `ℝ³`. -/
abbrev bv (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

/-! ### Curvature in local coordinates -/

/-- Partial derivative `∂ᵢ f`, taken within the set `s`. For interior coordinates `s = univ` and
this is the usual partial derivative; at a boundary point `s` is the closed half-space. -/
def pd (s : Set E3) (i : Fin 3) (f : E3 → ℝ) (x : E3) : ℝ :=
  fderivWithin ℝ f s x (bv i)

/-- A field of `3 × 3` matrices `x ↦ (Gᵢⱼ(x))`, the components of a metric in coordinates. -/
abbrev MetricField := E3 → Matrix (Fin 3) (Fin 3) ℝ

/-- Christoffel symbols `Γᵏᵢⱼ = ½ Gᵏˡ (∂ᵢ Gₗⱼ + ∂ⱼ Gₗᵢ - ∂ₗ Gᵢⱼ)`. -/
def christoffel (s : Set E3) (G : MetricField) (k i j : Fin 3) (x : E3) : ℝ :=
  (1 / 2) * ∑ l, (G x)⁻¹ k l *
    (pd s i (fun y => G y l j) x + pd s j (fun y => G y l i) x - pd s l (fun y => G y i j) x)

/-- Ricci tensor `Rᵢⱼ = ∂ₖ Γᵏᵢⱼ - ∂ⱼ Γᵏᵢₖ + Γᵏₖₗ Γˡᵢⱼ - Γᵏⱼₗ Γˡᵢₖ`. -/
def ricci (s : Set E3) (G : MetricField) (i j : Fin 3) (x : E3) : ℝ :=
  ∑ k, pd s k (christoffel s G k i j) x - ∑ k, pd s j (christoffel s G k i k) x
    + ∑ k, ∑ l, (christoffel s G k k l x * christoffel s G l i j x
        - christoffel s G k j l x * christoffel s G l i k x)

/-- Covariant Hessian `∇ᵢ∇ⱼ f = ∂ᵢ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f`. -/
def hessian (s : Set E3) (G : MetricField) (f : E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  pd s i (pd s j f) x - ∑ k, christoffel s G k i j x * pd s k f x

/-- Laplace–Beltrami operator `Δ f = Gⁱʲ ∇ᵢ∇ⱼ f`. -/
def laplacian (s : Set E3) (G : MetricField) (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, (G x)⁻¹ i j * hessian s G f i j x

/-- Scalar curvature `R = Gⁱʲ Rᵢⱼ`. -/
def scalarCurv (s : Set E3) (G : MetricField) (x : E3) : ℝ :=
  ∑ i, ∑ j, (G x)⁻¹ i j * ricci s G i j x

/-! ### Metrics on a 3-manifold with boundary, read in coordinates -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable (M) in
/-- Smooth Riemannian metrics on the 3-manifold with boundary `M` (smooth up to the boundary). -/
abbrev Metric :=
  ContMDiffRiemannianMetric (𝓡∂ 3) ∞ E3 (fun p : M => TangentSpace (𝓡∂ 3) p)

/-- The components `γ(∂ᵢ, ∂ⱼ)` of the metric `γ` in the parametrization `f : ℝ³ ⊇ s → M`. -/
def pullbackMetric (γ : Metric M) (s : Set E3) (f : E3 → M) : MetricField := fun x =>
  Matrix.of fun i j =>
    γ.inner (f x) (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f s x (bv i))
      (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f s x (bv j))

/-- `e` is a smooth coordinate system of `M` with values in an open subset of `ℝ³`. -/
structure IsCoord (e : OpenPartialHomeomorph M E3) : Prop where
  smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, E3) ∞ e e.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, E3) (𝓡∂ 3) ∞ e.symm e.target

/-- Components of `γ` in the coordinate system `e`. -/
def metricIn (γ : Metric M) (e : OpenPartialHomeomorph M E3) : MetricField :=
  pullbackMetric γ univ e.symm

/-- Components of `γ` in a half-space chart `c` of `M` (used at boundary points). -/
def metricInBdry (γ : Metric M) (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    MetricField :=
  pullbackMetric γ (range (𝓡∂ 3)) (c.extend (𝓡∂ 3)).symm

/-- Second fundamental form of `∂M` with respect to the inward unit normal `ν`, in a half-space
chart in which `∂M = {x⁰ = 0}`: `II(∂ₐ, ∂_b) = γ(∇ₐ∂_b, ν) = Γ⁰ₐ_b / √γ⁰⁰`, for `a, b ≠ 0`. -/
def secondFundamentalForm (γ : Metric M) (c : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    (a b : Fin 3) (x : E3) : ℝ :=
  christoffel (range (𝓡∂ 3)) (metricInBdry γ c) 0 a b x
    / Real.sqrt ((metricInBdry γ c x)⁻¹ 0 0)

/-- `γ` is scalar flat on the interior of `M`. -/
def IsScalarFlat (γ : Metric M) : Prop :=
  ∀ e : OpenPartialHomeomorph M E3, IsCoord e → e.source ⊆ (𝓡∂ 3).interior M →
    ∀ x ∈ e.target, scalarCurv univ (metricIn γ e) x = 0

/-! ### Asymptotic flatness -/

/-- `f = O(|x|⁻ᵃ)` as `|x| → ∞`, with the corresponding decay of first and second derivatives. -/
def DecayO2 (a : ℕ) (f : E3 → ℝ) : Prop :=
  ∃ C R : ℝ, ∀ x : E3, R < ‖x‖ →
    |f x| ≤ C / ‖x‖ ^ a ∧ (∀ i, |pd univ i f x| ≤ C / ‖x‖ ^ (a + 1)) ∧
      ∀ i j, |pd univ i (pd univ j f) x| ≤ C / ‖x‖ ^ (a + 2)

/-- `e` is a diffeomorphism from the complement of a compact subset of `M` onto the complement of a
closed ball in `ℝ³`, and `|x| → ∞` in this chart is the only end of `M`: what is left of `M` after
removing `{|x| > R'}` is compact for every `R'` (for small `R'` this says that the complement of the
domain of `e` is compact). For connected `M` with non-empty boundary and a metric asymptotically
flat in `e` the statement for large `R'` follows from the one for small `R'`; it is spelled out
because it matters for manifolds without boundary, such as `{|x| > R}` itself. -/
structure IsEnd (e : OpenPartialHomeomorph M E3) : Prop where
  isCoord : IsCoord e
  target_eq : ∃ R : ℝ, 0 < R ∧ e.target = {x | R < ‖x‖}
  compact_compl : ∀ R' : ℝ, IsCompact (e.source ∩ e ⁻¹' {x | R' < ‖x‖})ᶜ

/-- `Gᵢⱼ = c δᵢⱼ + O₂(|x|⁻¹)`. -/
def AsymptoticTo (c : ℝ) (G : MetricField) : Prop :=
  ∀ i j, DecayO2 1 (fun x => G x i j - c * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)

/-- The Arnowitt–Deser–Misner flux through the coordinate sphere of radius `r`,
`(16π)⁻¹ ∫_{S_r} (∂ⱼ Gᵢⱼ - ∂ᵢ Gⱼⱼ) νⁱ dA`, as an integral over the unit sphere. -/
def admFlux (G : MetricField) (r : ℝ) : ℝ :=
  (1 / (16 * Real.pi)) * ∫ ν : Metric.sphere (0 : E3) 1,
    (∑ i, ∑ j, (pd univ j (fun y => G y i j) (r • (ν : E3))
      - pd univ i (fun y => G y j j) (r • (ν : E3))) * (ν : E3) i) * r ^ 2
    ∂((volume : Measure E3).toSphere)

/-- The ADM mass of the asymptotically flat metric components `G` is `m`. -/
def HasADMMass (G : MetricField) (m : ℝ) : Prop :=
  Tendsto (admFlux G) atTop (𝓝 m)

/-! ### Static vacuum black hole exteriors -/

variable (M) in
/-- A static vacuum black hole exterior `(Σ, γ, V)` with `Σ = M`: a smooth Riemannian 3-manifold
with nonempty compact boundary and a smooth lapse `V`, positive on the interior, solving the static
vacuum equations `Δ V = 0`, `Ric(γ) = V⁻¹ ∇²V`, with non-degenerate horizon `∂Σ = {V = 0}`, and
asymptotically flat with one end and with `V = 1 - m/|x| + O(|x|⁻²)`.

* The static vacuum equations are equivalent to `Ric(-V² dt² + γ) = 0`: see
  `ricciFlat_staticMetric_iff` in `Spacetime.lean`.
* The horizon must be assumed non-empty: flat space with `V = 1`, `m = 0` satisfies all the other
  conditions.
* The structure is inhabited for every `m > 0`: see `exists_schwarzschild` in `Model.lean`. -/
structure StaticVacuumBlackHole where
  /-- the spatial metric -/
  γ : Metric M
  /-- the static potential (lapse) -/
  V : M → ℝ
  /-- the constant in `V = 1 - m/|x| + O(|x|⁻²)` -/
  m : ℝ
  /-- the asymptotically flat end -/
  e : OpenPartialHomeomorph M E3
  V_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ V
  compact_boundary : IsCompact ((𝓡∂ 3).boundary M)
  nonempty_boundary : ((𝓡∂ 3).boundary M).Nonempty
  V_pos : ∀ p ∈ (𝓡∂ 3).interior M, 0 < V p
  V_boundary : ∀ p ∈ (𝓡∂ 3).boundary M, V p = 0
  nondegenerate : ∀ p ∈ (𝓡∂ 3).boundary M, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) V p ≠ 0
  harmonic : ∀ c : OpenPartialHomeomorph M E3, IsCoord c → c.source ⊆ (𝓡∂ 3).interior M →
    ∀ x ∈ c.target, laplacian univ (metricIn γ c) (V ∘ c.symm) x = 0
  static : ∀ c : OpenPartialHomeomorph M E3, IsCoord c → c.source ⊆ (𝓡∂ 3).interior M →
    ∀ x ∈ c.target, ∀ i j, ricci univ (metricIn γ c) i j x
      = (V (c.symm x))⁻¹ * hessian univ (metricIn γ c) (V ∘ c.symm) i j x
  isEnd : IsEnd e
  metric_asymptotic : AsymptoticTo 1 (metricIn γ e)
  V_asymptotic : DecayO2 2 (fun x => V (e.symm x) - (1 - m / ‖x‖))

/-- `(M, γ, V)` is isometric to the time-symmetric exterior slice of the Schwarzschild solution of
mass `m`, in isotropic coordinates (which, unlike the areal radius, are smooth up to the horizon):
there is a smooth embedding `Φ` of `M` onto `{x ∈ ℝ³ : |x| ≥ m/2}` with
`γ = Φ^* ((1 + m/(2|x|))⁴ δ)` and `V = (1 - m/(2|x|))/(1 + m/(2|x|))`. -/
def IsSchwarzschildSlice (γ : Metric M) (V : M → ℝ) (m : ℝ) : Prop :=
  ∃ Φ : M → E3, ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ ∧ Topology.IsEmbedding Φ ∧
    range Φ = {x | m / 2 ≤ ‖x‖} ∧
    (∀ p, V p = (1 - m / (2 * ‖Φ p‖)) / (1 + m / (2 * ‖Φ p‖))) ∧
    ∀ (p : M) (v w : TangentSpace (𝓡∂ 3) p),
      γ.inner p v w = (1 + m / (2 * ‖Φ p‖)) ^ 4 *
        inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3)

end Manifold

/-! ### The positive mass theorem (rigidity case), as a proposition

This is the only ingredient of the uniqueness theorem that is *not* proved in this development. It
is never declared as an axiom: it appears as an explicit hypothesis of the final theorem. -/

/-- **Rigidity case of the Riemannian positive mass theorem**, for the glued and compactified
manifolds of Bunting and Masood-ul-Alam.

This is *not* the textbook theorem for smooth complete metrics, which does not apply directly: the
glued metric is only `C^{1,1}` across `∂N` and only Lipschitz (`W^{2,p}`, `p < 3`) at the added point.

Let `N` be a connected 3-manifold with compact boundary, with two smooth scalar-flat metrics
`g₁, g₂` which agree on `∂N` and induce opposite second fundamental forms there, so that gluing
`(N, g₁)` to `(N, g₂)` along `∂N` gives a manifold with a `C^{1,1}` metric. Suppose that outside a
compact set `N` is `ℝ³` minus a ball, that `g₁` is asymptotically flat there with zero ADM mass,
and that `|x|⁴ g₂ → c⁴ δ`, `c > 0`, so that the end of `g₂` is compactified by one point at infinity.
The glued and compactified manifold is then complete and asymptotically flat, with one end, zero
scalar curvature and zero mass, hence isometric to Euclidean space.  We only record the consequence
that its first sheet `(N, g₁)` embeds isometrically in `ℝ³`.

References: Schoen–Yau 1979, Witten 1981 (smooth case); Bunting–Masood-ul-Alam 1987, Miao 2002,
McFeron–Székelyhidi 2012 (metrics with a corner along a hypersurface); Lee–LeFloch 2015 (continuous
`W^{1,3}` metrics with non-negative distributional scalar curvature, on spin manifolds). -/
def PositiveMassRigidity.{u} : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] (g₁ g₂ : Metric N)
    (e : OpenPartialHomeomorph N E3) (c : ℝ),
    IsCompact ((𝓡∂ 3).boundary N) →
    -- the two sheets match to first order along the boundary
    (∀ p ∈ (𝓡∂ 3).boundary N, g₁.inner p = g₂.inner p) →
    (∀ φ ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ N, ∀ x ∈ (φ.extend (𝓡∂ 3)).target, x 0 = 0 →
      ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 →
        secondFundamentalForm g₁ φ a b x = - secondFundamentalForm g₂ φ a b x) →
    -- zero scalar curvature
    IsScalarFlat g₁ → IsScalarFlat g₂ →
    -- the first sheet is asymptotically flat with zero mass
    IsEnd e → AsymptoticTo 1 (metricIn g₁ e) → HasADMMass (metricIn g₁ e) 0 →
    -- the end of the second sheet closes up at one point
    0 < c → AsymptoticTo (c ^ 4) (fun x => ‖x‖ ^ 4 • metricIn g₂ e x) →
    ∃ Φ : N → E3, ContMDiff (𝓡∂ 3) 𝓘(ℝ, E3) ∞ Φ ∧ Function.Injective Φ ∧
      ∀ (p : N) (v w : TangentSpace (𝓡∂ 3) p), g₁.inner p v w =
        inner ℝ (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p v : E3) (mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) Φ p w : E3)

end StaticUniqueness
