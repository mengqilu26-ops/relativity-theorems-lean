import Mathlib

/-!
# Birkhoff's theorem: definitions

Setting: `M` is a smooth four-dimensional manifold (modelled on `EuclideanSpace ℝ (Fin 4)`),
`g` is a smooth Lorentzian metric of signature `(-,+,+,+)` on `M`, and `SO(3)` acts on `M` by
isometries whose non-trivial orbits are spacelike `2`-spheres.  Units `G = c = 1`.

Everything in the statement of the theorem is defined in this file: the Ricci tensor (from the
Christoffel symbols, in coordinates), spherical symmetry, the area radius, the Hawking mass, and
the model metrics (Schwarzschild, Kruskal-Szekeres, Minkowski).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Bundle

noncomputable section

namespace Birkhoff

set_option synthInstance.maxHeartbeats 200000

/-! ## Bilinear forms and curvature in coordinates

`G : E → E →L[ℝ] E →L[ℝ] ℝ` is a metric in a coordinate system on the vector space `E`:
`G x u v = g_x(u, v)`. -/

section Coordinate

/-- A bilinear form is *Lorentzian* (signature `(-,+,…,+)`): it is symmetric, some vector `v` has
`B v v < 0`, and `B` is positive definite on the `B`-orthogonal complement of `v`. -/
structure IsLorentzForm {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  symm : ∀ v w, B v w = B w v
  exists_timelike : ∃ v, B v v < 0 ∧ ∀ w, B v w = 0 → w ≠ 0 → 0 < B w w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric `G` differentiated and arranged as in the Koszul formula, as a bilinear form in
`(v, w)` for fixed `u` (Christoffel symbols of the first kind); see `koszul_apply`:
`Γ(u, v; w) = ½ (∂_u G(v, w) + ∂_v G(u, w) - ∂_w G(u, v))`. -/
def koszul (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x u : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ G x
  (1 / 2 : ℝ) • (D u + D.flip u - (D.flip u).flip)

theorem koszul_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v w : E) :
    koszul G x u v w =
      (1 / 2) * (fderiv ℝ G x u v w + fderiv ℝ G x v u w - fderiv ℝ G x w u v) := by
  simp [koszul]

/-- The Christoffel symbols `Γ_x(u, v) ∈ E` of the metric `G`, i.e. the Levi-Civita connection in
coordinates: `Γ_x(u, v)` is obtained from the functional `koszul G x u v` by raising the index with
the inverse of `G x : E → E*`, so `G_x(Γ_x(u, v), w) = koszul G x u v w`. -/
def christoffel (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x u : E) : E →L[ℝ] E :=
  (G x).inverse ∘L (koszul G x u)

theorem christoffel_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) :
    christoffel G x u v = (G x).inverse (koszul G x u v) := rfl

/-- The Riemann curvature `u ↦ R_x(u, v) w` of the metric `G`; see `curvature_apply`. -/
def curvature (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w : E) : E →L[ℝ] E :=
  fderiv ℝ (fun y ↦ christoffel G y v w) x - fderiv ℝ (fun y ↦ christoffel G y w) x v
    + christoffel G x (christoffel G x v w) - (christoffel G x v) ∘L (christoffel G x w)

/-- The textbook formula `R(u,v)w = ∂_u Γ(v,w) - ∂_v Γ(w,u) + Γ(Γ(v,w),u) - Γ(v,Γ(w,u))`,
i.e. `R(u,v)w = ∇_u ∇_v w - ∇_v ∇_u w` for coordinate-constant fields (recall that `Γ` is symmetric
for a symmetric `G`). -/
theorem curvature_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v w : E) :
    curvature G x v w u = fderiv ℝ (fun y ↦ christoffel G y v w) x u
      - fderiv ℝ (fun y ↦ christoffel G y w) x v u
      + christoffel G x (christoffel G x v w) u - christoffel G x v (christoffel G x w u) := by
  simp [curvature]

/-- The Ricci tensor in coordinates, `Ric_x(v, w) = tr (u ↦ R_x(u, v) w)`. -/
def ricci (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x v w : E) : ℝ :=
  LinearMap.trace ℝ E (curvature G x v w : E →ₗ[ℝ] E)

end Coordinate

/-- The covariant Hessian `∇_a ∇_b ρ = ∂_a ∂_b ρ - Γ^c_ab ∂_c ρ` of a function `ρ` on the plane with
metric `h`. -/
def hess (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) (x a b : ℝ × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ ρ) x a b - fderiv ℝ ρ x (christoffel h x a b)

/-! ## Lorentzian metrics on a four-manifold and their Ricci tensor -/

/-- Model space of the four-manifold. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)
/-- Euclidean three-space, on which `SO(3)` acts in the standard way. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The unit sphere in `ℝ³`. -/
abbrev S2 := Metric.sphere (0 : E3) 1

section Manifold

variable (M : Type*) [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

/-- A smooth Lorentzian metric (signature `(-,+,+,+)`) on the four-manifold `M`. -/
structure LorentzMetric where
  /-- the bilinear form `g_x` on `T_x M` -/
  val (x : M) : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ
  isLorentzForm (x : M) : IsLorentzForm (val x)
  contMDiff : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) x (val x))

variable {M}

/-- The expression of the metric `g` in a (local) parametrisation `ψ : E → M`:
`(ψ^* g)_y(u, v) = g_{ψ y}(dψ_y u, dψ_y v)`. -/
def LorentzMetric.pullback (g : LorentzMetric M) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ψ : E → M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let A : E →L[ℝ] E4 := mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := g.val (ψ y)
  B.bilinearComp A A

theorem LorentzMetric.pullback_apply (g : LorentzMetric M) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ψ : E → M) (y u v : E) :
    g.pullback ψ y u v =
      g.val (ψ y) (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y u) (mfderiv 𝓘(ℝ, E) (𝓡 4) ψ y v) := rfl

/-- The Ricci tensor of `g` at `p`: the coordinate Ricci tensor of `g` in the preferred chart at
`p`.  (Mathlib identifies `T_p M` with `E4` through that chart.)  It does not depend on the chart:
see `LorentzMetric.ricci_pullback` below in the development. -/
def LorentzMetric.ricciTensor (g : LorentzMetric M) (p : M) (u v : TangentSpace (𝓡 4) p) : ℝ :=
  ricci (g.pullback (extChartAt (𝓡 4) p).symm) (extChartAt (𝓡 4) p p) (u : E4) (v : E4)

/-- The vacuum Einstein equations (with zero cosmological constant), `Ric(g) = 0`. -/
def LorentzMetric.IsVacuum (g : LorentzMetric M) : Prop :=
  ∀ (p : M) (u v : TangentSpace (𝓡 4) p), g.ricciTensor p u v = 0

/-- `g⁻¹(dφ, dφ)`, the squared `g`-length of the differential of `φ : M → ℝ`. -/
def LorentzMetric.gradSq (g : LorentzMetric M) (φ : M → ℝ) (p : M) : ℝ :=
  let dφ : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) φ p
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := g.val p
  dφ (B.inverse dφ)

end Manifold

/-! ## Spherical symmetry -/

/-- The rotation group `SO(3)`, as a group of matrices. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The standard action of a rotation on `ℝ³`. -/
def rot (A : SO3) : E3 →L[ℝ] E3 := Matrix.toEuclideanCLM (𝕜 := ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)

/-- The matrix of the rotation by the angle `s` about the `i`-th coordinate axis. -/
def axisMatrix (i : Fin 3) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  match i with
  | 0 => !![1, 0, 0; 0, Real.cos s, -Real.sin s; 0, Real.sin s, Real.cos s]
  | 1 => !![Real.cos s, 0, Real.sin s; 0, 1, 0; -Real.sin s, 0, Real.cos s]
  | 2 => !![Real.cos s, -Real.sin s, 0; Real.sin s, Real.cos s, 0; 0, 0, 1]

/-- The rotation by the angle `s` about the `i`-th coordinate axis. -/
def axisRotation (i : Fin 3) (s : ℝ) : SO3 :=
  ⟨axisMatrix i s, by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    have h := Real.sin_sq_add_cos_sq s
    constructor
    · fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
        simp [axisMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
    · fin_cases i <;> simp [axisMatrix, Matrix.det_fin_three] <;> nlinarith⟩

section Symmetry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [MulAction SO3 M]

/-- The infinitesimal generator at `p` of the rotations about the `i`-th coordinate axis:
the velocity at `s = 0` of `s ↦ axisRotation i s • p`. -/
def generator (i : Fin 3) (p : M) : TangentSpace (𝓡 4) p :=
  let ξ : E4 := mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s : ℝ ↦ axisRotation i s • p) 0 (1 : ℝ)
  ξ

/-- `(M, g)` is *spherically symmetric*: `SO(3)` acts smoothly on `M` by isometries of `g`, and
every non-trivial orbit is a spacelike `2`-sphere.

* `smooth_action`: smoothness of the action `SO(3) × M → M`, tested on smooth families of
  rotations `A : ℝ³ → SO(3)` (these include inverse charts of the three-manifold `SO(3)`).
* `isometry`: each rotation preserves `g`.
* `orbit`: a point `p` is either fixed by all rotations, or its orbit is a `2`-sphere: there is an
  injective `SO(3)`-equivariant map from the unit sphere of `ℝ³` to `M` whose image contains `p`
  (hence is the orbit of `p`).
* `spacelike`: `g` is positive on the non-zero vectors tangent to the orbits, which are the linear
  combinations of the three generators. -/
structure LorentzMetric.IsSphericallySymmetric (g : LorentzMetric M) : Prop where
  smooth_action : ∀ A : E3 → SO3,
    (∀ i j, ContDiff ℝ ∞ (fun z ↦ (A z : Matrix (Fin 3) (Fin 3) ℝ) i j)) →
    ContMDiff (𝓘(ℝ, E3).prod (𝓡 4)) (𝓡 4) ∞ (fun x : E3 × M ↦ A x.1 • x.2)
  isometry : ∀ (A : SO3) (p : M) (u v : TangentSpace (𝓡 4) p),
    g.val (A • p) (mfderiv (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) p u)
      (mfderiv (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) p v) = g.val p u v
  orbit : ∀ p : M, (∀ A : SO3, A • p = p) ∨
    ∃ f : S2 → M, Function.Injective f ∧
      (∀ (A : SO3) (n n' : S2), (n' : E3) = rot A n → f n' = A • f n) ∧ p ∈ Set.range f
  spacelike : ∀ (p : M) (c : Fin 3 → ℝ), (∑ i, c i • generator i p) ≠ 0 →
    0 < g.val p (∑ i, c i • generator i p) (∑ i, c i • generator i p)

/-- The *area radius* `r ≥ 0`: `r² = ½ ∑ᵢ g(ξᵢ, ξᵢ)` where `ξᵢ` are the three generators of the
rotations.  On a round sphere of radius `r` in `ℝ³` the sum of the squared lengths of the three
rotation fields is `2 r²`; for a spherically symmetric metric the orbit of `p` with the induced
metric is the round sphere of radius `r(p)` (see `areaRadius_orbit`), so its area is
`4 π r(p)²`. -/
def LorentzMetric.areaRadius (g : LorentzMetric M) (p : M) : ℝ :=
  √((∑ i, g.val p (generator i p) (generator i p)) / 2)

/-- The *Hawking mass* `m = (r / 2) (1 - g⁻¹(dr, dr))`. -/
def LorentzMetric.hawkingMass (g : LorentzMetric M) (p : M) : ℝ :=
  g.areaRadius p / 2 * (1 - g.gradSq g.areaRadius p)

/-- The set `{r > 0, dr ≠ 0}`. -/
def LorentzMetric.regularSet (g : LorentzMetric M) : Set M :=
  {p | 0 < g.areaRadius p ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g.areaRadius p ≠ 0}

end Symmetry

/-! ## Model metrics -/

/-- The symmetric bilinear form `a dx² + 2 b dx dy + c dy²` on `ℝ × ℝ`. -/
def planarForm (a b c : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  let X : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let XX : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ := X.smulRight X
  let XY : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ := X.smulRight Y
  let YX : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ := Y.smulRight X
  let YY : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ := Y.smulRight Y
  a • XX + b • (XY + YX) + c • YY

theorem planarForm_apply (a b c : ℝ) (u v : ℝ × ℝ) :
    planarForm a b c u v =
      a * (u.1 * v.1) + b * (u.1 * v.2 + u.2 * v.1) + c * (u.2 * v.2) := by
  simp [planarForm]
  ring

/-- The model with corners of the product `(ℝ × ℝ) × S²`. -/
abbrev JW := (𝓘(ℝ, ℝ × ℝ)).prod (𝓡 2)

/-- The differential at `n` of the inclusion `S² ⊂ ℝ³`. -/
def dι (n : S2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) n

/-- The warped product `h + ρ² (dθ² + sin²θ dφ²)` on `(ℝ × ℝ) × S²`, where `h` is a metric on
(an open subset of) `ℝ × ℝ`; the round metric of `S²` is the one induced from `ℝ³`. -/
def warpedMetric (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) (z : (ℝ × ℝ) × S2)
    (u v : TangentSpace JW z) : ℝ :=
  let u' : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) := u
  let v' : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) := v
  h z.1 u'.1 v'.1 + ρ z.1 ^ 2 * ⟪dι z.2 u'.2, dι z.2 v'.2⟫

/-- The `(t, r)` part `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²` of the Schwarzschild metric. -/
def schwarzschildPlane (m : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  planarForm (-(1 - 2 * m / x.2)) 0 (1 - 2 * m / x.2)⁻¹

/-- The area radius of the Kruskal-Szekeres spacetime of mass `m > 0` as a function of `s = U V`:
the unique `r > 0` with `(1 - r/2m) e^{r/2m} = s` (for `s < 1`; see `kruskalRadius_spec`). -/
def kruskalRadius (m s : ℝ) : ℝ :=
  Function.invFunOn (fun r : ℝ ↦ (1 - r / (2 * m)) * Real.exp (r / (2 * m))) (Set.Ioi 0) s

/-- The `(U, V)` part `-(32 m³ / r) e^{-r/2m} dU dV` of the Kruskal-Szekeres metric,
`r = kruskalRadius m (U V)`. -/
def kruskalPlane (m : ℝ) (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  let r := kruskalRadius m (x.1 * x.2)
  planarForm 0 (-(32 * m ^ 3 / r * Real.exp (-r / (2 * m))) / 2) 0

/-- The Minkowski metric `-dt² + |dx|²` on `ℝ × ℝ³`. -/
def minkowski (u v : ℝ × E3) : ℝ := -(u.1 * v.1) + ⟪u.2, v.2⟫

section Isometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

/-- Near `p`, the map `Φ` is an isometry of `(M, g)` onto an open subset of the domain
`D ⊆ (ℝ × ℝ) × S²` with the warped product metric `h + ρ² dΩ²`: it is a local diffeomorphism at `p`
and `g = Φ^*(h + ρ² dΩ²)` near `p`. -/
def IsLocalIsometryToWarped (g : LorentzMetric M) (p : M) (Φ : M → (ℝ × ℝ) × S2)
    (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) : Prop :=
  IsLocalDiffeomorphAt (𝓡 4) JW ∞ Φ p ∧ ∀ᶠ q in nhds p, (Φ q).1 ∈ D ∧
    ∀ u v : TangentSpace (𝓡 4) q,
      g.val q u v = warpedMetric h ρ (Φ q) (mfderiv (𝓡 4) JW Φ q u) (mfderiv (𝓡 4) JW Φ q v)

/-- `(M, g)` is, near `p`, isometric to an open subset of the maximally extended Schwarzschild
spacetime of mass `m`:
* `m > 0`: the Kruskal-Szekeres spacetime `{(U, V, n) : U V < 1} ⊂ ℝ × ℝ × S²`;
* `m = 0`: Minkowski space `ℝ × ℝ³`;
* `m < 0`: the negative mass Schwarzschild metric on `{(t, r, n) : r > 0}`. -/
def IsLocallySchwarzschild (g : LorentzMetric M) (p : M) (m : ℝ) : Prop :=
  (0 < m ∧ ∃ Φ, IsLocalIsometryToWarped g p Φ {x | x.1 * x.2 < 1} (kruskalPlane m)
      (fun x ↦ kruskalRadius m (x.1 * x.2))) ∨
  (m = 0 ∧ ∃ Φ : M → ℝ × E3, IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℝ × E3) ∞ Φ p ∧
    ∀ᶠ q in nhds p, ∀ u v : TangentSpace (𝓡 4) q,
      g.val q u v = minkowski (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) Φ q u)
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) Φ q v)) ∨
  (m < 0 ∧ ∃ Φ, IsLocalIsometryToWarped g p Φ {x | 0 < x.2} (schwarzschildPlane m) (fun x ↦ x.2))

/-- `(M, g)` is *static* near `p` with time function `t`: there is a local one-parameter group `φ` of
isometries near `p` whose velocity field `K` (a Killing field) is timelike, satisfies `dt(K) = 1` and
is orthogonal to the level sets of `t` (hypersurface orthogonality).  These conditions determine `K`
from `g` and `t`; if `g = -f dt² + (terms without dt)` in coordinates `(t, …)`, then `K = ∂_t`.
This is a statement about a neighbourhood of `p` only. -/
def IsStaticNear (g : LorentzMetric M) (p : M) (t : M → ℝ) : Prop :=
  ∃ φ : ℝ → M → M,
    (∀ᶠ x in nhds ((0 : ℝ), p),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun x : ℝ × M ↦ φ x.1 x.2) x) ∧
    (∀ᶠ q in nhds p, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ t q) ∧
    (∀ᶠ q in nhds p, φ 0 q = q) ∧
    (∀ᶠ x : ℝ × ℝ × M in nhds (0, 0, p), φ x.1 (φ x.2.1 x.2.2) = φ (x.1 + x.2.1) x.2.2) ∧
    (∀ᶠ x : ℝ × M in nhds (0, p), ∀ u v : TangentSpace (𝓡 4) x.2,
      g.val (φ x.1 x.2) (mfderiv (𝓡 4) (𝓡 4) (φ x.1) x.2 u) (mfderiv (𝓡 4) (𝓡 4) (φ x.1) x.2 v)
        = g.val x.2 u v) ∧
    ∀ᶠ q in nhds p,
      let K : TangentSpace (𝓡 4) q :=
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s : ℝ ↦ φ s q) 0 (1 : ℝ) : E4)
      g.val q K K < 0 ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) t q K = (1 : ℝ) ∧
        ∀ v : TangentSpace (𝓡 4) q, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) t q v = (0 : ℝ) → g.val q K v = 0

end Isometry

end Birkhoff
