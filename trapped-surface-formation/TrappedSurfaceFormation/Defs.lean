/-
Formalization of the statement of Christodoulou's vacuum trapped surface formation theorem:
D. Christodoulou, *The Formation of Black Holes in General Relativity*, EMS, 2009 (arXiv:0805.3880).
See also S. Klainerman and I. Rodnianski, Acta Math. 208 (2012) 211-333 (arXiv:0912.5097).
-/
import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
import MathlibExt.Geometry.Manifold.Lorentzian.TrappedSurface
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Short pulse data, double null developments, and the statement of the theorem

The manifold of double null coordinates is `𝓜 = ℝ × ℝ × S²`, a point being `(u, v, θ)`. A solution
on the slab `0 ≤ u ≤ a`, `0 ≤ v ≤ δ` is a smooth Lorentzian metric on `𝓜` in double null gauge

  `g = -2 Ω² (du ⊗ dv + dv ⊗ du) + γ_{AB} (dθ^A - b^A du) (dθ^B - b^B du)`

which is Ricci flat on the slab. (A solution smooth up to the boundary of the slab extends, as a
metric in this gauge, to an open neighbourhood of the slab, and then to all of `ℝ × ℝ × S²` by
reparametrizing `u` and `v` outside the slab, so nothing is lost by asking for a metric on `𝓜`.)

`∂_v` is the outgoing null normal of the spheres `S_{u,v}` and `∂_u + b` is the incoming one. (In the
canonical coordinates of the monograph the shift is on the outgoing direction instead; the two
systems agree on both initial cones and differ on the slab by diffeomorphisms of the spheres.)

What is formalized is the theorem for Christodoulou's class of data, in which angular derivatives of
the shear cost no power of `δ`. The order `m` of the bounds is not made explicit, and the larger class
of data of Klainerman and Rodnianski is not covered.
-/

open Bundle Set Filter Topology MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Matrix

noncomputable section

namespace ShortPulse

open Lorentzian

/-! ### The manifold of double null coordinates -/

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

/-- The unit sphere `S²`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- The model space of the tangent spaces of `S²`. -/
abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The manifold `𝓜 = ℝ × ℝ × S²` of double null coordinates `(u, v, θ)`. -/
abbrev Cyl : Type := ℝ × ℝ × S2

/-- The model with corners of `𝓜`. -/
abbrev IC : ModelWithCorners ℝ (ℝ × ℝ × E2) (ModelProd ℝ (ModelProd ℝ E2)) :=
  𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))

/-- The sphere `S_{u,v} = {(u, v, θ) : θ ∈ S²}`. -/
def sphereAt (u v : ℝ) : S2 → Cyl := fun θ ↦ (u, v, θ)

/-- The coordinate vector field `∂_v`. -/
def dv : Π p : Cyl, TangentSpace IC p := fun _ ↦ ((0, 1, 0) : ℝ × ℝ × E2)

/-- A vector `w ∈ T_θ S²` as a vector tangent to `S_{u,v}` at `p = (u, v, θ)`. -/
def ang (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2) : TangentSpace IC p :=
  ((0, 0, w) : ℝ × ℝ × E2)

/-- The vector field `∂_u + b`, for a vector field `b` tangent to the spheres. -/
def duShift (b : Π p : Cyl, TangentSpace (𝓡 2) p.2.2) : Π p : Cyl, TangentSpace IC p :=
  fun p ↦ ((1, 0, b p) : ℝ × ℝ × E2)

/-- A basis of `T_θ S²`. The traces and norms below do not depend on this choice. -/
def bas (θ : S2) (i : Fin 2) : TangentSpace (𝓡 2) θ :=
  (EuclideanSpace.single i (1 : ℝ) : E2)

/-- The differential of the inclusion `S² → ℝ³`. -/
def dincl (θ : S2) : TangentSpace (𝓡 2) θ →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) θ

/-- The round metric of the unit sphere. -/
def round (θ : S2) (w w' : TangentSpace (𝓡 2) θ) : ℝ := ⟪dincl θ w, dincl θ w'⟫

/-- The derivative of a function on `S²` at `θ` in the direction `w ∈ T_θ S²`. -/
def sphereDeriv (f : S2 → ℝ) (θ : S2) (w : TangentSpace (𝓡 2) θ) : ℝ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f θ w

/-! ### Traces with respect to a metric on a two-dimensional space

`G` is the Gram matrix of the metric and `K` the matrix of a bilinear form in the same basis. -/

/-- The trace `tr_G K = G^{AB} K_{AB}`. -/
def gTr (G K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := (G⁻¹ * K).trace

/-- The squared norm `|K̂|²_G = |K|²_G - (tr_G K)² / 2` of the traceless part of a symmetric `K`,
where `|K|²_G = G^{AC} G^{BD} K_{AB} K_{CD}`. -/
def gShearSq (G K : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (G⁻¹ * K * (G⁻¹ * K)).trace - (gTr G K) ^ 2 / 2

/-- The product `⟨K̂, L̂⟩_G = G^{AC} G^{BD} K_{AB} L_{CD} - tr_G K tr_G L / 2` of traceless parts. -/
def gPair (G K L : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (G⁻¹ * K * (G⁻¹ * L)).trace - gTr G K * gTr G L / 2

/-! ### Geometry of the spheres in a spacetime structure on `𝓜` -/

section Geometry

variable (S : Spacetime IC Cyl)

/-- The Gram matrix at `p = (u, v, θ)` of the metric `γ` induced on `S_{u,v}`. -/
def gram (p : Cyl) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ S.g p (ang p (bas p.2.2 i)) (ang p (bas p.2.2 j))

/-- The matrix at `p` of the null second fundamental form `(X, Y) ↦ g(∇_X L, Y)` of `S_{u,v}`
along a vector field `L`. -/
def nullForm (L : Π p : Cyl, TangentSpace IC p) (p : Cyl) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ S.g p (S.connection L p (ang p (bas p.2.2 i))) (ang p (bas p.2.2 j))

/-- The expansion at `p` of the sphere `S_{u,v}` through `p` along `L`: the trace of the null
second fundamental form. For `L = ∂_v` this is `Ω tr χ`, for `L = ∂_u + b` it is `Ω tr χ̲`. -/
def expansion (L : Π p : Cyl, TangentSpace IC p) (p : Cyl) : ℝ :=
  gTr (gram S p) (nullForm S L p)

/-- The squared norm at `p` of the shear of `S_{u,v}` along `L`. For `L = ∂_v` this is
`Ω² |χ̂|²`. -/
def shearSq (L : Π p : Cyl, TangentSpace IC p) (p : Cyl) : ℝ :=
  gShearSq (gram S p) (nullForm S L p)

/-- **Double null gauge.** The metric has the form
`-2 Ω² (du ⊗ dv + dv ⊗ du) + γ_{AB} (dθ^A - b^A du) (dθ^B - b^B du)` with `γ` positive definite:
`∂_v` and `∂_u + b` are future directed null vector fields orthogonal to the spheres `S_{u,v}`,
their product is `-2 Ω²`, and the spheres are spacelike. -/
structure DoubleNull where
  /-- The lapse `Ω`. -/
  Ω : Cyl → ℝ
  /-- The shift `b`, tangent to the spheres. -/
  b : Π p : Cyl, TangentSpace (𝓡 2) p.2.2
  Ω_pos : ∀ p, 0 < Ω p
  Ω_smooth : ContMDiff IC 𝓘(ℝ, ℝ) ∞ Ω
  shift_smooth : ContMDiff IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
    fun p ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) p (duShift b p)
  out_future_null : ∀ p, S.IsFutureNull p (dv p)
  out_normal : ∀ p w, S.g p (dv p) (ang p w) = 0
  in_future_null : ∀ p, S.IsFutureNull p (duShift b p)
  in_normal : ∀ p w, S.g p (duShift b p) (ang p w) = 0
  lapse : ∀ p, S.g p (dv p) (duShift b p) = -2 * Ω p ^ 2
  spacelike : ∀ p w, w ≠ 0 → 0 < S.g p (ang p w) (ang p w)

end Geometry

/-! ### Characteristic data -/

/-- The radial projection `ℝ³ ∖ {0} → S²` (with an arbitrary value at `0`). -/
def toS2 (x : E3) : S2 :=
  if h : x = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

/-- **Characteristic data on the outgoing cone** `H₀ = {u = 0, 0 ≤ v ≤ δ}`, normalized by `Ω = 1`,
which continue the data of the Minkowski light cone of radius `r₀`.

The datum is the family `v ↦ γ_v` of metrics induced on the spheres `S_{0,v}`, all identified with
`S²` along the null generators. A symmetric two-tensor on `S²` is written as a function
`x ↦ h v x` on `ℝ³ ∖ {0}`, homogeneous of degree zero, with values in the bilinear forms on `ℝ³`
that vanish on the radial direction; on tangent vectors of `S²` at `θ` it is `h v θ`.

Since `h` is smooth across `v = 0` and Minkowskian for `v ≤ 0`, the shear vanishes to infinite order
at `v = 0`: as in the monograph and in Klainerman-Rodnianski, the spacetime is Minkowskian for `v < 0`.

The free part of the datum is the shear `χ̂₀`, the traceless part of `½ ∂_v γ_v`; the trace part is
fixed by the constraint equation `∂_v tr χ = - ½ (tr χ)² - |χ̂|²`, the `(v, v)` component of the
Einstein vacuum equations. -/
structure CharDatum (r₀ δ : ℝ) where
  /-- The metrics `γ_v`. -/
  h : ℝ → E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × E3 ↦ h z.1 z.2) {z | z.2 ≠ 0}
  homogeneous : ∀ (v : ℝ) (x : E3) (t : ℝ), 0 < t → h v (t • x) = h v x
  radial : ∀ (v : ℝ) (x y : E3), h v x x y = 0
  symm : ∀ (v : ℝ) (x y z : E3), h v x y z = h v x z y
  pos : ∀ v ∈ Icc 0 δ, ∀ (θ : S2) (w : TangentSpace (𝓡 2) θ), w ≠ 0 →
    0 < h v θ (dincl θ w) (dincl θ w)
  /-- For `v ≤ 0` the datum is that of the Minkowski light cone, `γ_v = (r₀ + v)² γ̊`. -/
  minkowski : ∀ v ∈ Ioc (-r₀) 0, ∀ (θ : S2) (w w' : TangentSpace (𝓡 2) θ),
    h v θ (dincl θ w) (dincl θ w') = (r₀ + v) ^ 2 * round θ w w'
  /-- The constraint `∂_v tr χ = - ½ (tr χ)² - |χ̂|²`. -/
  constraint : ∀ v ∈ Icc 0 δ, ∀ θ : S2,
    let G : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
      Matrix.of fun i j ↦ h s θ (dincl θ (bas θ i)) (dincl θ (bas θ j))
    let K : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
      Matrix.of fun i j ↦ deriv (fun t ↦ G t i j) s / 2
    deriv (fun s ↦ gTr (G s) (K s)) v = -(gTr (G v) (K v)) ^ 2 / 2 - gShearSq (G v) (K v)

namespace CharDatum

variable {r₀ δ : ℝ} (D : CharDatum r₀ δ)

/-- The Gram matrix of `γ_v` at `θ`. -/
def gram (v : ℝ) (θ : S2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ D.h v θ (dincl θ (bas θ i)) (dincl θ (bas θ j))

/-- The matrix of `χ = ½ ∂_v γ_v` at `θ`. -/
def chi (v : ℝ) (θ : S2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ D.gram s θ i j) v / 2

/-- The expansion `tr χ` of the datum. -/
def trChi (v : ℝ) (θ : S2) : ℝ := gTr (D.gram v θ) (D.chi v θ)

/-- The squared norm `|χ̂₀|²` of the shear of the datum. -/
def shearSq (v : ℝ) (θ : S2) : ℝ := gShearSq (D.gram v θ) (D.chi v θ)

/-- The shear `χ̂₀ = ½ ∂_v γ_v - ½ tr χ γ_v` of the datum, as a homogeneous function on `ℝ³ ∖ {0}`
with values in bilinear forms. -/
def shear (v : ℝ) (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • deriv (fun s ↦ D.h s x) v - (D.trChi v (toS2 x) / 2) • D.h v x

set_option synthInstance.maxHeartbeats 400000 in
/-- **Short pulse bounds of order `m`**: `χ̂₀` and its derivatives `(δ ∂_v)^j ∇^k χ̂₀`, `j + k ≤ m`,
are bounded by `C δ^{-1/2}` on `H₀`. -/
def ShortPulseBounds (m : ℕ) (C : ℝ) : Prop :=
  ∀ j k : ℕ, j + k ≤ m → ∀ v ∈ Icc 0 δ, ∀ θ : S2,
    δ ^ j * ‖iteratedFDeriv ℝ k (fun x ↦ iteratedDeriv j (fun s ↦ D.shear s x) v) (θ : E3)‖ ≤
      C * δ ^ (-(1 / 2) : ℝ)

end CharDatum

/-! ### Developments on the slab -/

/-- **Vacuum development on the slab** `0 ≤ u ≤ a`, `0 ≤ v ≤ δ`. The metric is Ricci flat on the
slab, it induces the datum `D` on the outgoing cone `u = 0`, and it induces on the incoming cone
`v = 0` the data of the Minkowski light cone whose section `S_{u,0}` is the round sphere of radius
`r₀ - u`: there `γ = (r₀ - u)² γ̊`, `Ω = 1`, `b = 0`, `χ = (r₀ - u) γ̊` and the torsion vanishes. -/
structure IsDevelopment {r₀ δ : ℝ} (D : CharDatum r₀ δ) (a : ℝ) (S : Spacetime IC Cyl)
    (N : DoubleNull S) : Prop where
  vacuum : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ (θ : S2) (x y : TangentSpace IC ((u, v, θ) : Cyl)),
    S.ricci (u, v, θ) x y = 0
  outgoing_metric : ∀ v ∈ Icc 0 δ, ∀ (θ : S2) (w w' : TangentSpace (𝓡 2) θ),
    S.g (0, v, θ) (ang (0, v, θ) w) (ang (0, v, θ) w') = D.h v θ (dincl θ w) (dincl θ w')
  outgoing_lapse : ∀ v ∈ Icc 0 δ, ∀ θ : S2, N.Ω (0, v, θ) = 1
  incoming_metric : ∀ u ∈ Icc 0 a, ∀ (θ : S2) (w w' : TangentSpace (𝓡 2) θ),
    S.g (u, 0, θ) (ang (u, 0, θ) w) (ang (u, 0, θ) w') = (r₀ - u) ^ 2 * round θ w w'
  incoming_lapse : ∀ u ∈ Icc 0 a, ∀ θ : S2, N.Ω (u, 0, θ) = 1
  incoming_shift : ∀ u ∈ Icc 0 a, ∀ θ : S2, N.b (u, 0, θ) = 0
  incoming_chi : ∀ u ∈ Icc 0 a, ∀ (θ : S2) (w w' : TangentSpace (𝓡 2) θ),
    S.g (u, 0, θ) (S.connection dv (u, 0, θ) (ang (u, 0, θ) w)) (ang (u, 0, θ) w') =
      (r₀ - u) * round θ w w'
  incoming_torsion : ∀ u ∈ Icc 0 a, ∀ (θ : S2) (w : TangentSpace (𝓡 2) θ),
    S.g (u, 0, θ) (S.connection dv (u, 0, θ) (ang (u, 0, θ) w)) (duShift N.b (u, 0, θ)) = 0

/-- **The statement of Christodoulou's trapped surface formation theorem.** There are an order `m`
and a threshold `Mth r₀ a`, smaller than `2 / r₀`, with the following property. Let `0 < a < r₀`.

* For all `C` and all `M > Mth r₀ a` there is `δ₀ > 0` such that for every `0 < δ < δ₀` and every
  characteristic datum which satisfies the short pulse bounds of order `m` with constant `C` and
  `∫₀^δ |χ̂₀|²(v, θ) dv ≥ M` for every `θ ∈ S²`, a vacuum development exists on the whole slab
  `0 ≤ u ≤ a`, `0 ≤ v ≤ δ`, and in the development (that is, in every one) the sphere `S_{a,δ}` is a
  closed trapped surface.
* For every `M' < 2 / r₀` there is `δ₁ > 0` such that for every `0 < δ < δ₁` and every
  characteristic datum with `∫₀^δ |χ̂₀|²(v, θ) dv ≤ M'` for every `θ ∈ S²`, in no development of
  it is any of the spheres `S_{0,v}`, `0 ≤ v ≤ δ`, of the initial foliation a closed trapped
  surface. -/
def TrappedSurfaceFormation : Prop :=
  ∃ (m : ℕ) (Mth : ℝ → ℝ → ℝ), ∀ r₀ a : ℝ, 0 < a → a < r₀ →
    Mth r₀ a < 2 / r₀ ∧
    (∀ C M : ℝ, 0 < C → Mth r₀ a < M → ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ D : CharDatum r₀ δ, D.ShortPulseBounds m C →
        (∀ θ : S2, M ≤ ∫ v in (0 : ℝ)..δ, D.shearSq v θ) →
        (∃ (S : Spacetime IC Cyl) (N : DoubleNull S), IsDevelopment D a S N) ∧
        ∀ (S : Spacetime IC Cyl) (N : DoubleNull S), IsDevelopment D a S N →
          S.IsClosedTrappedSurface (𝓡 2) (sphereAt a δ)) ∧
    (∀ M' : ℝ, M' < 2 / r₀ → ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ D : CharDatum r₀ δ, (∀ θ : S2, ∫ v in (0 : ℝ)..δ, D.shearSq v θ ≤ M') →
        ∀ (S : Spacetime IC Cyl) (N : DoubleNull S), IsDevelopment D a S N →
          ∀ v ∈ Icc 0 δ, ¬ S.IsClosedTrappedSurface (𝓡 2) (sphereAt 0 v))

/-! ### The input from the short pulse method -/

/-- **A priori bounds on the slab**, with constant `K`. They are pointwise bounds on the lapse and
the connection coefficients of the double null foliation and on one angular derivative of the torsion
(`torsion_deriv`) and of the shear (`shift_shear`, along the shift), at the points `p = (u, v, θ)` of
the slab, with the powers of `δ` of the short pulse hierarchy or weaker ones. In `SemiglobalExistence`
the constant `K` depends only on `r₀`, `a` and `C`, not on `δ` or on the datum. Here `L = ∂_v`,
`L̲ = ∂_u + b`, and `|w|` is the length of a vector `w` tangent to the sphere. No equation is assumed: Raychaudhuri's equation and the transport equation of the shear along the incoming
direction are derived from `Ric = 0` in the other files. -/
structure SlabBounds (r₀ a δ K : ℝ) (S : Spacetime IC Cyl) (N : DoubleNull S) : Prop where
  /-- `Ω ≥ 1/2`. -/
  lapse_lower : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ θ : S2, 1 / 2 ≤ N.Ω (u, v, θ)
  /-- `|∂_v log Ω| ≤ K`. -/
  lapse : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ θ : S2,
    |deriv (fun s ↦ Real.log (N.Ω (u, s, θ))) v| ≤ K
  /-- `|Ω tr χ| ≤ K`. -/
  outgoing_expansion : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ θ : S2, |expansion S dv (u, v, θ)| ≤ K
  /-- `|Ω tr χ̲ + 2 / (r₀ - u)| ≤ K δ^{1/2}`: the incoming expansion is close to its value in
  Minkowski space. -/
  incoming_expansion : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ θ : S2,
    |expansion S (duShift N.b) (u, v, θ) + 2 / (r₀ - u)| ≤ K * δ ^ (1 / 2 : ℝ)
  /-- `Ω² |χ̂|² ≤ K δ⁻¹`. -/
  outgoing_shear : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ θ : S2, shearSq S dv (u, v, θ) ≤ K * δ⁻¹
  /-- `Ω² |χ̲̂|² ≤ K`. -/
  incoming_shear : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ θ : S2,
    shearSq S (duShift N.b) (u, v, θ) ≤ K
  /-- `|g(∇_w L, L̲)| ≤ K |w|`, a bound on the torsion. -/
  torsion_out : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ (θ : S2) (w : TangentSpace (𝓡 2) θ),
    |S.g (u, v, θ) (S.connection dv (u, v, θ) (ang (u, v, θ) w)) (duShift N.b (u, v, θ))| ≤
      K * √(S.g (u, v, θ) (ang (u, v, θ) w) (ang (u, v, θ) w))
  /-- `|g(∇_w L̲, L)| ≤ K |w|`, a bound on the torsion. -/
  torsion_in : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ (θ : S2) (w : TangentSpace (𝓡 2) θ),
    |S.g (u, v, θ) (S.connection (duShift N.b) (u, v, θ) (ang (u, v, θ) w)) (dv (u, v, θ))| ≤
      K * √(S.g (u, v, θ) (ang (u, v, θ) w) (ang (u, v, θ) w))
  /-- `|g(∇_w (∇_{L̲} L), w')| ≤ K |w| |w'|`, a bound on one angular derivative of
  `∇_{L̲} L = 2 Ω² η`. -/
  torsion_deriv : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ (θ : S2) (w w' : TangentSpace (𝓡 2) θ),
    |S.g (u, v, θ) (S.connection (fun q ↦ S.connection dv q (duShift N.b q)) (u, v, θ)
        (ang (u, v, θ) w)) (ang (u, v, θ) w')| ≤
      K * √(S.g (u, v, θ) (ang (u, v, θ) w) (ang (u, v, θ) w)) *
        √(S.g (u, v, θ) (ang (u, v, θ) w') (ang (u, v, θ) w'))
  /-- `|b · ∇(Ω² |χ̂|²)| ≤ K δ^{-1/2}`, a bound on the shift and on one angular derivative of the
  shear. -/
  shift_shear : ∀ u ∈ Icc 0 a, ∀ v ∈ Icc 0 δ, ∀ θ : S2,
    |sphereDeriv (fun θ' ↦ shearSq S dv (u, v, θ')) θ (N.b (u, v, θ))| ≤
      K * δ ^ (-(1 / 2) : ℝ)

/-- **Semi-global existence for short pulse data** (a hypothesis of the main theorem, not proved
here). There is an order `m` such that for all `0 < a < r₀` and `C` there are `K` and `δ₁ > 0` for
which every characteristic datum on `0 ≤ v ≤ δ < δ₁` with the short pulse bounds of order `m` and
constant `C` has a vacuum development on the slab `0 ≤ u ≤ a`, `0 ≤ v ≤ δ`, and the development (that
is, every one, by uniqueness for the characteristic initial value problem in this gauge) satisfies
`SlabBounds` with constant `K`.

This is the content of the existence theorem of the monograph (Theorem 16.1 and the estimates of
chapters 3 to 7), after a rescaling. In it `χ̂ = O(δ^{-1/2})`, `χ̲̂ = O(δ^{1/2})`, `tr χ`, `ω`, `∇η`
are `O(1)`, `η`, `η̲` are `O(δ^{1/2})` and `Ω tr χ̲ + 2 / (r₀ - u)` is `O(δ)`. The hypothesis does not
mention a lower bound on the pulse or the sign of `tr χ`. -/
def SemiglobalExistence : Prop :=
  ∃ m : ℕ, ∀ r₀ a : ℝ, 0 < a → a < r₀ → ∀ C : ℝ, 0 < C →
    ∃ K : ℝ, ∃ δ₁ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₁ →
      ∀ D : CharDatum r₀ δ, D.ShortPulseBounds m C →
        (∃ (S : Spacetime IC Cyl) (N : DoubleNull S), IsDevelopment D a S N) ∧
        ∀ (S : Spacetime IC Cyl) (N : DoubleNull S), IsDevelopment D a S N →
          SlabBounds r₀ a δ K S N

end ShortPulse
