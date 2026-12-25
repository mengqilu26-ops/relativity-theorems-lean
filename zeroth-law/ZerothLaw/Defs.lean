import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Killing horizons, surface gravity, Einstein's equation, dominant energy condition

Everything needed to state the zeroth law of black hole mechanics (Bardeen, Carter, Hawking 1973).
The spacetime itself (`Lorentzian.Spacetime`: a smooth Lorentzian metric of signature `(-,+,…,+)`,
its Levi-Civita connection and a time orientation) and its Ricci tensor (`Spacetime.ricci`) are
those of the ATLAS library, copied unchanged under `atlas-lean/MathlibExt/`.
-/

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace ZerothLaw

open Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Embedded hypersurfaces -/

/-- `f` is a defining function of the set `𝓗` on the open set `U`: `f` is `C^∞` on `U`,
`𝓗 ∩ U = {f = 0} ∩ U`, and `df ≠ 0` at the points of `𝓗 ∩ U`. -/
structure IsLocalDefiningFunction (𝓗 U : Set M) (f : M → ℝ) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U
  mem_iff : ∀ q ∈ U, (q ∈ 𝓗 ↔ f q = 0)
  mfderiv_ne_zero : ∀ q ∈ U, q ∈ 𝓗 → mfderiv I 𝓘(ℝ, ℝ) f q ≠ 0

/-- A smooth embedded hypersurface: a set that near each of its points is the zero set of a
smooth function with nonvanishing differential. -/
def IsEmbeddedHypersurface (𝓗 : Set M) : Prop :=
  ∀ p ∈ 𝓗, ∃ (U : Set M) (f : M → ℝ), p ∈ U ∧ IsLocalDefiningFunction I 𝓗 U f

/-- `v ∈ T_pM` is tangent to the hypersurface `𝓗`: it is killed by the differential of a local
defining function. (`isTangentTo_iff` shows that the choice of defining function is
irrelevant.) -/
def IsTangentTo (𝓗 : Set M) (p : M) (v : TangentSpace I p) : Prop :=
  ∃ (U : Set M) (f : M → ℝ), p ∈ U ∧ IsLocalDefiningFunction I 𝓗 U f ∧
    mfderiv I 𝓘(ℝ, ℝ) f p v = 0

variable {I}
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] (S : Spacetime I M)

/-! ### Killing fields, Killing horizons and surface gravity -/

/-- A Killing vector field: smooth, with `∇_μ K_ν + ∇_ν K_μ = 0`. -/
structure IsKillingField (K : Π x : M, TangentSpace I x) : Prop where
  contMDiff : CMDiff ∞ (T% K)
  killing : ∀ (x : M) (u v : TangentSpace I x),
    S.g x (S.connection K x u) v + S.g x u (S.connection K x v) = 0

/-- A Killing horizon of `K`: a smooth embedded hypersurface `𝓗` such that `K` is a Killing field
which at each point of `𝓗` is null, nonzero (part of `IsNull`) and normal to `𝓗`. Since its
normal is null, `𝓗` is a null hypersurface. -/
structure IsKillingHorizon (K : Π x : M, TangentSpace I x) (𝓗 : Set M) : Prop where
  killing : IsKillingField S K
  hypersurface : IsEmbeddedHypersurface I 𝓗
  null : ∀ p ∈ 𝓗, S.IsNull p (K p)
  normal : ∀ p ∈ 𝓗, ∀ v : TangentSpace I p, IsTangentTo I 𝓗 p v → S.g p (K p) v = 0

/-- `κ` is the surface gravity of `K` at `p`: `K^ν ∇_ν K^μ = κ K^μ`. -/
def IsSurfaceGravityAt (K : Π x : M, TangentSpace I x) (p : M) (κ : ℝ) : Prop :=
  S.connection K p (K p) = κ • K p

open Classical in
/-- The surface gravity as a function: the number `κ` with `K^ν ∇_ν K^μ = κ K^μ` at `p`, and
the junk value `0` if there is none. Where `K` vanishes every number qualifies and the value is
arbitrary. On a Killing horizon `K` is nonzero, and the number exists and is unique
(`IsKillingHorizon.existsUnique_surfaceGravity`). -/
def surfaceGravity (K : Π x : M, TangentSpace I x) (p : M) : ℝ :=
  if h : ∃ κ : ℝ, IsSurfaceGravityAt S K p κ then h.choose else 0

/-! ### Einstein's equation and the dominant energy condition -/

/-- The scalar curvature `R = g^{μν} R_{μν}`, where `g^{μν}` is the inverse of the matrix of `g` in
a basis of `T_xM`. (`scalarCurvature_eq_of_basis` shows that any basis gives the same number.) -/
def scalarCurvature (x : M) : ℝ :=
  let b := Module.finBasis ℝ (TangentSpace I x)
  ((Matrix.of fun i j ↦ S.g x (b i) (b j))⁻¹ * Matrix.of fun i j ↦ S.ricci x (b i) (b j)).trace

/-- A stress-energy tensor: a field of bilinear forms on the tangent spaces. No regularity is
needed. -/
abbrev StressEnergy (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] : Type _ :=
  Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

/-- Einstein's equation `R_{μν} - (1/2) R g_{μν} + Λ g_{μν} = 8π T_{μν}` in units `G = c = 1`. -/
def EinsteinEquationWithLambda (Λ : ℝ) (T : StressEnergy I M) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    S.ricci x v w - 1 / 2 * scalarCurvature S x * S.g x v w + Λ * S.g x v w
      = 8 * Real.pi * T x v w

/-- Einstein's equation `G_{μν} = R_{μν} - (1/2) R g_{μν} = 8π T_{μν}` in units `G = c = 1`. -/
def EinsteinEquation (T : StressEnergy I M) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    S.ricci x v w - 1 / 2 * scalarCurvature S x * S.g x v w = 8 * Real.pi * T x v w

/-- The dominant energy condition: for every future-directed causal `Y`, the vector
`W^μ = -T^μ_ν Y^ν` (that is, `g(W, Z) = -T(Z, Y)` for all `Z`) is future-directed causal or zero.
The zero vector has to be allowed: it occurs in vacuum. -/
def DominantEnergyCondition (T : StressEnergy I M) : Prop :=
  ∀ (x : M) (Y : TangentSpace I x), S.IsFutureCausal x Y →
    ∃ W : TangentSpace I x, (∀ Z : TangentSpace I x, S.g x W Z = - T x Z Y) ∧
      (W = 0 ∨ S.IsFutureCausal x W)

end ZerothLaw
