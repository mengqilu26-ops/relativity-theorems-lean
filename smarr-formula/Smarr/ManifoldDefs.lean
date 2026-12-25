import Smarr.Main
/-!
# The Smarr formula on an arbitrary four-dimensional spacetime manifold

`M` is any smooth manifold modelled on `ℝ⁴`.  A tensor field is described by its components in the
charts of the atlas, and the coordinate expressions are those of `Smarr.Defs`.
-/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff Manifold
noncomputable section
namespace Smarr

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R4 M]

/-- The coordinate vector `∂ᵢ` of the chart `e`, at the point with coordinates `y`. -/
def frame (e : OpenPartialHomeomorph M R4) (y : R4) (i : Fin 4) :
    TangentSpace 𝓘(ℝ, R4) (e.symm y) :=
  mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, R4) e.symm y (Pi.single i 1 : R4)

/-- A field of bilinear forms on the tangent spaces of `M`. -/
abbrev BilinField (M : Type*) [TopologicalSpace M] [ChartedSpace R4 M] :=
  ∀ p : M, TangentSpace 𝓘(ℝ, R4) p →L[ℝ] TangentSpace 𝓘(ℝ, R4) p →L[ℝ] ℝ

/-- A vector field on `M`. -/
abbrev VField (M : Type*) [TopologicalSpace M] [ChartedSpace R4 M] :=
  ∀ p : M, TangentSpace 𝓘(ℝ, R4) p

/-- Components `g_{ij}` of `g` in the chart `e`. -/
def metricIn (g : BilinField M) (e : OpenPartialHomeomorph M R4) (y : R4) : Mat4 :=
  Matrix.of fun i j => g (e.symm y) (frame e y i) (frame e y j)

/-- Components `ξⁱ` of the vector field `ξ` in the chart `e`. -/
def fieldIn (ξ : VField M) (e : OpenPartialHomeomorph M R4) (y : R4) : R4 :=
  mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, R4) e (e.symm y) (ξ (e.symm y))

/-- An oriented Lorentzian four-manifold: a smooth metric `g` of signature `(-,+,+,+)` and a smooth
volume form `ε`, normalized by `ε(v₀,v₁,v₂,v₃)² = -det g(vᵢ,vⱼ)`. -/
structure OrientedSpacetime (M : Type*) [TopologicalSpace M] [ChartedSpace R4 M] where
  /-- the metric -/
  g : BilinField M
  /-- the volume form -/
  vol : ∀ p : M, TangentSpace 𝓘(ℝ, R4) p [⋀^Fin 4]→L[ℝ] ℝ
  /-- Lorentzian signature: every tangent space has an orthonormal frame. -/
  lorentzian : ∀ p, ∃ f : Fin 4 → TangentSpace 𝓘(ℝ, R4) p,
    ∀ i j, g p (f i) (f j) = Matrix.diagonal ![-1, 1, 1, 1] i j
  vol_sq : ∀ p (v : Fin 4 → TangentSpace 𝓘(ℝ, R4) p),
    vol p v ^ 2 = -(Matrix.of fun i j => g p (v i) (v j)).det
  smooth_g : ∀ e ∈ atlas R4 M, ∀ i j, ContDiffOn ℝ ∞ (fun y => metricIn g e y i j) e.target
  smooth_vol : ∀ e ∈ atlas R4 M, ContDiffOn ℝ ∞ (fun y => vol (e.symm y) (frame e y)) e.target

namespace OrientedSpacetime

/-- `ξ` is a smooth vector field. -/
def IsSmoothField (ξ : VField M) : Prop :=
  ∀ e ∈ atlas R4 M, ∀ i, ContDiffOn ℝ ∞ (fun y => fieldIn ξ e y i) e.target

/-- `ξ` is a Killing field: `L_ξ g = 0`, in every chart. -/
def IsKilling (S : OrientedSpacetime M) (ξ : VField M) : Prop :=
  ∀ e ∈ atlas R4 M, ∀ y ∈ e.target, ∀ a b, lieMetric (metricIn S.g e) (fieldIn ξ e) a b y = 0

/-- The Ricci tensor vanishes at `p`, in every chart around `p`. -/
def IsRicciFlatAt (S : OrientedSpacetime M) (p : M) : Prop :=
  ∀ e ∈ atlas R4 M, p ∈ e.source → ∀ b c, ricci (metricIn S.g e) b c (e p) = 0

/-- The Komar two-form `⋆dξ♭` on `T_p M`, computed in the preferred chart at `p`, whose coordinate
frame at `p` is the standard basis of `T_p M = ℝ⁴`. -/
def komar (S : OrientedSpacetime M) (ξ : VField M) (p : M) (u v : TangentSpace 𝓘(ℝ, R4) p) : ℝ :=
  hodge2 (S.vol p fun i => (Pi.single i 1 : R4))
    (Matrix.of fun i j => S.g p (Pi.single i 1 : R4) (Pi.single j 1 : R4))
    (dFlat (metricIn S.g (chartAt R4 p)) (fieldIn ξ (chartAt R4 p)) (chartAt R4 p p)) u v

/-- The pushforward `dΦ_x(u)` of a vector `u : ℝ³` under the slice map `Φ`. -/
def push (Φ : R3 → M) (x : R3) (u : R3) : TangentSpace 𝓘(ℝ, R4) (Φ x) :=
  mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R4) Φ x u

/-- `∮_{S_r} ⋆dξ♭`, over `S_r = Φ {|x| = r}`. -/
def flux (S : OrientedSpacetime M) (ξ : VField M) (Φ : R3 → M) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    S.komar ξ (Φ (sph r θ φ)) (push Φ (sph r θ φ) (eθ r θ φ)) (push Φ (sph r θ φ) (eφ r θ φ))

/-- Area of `Φ {|x| = 1}`. -/
def horizonArea (S : OrientedSpacetime M) (Φ : R3 → M) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    let x := sph 1 θ φ
    let u := push Φ x (eθ 1 θ φ)
    let v := push Φ x (eφ 1 θ φ)
    √(S.g (Φ x) u u * S.g (Φ x) v v - S.g (Φ x) u v ^ 2)

/-- The exterior of a vacuum black hole whose horizon is a Killing horizon of `χ = ξ + Ω ψ` with
surface gravity `κ`; compare `IsVacuumBlackHole`. -/
structure IsVacuumBlackHole (S : OrientedSpacetime M) (ξ ψ : VField M) (N : Set R3) (Φ : R3 → M)
    (Ω κ : ℝ) : Prop where
  smooth_ξ : IsSmoothField ξ
  smooth_ψ : IsSmoothField ψ
  killing_ξ : S.IsKilling ξ
  killing_ψ : S.IsKilling ψ
  isOpen_N : IsOpen N
  ext_subset : Ext ⊆ N
  smooth_Φ : ContMDiffOn 𝓘(ℝ, R3) 𝓘(ℝ, R4) ∞ Φ N
  vacuum : ∀ x ∈ Ext, S.IsRicciFlatAt (Φ x)
  null : ∀ x ∈ S2, S.g (Φ x) (ξ (Φ x) + Ω • ψ (Φ x)) (ξ (Φ x) + Ω • ψ (Φ x)) = 0
  normal : ∀ x ∈ S2, ∀ u : R3, x ⬝ᵥ u = 0 →
    S.g (Φ x) (ξ (Φ x) + Ω • ψ (Φ x)) (push Φ x u) = 0
  /-- `d(g(χ,χ)) = -2κ χ♭` on the horizon cross-section. -/
  surface_gravity : ∀ x ∈ S2, ∀ v : TangentSpace 𝓘(ℝ, R4) (Φ x),
    mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) (fun p : M => S.g p (ξ p + Ω • ψ p) (ξ p + Ω • ψ p)) (Φ x) v
      = (-2 * κ * S.g (Φ x) (ξ (Φ x) + Ω • ψ (Φ x)) v : ℝ)
  outward : ∀ x ∈ S2, 0 < S.g (Φ x) (ξ (Φ x) + Ω • ψ (Φ x)) (push Φ x x)
  oriented : ∀ x ∈ S2, 0 < S.vol (Φ x)
    ![ξ (Φ x) + Ω • ψ (Φ x), push Φ x (Pi.single 0 1), push Φ x (Pi.single 1 1),
      push Φ x (Pi.single 2 1)]

end OrientedSpacetime
end Smarr
