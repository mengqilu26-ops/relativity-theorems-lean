import Mathlib

/-!
# Coordinate Lorentzian geometry for the Smarr formula

Signature `(-,+,+,+)`, units `G = c = 1`.  Everything here is the textbook coordinate expression
on (an open subset of) `ℝ⁴`.
-/

open Matrix MeasureTheory
open scoped ContDiff

noncomputable section

namespace Smarr

/-- Coordinate space `ℝ⁴` for spacetime. -/
abbrev R4 := Fin 4 → ℝ
/-- Coordinate space `ℝ³` for a spatial slice. -/
abbrev R3 := Fin 3 → ℝ
/-- `4 × 4` real matrices: components of a bilinear form. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The partial derivative `∂ₐ f (x)`. -/
def pd (a : Fin 4) (f : R4 → ℝ) (x : R4) : ℝ := fderiv ℝ f x (Pi.single a 1)

/-- The value `G(u,v) = G_{ab} uᵃ vᵇ` of a bilinear form. -/
def ip (G : Mat4) (u v : R4) : ℝ := ∑ a, ∑ b, G a b * u a * v b

/-- `G` has Lorentzian signature `(-,+,+,+)`: it has an orthonormal frame, the columns of `P`. -/
def IsLorentzian (G : Mat4) : Prop :=
  ∃ P : Mat4, P.det ≠ 0 ∧ Pᵀ * G * P = Matrix.diagonal ![-1, 1, 1, 1]

/-- Christoffel symbols `Γᵃ_{bc} = ½ gᵃᵈ (∂_b g_{dc} + ∂_c g_{db} - ∂_d g_{bc})`. -/
def christoffel (g : R4 → Mat4) (a b c : Fin 4) (x : R4) : ℝ :=
  1 / 2 * ∑ d, (g x)⁻¹ a d *
    (pd b (fun y => g y d c) x + pd c (fun y => g y d b) x - pd d (fun y => g y b c) x)

/-- Ricci tensor
`R_{bc} = ∂ₐ Γᵃ_{bc} - ∂_c Γᵃ_{ba} + Γᵃ_{ad} Γᵈ_{bc} - Γᵃ_{cd} Γᵈ_{ba}`. -/
def ricci (g : R4 → Mat4) (b c : Fin 4) (x : R4) : ℝ :=
  ∑ a, pd a (christoffel g a b c) x - ∑ a, pd c (christoffel g a b a) x
    + ∑ a, ∑ d, (christoffel g a a d x * christoffel g d b c x
        - christoffel g a c d x * christoffel g d b a x)

/-- The Lie derivative `(L_ξ g)_{ab} = ξᶜ ∂_c g_{ab} + g_{cb} ∂ₐ ξᶜ + g_{ac} ∂_b ξᶜ`. -/
def lieMetric (g : R4 → Mat4) (ξ : R4 → R4) (a b : Fin 4) (x : R4) : ℝ :=
  ∑ c, (ξ x c * pd c (fun y => g y a b) x + g x c b * pd a (fun y => ξ y c) x
    + g x a c * pd b (fun y => ξ y c) x)

/-- The one-form `ξ♭`, with components `ξₐ = g_{ab} ξᵇ`. -/
def flat (g : R4 → Mat4) (ξ : R4 → R4) (a : Fin 4) (x : R4) : ℝ := ∑ b, g x a b * ξ x b

/-- The two-form `dξ♭`, with components `∂ₐ ξ_b - ∂_b ξₐ`. -/
def dFlat (g : R4 → Mat4) (ξ : R4 → R4) (x : R4) : Mat4 :=
  Matrix.of fun a b => pd a (flat g ξ b) x - pd b (flat g ξ a) x

/-- The Hodge dual of a two-form `F` for the metric `G` and the volume form
`ε = w dx⁰∧dx¹∧dx²∧dx³`:
`(⋆F)(u,v) = ½ ε(u, v, e_c, e_d) Fᶜᵈ`, where `Fᶜᵈ = Gᶜᵃ Gᵈᵇ F_{ab}`. -/
def hodge2 (w : ℝ) (G F : Mat4) (u v : R4) : ℝ :=
  1 / 2 * ∑ c, ∑ d, (G⁻¹ * F * (G⁻¹)ᵀ) c d *
    (w * (Matrix.of ![u, v, Pi.single c 1, Pi.single d 1]).det)

/-- The Komar two-form `⋆ dξ♭` for the volume form `√|det g| dx⁰∧dx¹∧dx²∧dx³`. -/
def komarForm (g : R4 → Mat4) (ξ : R4 → R4) (x : R4) (u v : R4) : ℝ :=
  hodge2 (√|(g x).det|) (g x) (dFlat g ξ x) u v

/-- Spherical coordinates `(r sin θ cos φ, r sin θ sin φ, r cos θ)`. -/
def sph (r θ φ : ℝ) : R3 :=
  ![r * Real.sin θ * Real.cos φ, r * Real.sin θ * Real.sin φ, r * Real.cos θ]

/-- The closed exterior `{|x| ≥ 1}` of the unit ball in `ℝ³`. -/
def Ext : Set R3 := {x | 1 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2}

/-- The coordinate vector `∂_θ (sph r θ φ)`. -/
def eθ (r θ φ : ℝ) : R3 :=
  ![r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, -(r * Real.sin θ)]

/-- The coordinate vector `∂_φ (sph r θ φ)`. -/
def eφ (r θ φ : ℝ) : R3 :=
  ![-(r * Real.sin θ * Real.sin φ), r * Real.sin θ * Real.cos φ, 0]

/-- The tangent vector `∂_θ` of the surface `(θ,φ) ↦ Φ (sph r θ φ)`. -/
def tθ (Φ : R3 → R4) (r θ φ : ℝ) : R4 := fderiv ℝ Φ (sph r θ φ) (eθ r θ φ)
/-- The tangent vector `∂_φ` of the surface `(θ,φ) ↦ Φ (sph r θ φ)`. -/
def tφ (Φ : R3 → R4) (r θ φ : ℝ) : R4 := fderiv ℝ Φ (sph r θ φ) (eφ r θ φ)

/-- `∮_{S_r} ⋆dξ♭` over the surface `S_r = Φ {|x| = r}`, oriented by `(∂_θ, ∂_φ)`. -/
def komarFlux (g : R4 → Mat4) (ξ : R4 → R4) (Φ : R3 → R4) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    komarForm g ξ (Φ (sph r θ φ)) (tθ Φ r θ φ) (tφ Φ r θ φ)

/-- Area of the surface `Φ {|x| = r}`: the integral of the area element
`√(g_{θθ} g_{φφ} - g_{θφ}²) dθ dφ` of the induced metric. -/
def area (g : R4 → Mat4) (Φ : R3 → R4) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    √(ip (g (Φ (sph r θ φ))) (tθ Φ r θ φ) (tθ Φ r θ φ)
        * ip (g (Φ (sph r θ φ))) (tφ Φ r θ φ) (tφ Φ r θ φ)
      - ip (g (Φ (sph r θ φ))) (tθ Φ r θ φ) (tφ Φ r θ φ) ^ 2)

/-- `κ` is the surface gravity of `χ` at `p`: `∂ₐ (g(χ,χ)) = -2 κ χₐ`. -/
def IsSurfaceGravityAt (g : R4 → Mat4) (χ : R4 → R4) (κ : ℝ) (p : R4) : Prop :=
  ∀ a, pd a (fun y => ip (g y) (χ y) (χ y)) p = -2 * κ * flat g χ a p

end Smarr
