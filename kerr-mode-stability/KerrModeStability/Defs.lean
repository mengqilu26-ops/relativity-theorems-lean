import Mathlib

/-!
# Mode solutions of the Teukolsky equation on subextremal Kerr: definitions

Units `G = c = 1`, signature `(-,+,+,+)`, Boyer–Lindquist coordinates `(t, r, θ, φ)`.
The definitions follow the roadmap page `whiting-mode-stability-of-kerr.md`
(facebookresearch/atlas-lean, PR 41569), except that the page's asymptotic condition at the horizon is
read as smoothness up to the horizon; see `IngoingAtHorizon`.
There are no theorems here, only the objects that the main theorem talks about.
-/

open Set Filter Topology

noncomputable section

namespace KerrModeStability

/-- `Δ = r² - 2Mr + a²`. -/
def Delta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The horizon radius `r₊ = M + √(M² - a²)`. -/
def rPlus (M a : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2)

/-- The inner radius `r₋ = M - √(M² - a²)`. -/
def rMinus (M a : ℝ) : ℝ := M - √(M ^ 2 - a ^ 2)

/-- The horizon angular velocity `Ω_H = a / (r₊² + a²)`. -/
def OmegaH (M a : ℝ) : ℝ := a / (rPlus M a ^ 2 + a ^ 2)

/-- `k = ω - m Ω_H`. -/
def kH (M a : ℝ) (ω : ℂ) (m : ℤ) : ℂ := ω - (m : ℂ) * (OmegaH M a : ℂ)

/-- `K = (r² + a²) ω - a m`. -/
def Kr (a : ℝ) (ω : ℂ) (m : ℤ) (r : ℝ) : ℂ := ((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * ω - (a : ℂ) * (m : ℂ)

/-- `rs` is a tortoise coordinate on the exterior: `d rs / dr = (r² + a²) / Δ` for `r > r₊`.
(It is determined up to an additive constant, which is irrelevant for the boundary conditions.) -/
def IsTortoise (M a : ℝ) (rs : ℝ → ℝ) : Prop :=
  ∀ r, rPlus M a < r → HasDerivAt rs ((r ^ 2 + a ^ 2) / Delta M a r) r

/-- The radial Teukolsky equation on the exterior `r > r₊`:
`Δ^{-s} d/dr (Δ^{s+1} dR/dr) + ((K² - 2is(r-M)K)/Δ + 4isωr - λ) R = 0`. -/
def RadialTeukolsky (M a : ℝ) (s : ℤ) (ω : ℂ) (m : ℤ) (lam : ℂ) (R : ℝ → ℂ) : Prop :=
  ∀ r, rPlus M a < r →
    ((Delta M a r : ℝ) : ℂ) ^ (-s) *
        deriv (fun x : ℝ => ((Delta M a x : ℝ) : ℂ) ^ (s + 1) * deriv R x) r +
      ((Kr a ω m r ^ 2 - 2 * Complex.I * (s : ℂ) * ((r : ℂ) - (M : ℂ)) * Kr a ω m r) /
            ((Delta M a r : ℝ) : ℂ) +
          4 * Complex.I * (s : ℂ) * ω * (r : ℂ) - lam) * R r = 0

/-- Ingoing at the future event horizon: `R ~ Δ^{-s} e^{-i k r_*}` as `r → r₊`, i.e.
`Δ^s e^{i k r_*} R` extends to a function that is smooth up to and including `r = r₊`
(equivalently, the mode is smooth across the future horizon in ingoing Kerr coordinates and a
regular frame).

The leading coefficient is allowed to vanish.  For `s ≥ 1` the smoothness cannot be weakened to
convergence of `Δ^s e^{i k r_*} R`: when `0 < Im ω` is small the *outgoing* solution, which behaves
like `e^{i k r_*}`, is smaller near `r₊` than the ingoing one, which behaves like
`Δ^{-s} e^{-i k r_*}`, so mere convergence would not exclude an outgoing contribution. -/
def IngoingAtHorizon (M a : ℝ) (s : ℤ) (ω : ℂ) (m : ℤ) (rs : ℝ → ℝ) (R : ℝ → ℂ) : Prop :=
  ∃ g : ℝ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g (Ici (rPlus M a)) ∧
    ∀ r, rPlus M a < r →
      ((Delta M a r : ℝ) : ℂ) ^ s * Complex.exp (Complex.I * kH M a ω m * (rs r : ℂ)) * R r = g r

/-- Outgoing at null infinity: `R ~ r^{-1-2s} e^{i ω r_*}` as `r → ∞`, i.e.
`r^{1+2s} e^{-i ω r_*} R` converges. -/
def OutgoingAtInfinity (s : ℤ) (ω : ℂ) (rs : ℝ → ℝ) (R : ℝ → ℂ) : Prop :=
  ∃ c : ℂ, Tendsto
    (fun r : ℝ => (r : ℂ) ^ (1 + 2 * s) * Complex.exp (-(Complex.I * ω * (rs r : ℂ))) * R r)
    atTop (𝓝 c)

/-- `R` is the radial part of a mode solution. -/
structure IsRadialMode (M a : ℝ) (s : ℤ) (ω : ℂ) (m : ℤ) (lam : ℂ) (R : ℝ → ℂ) : Prop where
  contDiff : ContDiffOn ℝ 2 R (Ioi (rPlus M a))
  ode : RadialTeukolsky M a s ω m lam R
  boundary : ∃ rs : ℝ → ℝ, IsTortoise M a rs ∧
    IngoingAtHorizon M a s ω m rs R ∧ OutgoingAtInfinity s ω rs R

/-- The spin-weighted spheroidal (angular Teukolsky) equation on `0 < θ < π`, with separation
constant `λ = A + a²ω² - 2amω`:
`(1/sin θ) d/dθ (sin θ dS/dθ) + (a²ω² cos²θ - m²/sin²θ - 2aωs cos θ - 2ms cos θ/sin²θ
  - s² cot²θ + s + A) S = 0`. -/
def SpheroidalEquation (a : ℝ) (s : ℤ) (ω : ℂ) (m : ℤ) (lam : ℂ) (S : ℝ → ℂ) : Prop :=
  ∀ θ ∈ Ioo 0 Real.pi,
    1 / (Real.sin θ : ℂ) * deriv (fun x : ℝ => (Real.sin x : ℂ) * deriv S x) θ +
      ((a : ℂ) ^ 2 * ω ^ 2 * (Real.cos θ : ℂ) ^ 2 - (m : ℂ) ^ 2 / (Real.sin θ : ℂ) ^ 2
          - 2 * (a : ℂ) * ω * (s : ℂ) * (Real.cos θ : ℂ)
          - 2 * (m : ℂ) * (s : ℂ) * (Real.cos θ : ℂ) / (Real.sin θ : ℂ) ^ 2
          - (s : ℂ) ^ 2 * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) ^ 2 + (s : ℂ)
          + (lam - (a : ℂ) ^ 2 * ω ^ 2 + 2 * (a : ℂ) * (m : ℂ) * ω)) * S θ = 0

/-- `S` is a smooth spin-weighted spheroidal harmonic of spin weight `s`, azimuthal number `m`
and separation constant `λ`.  Smoothness of the spin-weighted function `e^{imφ} S(θ)` on the
sphere, including the poles, is expressed in the standard way:
`S(θ) = sin(θ/2)^{|m+s|} cos(θ/2)^{|m-s|} h(cos θ)` with `h` smooth on `[-1,1]`. -/
structure IsSpheroidalHarmonic (a : ℝ) (s : ℤ) (ω : ℂ) (m : ℤ) (lam : ℂ) (S : ℝ → ℂ) : Prop where
  ode : SpheroidalEquation a s ω m lam S
  regular : ∃ h : ℝ → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) h (Icc (-1) 1) ∧
    ∀ θ ∈ Ioo 0 Real.pi, S θ =
      (Real.sin (θ / 2) : ℂ) ^ (m + s).natAbs * (Real.cos (θ / 2) : ℂ) ^ (m - s).natAbs *
        h (Real.cos θ)

/-- A mode solution of frequency `ω` and azimuthal number `m` for the spin-`s` Teukolsky equation:
`ψ = e^{-iωt} e^{imφ} S(θ) R(r)` on the exterior, with `S` a smooth spin-weighted spheroidal
harmonic and `R` a solution of the radial equation with the physical boundary conditions. -/
def IsModeSolution (M a : ℝ) (s : ℤ) (ω : ℂ) (m : ℤ) (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∃ (lam : ℂ) (S R : ℝ → ℂ),
    IsSpheroidalHarmonic a s ω m lam S ∧ IsRadialMode M a s ω m lam R ∧
      ∀ t r θ φ : ℝ, rPlus M a < r → θ ∈ Ioo 0 Real.pi →
        ψ t r θ φ = Complex.exp (-(Complex.I * ω * (t : ℂ))) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * S θ * R r

/-- Teukolsky's master operator in vacuum (Teukolsky 1973, eq. (4.7)), in Boyer–Lindquist
coordinates and the Kinnersley tetrad.  The master equation is `teukolskyOp M a s ψ = 0`. -/
def teukolskyOp (M a : ℝ) (s : ℤ) (ψ : ℝ → ℝ → ℝ → ℝ → ℂ) (t r θ φ : ℝ) : ℂ :=
  (((r ^ 2 + a ^ 2) ^ 2 / Delta M a r - a ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ) *
      deriv (fun t₁ : ℝ => deriv (fun t₂ : ℝ => ψ t₂ r θ φ) t₁) t
    + ((4 * M * a * r / Delta M a r : ℝ) : ℂ) *
      deriv (fun t₁ : ℝ => deriv (fun φ₁ : ℝ => ψ t₁ r θ φ₁) φ) t
    + ((a ^ 2 / Delta M a r - 1 / Real.sin θ ^ 2 : ℝ) : ℂ) *
      deriv (fun φ₁ : ℝ => deriv (fun φ₂ : ℝ => ψ t r θ φ₂) φ₁) φ
    - ((Delta M a r : ℝ) : ℂ) ^ (-s) *
      deriv (fun r₁ : ℝ => ((Delta M a r₁ : ℝ) : ℂ) ^ (s + 1) *
        deriv (fun r₂ : ℝ => ψ t r₂ θ φ) r₁) r
    - 1 / (Real.sin θ : ℂ) *
      deriv (fun θ₁ : ℝ => (Real.sin θ₁ : ℂ) * deriv (fun θ₂ : ℝ => ψ t r θ₂ φ) θ₁) θ
    - 2 * (s : ℂ) * (((a * (r - M) / Delta M a r : ℝ) : ℂ) +
        Complex.I * (Real.cos θ : ℂ) / (Real.sin θ : ℂ) ^ 2) *
      deriv (fun φ₁ : ℝ => ψ t r θ φ₁) φ
    - 2 * (s : ℂ) * (((M * (r ^ 2 - a ^ 2) / Delta M a r - r : ℝ) : ℂ) -
        Complex.I * (a : ℂ) * (Real.cos θ : ℂ)) *
      deriv (fun t₁ : ℝ => ψ t₁ r θ φ) t
    + (((s : ℝ) ^ 2 * (Real.cos θ / Real.sin θ) ^ 2 - (s : ℝ) : ℝ) : ℂ) * ψ t r θ φ

end KerrModeStability
