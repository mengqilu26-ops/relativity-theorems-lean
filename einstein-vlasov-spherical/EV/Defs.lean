/-
Spherically symmetric Einstein–Vlasov system in Schwarzschild coordinates:
the definitions that appear in the statement of the Rein–Rendall theorem.

Units G = c = 1, rest mass 1, signature (-,+,+,+).
Metric:  -e^{2μ(t,r)} dt² + e^{2λ(t,r)} dr² + r² (dθ² + sin²θ dφ²).
-/
import Mathlib

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Particle energy `√(1+|v|²)`. -/
def en (v : E3) : ℝ := √(1 + ‖v‖ ^ 2)

/-- Energy density `ρ(x) = ∫ √(1+|v|²) f(x,v) dv` of a time slice `g`. -/
def rho (g : E3 → E3 → ℝ) (x : E3) : ℝ := ∫ v, en v * g x v

/-- Radial pressure `p(x) = ∫ (x·v/r)² f(x,v) dv/√(1+|v|²)` of a time slice `g`. -/
def prs (g : E3 → E3 → ℝ) (x : E3) : ℝ := ∫ v, (⟪x, v⟫ / ‖x‖) ^ 2 * g x v / en v

/-- `m(r) = ∫_{|y|<r} ρ(y) dy`. -/
def massIn (g : E3 → E3 → ℝ) (r : ℝ) : ℝ := ∫ y in Metric.ball (0 : E3) r, rho g y

/-- Admissible initial data: nonnegative, spherically symmetric, `C¹` with compact support,
and `2 m(r) < r` for all `r > 0`. -/
structure IsInitialData (g : E3 → E3 → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (fun z : E3 × E3 => g z.1 z.2)
  compact : HasCompactSupport (fun z : E3 × E3 => g z.1 z.2)
  nonneg : ∀ x v, 0 ≤ g x v
  symm : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) x v, g (A x) (A v) = g x v
  noTrapped : ∀ r > 0, 2 * massIn g r < r

/-- `(f, λ, μ)` is a `C¹` solution of the spherically symmetric Einstein–Vlasov system on the
time interval `I` (used with `I = [0,T)` and `I = [0,∞)`), with regular centre and
asymptotic flatness.  Derivatives in `t` are taken within `I`, so they are one-sided at `t = 0`. -/
structure IsSolution (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ) (lam mu : ℝ → ℝ → ℝ) : Prop where
  f_C1 : ContDiffOn ℝ 1 (fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) (I ×ˢ univ)
  f_nonneg : ∀ t ∈ I, ∀ x v, 0 ≤ f t x v
  f_symm : ∀ t ∈ I, ∀ (A : E3 ≃ₗᵢ[ℝ] E3) x v, f t (A x) (A v) = f t x v
  /-- compact support in `(x,v)`, locally uniformly in time -/
  f_supp : ∀ t ∈ I, ∃ R, ∀ s ∈ I, s ≤ t → ∀ x v, f s x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R
  lam_C1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => lam q.1 q.2) (I ×ˢ Ici 0)
  mu_C1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => mu q.1 q.2) (I ×ˢ Ici 0)
  lam_zero : ∀ t ∈ I, lam t 0 = 0
  lam_lim : ∀ t ∈ I, Tendsto (lam t) atTop (𝓝 0)
  mu_lim : ∀ t ∈ I, Tendsto (mu t) atTop (𝓝 0)
  /-- the Vlasov equation -/
  vlasov : ∀ t ∈ I, ∀ x v : E3, x ≠ 0 →
    derivWithin (fun s => f s x v) I t
      + exp (mu t ‖x‖ - lam t ‖x‖) * fderiv ℝ (fun y => f t y v) x ((1 / √(1 + ‖v‖ ^ 2)) • v)
      - (derivWithin (fun s => lam s ‖x‖) I t * (⟪x, v⟫ / ‖x‖)
          + exp (mu t ‖x‖ - lam t ‖x‖) * deriv (mu t) ‖x‖ * √(1 + ‖v‖ ^ 2))
        * fderiv ℝ (fun w => f t x w) v ((1 / ‖x‖) • x) = 0
  /-- the first field equation -/
  field_lam : ∀ t ∈ I, ∀ x : E3, x ≠ 0 →
    exp (-2 * lam t ‖x‖) * (2 * ‖x‖ * deriv (lam t) ‖x‖ - 1) + 1
      = 8 * π * ‖x‖ ^ 2 * rho (f t) x
  /-- the second field equation -/
  field_mu : ∀ t ∈ I, ∀ x : E3, x ≠ 0 →
    exp (-2 * lam t ‖x‖) * (2 * ‖x‖ * deriv (mu t) ‖x‖ + 1) - 1
      = 8 * π * ‖x‖ ^ 2 * prs (f t) x

/-- The spacetime metric in Cartesian coordinates `(t,x) ∈ ℝ × ℝ³`:
`-e^{2μ}dt² + |dx|² + (e^{2λ}-1) dr²` with `dr = x·dx/|x|`, which is
`-e^{2μ}dt² + e^{2λ}dr² + r²(dθ²+sin²θ dφ²)`. -/
def metric (lam mu : ℝ → ℝ → ℝ) (p u w : ℝ × E3) : ℝ :=
  -exp (2 * mu p.1 ‖p.2‖) * u.1 * w.1 + ⟪u.2, w.2⟫
    + (exp (2 * lam p.1 ‖p.2‖) - 1) * (⟪p.2, u.2⟫ / ‖p.2‖) * (⟪p.2, w.2⟫ / ‖p.2‖)

/-- The spacetime region `t ≥ 0`. -/
def region : Set (ℝ × E3) := Ici 0 ×ˢ univ

/-- `γ` with velocity `γ'` is an affinely parametrised geodesic of the metric on the parameter
set `J`, staying in `t ≥ 0`.  The geodesic equation is written in its Euler–Lagrange form
`d/ds (g(γ',w)) = ½ ∂_w g (γ',γ')` for every fixed coordinate vector `w`. -/
structure IsGeodesicOn (lam mu : ℝ → ℝ → ℝ) (J : Set ℝ) (γ γ' : ℝ → ℝ × E3) : Prop where
  mem : ∀ s ∈ J, γ s ∈ region
  vel : ∀ s ∈ J, HasDerivWithinAt γ (γ' s) J s
  eq : ∀ s ∈ J, ∀ w : ℝ × E3,
    HasDerivWithinAt (fun σ => metric lam mu (γ σ) (γ' σ) w)
      (1 / 2 * fderivWithin ℝ (fun p => metric lam mu p (γ' s) (γ' s)) region (γ s) w) J s

/-- `u` is a future-directed causal (timelike or null) vector at `p`. -/
def FutureCausal (lam mu : ℝ → ℝ → ℝ) (p u : ℝ × E3) : Prop :=
  metric lam mu p u u ≤ 0 ∧ 0 < u.1

/-- Future geodesic completeness of the spacetime `t ≥ 0`: the metric is `C¹`, from every point
there starts a geodesic with any prescribed future-directed causal velocity which is defined for
all affine parameters `s ≥ 0`, and every future-directed causal geodesic defined on some `[0,b)`
extends to one defined on `[0,∞)`. -/
structure FutureGeodesicallyComplete (lam mu : ℝ → ℝ → ℝ) : Prop where
  metric_C1 : ∀ u w, ContDiffOn ℝ 1 (fun p => metric lam mu p u w) region
  exists_complete : ∀ p ∈ region, ∀ u, FutureCausal lam mu p u →
    ∃ γ γ', IsGeodesicOn lam mu (Ici 0) γ γ' ∧ γ 0 = p ∧ γ' 0 = u
  extend : ∀ b > 0, ∀ γ γ', IsGeodesicOn lam mu (Ico 0 b) γ γ' → FutureCausal lam mu (γ 0) (γ' 0) →
    ∃ Γ Γ', IsGeodesicOn lam mu (Ici 0) Γ Γ' ∧ ∀ s ∈ Ico 0 b, Γ s = γ s ∧ Γ' s = γ' s

end EV
