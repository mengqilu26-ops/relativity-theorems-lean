import BDNK.Defs

/-!
# Strong shocks in the sharply causal conformal BDNK fluid: definitions

The fluid is an instance of `BDNK.Fluid`, and profiles are plane-symmetric stationary fields in Minkowski
space whose stress tensor `BDNK.Fields.stress` has constant `T¹¹` and `T⁰¹`.
-/

open Filter Topology

noncomputable section

namespace BDNK.Shock

open BDNK

/-- The conformal BDNK fluid with `P = ε/3`, `η = η₀ ε^{3/4}`, `ζ = 0` and the parameter
`e = 4η/(3μ)` in the sharply causal case (see `sharpFluid_quad` : the squared sound speeds are `1` and
`(1-e)/9`). -/
def sharpFluid (e η₀ : ℝ) : Fluid where
  P := fun ε => ε / 3
  η := fun ε => η₀ * ε ^ (3 / 4 : ℝ)
  ζ := fun _ => 0
  τε := fun ε => 3 / e * (η₀ * ε ^ (3 / 4 : ℝ)) / ε
  τP := fun ε => 1 / e * (η₀ * ε ^ (3 / 4 : ℝ)) / ε
  τQ := fun ε => 9 / (4 - e) * (η₀ * ε ^ (3 / 4 : ℝ)) / ε
  βε := fun ε => 3 / (4 - e) * (η₀ * ε ^ (3 / 4 : ℝ)) / ε

/-- Stationary plane-symmetric fields in Minkowski space: energy density `ε(x¹)` and velocity
`u = (√(1+v²), v, 0, 0)` with `v = v(x¹)`. -/
def planar (ε v : ℝ → ℝ) : Fields where
  g := fun _ => mink
  ε := fun p => ε (p 1)
  u := fun p => ![√(1 + v (p 1) ^ 2), v (p 1), 0, 0]

/-- The constant states `(ε₋, v₋)`, `(ε₊, v₊)` form a standing shock: the fluid enters with the larger
velocity, and the fluxes `T¹¹`, `T⁰¹` of the two states agree. -/
structure IsShock (C : Fluid) (εm vm εp vp : ℝ) : Prop where
  εm_pos : 0 < εm
  εp_pos : 0 < εp
  vp_pos : 0 < vp
  vp_lt : vp < vm
  flux11 : (planar (fun _ => εm) (fun _ => vm)).stress C 1 1 0
    = (planar (fun _ => εp) (fun _ => vp)).stress C 1 1 0
  flux01 : (planar (fun _ => εm) (fun _ => vm)).stress C 0 1 0
    = (planar (fun _ => εp) (fun _ => vp)).stress C 0 1 0

/-- `(ε, v)` is a C¹ profile of the shock: positive energy density, constant fluxes `T¹¹`, `T⁰¹` of
the full viscous stress tensor, and the two states as limits. -/
structure IsProfile (C : Fluid) (εm vm εp vp : ℝ) (ε v : ℝ → ℝ) : Prop where
  ε_C1 : ContDiff ℝ 1 ε
  v_C1 : ContDiff ℝ 1 v
  ε_pos : ∀ x, 0 < ε x
  flux11 : ∃ k, ∀ p, (planar ε v).stress C 1 1 p = k
  flux01 : ∃ k, ∀ p, (planar ε v).stress C 0 1 p = k
  ε_bot : Tendsto ε atBot (𝓝 εm)
  v_bot : Tendsto v atBot (𝓝 vm)
  ε_top : Tendsto ε atTop (𝓝 εp)
  v_top : Tendsto v atTop (𝓝 vp)

/-! ### The reduced planar system, `w = v²`, `a = ε / T¹¹`, `q = T⁰¹ / T¹¹` -/

def S5 (e w : ℝ) : ℝ := 2 * (e + 8) * w + 5 * e + 4
def S3 (e w : ℝ) : ℝ := 2 * (e + 8) * w + 3 * e
def P0 (e w : ℝ) : ℝ := (e + 2) * (e + 8) * w + (1 - e) * (4 - e)
def P1 (e w : ℝ) : ℝ := (e + 2) * (e + 8) * w + e ^ 2 + e + 16
/-- `h = √(w(1+w))`. -/
def hh (w : ℝ) : ℝ := √(w * (1 + w))
/-- The flux ratio `T⁰¹/T¹¹` of the ideal state with `v² = w`. -/
def qOf (w : ℝ) : ℝ := 4 * hh w / (4 * w + 1)
/-- The energy density, divided by `T¹¹`, of the ideal state with `v² = w`. -/
def restA (w : ℝ) : ℝ := 3 / (4 * w + 1)
/-- The value of `v²` at which the profile equation is singular. -/
def ws (e : ℝ) : ℝ := (1 - e) / (8 + e)

def Phi (e q a w : ℝ) : ℝ :=
  e * a * w * ((e + 2) * w + e - 7) + w * P1 e w - q * hh w * P0 e w
def Gam (e q a w : ℝ) : ℝ :=
  -(e * a * (1 + w) * (2 * w - 1)) + q * hh w * S5 e w - (1 + w) * S3 e w

/-- What the analysis uses about a profile, in the variables `a`, `w`. The equations are only needed as long as
`w` has not gone below the singular value. -/
structure Prof (e wm wp : ℝ) (a w : ℝ → ℝ) : Prop where
  a_pos : ∀ x, 0 < a x
  a_diff : Differentiable ℝ a
  w_diff : Differentiable ℝ w
  ode : ∀ x, (∀ y ≤ x, ws e ≤ w y) → ws e < w x → ∃ g > 0,
    deriv a x = 2 * g * a x * Phi e (qOf wm) (a x) (w x) ∧
    deriv w x = 3 * g * w x * Gam e (qOf wm) (a x) (w x)
  sing : ∀ x, (∀ y ≤ x, ws e ≤ w y) → w x = ws e → Gam e (qOf wm) (a x) (w x) = 0
  a_bot : Tendsto a atBot (𝓝 (restA wm))
  w_bot : Tendsto w atBot (𝓝 wm)
  a_top : Tendsto a atTop (𝓝 (restA wp))
  w_top : Tendsto w atTop (𝓝 wp)

end BDNK.Shock
