/-
Internal notions: the reduced (Cartesian) form of the spherically symmetric Einstein–Vlasov
system, in which the metric is eliminated in favour of `f`.
-/
import EV.Defs

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-- uncurry a time slice -/
abbrev unc (g : E3 → E3 → ℝ) : E3 × E3 → ℝ := fun z => g z.1 z.2
/-- curry a function on phase space -/
abbrev cur (h : E3 × E3 → ℝ) : E3 → E3 → ℝ := fun x v => h (x, v)

/-- a fixed unit vector -/
def e0 : E3 := EuclideanSpace.single 0 1

/-- momentum density `∫ v f dv` (`= j(r) x/r`) -/
def JJ (g : E3 → E3 → ℝ) (x : E3) : E3 := ∫ v, g x v • v
/-- `∫ (x·v) v f dv/√(1+|v|²)` (`= p(r) x`) -/
def PP (g : E3 → E3 → ℝ) (x : E3) : E3 := ∫ v, (g x v * ⟪x, v⟫ / en v) • v
/-- `m(r)/r³` -/
def mm (g : E3 → E3 → ℝ) (x : E3) : ℝ := 4 * π * ∫ s in (0:ℝ)..1, s ^ 2 * rho g (s • x)
/-- `e^{-2λ} = 1 - 2m/r` -/
def DD (g : E3 → E3 → ℝ) (x : E3) : ℝ := 1 - 2 * ‖x‖ ^ 2 * mm g x
/-- `e^{λ+μ}` -/
def AA (g : E3 → E3 → ℝ) (x : E3) : ℝ :=
  exp (-(4 * π) * ∫ s in Ioi ‖x‖, s * (rho g (s • e0) + prs g (s • e0)) / DD g (s • e0))

/-- the characteristic vector field `(ẋ, v̇)` determined by the slice `g` -/
def Kt (g : E3 → E3 → ℝ) (z : E3 × E3) : E3 × E3 :=
  ((AA g z.1 * DD g z.1 / en z.2) • z.2,
   AA g z.1 • ((4 * π * ⟪JJ g z.1, z.2⟫) • z.1
      - en z.2 • (mm g z.1 • z.1 + (4 * π) • PP g z.1)))

/-- smooth rotation invariant cutoff: `1` on `{|x| ≤ Q, |v| ≤ Q}`, `0` if `|x|² ≥ Q²+1` or
`|v|² ≥ Q²+1` -/
def chi (Q : ℝ) (z : E3 × E3) : ℝ :=
  smoothTransition (Q ^ 2 + 1 - ‖z.1‖ ^ 2) * smoothTransition (Q ^ 2 + 1 - ‖z.2‖ ^ 2)

/-- cut off field -/
def Kc (Q : ℝ) (g : E3 → E3 → ℝ) (z : E3 × E3) : E3 × E3 := chi Q z • Kt g z

/-- `λ` reconstructed from the slice -/
def lamOf (g : E3 → E3 → ℝ) (r : ℝ) : ℝ := -(1 / 2) * log (DD g (r • e0))
/-- `μ` reconstructed from the slice -/
def muOf (g : E3 → E3 → ℝ) (r : ℝ) : ℝ := log (AA g (r • e0)) - lamOf g r

/-- continuous spherically symmetric slice with `0 ≤ g ≤ F` supported in `|x| ≤ R`, `|v| ≤ P` -/
structure Slice (F R P : ℝ) (g : E3 → E3 → ℝ) : Prop where
  cont : Continuous (unc g)
  nonneg : ∀ x v, 0 ≤ g x v
  le_F : ∀ x v, g x v ≤ F
  symm : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) x v, g (A x) (A v) = g x v
  supp : ∀ x v, g x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ P

/-- a family of slices, defined for all times, continuous with its phase space derivative -/
structure SliceFam (F R P : ℝ) (f : ℝ → E3 → E3 → ℝ) : Prop where
  slice : ∀ t, Slice F R P (f t)
  c1 : ∀ t, ContDiff ℝ 1 (unc (f t))
  cont : Continuous (fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2)
  dcont : Continuous (fun q : ℝ × E3 × E3 => fderiv ℝ (unc (f q.1)) q.2)

/-- `[0,T)` or `[0,∞)` -/
structure TimeInt (I : Set ℝ) : Prop where
  zero_mem : (0:ℝ) ∈ I
  nonneg : ∀ t ∈ I, 0 ≤ t
  icc : ∀ t ∈ I, Icc 0 t ⊆ I
  right : ∀ t ∈ I, ∃ t' ∈ I, t < t'

/-- `C¹` family of slices on `I` -/
structure Fam (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ) : Prop where
  c1 : ContDiffOn ℝ 1 (fun q : ℝ × E3 × E3 => f q.1 q.2.1 q.2.2) (I ×ˢ univ)
  nonneg : ∀ t ∈ I, ∀ x v, 0 ≤ f t x v
  symm : ∀ t ∈ I, ∀ (A : E3 ≃ₗᵢ[ℝ] E3) x v, f t (A x) (A v) = f t x v
  supp : ∀ t ∈ I, ∃ R, ∀ s ∈ I, s ≤ t → ∀ x v, f s x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ R

/-- solution of the reduced system -/
structure IsRed (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ) : Prop extends Fam I f where
  dpos : ∀ t ∈ I, ∀ x, 0 < DD (f t) x
  vlasov : ∀ t ∈ I, 0 < t → ∀ z : E3 × E3,
    HasDerivAt (fun s => f s z.1 z.2) (-(fderiv ℝ (unc (f t)) z (Kt (f t) z))) t

/-- `clamp T t = max 0 (min t T)` -/
def clamp (T t : ℝ) : ℝ := max 0 (min t T)

/-- the "good unknown" in the variational equation -/
def good (g : E3 → E3 → ℝ) (x v y u : E3) : E3 :=
  u - (4 * π * en v / DD g x * ⟪x, y⟫) • JJ g x

/-- derivative of `v ↦ v/√(1+|v|²)` -/
def velD (v : E3) : E3 →L[ℝ] E3 := fderiv ℝ (fun w : E3 => (1 / en w) • w) v

/-- global flow `Φ s t y` (value at time `s` of the solution passing through `y` at time `t`)
with derivative `W` -/
structure IsFlow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ℝ → E → E) (DK : ℝ → E → E →L[ℝ] E)
    (Φ : ℝ → ℝ → E → E) (W : ℝ → ℝ → E → E →L[ℝ] E) : Prop where
  self : ∀ t y, Φ t t y = y
  deriv : ∀ s t y, HasDerivAt (fun s => Φ s t y) (K s (Φ s t y)) s
  comp : ∀ s r t y, Φ s r (Φ r t y) = Φ s t y
  W_self : ∀ t y, W t t y = ContinuousLinearMap.id ℝ E
  W_deriv : ∀ s t y, HasDerivAt (fun s => W s t y) ((DK s (Φ s t y)).comp (W s t y)) s
  hasFDeriv : ∀ s t y, HasFDerivAt (fun y => Φ s t y) (W s t y) y
  cont : Continuous (fun q : ℝ × ℝ × E => Φ q.1 q.2.1 q.2.2)
  W_cont : Continuous (fun q : ℝ × ℝ × E => W q.1 q.2.1 q.2.2)

end EV
