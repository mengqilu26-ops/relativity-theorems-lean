import Mathlib

/-!
# Bemfica–Disconzi–Noronha–Kovtun viscous fluids: definitions

Everything is written in a coordinate chart, so space-time is (an open piece of) `Fin 4 → ℝ`, and a
metric is a matrix-valued function.  Signature `(-,+,+,+)`, units `G = c = 1`.
No object below is "the principal symbol, by fiat": the stress tensor, its covariant divergence, the
Ricci tensor and the harmonic-gauge Einstein operator are defined from the fields and their
coordinate derivatives, and the principal symbol is extracted from those operators.
-/

open scoped BigOperators Matrix

noncomputable section

namespace BDNK

/-- Coordinates of a chart of space-time. -/
abbrev Pt := Fin 4 → ℝ

/-- Covectors at a point, in components. -/
abbrev Cov := Fin 4 → ℝ

/-- Coordinate partial derivative `∂_i f (x)`. -/
def pd (i : Fin 4) (f : Pt → ℝ) (x : Pt) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- The constitutive functions of the fluid, all functions of the energy density `ε`:
pressure, shear and bulk viscosity, and the further transport coefficients. -/
structure Fluid where
  P : ℝ → ℝ
  η : ℝ → ℝ
  ζ : ℝ → ℝ
  τε : ℝ → ℝ
  τP : ℝ → ℝ
  τQ : ℝ → ℝ
  βε : ℝ → ℝ

/-- The unknowns: metric `g_{ab}`, energy density `ε`, velocity `u^a`. -/
structure Fields where
  g : Pt → Matrix (Fin 4) (Fin 4) ℝ
  ε : Pt → ℝ
  u : Pt → Fin 4 → ℝ

/-! ### Geometry -/

/-- Christoffel symbols `Γ^l_{ab} = ½ g^{lk} (∂_a g_{bk} + ∂_b g_{ak} - ∂_k g_{ab})`. -/
def christoffel (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (l a b : Fin 4) (x : Pt) : ℝ :=
  1 / 2 * ∑ k, (g x)⁻¹ l k *
    (pd a (fun y => g y b k) x + pd b (fun y => g y a k) x - pd k (fun y => g y a b) x)

/-- Ricci tensor
`R_{ab} = ∂_l Γ^l_{ab} - ∂_b Γ^l_{al} + Γ^l_{lk} Γ^k_{ab} - Γ^l_{bk} Γ^k_{al}`. -/
def ricci (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) (x : Pt) : ℝ :=
  ∑ l, pd l (christoffel g l a b) x - ∑ l, pd b (christoffel g l a l) x
    + ∑ l, ∑ k, (christoffel g l l k x * christoffel g k a b x
        - christoffel g l b k x * christoffel g k a l x)

/-- Scalar curvature. -/
def scalarCurv (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * ricci g a b x

/-- Einstein tensor `R_{ab} - ½ R g_{ab}`. -/
def einsteinTensor (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) (x : Pt) : ℝ :=
  ricci g a b x - 1 / 2 * scalarCurv g x * g x a b

/-- The harmonic-gauge quantity `F_n = g_{nl} g^{ab} Γ^l_{ab}`.  The coordinates are harmonic
exactly when it vanishes. -/
def gaugeLow (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (n : Fin 4) (x : Pt) : ℝ :=
  ∑ l, g x n l * ∑ a, ∑ b, (g x)⁻¹ a b * christoffel g l a b x

/-- Ricci tensor reduced by the harmonic gauge, `R_{ab} - ½ (∂_a F_b + ∂_b F_a)`. -/
def reducedRicci (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) (x : Pt) : ℝ :=
  ricci g a b x - 1 / 2 * (pd a (gaugeLow g b) x + pd b (gaugeLow g a) x)

/-! ### The fluid -/

namespace Fields

variable (φ : Fields)

/-- `∇_a u^m`. -/
def covU (a m : Fin 4) (x : Pt) : ℝ :=
  pd a (fun y => φ.u y m) x + ∑ l, christoffel φ.g m a l x * φ.u x l

/-- `∇_a u_b = g_{bk} ∇_a u^k`. -/
def covULow (a b : Fin 4) (x : Pt) : ℝ := ∑ k, φ.g x b k * φ.covU a k x

/-- `u_a`. -/
def uLow (a : Fin 4) (x : Pt) : ℝ := ∑ b, φ.g x a b * φ.u x b

/-- `Δ^{mn} = g^{mn} + u^m u^n`. -/
def projUp (m n : Fin 4) (x : Pt) : ℝ := (φ.g x)⁻¹ m n + φ.u x m * φ.u x n

/-- `Δ_{ab} = g_{ab} + u_a u_b`. -/
def projLow (a b : Fin 4) (x : Pt) : ℝ := φ.g x a b + φ.uLow a x * φ.uLow b x

/-- Expansion `∇_a u^a`. -/
def expansion (x : Pt) : ℝ := ∑ a, φ.covU a a x

/-- `u^a ∇_a ε`. -/
def dotEps (x : Pt) : ℝ := ∑ a, φ.u x a * pd a φ.ε x

/-- `u^a ∇_a u^m`. -/
def accel (m : Fin 4) (x : Pt) : ℝ := ∑ a, φ.u x a * φ.covU a m x

/-- Shear tensor
`σ^{mn} = ½ Δ^{ma} Δ^{nb} (∇_a u_b + ∇_b u_a - ⅔ Δ_{ab} ∇_l u^l)`. -/
def shear (m n : Fin 4) (x : Pt) : ℝ :=
  1 / 2 * ∑ a, ∑ b, φ.projUp m a x * φ.projUp n b x *
    (φ.covULow a b x + φ.covULow b a x - 2 / 3 * φ.projLow a b x * φ.expansion x)

variable (C : Fluid)

/-- `𝒜 = τ_ε (u^a ∇_a ε + (ε + P) ∇_a u^a)`. -/
def corrA (x : Pt) : ℝ :=
  C.τε (φ.ε x) * (φ.dotEps x + (φ.ε x + C.P (φ.ε x)) * φ.expansion x)

/-- `Π = -ζ ∇_a u^a + τ_P (u^a ∇_a ε + (ε + P) ∇_a u^a)`. -/
def corrPi (x : Pt) : ℝ :=
  -(C.ζ (φ.ε x)) * φ.expansion x
    + C.τP (φ.ε x) * (φ.dotEps x + (φ.ε x + C.P (φ.ε x)) * φ.expansion x)

/-- `𝒬^m = τ_Q (ε + P) u^a ∇_a u^m + β_ε Δ^{mn} ∇_n ε`. -/
def corrQ (m : Fin 4) (x : Pt) : ℝ :=
  C.τQ (φ.ε x) * (φ.ε x + C.P (φ.ε x)) * φ.accel m x
    + C.βε (φ.ε x) * ∑ n, φ.projUp m n x * pd n φ.ε x

/-- The BDNK stress tensor
`T^{mn} = (ε+𝒜) u^m u^n + (P+Π) Δ^{mn} - 2 η σ^{mn} + u^m 𝒬^n + u^n 𝒬^m`. -/
def stress (m n : Fin 4) (x : Pt) : ℝ :=
  (φ.ε x + φ.corrA C x) * φ.u x m * φ.u x n
    + (C.P (φ.ε x) + φ.corrPi C x) * φ.projUp m n x
    - 2 * C.η (φ.ε x) * φ.shear m n x
    + φ.u x m * φ.corrQ C n x + φ.u x n * φ.corrQ C m x

/-- The fluid equations of motion are `divStress = 0`, where
`divStress n = ∇_m T^{mn} = ∂_m T^{mn} + Γ^m_{ml} T^{ln} + Γ^n_{ml} T^{ml}`. -/
def divStress (n : Fin 4) (x : Pt) : ℝ :=
  ∑ m, pd m (φ.stress C m n) x
    + ∑ m, ∑ l, christoffel φ.g m m l x * φ.stress C l n x
    + ∑ m, ∑ l, christoffel φ.g n m l x * φ.stress C m l x

/-- `T_{ab}`. -/
def stressLow (a b : Fin 4) (x : Pt) : ℝ :=
  ∑ m, ∑ n, φ.g x a m * φ.g x b n * φ.stress C m n x

/-- `g_{ab} T^{ab}`. -/
def stressTrace (x : Pt) : ℝ := ∑ m, ∑ n, φ.g x m n * φ.stress C m n x

/-- Einstein's equations coupled to the fluid are `einsteinEq = 0`, where
`einsteinEq a b = R_{ab} - ½ R g_{ab} - 8 π T_{ab}`. -/
def einsteinEq (a b : Fin 4) (x : Pt) : ℝ :=
  einsteinTensor φ.g a b x - 8 * Real.pi * φ.stressLow C a b x

/-- Einstein's equations in harmonic gauge (trace-reversed):
`R_{ab} - ½ (∂_a F_b + ∂_b F_a) - 8 π (T_{ab} - ½ T g_{ab})`. -/
def reducedEinsteinEq (a b : Fin 4) (x : Pt) : ℝ :=
  reducedRicci φ.g a b x
    - 8 * Real.pi * (φ.stressLow C a b x - 1 / 2 * φ.stressTrace C x * φ.g x a b)

end Fields

/-! ### Principal symbols, characteristics, hyperbolicity

For a second-order quasilinear operator `𝒫`, adding to the fields `½ S² ψ` with `S(p) = 0`,
`dS(p) = ξ` leaves the 1-jet at `p` unchanged and changes `∂_a ∂_b` of the fields at `p` by
`ξ_a ξ_b ψ`.  Hence `𝒫(φ + ½ S² ψ)(p) - 𝒫(φ)(p)` is exactly the principal symbol of `𝒫` at `φ`,
in the direction `ξ`, applied to the amplitude `ψ`. -/

/-- `½ (ξ·(x-p))²`. -/
def bump (p : Pt) (ξ : Cov) (x : Pt) : ℝ := 1 / 2 * (∑ i, ξ i * (x i - p i)) ^ 2

/-- Amplitudes `(δε, δu)` of the fluid on a fixed background. -/
abbrev FluidAmp := ℝ × (Fin 4 → ℝ)

/-- Amplitudes `(δε, δu, δg)` of the coupled system. -/
abbrev CoupledAmp := ℝ × (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ

/-- The fields `φ + ½ S² ψ`. -/
def Fields.perturb (φ : Fields) (p : Pt) (ξ : Cov) (ψ : CoupledAmp) : Fields where
  g := fun x => φ.g x + bump p ξ x • ψ.2.2
  ε := fun x => φ.ε x + bump p ξ x * ψ.1
  u := fun x => φ.u x + bump p ξ x • ψ.2.1

/-- Principal symbol of the fluid equations with the metric among the unknowns. -/
def fluidSymbolFull (C : Fluid) (φ : Fields) (p : Pt) (ξ : Cov) (ψ : CoupledAmp) : Fin 4 → ℝ :=
  fun n => (φ.perturb p ξ ψ).divStress C n p - φ.divStress C n p

/-- Principal symbol of the fluid equations on the fixed background metric. -/
def fluidSymbol (C : Fluid) (φ : Fields) (p : Pt) (ξ : Cov) (ψ : FluidAmp) : Fin 4 → ℝ :=
  fluidSymbolFull C φ p ξ (ψ.1, ψ.2, 0)

/-- Principal symbol of the harmonic-gauge Einstein equations. -/
def einsteinSymbol (C : Fluid) (φ : Fields) (p : Pt) (ξ : Cov) (ψ : CoupledAmp) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => (φ.perturb p ξ ψ).reducedEinsteinEq C a b p - φ.reducedEinsteinEq C a b p

/-- Principal symbol of the coupled Einstein–BDNK system in harmonic gauge. -/
def coupledSymbol (C : Fluid) (φ : Fields) (p : Pt) (ξ : Cov) (ψ : CoupledAmp) :
    (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ :=
  (fluidSymbolFull C φ p ξ ψ, einsteinSymbol C φ p ξ ψ)

/-- Fluid amplitudes compatible with `g_{ab} u^a u^b = -1`, i.e. `u_a δu^a = 0`. -/
def fluidTangent (φ : Fields) (p : Pt) : Submodule ℝ FluidAmp where
  carrier := {ψ | ∑ a, ∑ b, φ.g p a b * φ.u p a * ψ.2 b = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib] at *
    rw [hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at *
    have : ∀ a b, φ.g p a b * φ.u p a * (c * x.2 b) = c * (φ.g p a b * φ.u p a * x.2 b) := by
      intros; ring
    simp only [this, ← Finset.mul_sum, hx, mul_zero]

/-- Coupled amplitudes with `δg` symmetric and compatible with `g_{ab} u^a u^b = -1`, i.e.
`2 u_a δu^a + δg_{ab} u^a u^b = 0`. -/
def coupledTangent (φ : Fields) (p : Pt) : Submodule ℝ CoupledAmp where
  carrier := {ψ | ψ.2.2.IsSymm ∧
    2 * (∑ a, ∑ b, φ.g p a b * φ.u p a * ψ.2.1 b) + ∑ a, ∑ b, ψ.2.2 a b * φ.u p a * φ.u p b = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨hx.add hy, ?_⟩
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Matrix.add_apply, mul_add, add_mul,
      Finset.sum_add_distrib] at *
    linarith
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    refine ⟨hx.smul c, ?_⟩
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul] at *
    have h1 : ∀ a b, φ.g p a b * φ.u p a * (c * x.2.1 b) = c * (φ.g p a b * φ.u p a * x.2.1 b) := by
      intros; ring
    have h2 : ∀ a b, c * x.2.2 a b * φ.u p a * φ.u p b = c * (x.2.2 a b * φ.u p a * φ.u p b) := by
      intros; ring
    simp only [h1, h2, ← Finset.mul_sum]
    linear_combination c * hx'

section Abstract

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- `ξ` is characteristic for the symbol `S` on the amplitudes `T`: `S(ξ)` has a kernel. -/
def IsCharacteristic (S : Cov → V → W) (T : Submodule ℝ V) (ξ : Cov) : Prop :=
  ∃ ψ ∈ T, ψ ≠ 0 ∧ S ξ ψ = 0

/-- The complex number `z` is a root of the characteristic equation in the direction `n`:
`S(z n + k)` has a complex kernel vector `ψ₁ + i ψ₂`.  Here `S`, which is quadratic in `ξ`, is
extended to the complex covector `z n + k` by
`S(z n + k) = z² S(n) + z (S(n+k) - S(n) - S(k)) + S(k)`; the two equations are its real and
imaginary parts. -/
def IsComplexRoot (S : Cov → V → W) (T : Submodule ℝ V) (n k : Cov) (z : ℂ) : Prop :=
  ∃ ψ₁ ∈ T, ∃ ψ₂ ∈ T, (ψ₁ ≠ 0 ∨ ψ₂ ≠ 0) ∧
    (z ^ 2).re • S n ψ₁ - (z ^ 2).im • S n ψ₂
      + z.re • (S (n + k) ψ₁ - S n ψ₁ - S k ψ₁) - z.im • (S (n + k) ψ₂ - S n ψ₂ - S k ψ₂)
      + S k ψ₁ = 0 ∧
    (z ^ 2).re • S n ψ₂ + (z ^ 2).im • S n ψ₁
      + z.re • (S (n + k) ψ₂ - S n ψ₂ - S k ψ₂) + z.im • (S (n + k) ψ₁ - S n ψ₁ - S k ψ₁)
      + S k ψ₂ = 0

/-- Strong hyperbolicity in the direction `n`: `S(n)` is invertible on `T`, and for each `k` not
proportional to `n` the eigenvalue problem `S(Λ n + k) ψ = 0` has real eigenvalues and a complete
set of eigenvectors, i.e. the vectors `(ψ, Λ ψ)` span the whole space of Cauchy data `T × T`. -/
def StronglyHyperbolic (S : Cov → V → W) (T : Submodule ℝ V) (n : Cov) : Prop :=
  (∀ ψ ∈ T, S n ψ = 0 → ψ = 0) ∧
  ∀ k : Cov, (∀ c : ℝ, k ≠ c • n) → ∀ χ₀ ∈ T, ∀ χ₁ ∈ T,
    (χ₀, χ₁) ∈ Submodule.span ℝ
      {q : V × V | ∃ Λ : ℝ, ∃ ψ ∈ T, S (Λ • n + k) ψ = 0 ∧ q = (ψ, Λ • ψ)}

end Abstract

/-- `g^{ab} ξ_a ξ_b`. -/
def cometric (G : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Cov) : ℝ := ∑ a, ∑ b, G⁻¹ a b * ξ a * ξ b

/-- Causality of a system with symbol `S`, as in Bemfica–Disconzi–Noronha:
(C1) the roots of the characteristic equation in any timelike direction are real;
(C2) every characteristic covector is spacelike or null, i.e. lies outside or on the light cone. -/
def Causal {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (G : Matrix (Fin 4) (Fin 4) ℝ) (S : Cov → V → W) (T : Submodule ℝ V) : Prop :=
  (∀ n k : Cov, cometric G n < 0 → ∀ z : ℂ, IsComplexRoot S T n k z → z.im = 0) ∧
  (∀ ξ : Cov, IsCharacteristic S T ξ → 0 ≤ cometric G ξ)

/-! ### Hypotheses on the state -/

/-- The Minkowski metric `diag(-1,1,1,1)`. -/
def mink : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, 1, 1, 1]

/-- `G` has Lorentzian signature: it is `diag(-1,1,1,1)` in some frame. -/
def Lorentzian (G : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ e : Matrix (Fin 4) (Fin 4) ℝ, IsUnit e.det ∧ eᵀ * G * e = mink

/-- Regularity and algebraic constraints for a state near the point `p`. -/
structure RegularAt (C : Fluid) (φ : Fields) (p : Pt) : Prop where
  g_smooth : ∀ a b, ContDiffAt ℝ 2 (fun x => φ.g x a b) p
  ε_smooth : ContDiffAt ℝ 2 φ.ε p
  u_smooth : ∀ a, ContDiffAt ℝ 2 (fun x => φ.u x a) p
  g_symm : ∀ x, (φ.g x).IsSymm
  g_lorentz : Lorentzian (φ.g p)
  u_unit : ∑ a, ∑ b, φ.g p a b * φ.u p a * φ.u p b = -1
  P_diff : DifferentiableAt ℝ C.P (φ.ε p)
  η_diff : DifferentiableAt ℝ C.η (φ.ε p)
  ζ_diff : DifferentiableAt ℝ C.ζ (φ.ε p)
  τε_diff : DifferentiableAt ℝ C.τε (φ.ε p)
  τP_diff : DifferentiableAt ℝ C.τP (φ.ε p)
  τQ_diff : DifferentiableAt ℝ C.τQ (φ.ε p)
  βε_diff : DifferentiableAt ℝ C.βε (φ.ε p)

/-! ### The explicit inequalities -/

/-- Values of the constitutive functions at one energy density: `ρ = ε + P`, `c2 = dP/dε`, and
the transport coefficients. -/
structure Coef where
  ρ : ℝ
  c2 : ℝ
  η : ℝ
  ζ : ℝ
  τε : ℝ
  τP : ℝ
  τQ : ℝ
  βε : ℝ

/-- The coefficients of the fluid `C` at energy density `e`. -/
def Fluid.coef (C : Fluid) (e : ℝ) : Coef where
  ρ := e + C.P e
  c2 := deriv C.P e
  η := C.η e
  ζ := C.ζ e
  τε := C.τε e
  τP := C.τP e
  τQ := C.τQ e
  βε := C.βε e

namespace Coef

variable (c : Coef)

/-- `V = ζ + 4η/3`. -/
def visc : ℝ := c.ζ + 4 / 3 * c.η

/-- Coefficients of the sound-channel form `A b⁴ - B b² y + D y²`. -/
def quadA : ℝ := c.ρ * c.τε * c.τQ
def quadB : ℝ := c.τε * (c.ρ * c.βε + c.visc) + c.ρ * c.τP * c.τQ
def quadD : ℝ := c.βε * (c.ρ * c.τP - c.visc)

/-- Standing sign assumptions. -/
structure Basic : Prop where
  ρ_pos : 0 < c.ρ
  τε_pos : 0 < c.τε
  τQ_pos : 0 < c.τQ
  η_nonneg : 0 ≤ c.η

/-- The causality inequalities (with weak inequalities, so null characteristics are allowed). -/
structure CausalIneq : Prop where
  shear : c.η ≤ c.ρ * c.τQ
  disc : 4 * c.quadA * c.quadD ≤ c.quadB ^ 2
  D_nonneg : 0 ≤ c.quadD
  B_nonneg : 0 ≤ c.quadB
  B_le : c.quadB ≤ 2 * c.quadA
  B_le' : c.quadB ≤ c.quadA + c.quadD

/-- The strict inequalities, with `η > 0`. -/
structure StrictIneq : Prop where
  η_pos : 0 < c.η
  shear : c.η < c.ρ * c.τQ
  disc : 4 * c.quadA * c.quadD < c.quadB ^ 2
  D_pos : 0 < c.quadD
  B_nonneg : 0 ≤ c.quadB
  B_lt : c.quadB < 2 * c.quadA
  B_lt' : c.quadB < c.quadA + c.quadD

/-- The further inequalities for linear stability.  With `s = τ_ε + τ_Q` and
`G = ζ + 4η/3 + ρ c_s² s`, the last one is the Routh–Hurwitz inequality at large wave number. -/
structure StableIneq : Prop where
  η_pos : 0 < c.η
  ζ_nonneg : 0 ≤ c.ζ
  c2_pos : 0 < c.c2
  hurwitz : c.quadA * (c.visc + c.ρ * c.c2 * (c.τε + c.τQ)) ^ 2
      + c.ρ ^ 2 * (c.τε + c.τQ) ^ 2 * c.quadD
    ≤ c.ρ * (c.τε + c.τQ) * c.quadB * (c.visc + c.ρ * c.c2 * (c.τε + c.τQ))

end Coef

/-- The inequalities (6), (7a)–(7c) of Bemfica–Disconzi–Noronha, Phys. Rev. D 100 (2019) 104020,
in that paper's variables. -/
structure BDN2019 (lam χ₁ χ₂ χ₃ χ₄ η c2 : ℝ) : Prop where
  lam_pos : 0 < lam
  χ₁_pos : 0 < χ₁
  η_nonneg : 0 ≤ η
  eq6 : 0 ≤ 9 * lam ^ 2 * χ₂ ^ 2 * c2 ^ 2
      + 6 * lam * c2 * (χ₁ * (4 * η - 3 * χ₄) * (2 * lam + χ₂) + 3 * χ₂ * χ₃ * (lam + χ₂))
      + (χ₁ * (4 * η - 3 * χ₄) + 3 * χ₃ * (lam + χ₂)) ^ 2
  eq7a : η ≤ lam
  eq7b : 0 ≤ c2 * (3 * χ₄ - 4 * η)
  eq7c_left : c2 * lam * χ₂ + lam * χ₃ + χ₂ * χ₃ - χ₁ * (χ₄ - 4 / 3 * η)
      ≤ lam * χ₁ + c2 * lam * (χ₄ - 4 * η / 3)
  eq7c_right : 0 ≤ c2 * lam * χ₂ + lam * χ₃ + χ₂ * χ₃ - χ₁ * (χ₄ - 4 / 3 * η)

/-! ### Linearization about constant states in Minkowski space -/

/-- The constant state `(ε₀, u₀)` in Minkowski space, plus `s` times a perturbation `(e, v)`. -/
def linePerturb (ε₀ : ℝ) (u₀ : Fin 4 → ℝ) (e : Pt → ℝ) (v : Pt → Fin 4 → ℝ) (s : ℝ) : Fields where
  g := fun _ => mink
  ε := fun x => ε₀ + s * e x
  u := fun x a => u₀ a + s * v x a

/-- `(e, v)` solves the fluid equations linearized about the constant state `(ε₀, u₀)`:
the derivative at `s = 0` of `∇_m T^{mn}` along the perturbation vanishes at every point, and the
linearized normalization `u₀ · v = 0` holds. -/
def IsLinearizedSolution (C : Fluid) (ε₀ : ℝ) (u₀ : Fin 4 → ℝ)
    (e : Pt → ℝ) (v : Pt → Fin 4 → ℝ) : Prop :=
  (∀ x, ∑ a, ∑ b, mink a b * u₀ a * v x b = 0) ∧
  ∀ x n, HasDerivAt (fun s => (linePerturb ε₀ u₀ e v s).divStress C n x) 0 0

/-- The mode `exp(Γ t + i k·x)`, `t = x⁰`. -/
def mode (Γ : ℂ) (k : Fin 3 → ℝ) (x : Pt) : ℂ :=
  Complex.exp (Γ * (x 0 : ℂ) + Complex.I * ∑ j : Fin 3, (k j : ℂ) * (x j.succ : ℂ))

/-- The complex plane wave `(E, U) exp(Γ t + i k·x)` solves the linearized equations: its real
and imaginary parts do. -/
def IsModeSolution (C : Fluid) (ε₀ : ℝ) (u₀ : Fin 4 → ℝ) (Γ : ℂ) (k : Fin 3 → ℝ)
    (E : ℂ) (U : Fin 4 → ℂ) : Prop :=
  IsLinearizedSolution C ε₀ u₀ (fun x => (E * mode Γ k x).re) (fun x a => (U a * mode Γ k x).re) ∧
  IsLinearizedSolution C ε₀ u₀ (fun x => (E * mode Γ k x).im) (fun x a => (U a * mode Γ k x).im)

end BDNK
