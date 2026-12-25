import KerrCauchyHorizon.Radius

/-! # The Kerr metric solves the vacuum Einstein equations; its horizons are null

On the open set `r > 0` every component of the metric, of its inverse and of the Christoffel
symbols is a polynomial in the five functions `r, S = 1/Σ, n₀, n₁, n₂` (with coefficients depending
on `σ, M, a`), and so are the partial derivatives of these five functions. We therefore represent
these components by formal polynomials (`Vac.KPoly`), differentiate them formally, and check the
resulting identities modulo the relations `|n|² = 1`, `S (r² + a² n₂²) = 1`, `σ² = 1`.
The table of Christoffel symbols and the cofactors in the `linear_combination` calls were computed
by a computer algebra system; Lean checks them. -/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

/-- The components of the Kerr metric are `ηᵢⱼ + H ℓᵢ ℓⱼ`. -/
theorem comp_kerrG (σ M a : ℝ) (p : E4) (i j : Fin 4) :
    comp (kerrG σ M a) i j p =
      (if i = j then etaSign i else 0) + kerrH M a p *
        (![σ, kerrN σ a p 0, kerrN σ a p 1, kerrN σ a p 2] i *
          ![σ, kerrN σ a p 0, kerrN σ a p 1, kerrN σ a p 2] j) := by
  have hd (i j : Fin 4) : dx i (dir j) = if i = j then 1 else 0 := by
    simp [dx, dir]
  have hL (i : Fin 4) : kerrL σ a p (dir i) =
      ![σ, kerrN σ a p 0, kerrN σ a p 1, kerrN σ a p 2] i := by
    fin_cases i <;> simp [kerrL, hd]
  have he : eta (dir i) (dir j) = if i = j then etaSign i else 0 := by
    fin_cases i <;> fin_cases j <;> simp [eta, tens, hd, Fin.sum_univ_four]
  have h1 : comp (kerrG σ M a) i j p =
      eta (dir i) (dir j) + kerrH M a p * (kerrL σ a p (dir i) * kerrL σ a p (dir j)) := by
    simp [comp, kerrG, tens]
  rw [h1, he, hL, hL]

/-- The inverse Kerr metric is `η⁻¹ - H ℓ♯ ⊗ ℓ♯`, `ℓ♯ = (-σ, n)`. -/
theorem compInv_kerrG {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (i j : Fin 4) :
    compInv (kerrG σ M a) i j p =
      (if i = j then etaSign i else 0) - kerrH M a p *
        (![-σ, kerrN σ a p 0, kerrN σ a p 1, kerrN σ a p 2] i *
          ![-σ, kerrN σ a p 0, kerrN σ a p 1, kerrN σ a p 2] j) := by
  have hn := kerrN_norm hσ hr
  have key : (Matrix.of fun i j ↦ comp (kerrG σ M a) i j p)⁻¹ =
      Matrix.of fun i j ↦ (if i = j then etaSign i else 0) - kerrH M a p *
        (![-σ, kerrN σ a p 0, kerrN σ a p 1, kerrN σ a p 2] i *
          ![-σ, kerrN σ a p 0, kerrN σ a p 1, kerrN σ a p 2] j) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, comp_kerrG, Fin.sum_univ_four]
    generalize kerrH M a p = H
    generalize kerrN σ a p 0 = x at *
    generalize kerrN σ a p 1 = y at *
    generalize kerrN σ a p 2 = z at *
    have e : ∀ u v : ℝ, u = v + -H ^ 2 * (![σ, x, y, z] i * ![-σ, x, y, z] j) *
        ((x ^ 2 + y ^ 2 + z ^ 2) - 1 - (σ ^ 2 - 1)) → u = v := by
      intro u v h
      rw [h, hn, hσ]; ring
    apply e
    fin_cases i <;> fin_cases j <;> simp [etaSign] <;> ring
  rw [compInv, key, Matrix.of_apply]

namespace Vac

/-- Formal polynomials in the five functions `r, S, n₀, n₁, n₂`. -/
inductive KPoly : Type
  | c (t : ℝ) : KPoly
  | R : KPoly
  | S : KPoly
  | X : KPoly
  | Y : KPoly
  | Z : KPoly
  | add (e f : KPoly) : KPoly
  | mul (e f : KPoly) : KPoly
  | pow (e : KPoly) (n : ℕ) : KPoly

local infixl:65 " +ₖ " => KPoly.add
local infixl:70 " *ₖ " => KPoly.mul

namespace KPoly

/-- Evaluation. -/
def ev (r S x y z : ℝ) : KPoly → ℝ
  | c t => t
  | R => r
  | KPoly.S => S
  | X => x
  | Y => y
  | Z => z
  | add e f => ev r S x y z e + ev r S x y z f
  | mul e f => ev r S x y z e * ev r S x y z f
  | pow e n => ev r S x y z e ^ n

/-- The derivative, given the derivatives of the five functions. -/
def dv (r S x y z r' S' x' y' z' : ℝ) : KPoly → ℝ
  | c _ => 0
  | R => r'
  | KPoly.S => S'
  | X => x'
  | Y => y'
  | Z => z'
  | add e f => dv r S x y z r' S' x' y' z' e + dv r S x y z r' S' x' y' z' f
  | mul e f => dv r S x y z r' S' x' y' z' e * ev r S x y z f
      + ev r S x y z e * dv r S x y z r' S' x' y' z' f
  | pow e n => n * ev r S x y z e ^ (n - 1) * dv r S x y z r' S' x' y' z' e

end KPoly

/-- `∂ᵢ r`. -/
def dR (σ a r S x y z : ℝ) : Fin 4 → ℝ :=
  ![0, r * S * (r * x - σ * a * y), r * S * (r * y + σ * a * x), z * (r ^ 2 + a ^ 2) * S]

/-- `∂ᵢ n₀`. -/
def dX (σ a r S x y z : ℝ) : Fin 4 → ℝ :=
  ![0, r * S * (1 - x * x), -(r * S * y * x) + σ * a * z * S * z,
    -(r * S * z * x) - σ * a * z * S * y]

/-- `∂ᵢ n₁`. -/
def dY (σ a r S x y z : ℝ) : Fin 4 → ℝ :=
  ![0, -(r * S * x * y) - σ * a * z * S * z, r * S * (1 - y * y),
    -(r * S * z * y) + σ * a * z * S * x]

/-- `∂ᵢ n₂`. -/
def dZ (σ a r S x y z : ℝ) : Fin 4 → ℝ :=
  ![0, -(r * S * x * z) + σ * a * z * S * y, -(r * S * y * z) - σ * a * z * S * x,
    r * S * (1 - z * z)]

/-- `∂ᵢ S`. -/
def dS (σ a r S x y z : ℝ) (i : Fin 4) : ℝ :=
  -S ^ 2 * (2 * r * dR σ a r S x y z i + 2 * a ^ 2 * z * dZ σ a r S x y z i)

/-- `∂ᵢ` of a formal polynomial. -/
def D (σ a r S x y z : ℝ) (i : Fin 4) (e : KPoly) : ℝ :=
  e.dv r S x y z (dR σ a r S x y z i) (dS σ a r S x y z i) (dX σ a r S x y z i)
    (dY σ a r S x y z i) (dZ σ a r S x y z i)

/-- Evaluation at a point of Kerr–Schild space. -/
def at' (σ a : ℝ) (p : E4) (e : KPoly) : ℝ :=
  e.ev (kerrR a p) (kerrS a p) (kerrN σ a p 0) (kerrN σ a p 1) (kerrN σ a p 2)

/-- The formal derivative at a point of Kerr–Schild space. -/
def Dat (σ a : ℝ) (p : E4) (i : Fin 4) (e : KPoly) : ℝ :=
  D σ a (kerrR a p) (kerrS a p) (kerrN σ a p 0) (kerrN σ a p 1) (kerrN σ a p 2) i e

theorem differentiableAt_kerrR {a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    DifferentiableAt ℝ (kerrR a) p :=
  ((contDiffOn_kerrR a).contDiffAt ((isOpen_kerrDomain a).mem_nhds hr)).differentiableAt (by simp)

theorem differentiableAt_kerrN (σ : ℝ) {a : ℝ} {p : E4} (hr : 0 < kerrR a p) (j : Fin 3) :
    DifferentiableAt ℝ (fun q ↦ kerrN σ a q j) p :=
  ((contDiffOn_kerrN σ a j).contDiffAt
    ((isOpen_kerrDomain a).mem_nhds hr)).differentiableAt (by simp)

theorem differentiableAt_kerrS {a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    DifferentiableAt ℝ (kerrS a) p :=
  ((contDiffOn_kerrS a).contDiffAt ((isOpen_kerrDomain a).mem_nhds hr)).differentiableAt (by simp)

theorem pd_kerrS {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (i : Fin 4) :
    pd i (kerrS a) p =
      dS σ a (kerrR a p) (kerrS a p) (kerrN σ a p 0) (kerrN σ a p 1) (kerrN σ a p 2) i := by
  have hS : kerrS a = fun q ↦ (kerrR a q ^ 2 + a ^ 2 * kerrN σ a q 2 ^ 2)⁻¹ := by
    funext q; rw [kerrS, kerrN_two]
  have h0 : kerrR a p ^ 2 + a ^ 2 * kerrN σ a p 2 ^ 2 ≠ 0 := by positivity
  have hR := (differentiableAt_kerrR hr).hasFDerivAt
  have hZ := (differentiableAt_kerrN σ hr 2).hasFDerivAt
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt p ((hR.pow 2).add ((hZ.pow 2).const_mul (a ^ 2)))
  have h1 : pd i (kerrS a) p = -((kerrR a p ^ 2 + a ^ 2 * kerrN σ a p 2 ^ 2)⁻¹) ^ 2 *
      (2 * kerrR a p * pd i (kerrR a) p +
        2 * a ^ 2 * kerrN σ a p 2 * pd i (fun q ↦ kerrN σ a q 2) p) := by
    rw [pd, hS]
    refine (DFunLike.congr_fun h.fderiv (dir i)).trans ?_
    simp [pd]
    ring
  have h2 : (kerrR a p ^ 2 + a ^ 2 * kerrN σ a p 2 ^ 2)⁻¹ = kerrS a p := by rw [hS]
  rw [h1, h2, pd_kerrR hσ hr, pd_kerrN hσ hr, dS]
  congr 2
  fin_cases i <;> simp [dZ]

theorem at_hasDeriv {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (i : Fin 4)
    (e : KPoly) :
    DifferentiableAt ℝ (fun q ↦ at' σ a q e) p ∧ pd i (fun q ↦ at' σ a q e) p = Dat σ a p i e := by
  induction e with
  | c t => exact ⟨differentiableAt_const _, by simp [pd, at', Dat, D, KPoly.ev, KPoly.dv]⟩
  | R => exact ⟨differentiableAt_kerrR hr, pd_kerrR hσ hr i⟩
  | S => exact ⟨differentiableAt_kerrS hr, pd_kerrS hσ hr i⟩
  | X =>
    refine ⟨differentiableAt_kerrN σ hr 0, (pd_kerrN hσ hr i 0).trans ?_⟩
    fin_cases i <;> simp [Dat, D, KPoly.dv, dX]
  | Y =>
    refine ⟨differentiableAt_kerrN σ hr 1, (pd_kerrN hσ hr i 1).trans ?_⟩
    fin_cases i <;> simp [Dat, D, KPoly.dv, dY]
  | Z =>
    refine ⟨differentiableAt_kerrN σ hr 2, (pd_kerrN hσ hr i 2).trans ?_⟩
    fin_cases i <;> simp [Dat, D, KPoly.dv, dZ]
  | add e f he hf =>
    refine ⟨he.1.add hf.1, ?_⟩
    have h := (he.1.hasFDerivAt.add hf.1.hasFDerivAt).fderiv
    change fderiv ℝ ((fun q ↦ at' σ a q e) + fun q ↦ at' σ a q f) p (dir i) = _
    rw [h]
    exact congrArg₂ (· + ·) he.2 hf.2
  | mul e f he hf =>
    refine ⟨he.1.mul hf.1, ?_⟩
    have h := (he.1.hasFDerivAt.mul hf.1.hasFDerivAt).fderiv
    change fderiv ℝ ((fun q ↦ at' σ a q e) * fun q ↦ at' σ a q f) p (dir i) = _
    rw [h]
    change at' σ a p e * pd i (fun q ↦ at' σ a q f) p + at' σ a p f * pd i (fun q ↦ at' σ a q e) p
      = Dat σ a p i e * at' σ a p f + at' σ a p e * Dat σ a p i f
    rw [he.2, hf.2]; ring
  | pow e n he =>
    refine ⟨he.1.pow n, ?_⟩
    have h := (he.1.hasFDerivAt.pow n).fderiv
    change fderiv ℝ (fun q ↦ at' σ a q e ^ n) p (dir i) = _
    rw [h]
    change (n • at' σ a p e ^ (n - 1)) * pd i (fun q ↦ at' σ a q e) p
      = n * at' σ a p e ^ (n - 1) * Dat σ a p i e
    rw [he.2, nsmul_eq_mul]

theorem pd_at {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (i : Fin 4) (e : KPoly) :
    pd i (fun q ↦ at' σ a q e) p = Dat σ a p i e := (at_hasDeriv hσ hr i e).2

/-! ### The metric and the formulas to be checked -/

/-- `ℓ = (σ, n)`. -/
def l (σ : ℝ) : Fin 4 → KPoly := ![.c σ, .X, .Y, .Z]

/-- The metric components. -/
def gm (σ M : ℝ) (i j : Fin 4) : KPoly :=
  .c (if i = j then etaSign i else 0) +ₖ .c (2 * M) *ₖ .R *ₖ .S *ₖ (l σ i *ₖ l σ j)

/-- The components of the inverse metric. -/
def gi (σ M r S x y z : ℝ) (i j : Fin 4) : ℝ :=
  (if i = j then etaSign i else 0) - 2 * M * r * S * (![-σ, x, y, z] i * ![-σ, x, y, z] j)

/-- The Christoffel symbols, computed from the metric. -/
def chr (σ M a r S x y z : ℝ) (k i j : Fin 4) : ℝ :=
  (1 / 2) * ∑ m, gi σ M r S x y z k m *
    (D σ a r S x y z i (gm σ M j m) + D σ a r S x y z j (gm σ M i m) - D σ a r S x y z m (gm σ M i j))

/-! ### The table of Christoffel symbols -/

section Table

set_option linter.unusedVariables false

/-- `Γ^0_00`. -/
def g000 (σ M a : ℝ) : KPoly :=
  .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2

/-- `Γ^0_01`. -/
def g001 (σ M a : ℝ) : KPoly :=
  .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X
  +ₖ .c (3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y +ₖ .c (-3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X

/-- `Γ^0_02`. -/
def g002 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X +ₖ .c (-3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y

/-- `Γ^0_03`. -/
def g003 (σ M a : ℝ) : KPoly :=
  .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Z +ₖ .c (4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Z +ₖ .c (-3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Z
  +ₖ .c (-a ^ 2 * M) *ₖ .pow .S 2 *ₖ .Z +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Z

/-- `Γ^0_11`. -/
def g011 (σ M a : ℝ) : KPoly :=
  .c (-8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 2
  +ₖ .c (-8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2
  +ₖ .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (-8 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y
  +ₖ .c (8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 +ₖ .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3
  +ₖ .c (4 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 2
  +ₖ .c (4 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Z 2
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 2
  +ₖ .c (6 * a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y +ₖ .c (-6 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2

/-- `Γ^0_12`. -/
def g012 (σ M a : ℝ) : KPoly :=
  .c (8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .Y
  +ₖ .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y
  +ₖ .c (-8 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2
  +ₖ .c (-4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3
  +ₖ .c (-4 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .Y
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y
  +ₖ .c (6 * a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2
  +ₖ .c (3 * a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 2 +ₖ .c (-3 * a * M) *ₖ .R *ₖ .pow .S 2

/-- `Γ^0_13`. -/
def g013 (σ M a : ℝ) : KPoly :=
  .c (8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (4 * a ^ 2 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (-4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .Z
  +ₖ .c (-a ^ 2 * σ * M) *ₖ .pow .S 2 *ₖ .X *ₖ .Z
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Z
  +ₖ .c (3 * a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .Z

/-- `Γ^0_22`. -/
def g022 (σ M a : ℝ) : KPoly :=
  .c (8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 2
  +ₖ .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2
  +ₖ .c (8 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y
  +ₖ .c (-4 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 2
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2
  +ₖ .c (-6 * a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y +ₖ .c (-2 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2

/-- `Γ^0_23`. -/
def g023 (σ M a : ℝ) : KPoly :=
  .c (8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (4 * a ^ 2 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (-4 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y *ₖ .Z
  +ₖ .c (-a ^ 2 * σ * M) *ₖ .pow .S 2 *ₖ .Y *ₖ .Z
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .Z
  +ₖ .c (-3 * a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Z

/-- `Γ^0_33`. -/
def g033 (σ M a : ℝ) : KPoly :=
  .c (8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (-8 * σ * M) *ₖ .pow .R 4 *ₖ .pow .S 3
  +ₖ .c (-4 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Z 2
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 2
  +ₖ .c (8 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 2 +ₖ .c (-2 * σ * M) *ₖ .S

/-- `Γ^1_00`. -/
def g100 (σ M a : ℝ) : KPoly :=
  .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X
  +ₖ .c (3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y +ₖ .c (-3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X

/-- `Γ^1_01`. -/
def g101 (σ M a : ℝ) : KPoly :=
  .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2
  +ₖ .c (4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2
  +ₖ .c (-2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 2 +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2

/-- `Γ^1_02`. -/
def g102 (σ M a : ℝ) : KPoly :=
  .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y
  +ₖ .c (4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (-4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y
  +ₖ .c (-a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 2 +ₖ .c (3 * a * M) *ₖ .R *ₖ .pow .S 2

/-- `Γ^1_03`. -/
def g103 (σ M a : ℝ) : KPoly :=
  .c (-4 * a ^ 2 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (-4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (a ^ 2 * σ * M) *ₖ .pow .S 2 *ₖ .X *ₖ .Z
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Z
  +ₖ .c (a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .Z

/-- `Γ^1_11`. -/
def g111 (σ M a : ℝ) : KPoly :=
  .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X
  +ₖ .c (3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y +ₖ .c (3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X

/-- `Γ^1_12`. -/
def g112 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y

/-- `Γ^1_13`. -/
def g113 (σ M a : ℝ) : KPoly :=
  .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (-8 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Z 3
  +ₖ .c (-a ^ 2 * M) *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 3 +ₖ .c (6 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Z
  +ₖ .c (a ^ 2 * M) *ₖ .pow .S 2 *ₖ .Z +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Z
  +ₖ .c (-M) *ₖ .S *ₖ .Z

/-- `Γ^1_22`. -/
def g122 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (8 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-8 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (-2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (6 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y +ₖ .c (2 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X

/-- `Γ^1_23`. -/
def g123 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 3
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (a ^ 2 * M) *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Z

/-- `Γ^1_33`. -/
def g133 (σ M a : ℝ) : KPoly :=
  .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (8 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-8 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X +ₖ .c (2 * M) *ₖ .S *ₖ .X

/-- `Γ^2_00`. -/
def g200 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X +ₖ .c (-3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y

/-- `Γ^2_01`. -/
def g201 (σ M a : ℝ) : KPoly :=
  .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y
  +ₖ .c (-4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y
  +ₖ .c (a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 2 +ₖ .c (-3 * a * M) *ₖ .R *ₖ .pow .S 2

/-- `Γ^2_02`. -/
def g202 (σ M a : ℝ) : KPoly :=
  .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2

/-- `Γ^2_03`. -/
def g203 (σ M a : ℝ) : KPoly :=
  .c (-4 * a ^ 2 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (a ^ 2 * σ * M) *ₖ .pow .S 2 *ₖ .Y *ₖ .Z
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .Z
  +ₖ .c (-a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Z

/-- `Γ^2_11`. -/
def g211 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X +ₖ .c (3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y

/-- `Γ^2_12`. -/
def g212 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (-2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2

/-- `Γ^2_13`. -/
def g213 (σ M a : ℝ) : KPoly :=
  .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 3
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (a ^ 2 * M) *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Z

/-- `Γ^2_22`. -/
def g222 (σ M a : ℝ) : KPoly :=
  .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 3
  +ₖ .c (3 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Y 2
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 3
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 3 +ₖ .c (2 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y

/-- `Γ^2_23`. -/
def g223 (σ M a : ℝ) : KPoly :=
  .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (a ^ 2 * M) *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z

/-- `Γ^2_33`. -/
def g233 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (8 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y
  +ₖ .c (a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-8 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y +ₖ .c (2 * M) *ₖ .S *ₖ .Y

/-- `Γ^3_00`. -/
def g300 (σ M a : ℝ) : KPoly :=
  .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Z +ₖ .c (4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Z +ₖ .c (-a ^ 2 * M) *ₖ .pow .S 2 *ₖ .Z
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Z

/-- `Γ^3_01`. -/
def g301 (σ M a : ℝ) : KPoly :=
  .c (4 * a ^ 2 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (-a ^ 2 * σ * M) *ₖ .pow .S 2 *ₖ .X *ₖ .Z
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Z
  +ₖ .c (-a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .Z

/-- `Γ^3_02`. -/
def g302 (σ M a : ℝ) : KPoly :=
  .c (4 * a ^ 2 * σ * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * a * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Z
  +ₖ .c (-a ^ 2 * σ * M) *ₖ .pow .S 2 *ₖ .Y *ₖ .Z
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .Z
  +ₖ .c (a * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Z

/-- `Γ^3_03`. -/
def g303 (σ M a : ℝ) : KPoly :=
  .c (-4 * σ * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 2
  +ₖ .c (2 * σ * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 2

/-- `Γ^3_11`. -/
def g311 (σ M a : ℝ) : KPoly :=
  .c (8 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (-4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Z 3
  +ₖ .c (a ^ 2 * M) *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 3
  +ₖ .c (-2 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Z +ₖ .c (-a ^ 2 * M) *ₖ .pow .S 2 *ₖ .Z
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Z +ₖ .c (M) *ₖ .S *ₖ .Z

/-- `Γ^3_12`. -/
def g312 (σ M a : ℝ) : KPoly :=
  .c (8 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Z
  +ₖ .c (-2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 3
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-a ^ 2 * M) *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Z

/-- `Γ^3_13`. -/
def g313 (σ M a : ℝ) : KPoly :=
  .c (4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2

/-- `Γ^3_22`. -/
def g322 (σ M a : ℝ) : KPoly :=
  .c (-8 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (4 * a ^ 2 * M) *ₖ .pow .R 2 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (2 * a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .Y *ₖ .Z
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (-a ^ 2 * M) *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Y 2 *ₖ .Z
  +ₖ .c (2 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Z

/-- `Γ^3_23`. -/
def g323 (σ M a : ℝ) : KPoly :=
  .c (-4 * a * σ * M) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (a * σ * M) *ₖ .R *ₖ .pow .S 2 *ₖ .X *ₖ .pow .Z 2
  +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .Y *ₖ .pow .Z 2

/-- `Γ^3_33`. -/
def g333 (σ M a : ℝ) : KPoly :=
  .c (-4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (-4 * M ^ 2) *ₖ .pow .R 3 *ₖ .pow .S 3 *ₖ .pow .Z 3
  +ₖ .c (4 * M) *ₖ .pow .R 4 *ₖ .pow .S 3 *ₖ .Z +ₖ .c (M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .pow .Z 3
  +ₖ .c (2 * M ^ 2) *ₖ .R *ₖ .pow .S 2 *ₖ .pow .Z 3 +ₖ .c (-3 * M) *ₖ .pow .R 2 *ₖ .pow .S 2 *ₖ .Z
  +ₖ .c (M) *ₖ .S *ₖ .Z

/-- The Christoffel symbols `Γᵏᵢⱼ` of the Kerr metric. -/
def G (σ M a : ℝ) : Fin 4 → Fin 4 → Fin 4 → KPoly :=
  ![![![g000 σ M a, g001 σ M a, g002 σ M a, g003 σ M a],
     ![g001 σ M a, g011 σ M a, g012 σ M a, g013 σ M a],
     ![g002 σ M a, g012 σ M a, g022 σ M a, g023 σ M a],
     ![g003 σ M a, g013 σ M a, g023 σ M a, g033 σ M a]],
    ![![g100 σ M a, g101 σ M a, g102 σ M a, g103 σ M a],
     ![g101 σ M a, g111 σ M a, g112 σ M a, g113 σ M a],
     ![g102 σ M a, g112 σ M a, g122 σ M a, g123 σ M a],
     ![g103 σ M a, g113 σ M a, g123 σ M a, g133 σ M a]],
    ![![g200 σ M a, g201 σ M a, g202 σ M a, g203 σ M a],
     ![g201 σ M a, g211 σ M a, g212 σ M a, g213 σ M a],
     ![g202 σ M a, g212 σ M a, g222 σ M a, g223 σ M a],
     ![g203 σ M a, g213 σ M a, g223 σ M a, g233 σ M a]],
    ![![g300 σ M a, g301 σ M a, g302 σ M a, g303 σ M a],
     ![g301 σ M a, g311 σ M a, g312 σ M a, g313 σ M a],
     ![g302 σ M a, g312 σ M a, g322 σ M a, g323 σ M a],
     ![g303 σ M a, g313 σ M a, g323 σ M a, g333 σ M a]]]

end Table

theorem G_symm (σ M a : ℝ) (k i j : Fin 4) : G σ M a k i j = G σ M a k j i := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> rfl

/-- The trace `Γᵏᵢₖ`. -/
def trG (σ M a : ℝ) (i : Fin 4) : KPoly :=
  G σ M a 0 i 0 +ₖ G σ M a 1 i 1 +ₖ G σ M a 2 i 2 +ₖ G σ M a 3 i 3

/-- The Ricci tensor, given that `Γᵏᵢₖ = 0`. -/
def ric (σ M a r S x y z : ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, D σ a r S x y z k (G σ M a k i j) -
    ∑ k, ∑ m, (G σ M a k j m).ev r S x y z * (G σ M a m i k).ev r S x y z

/-- Unfold the definitions above at numerical indices. -/
local macro "vac_unfold" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [chr, trG, ric, Fin.sum_univ_four, gm, gi, l, G, D, KPoly.ev, KPoly.dv, dR, dS, dX, dY,
    dZ, etaSign, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false, $ls,*])


section Certificates

variable {σ M a r S x y z : ℝ}

/-! ### Verification of the table -/

theorem chr_000 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 0 0 = (G σ M a 0 0 0).ev r S x y z := by
  vac_unfold [g000]
  linear_combination
    (-4 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 3 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * σ ^ 3 * M ^ 2
    - 2 * r ^ 3 * S ^ 3 * σ ^ 3 * M ^ 2) * hn + (4 * r ^ 3 * S ^ 3 * σ ^ 3 * M ^ 2
    - 2 * r * S ^ 2 * σ ^ 3 * M ^ 2) * hS + (4 * r ^ 3 * S ^ 3 * σ * M ^ 2
    - 2 * r * S ^ 2 * σ * M ^ 2) * hσ

theorem chr_001 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 0 1 = (G σ M a 0 0 1).ev r S x y z := by
  vac_unfold [g001]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 3 * σ ^ 3 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * y * a * σ ^ 3 * M ^ 2 - 2 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2) * hn
    + (4 * r ^ 2 * S ^ 3 * y * a * σ ^ 5 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * x * σ ^ 4 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * x * σ ^ 2 * M ^ 2
    + 2 * r * S ^ 2 * y * a * σ ^ 3 * M - 2 * r ^ 2 * S ^ 2 * x * σ ^ 2 * M
    - 2 * r * S ^ 2 * x * σ ^ 2 * M ^ 2) * hS + (-8 * r ^ 4 * S ^ 4 * y * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 5 * S ^ 4 * x * σ ^ 2 * M ^ 2 + 6 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2
    - 6 * r ^ 3 * S ^ 3 * x * σ ^ 2 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * y * a * σ * M
    + 4 * r ^ 4 * S ^ 3 * x * M + 4 * r ^ 3 * S ^ 3 * x * M ^ 2 + 3 * r * S ^ 2 * y * a * σ * M
    - 3 * r ^ 2 * S ^ 2 * x * M - 2 * r * S ^ 2 * x * M ^ 2) * hσ

theorem chr_002 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 0 2 = (G σ M a 0 0 2).ev r S x y z := by
  vac_unfold [g002]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * x * z ^ 2 * a ^ 3 * σ ^ 3 * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * x * a * σ ^ 3 * M ^ 2 + 2 * r ^ 2 * S ^ 3 * x * a * σ ^ 3 * M ^ 2) * hn
    + (-4 * r ^ 2 * S ^ 3 * x * a * σ ^ 5 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * y * σ ^ 4 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * a * σ ^ 3 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * x * a * σ ^ 3 * M - 2 * r ^ 2 * S ^ 2 * y * σ ^ 2 * M
    - 2 * r * S ^ 2 * y * σ ^ 2 * M ^ 2) * hS + (8 * r ^ 4 * S ^ 4 * x * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 5 * S ^ 4 * y * σ ^ 2 * M ^ 2 - 6 * r ^ 2 * S ^ 3 * x * a * σ ^ 3 * M ^ 2
    - 6 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2 + 4 * r ^ 3 * S ^ 3 * x * a * σ * M
    + 4 * r ^ 4 * S ^ 3 * y * M + 4 * r ^ 3 * S ^ 3 * y * M ^ 2 - 3 * r * S ^ 2 * x * a * σ * M
    - 3 * r ^ 2 * S ^ 2 * y * M - 2 * r * S ^ 2 * y * M ^ 2) * hσ

theorem chr_003 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 0 3 = (G σ M a 0 0 3).ev r S x y z := by
  vac_unfold [g003]
  linear_combination
    (-8 * r ^ 3 * S ^ 4 * z * a ^ 2 * σ ^ 2 * M ^ 2
    + 2 * r * S ^ 3 * z * a ^ 2 * σ ^ 2 * M ^ 2) * hn + (-4 * r ^ 3 * S ^ 3 * z * σ ^ 4 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * z * σ ^ 2 * M ^ 2 - 2 * r ^ 2 * S ^ 2 * z * σ ^ 2 * M
    - 2 * r * S ^ 2 * z * σ ^ 2 * M ^ 2) * hS + (8 * r ^ 5 * S ^ 4 * z * σ ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * z * a ^ 2 * σ ^ 2 * M ^ 2 - 6 * r ^ 3 * S ^ 3 * z * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 3 * z * a ^ 2 * σ ^ 2 * M ^ 2 + 4 * r ^ 4 * S ^ 3 * z * M
    + 4 * r ^ 2 * S ^ 3 * z * a ^ 2 * M + 4 * r ^ 3 * S ^ 3 * z * M ^ 2
    - 3 * r ^ 2 * S ^ 2 * z * M - S ^ 2 * z * a ^ 2 * M - 2 * r * S ^ 2 * z * M ^ 2) * hσ

theorem chr_011 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 1 1 = (G σ M a 0 1 1).ev r S x y z := by
  vac_unfold [g011]
  linear_combination
    (-8 * r ^ 2 * S ^ 4 * x * y * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 3 * S ^ 4 * x ^ 2 * z ^ 2 * a ^ 2 * σ * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 3 * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2 - 4 * r ^ 5 * S ^ 4 * x ^ 2 * σ * M ^ 2
    + 12 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ * M ^ 2 + 8 * r ^ 5 * S ^ 4 * σ ^ 3 * M ^ 2
    - 4 * r ^ 5 * S ^ 4 * σ * M ^ 2 - 4 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * z ^ 2 * a ^ 2 * σ * M - 2 * r ^ 3 * S ^ 3 * x ^ 2 * σ * M ^ 2
    - 2 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ * M ^ 2 + 4 * r ^ 4 * S ^ 3 * σ * M
    + 2 * r ^ 3 * S ^ 3 * σ * M ^ 2) * hn + (8 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 4 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y ^ 2 * σ ^ 3 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * z ^ 2 * σ ^ 3 * M ^ 2
    - 8 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 - 12 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2
    - 12 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * σ ^ 3 * M ^ 2
    + 4 * r * S ^ 2 * x * y * a * σ ^ 2 * M + 12 * r ^ 3 * S ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 2 * y ^ 2 * σ * M + 4 * r ^ 2 * S ^ 2 * z ^ 2 * σ * M
    + 2 * r * S ^ 2 * y ^ 2 * σ * M ^ 2 + 2 * r * S ^ 2 * z ^ 2 * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 2 * σ * M - 2 * r * S ^ 2 * σ * M ^ 2) * hS
    + (-16 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2 - 16 * r ^ 5 * S ^ 4 * y ^ 2 * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * z ^ 2 * σ * M ^ 2 + 16 * r ^ 5 * S ^ 4 * σ * M ^ 2
    + 12 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * x * y * a * M
    - 12 * r ^ 3 * S ^ 3 * σ * M ^ 2 + 6 * r * S ^ 2 * x * y * a * M) * hσ

theorem chr_012 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 1 2 = (G σ M a 0 1 2).ev r S x y z := by
  vac_unfold [g012]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * x ^ 2 * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 3 * σ ^ 4 * M ^ 2
    + 4 * r ^ 3 * S ^ 4 * x * y * z ^ 2 * a ^ 2 * σ * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * x ^ 2 * a * σ ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * y ^ 2 * a * σ ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2 + 4 * r ^ 4 * S ^ 4 * a * σ ^ 4 * M ^ 2
    - 4 * r ^ 5 * S ^ 4 * x * y * σ * M ^ 2 - 4 * r ^ 4 * S ^ 4 * a * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 3 * z ^ 2 * a ^ 3 * σ ^ 2 * M + 2 * r ^ 2 * S ^ 3 * x ^ 2 * a * σ ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2 - 2 * r ^ 2 * S ^ 3 * a * σ ^ 4 * M ^ 2
    - 2 * r ^ 3 * S ^ 3 * x * y * σ * M ^ 2 + 2 * r ^ 3 * S ^ 3 * a * σ ^ 2 * M
    + 2 * r ^ 2 * S ^ 3 * a * σ ^ 2 * M ^ 2 - r * S ^ 2 * a * σ ^ 2 * M) * hn
    + (8 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 4 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ ^ 4 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * x * y * σ ^ 3 * M ^ 2
    - 8 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ ^ 2 * M ^ 2 - 4 * r ^ 2 * S ^ 3 * a * σ ^ 4 * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * x * y * σ * M ^ 2 + 4 * r ^ 2 * S ^ 3 * a * σ ^ 2 * M ^ 2
    + 4 * r * S ^ 2 * y ^ 2 * a * σ ^ 2 * M + 2 * r * S ^ 2 * z ^ 2 * a * σ ^ 2 * M
    - 4 * r ^ 2 * S ^ 2 * x * y * σ * M - 2 * r * S ^ 2 * x * y * σ * M ^ 2
    - 2 * r * S ^ 2 * a * σ ^ 2 * M) * hS + (-16 * r ^ 4 * S ^ 4 * y ^ 2 * a * σ ^ 2 * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * z ^ 2 * a * σ ^ 2 * M ^ 2 + 16 * r ^ 5 * S ^ 4 * x * y * σ * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * a * σ ^ 2 * M ^ 2 + 12 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * x * y * σ * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y ^ 2 * a * M - 4 * r ^ 3 * S ^ 3 * z ^ 2 * a * M
    - 6 * r ^ 2 * S ^ 3 * a * σ ^ 2 * M ^ 2 + 4 * r ^ 3 * S ^ 3 * a * M
    + 6 * r * S ^ 2 * y ^ 2 * a * M + 3 * r * S ^ 2 * z ^ 2 * a * M - 3 * r * S ^ 2 * a * M) * hσ

theorem chr_013 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 1 3 = (G σ M a 0 1 3).ev r S x y z := by
  vac_unfold [g013]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * y * z ^ 3 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 3 * S ^ 4 * x * z ^ 3 * a ^ 2 * σ * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * y * z * a * σ ^ 2 * M ^ 2 - 4 * r ^ 5 * S ^ 4 * x * z * σ * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * x * z * a ^ 2 * σ * M ^ 2
    - 2 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 2 * M ^ 2 - 2 * r ^ 3 * S ^ 3 * x * z * σ * M ^ 2
    + 2 * r * S ^ 3 * x * z * a ^ 2 * σ * M ^ 2) * hn
    + (4 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 4 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * x * z * σ ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 2 * M ^ 2 + 12 * r ^ 3 * S ^ 3 * x * z * σ * M ^ 2
    + 2 * r * S ^ 2 * y * z * a * σ ^ 2 * M - 4 * r ^ 2 * S ^ 2 * x * z * σ * M
    - 2 * r * S ^ 2 * x * z * σ * M ^ 2) * hS + (-8 * r ^ 4 * S ^ 4 * y * z * a * σ ^ 2 * M ^ 2
    + 16 * r ^ 5 * S ^ 4 * x * z * σ * M ^ 2 + 8 * r ^ 3 * S ^ 4 * x * z * a ^ 2 * σ * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * x * z * σ * M ^ 2
    - 2 * r * S ^ 3 * x * z * a ^ 2 * σ * M ^ 2 - 4 * r ^ 3 * S ^ 3 * y * z * a * M
    + 3 * r * S ^ 2 * y * z * a * M) * hσ

theorem chr_022 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 2 2 = (G σ M a 0 2 2).ev r S x y z := by
  vac_unfold [g022]
  linear_combination
    (8 * r ^ 2 * S ^ 4 * x * y * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * σ * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2 - 4 * r ^ 5 * S ^ 4 * y ^ 2 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 - 2 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2
    + 4 * r ^ 3 * S ^ 3 * σ * M ^ 2) * hn + (-8 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 4 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y ^ 2 * σ ^ 3 * M ^ 2 + 8 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2 - 4 * r * S ^ 2 * x * y * a * σ ^ 2 * M
    - 4 * r ^ 2 * S ^ 2 * y ^ 2 * σ * M - 2 * r * S ^ 2 * y ^ 2 * σ * M ^ 2) * hS
    + (16 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2 + 16 * r ^ 5 * S ^ 4 * y ^ 2 * σ * M ^ 2
    - 12 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y * a * M - 4 * r ^ 3 * S ^ 3 * σ * M ^ 2
    - 6 * r * S ^ 2 * x * y * a * M) * hσ

theorem chr_023 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 2 3 = (G σ M a 0 2 3).ev r S x y z := by
  vac_unfold [g023]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * x * z ^ 3 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 3 * S ^ 4 * y * z ^ 3 * a ^ 2 * σ * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * x * z * a * σ ^ 2 * M ^ 2 - 4 * r ^ 5 * S ^ 4 * y * z * σ * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * σ * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 2 * M ^ 2 - 2 * r ^ 3 * S ^ 3 * y * z * σ * M ^ 2
    + 2 * r * S ^ 3 * y * z * a ^ 2 * σ * M ^ 2) * hn
    + (-4 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 4 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y * z * σ ^ 3 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 2 * M ^ 2 + 12 * r ^ 3 * S ^ 3 * y * z * σ * M ^ 2
    - 2 * r * S ^ 2 * x * z * a * σ ^ 2 * M - 4 * r ^ 2 * S ^ 2 * y * z * σ * M
    - 2 * r * S ^ 2 * y * z * σ * M ^ 2) * hS + (8 * r ^ 4 * S ^ 4 * x * z * a * σ ^ 2 * M ^ 2
    + 16 * r ^ 5 * S ^ 4 * y * z * σ * M ^ 2 + 8 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * σ * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y * z * σ * M ^ 2
    - 2 * r * S ^ 3 * y * z * a ^ 2 * σ * M ^ 2 + 4 * r ^ 3 * S ^ 3 * x * z * a * M
    - 3 * r * S ^ 2 * x * z * a * M) * hσ

theorem chr_033 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 0 3 3 = (G σ M a 0 3 3).ev r S x y z := by
  vac_unfold [g033]
  linear_combination
    (4 * r ^ 3 * S ^ 4 * z ^ 4 * a ^ 2 * σ * M ^ 2 - 4 * r ^ 5 * S ^ 4 * z ^ 2 * σ * M ^ 2
    - 16 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ * M ^ 2 - 2 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2
    + 4 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ * M ^ 2 + 4 * r ^ 3 * S ^ 3 * σ * M ^ 2) * hn
    + (-8 * r ^ 3 * S ^ 3 * z ^ 2 * σ ^ 3 * M ^ 2 + 12 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2
    + 16 * r ^ 3 * S ^ 3 * σ ^ 3 * M ^ 2 - 16 * r ^ 3 * S ^ 3 * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 2 * z ^ 2 * σ * M - 2 * r * S ^ 2 * z ^ 2 * σ * M ^ 2
    - 4 * r * S ^ 2 * σ ^ 3 * M ^ 2 + 8 * r ^ 2 * S ^ 2 * σ * M + 4 * r * S ^ 2 * σ * M ^ 2
    - 2 * S * σ * M) * hS + (16 * r ^ 5 * S ^ 4 * z ^ 2 * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2
    + 16 * r ^ 3 * S ^ 3 * σ * M ^ 2 - 4 * r * S ^ 2 * σ * M ^ 2) * hσ

theorem chr_100 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 0 0 = (G σ M a 1 0 0).ev r S x y z := by
  vac_unfold [g100]
  linear_combination
    (4 * r ^ 3 * S ^ 4 * x * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 4 * r ^ 5 * S ^ 4 * x * σ ^ 2 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * x * σ ^ 2 * M ^ 2) * hn + (-4 * r ^ 3 * S ^ 3 * x * σ ^ 2 * M ^ 2
    + 2 * r * S ^ 2 * y * a * σ ^ 3 * M - 2 * r ^ 2 * S ^ 2 * x * σ ^ 2 * M
    + 2 * r * S ^ 2 * x * σ ^ 2 * M ^ 2) * hS + (-4 * r ^ 3 * S ^ 3 * y * a * σ * M
    + 4 * r ^ 4 * S ^ 3 * x * M - 4 * r ^ 3 * S ^ 3 * x * M ^ 2 + 3 * r * S ^ 2 * y * a * σ * M
    - 3 * r ^ 2 * S ^ 2 * x * M + 2 * r * S ^ 2 * x * M ^ 2) * hσ

theorem chr_101 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 0 1 = (G σ M a 1 0 1).ev r S x y z := by
  vac_unfold [g101]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * x * y * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 3 * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ * M ^ 2 - 4 * r ^ 5 * S ^ 4 * σ ^ 3 * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 + 2 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * σ ^ 3 * M ^ 2) * hn + (-4 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 4 * M ^ 2
    - 4 * r ^ 3 * S ^ 3 * y ^ 2 * σ ^ 3 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * z ^ 2 * σ ^ 3 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2 + 4 * r ^ 3 * S ^ 3 * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * σ * M ^ 2 - 2 * r * S ^ 2 * y ^ 2 * σ * M ^ 2
    - 2 * r * S ^ 2 * z ^ 2 * σ * M ^ 2 + 2 * r * S ^ 2 * σ * M ^ 2) * hS
    + (8 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2 + 8 * r ^ 5 * S ^ 4 * y ^ 2 * σ * M ^ 2
    + 8 * r ^ 5 * S ^ 4 * z ^ 2 * σ * M ^ 2 - 8 * r ^ 5 * S ^ 4 * σ * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 - 6 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2
    - 6 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2 + 6 * r ^ 3 * S ^ 3 * σ * M ^ 2) * hσ

theorem chr_102 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 0 2 = (G σ M a 1 0 2).ev r S x y z := by
  vac_unfold [g102]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x ^ 2 * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 3 * σ ^ 4 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x ^ 2 * a * σ ^ 2 * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2 - 4 * r ^ 4 * S ^ 4 * a * σ ^ 4 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * a * σ ^ 2 * M ^ 2 + 2 * r * S ^ 3 * z ^ 2 * a ^ 3 * σ ^ 2 * M
    - 2 * r ^ 2 * S ^ 3 * x ^ 2 * a * σ ^ 2 * M ^ 2 + 2 * r ^ 2 * S ^ 3 * a * σ ^ 4 * M ^ 2
    - 2 * r ^ 3 * S ^ 3 * a * σ ^ 2 * M - 2 * r ^ 2 * S ^ 3 * a * σ ^ 2 * M ^ 2
    + r * S ^ 2 * a * σ ^ 2 * M) * hn + (-4 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 4 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ ^ 4 * M ^ 2 + 4 * r ^ 3 * S ^ 3 * x * y * σ ^ 3 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ ^ 2 * M ^ 2 + 4 * r ^ 2 * S ^ 3 * a * σ ^ 4 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * x * y * σ * M ^ 2 - 4 * r ^ 2 * S ^ 3 * a * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * z ^ 2 * a * σ ^ 2 * M + 2 * r * S ^ 2 * x * y * σ * M ^ 2
    + 2 * r * S ^ 2 * a * σ ^ 2 * M) * hS + (8 * r ^ 4 * S ^ 4 * y ^ 2 * a * σ ^ 2 * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * z ^ 2 * a * σ ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * x * y * σ * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * a * σ ^ 2 * M ^ 2 - 6 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ ^ 2 * M ^ 2 + 6 * r ^ 3 * S ^ 3 * x * y * σ * M ^ 2
    + 4 * r ^ 3 * S ^ 3 * z ^ 2 * a * M + 6 * r ^ 2 * S ^ 3 * a * σ ^ 2 * M ^ 2
    - 4 * r ^ 3 * S ^ 3 * a * M - r * S ^ 2 * z ^ 2 * a * M + 3 * r * S ^ 2 * a * M) * hσ

theorem chr_103 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 0 3 = (G σ M a 1 0 3).ev r S x y z := by
  vac_unfold [g103]
  linear_combination
    (8 * r ^ 3 * S ^ 4 * x * z * a ^ 2 * σ * M ^ 2
    - 2 * r * S ^ 3 * x * z * a ^ 2 * σ * M ^ 2) * hn + (4 * r ^ 3 * S ^ 3 * x * z * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * x * z * σ * M ^ 2 + 2 * r * S ^ 2 * y * z * a * σ ^ 2 * M
    + 2 * r * S ^ 2 * x * z * σ * M ^ 2) * hS + (-8 * r ^ 5 * S ^ 4 * x * z * σ * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * x * z * a ^ 2 * σ * M ^ 2 + 6 * r ^ 3 * S ^ 3 * x * z * σ * M ^ 2
    + 2 * r * S ^ 3 * x * z * a ^ 2 * σ * M ^ 2 - 4 * r ^ 3 * S ^ 3 * y * z * a * M
    + r * S ^ 2 * y * z * a * M) * hσ

theorem chr_111 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 1 1 = (G σ M a 1 1 1).ev r S x y z := by
  vac_unfold [g111]
  linear_combination
    (8 * r ^ 2 * S ^ 4 * x ^ 2 * y * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 8 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 3 * σ ^ 3 * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x ^ 3 * z ^ 2 * a ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * x * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * x ^ 2 * y * a * σ * M ^ 2
    + 8 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 3 * σ * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * y * a * σ ^ 3 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x ^ 3 * M ^ 2
    - 12 * r ^ 3 * S ^ 4 * x * z ^ 2 * a ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * x * σ ^ 2 * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * y * a * σ * M ^ 2 - 2 * r * S ^ 3 * y * z ^ 2 * a ^ 3 * σ * M
    + 4 * r ^ 5 * S ^ 4 * x * M ^ 2 + 4 * r ^ 2 * S ^ 3 * x ^ 2 * y * a * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2 + 2 * r ^ 2 * S ^ 3 * x * z ^ 2 * a ^ 2 * M
    + 2 * r ^ 3 * S ^ 3 * x ^ 3 * M ^ 2 + 2 * r * S ^ 3 * x * z ^ 2 * a ^ 2 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * y * a * σ * M + 4 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2
    - 2 * r ^ 4 * S ^ 3 * x * M - 2 * r ^ 3 * S ^ 3 * x * M ^ 2 - r * S ^ 2 * y * a * σ * M
    - r ^ 2 * S ^ 2 * x * M) * hn + (8 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * x * y ^ 2 * σ ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * x * z ^ 2 * σ ^ 2 * M ^ 2 - 8 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ * M ^ 2
    - 8 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 - 8 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2 + 12 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * σ ^ 2 * M ^ 2 + 8 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2
    + 2 * r * S ^ 2 * y ^ 3 * a * σ * M + 2 * r * S ^ 2 * y * z ^ 2 * a * σ * M
    - 12 * r ^ 3 * S ^ 3 * x * M ^ 2 - 2 * r ^ 2 * S ^ 2 * x * y ^ 2 * M
    - 2 * r ^ 2 * S ^ 2 * x * z ^ 2 * M - 2 * r * S ^ 2 * x * y ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * x * z ^ 2 * M ^ 2 - 2 * r * S ^ 2 * y * a * σ * M
    + 2 * r ^ 2 * S ^ 2 * x * M + 2 * r * S ^ 2 * x * M ^ 2) * hS
    + (-16 * r ^ 4 * S ^ 4 * y ^ 3 * a * σ * M ^ 2
    - 16 * r ^ 4 * S ^ 4 * y * z ^ 2 * a * σ * M ^ 2 + 16 * r ^ 5 * S ^ 4 * x * y ^ 2 * M ^ 2
    + 16 * r ^ 5 * S ^ 4 * x * z ^ 2 * M ^ 2 + 16 * r ^ 4 * S ^ 4 * y * a * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * x * M ^ 2 + 12 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ * M ^ 2
    + 12 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2 - 12 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * x * M ^ 2) * hσ

theorem chr_112 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 1 2 = (G σ M a 1 1 2).ev r S x y z := by
  vac_unfold [g112]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x ^ 3 * z ^ 2 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * x * y ^ 2 * z ^ 2 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * x * z ^ 2 * a ^ 3 * σ ^ 3 * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x ^ 2 * y * z ^ 2 * a ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * y * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x ^ 3 * a * σ * M ^ 2 - 4 * r ^ 4 * S ^ 4 * x * y ^ 2 * a * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * x * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * x * a * σ ^ 3 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x ^ 2 * y * M ^ 2
    - 12 * r ^ 3 * S ^ 4 * y * z ^ 2 * a ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * y * σ ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x * a * σ * M ^ 2 + 2 * r * S ^ 3 * x * z ^ 2 * a ^ 3 * σ * M
    + 4 * r ^ 5 * S ^ 4 * y * M ^ 2 - 2 * r ^ 2 * S ^ 3 * x ^ 3 * a * σ * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2 + 2 * r ^ 2 * S ^ 3 * x * a * σ ^ 3 * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * y * z ^ 2 * a ^ 2 * M + 2 * r ^ 3 * S ^ 3 * x ^ 2 * y * M ^ 2
    + 2 * r * S ^ 3 * y * z ^ 2 * a ^ 2 * M ^ 2 - 2 * r ^ 3 * S ^ 3 * x * a * σ * M
    - 2 * r ^ 2 * S ^ 3 * x * a * σ * M ^ 2 - 2 * r ^ 4 * S ^ 3 * y * M
    + 2 * r ^ 3 * S ^ 3 * y * M ^ 2 + r * S ^ 2 * x * a * σ * M - r ^ 2 * S ^ 2 * y * M) * hn
    + (-8 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * x * z ^ 2 * a * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y ^ 3 * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y * z ^ 2 * σ ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * z ^ 2 * a * σ * M ^ 2 + 4 * r ^ 2 * S ^ 3 * x * a * σ ^ 3 * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * y ^ 3 * M ^ 2 + 12 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2 - 4 * r ^ 2 * S ^ 3 * x * a * σ * M ^ 2
    - 2 * r * S ^ 2 * x * y ^ 2 * a * σ * M - 2 * r * S ^ 2 * x * z ^ 2 * a * σ * M
    - 12 * r ^ 3 * S ^ 3 * y * M ^ 2 - 2 * r ^ 2 * S ^ 2 * y ^ 3 * M
    - 2 * r ^ 2 * S ^ 2 * y * z ^ 2 * M - 2 * r * S ^ 2 * y ^ 3 * M ^ 2
    - 2 * r * S ^ 2 * y * z ^ 2 * M ^ 2 + 2 * r * S ^ 2 * x * a * σ * M
    + 2 * r ^ 2 * S ^ 2 * y * M + 2 * r * S ^ 2 * y * M ^ 2) * hS
    + (16 * r ^ 4 * S ^ 4 * x * y ^ 2 * a * σ * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * x * z ^ 2 * a * σ * M ^ 2 + 16 * r ^ 5 * S ^ 4 * y ^ 3 * M ^ 2
    + 16 * r ^ 5 * S ^ 4 * y * z ^ 2 * M ^ 2 - 8 * r ^ 4 * S ^ 4 * x * a * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * y * M ^ 2 - 12 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * x * z ^ 2 * a * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2 + 6 * r ^ 2 * S ^ 3 * x * a * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y * M ^ 2) * hσ

theorem chr_113 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 1 3 = (G σ M a 1 1 3).ev r S x y z := by
  vac_unfold [g113]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * x * y * z ^ 3 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x ^ 2 * z ^ 3 * a ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * z ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x ^ 2 * z * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * x ^ 2 * z * a ^ 2 * M ^ 2 - 12 * r ^ 3 * S ^ 4 * z ^ 3 * a ^ 2 * M ^ 2
    - 8 * r ^ 5 * S ^ 4 * z * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 4 * z * a ^ 2 * σ ^ 2 * M ^ 2
    + 4 * r ^ 5 * S ^ 4 * z * M ^ 2 + 8 * r ^ 3 * S ^ 4 * z * a ^ 2 * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 + 2 * r ^ 2 * S ^ 3 * z ^ 3 * a ^ 2 * M
    + 2 * r ^ 3 * S ^ 3 * x ^ 2 * z * M ^ 2 - 2 * r * S ^ 3 * x ^ 2 * z * a ^ 2 * M ^ 2
    + 2 * r * S ^ 3 * z ^ 3 * a ^ 2 * M ^ 2 + 2 * r * S ^ 3 * z * a ^ 2 * σ ^ 2 * M ^ 2
    - 2 * r ^ 4 * S ^ 3 * z * M - 4 * r ^ 2 * S ^ 3 * z * a ^ 2 * M
    + 2 * r ^ 3 * S ^ 3 * z * M ^ 2 - 2 * r * S ^ 3 * z * a ^ 2 * M ^ 2 - r ^ 2 * S ^ 2 * z * M
    + S ^ 2 * z * a ^ 2 * M) * hn + (-4 * r ^ 2 * S ^ 3 * x * y * z * a * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * z ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 + 12 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * z ^ 3 * M ^ 2 + 16 * r ^ 3 * S ^ 3 * z * σ ^ 2 * M ^ 2
    - 20 * r ^ 3 * S ^ 3 * z * M ^ 2 - 2 * r ^ 2 * S ^ 2 * y ^ 2 * z * M
    - 2 * r ^ 2 * S ^ 2 * z ^ 3 * M - 2 * r * S ^ 2 * y ^ 2 * z * M ^ 2
    - 2 * r * S ^ 2 * z ^ 3 * M ^ 2 - 2 * r * S ^ 2 * z * σ ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 2 * z * M + 4 * r * S ^ 2 * z * M ^ 2 - S * z * M) * hS
    + (8 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2 + 16 * r ^ 5 * S ^ 4 * y ^ 2 * z * M ^ 2
    + 16 * r ^ 5 * S ^ 4 * z ^ 3 * M ^ 2 + 8 * r ^ 3 * S ^ 4 * y ^ 2 * z * a ^ 2 * M ^ 2
    - 24 * r ^ 5 * S ^ 4 * z * M ^ 2 - 8 * r ^ 3 * S ^ 4 * z * a ^ 2 * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * z ^ 3 * M ^ 2 - 2 * r * S ^ 3 * y ^ 2 * z * a ^ 2 * M ^ 2
    + 18 * r ^ 3 * S ^ 3 * z * M ^ 2 + 2 * r * S ^ 3 * z * a ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * z * M ^ 2) * hσ

theorem chr_122 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 2 2 = (G σ M a 1 2 2).ev r S x y z := by
  vac_unfold [g122]
  linear_combination
    (-8 * r ^ 2 * S ^ 4 * x ^ 2 * y * z ^ 2 * a ^ 3 * σ * M ^ 2
    + 8 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 3 * σ ^ 3 * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * x ^ 2 * y * a * σ * M ^ 2
    - 8 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * y * a * σ ^ 3 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x * y ^ 2 * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * y * a * σ * M ^ 2 + 4 * r * S ^ 3 * y * z ^ 2 * a ^ 3 * σ * M
    - 4 * r ^ 2 * S ^ 3 * x ^ 2 * y * a * σ * M ^ 2 + 4 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * y * a * σ * M
    - 4 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2 - 4 * r ^ 3 * S ^ 3 * x * M ^ 2
    + 2 * r * S ^ 2 * y * a * σ * M) * hn + (-8 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ ^ 3 * M ^ 2
    - 8 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y ^ 2 * σ ^ 2 * M ^ 2 + 8 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ * M ^ 2
    + 8 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 + 8 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2
    - 12 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2 - 8 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2
    - 2 * r * S ^ 2 * y ^ 3 * a * σ * M - 4 * r * S ^ 2 * y * z ^ 2 * a * σ * M
    + 2 * r ^ 2 * S ^ 2 * x * y ^ 2 * M + 2 * r * S ^ 2 * x * y ^ 2 * M ^ 2
    + 4 * r * S ^ 2 * y * a * σ * M) * hS + (16 * r ^ 4 * S ^ 4 * y ^ 3 * a * σ * M ^ 2
    + 16 * r ^ 4 * S ^ 4 * y * z ^ 2 * a * σ * M ^ 2 - 16 * r ^ 5 * S ^ 4 * x * y ^ 2 * M ^ 2
    - 16 * r ^ 4 * S ^ 4 * y * a * σ * M ^ 2 - 12 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ * M ^ 2
    - 12 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2
    + 12 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2 + 4 * r ^ 3 * S ^ 3 * x * M ^ 2) * hσ

theorem chr_123 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 2 3 = (G σ M a 1 2 3).ev r S x y z := by
  vac_unfold [g123]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x ^ 2 * z ^ 3 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * z ^ 3 * a ^ 3 * σ ^ 3 * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x * y * z ^ 3 * a ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x ^ 2 * z * a * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * z ^ 3 * a ^ 3 * σ * M ^ 2 - 4 * r ^ 4 * S ^ 4 * z * a * σ ^ 3 * M ^ 2
    + 4 * r ^ 5 * S ^ 4 * x * y * z * M ^ 2 + 8 * r ^ 3 * S ^ 4 * x * y * z * a ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * z * a * σ * M ^ 2 + 2 * r * S ^ 3 * z ^ 3 * a ^ 3 * σ * M
    - 2 * r ^ 2 * S ^ 3 * x ^ 2 * z * a * σ * M ^ 2 + 2 * r ^ 2 * S ^ 3 * z * a * σ ^ 3 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2 - 2 * r * S ^ 3 * x * y * z * a ^ 2 * M ^ 2
    - 2 * r ^ 3 * S ^ 3 * z * a * σ * M - 2 * r ^ 2 * S ^ 3 * z * a * σ * M ^ 2
    + r * S ^ 2 * z * a * σ * M) * hn + (-4 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * z ^ 3 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y * z * σ ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 + 4 * r ^ 2 * S ^ 3 * z ^ 3 * a * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * z * a * σ ^ 3 * M ^ 2 - 12 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * z * a * σ * M ^ 2 - 2 * r * S ^ 2 * z ^ 3 * a * σ * M
    + 2 * r ^ 2 * S ^ 2 * x * y * z * M + 2 * r * S ^ 2 * x * y * z * M ^ 2
    + 2 * r * S ^ 2 * z * a * σ * M) * hS + (8 * r ^ 4 * S ^ 4 * y ^ 2 * z * a * σ * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * z ^ 3 * a * σ * M ^ 2 - 16 * r ^ 5 * S ^ 4 * x * y * z * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * x * y * z * a ^ 2 * M ^ 2 - 8 * r ^ 4 * S ^ 4 * z * a * σ * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 - 6 * r ^ 2 * S ^ 3 * z ^ 3 * a * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2 + 2 * r * S ^ 3 * x * y * z * a ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * z * a * σ * M ^ 2) * hσ

theorem chr_133 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 1 3 3 = (G σ M a 1 3 3).ev r S x y z := by
  vac_unfold [g133]
  linear_combination
    (-4 * r ^ 3 * S ^ 4 * x * z ^ 4 * a ^ 2 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x * z ^ 2 * M ^ 2
    + 16 * r ^ 3 * S ^ 4 * x * z ^ 2 * a ^ 2 * M ^ 2 + 2 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2
    - 4 * r * S ^ 3 * x * z ^ 2 * a ^ 2 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * x * M ^ 2) * hn
    + (8 * r ^ 3 * S ^ 3 * x * z ^ 2 * σ ^ 2 * M ^ 2 - 12 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2
    - 16 * r ^ 3 * S ^ 3 * x * σ ^ 2 * M ^ 2 + 2 * r * S ^ 2 * y * z ^ 2 * a * σ * M
    + 16 * r ^ 3 * S ^ 3 * x * M ^ 2 + 2 * r ^ 2 * S ^ 2 * x * z ^ 2 * M
    + 2 * r * S ^ 2 * x * z ^ 2 * M ^ 2 + 4 * r * S ^ 2 * x * σ ^ 2 * M ^ 2
    - 8 * r ^ 2 * S ^ 2 * x * M - 4 * r * S ^ 2 * x * M ^ 2 + 2 * S * x * M) * hS
    + (-16 * r ^ 5 * S ^ 4 * x * z ^ 2 * M ^ 2 + 16 * r ^ 5 * S ^ 4 * x * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2 - 16 * r ^ 3 * S ^ 3 * x * M ^ 2
    + 4 * r * S ^ 2 * x * M ^ 2) * hσ

theorem chr_200 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 0 0 = (G σ M a 2 0 0).ev r S x y z := by
  vac_unfold [g200]
  linear_combination
    (4 * r ^ 3 * S ^ 4 * y * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 4 * r ^ 5 * S ^ 4 * y * σ ^ 2 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2) * hn + (-4 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * x * a * σ ^ 3 * M - 2 * r ^ 2 * S ^ 2 * y * σ ^ 2 * M
    + 2 * r * S ^ 2 * y * σ ^ 2 * M ^ 2) * hS + (4 * r ^ 3 * S ^ 3 * x * a * σ * M
    + 4 * r ^ 4 * S ^ 3 * y * M - 4 * r ^ 3 * S ^ 3 * y * M ^ 2 - 3 * r * S ^ 2 * x * a * σ * M
    - 3 * r ^ 2 * S ^ 2 * y * M + 2 * r * S ^ 2 * y * M ^ 2) * hσ

theorem chr_201 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 0 1 = (G σ M a 2 0 1).ev r S x y z := by
  vac_unfold [g201]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * y ^ 2 * a * σ ^ 2 * M ^ 2 - 2 * r * S ^ 3 * z ^ 2 * a ^ 3 * σ ^ 2 * M
    + 2 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2 + 2 * r ^ 3 * S ^ 3 * a * σ ^ 2 * M
    - r * S ^ 2 * a * σ ^ 2 * M) * hn + (-4 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 4 * M ^ 2
    + 4 * r ^ 3 * S ^ 3 * x * y * σ ^ 3 * M ^ 2 + 4 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * x * y * σ * M ^ 2 + 2 * r * S ^ 2 * z ^ 2 * a * σ ^ 2 * M
    + 2 * r * S ^ 2 * x * y * σ * M ^ 2 - 2 * r * S ^ 2 * a * σ ^ 2 * M) * hS
    + (8 * r ^ 4 * S ^ 4 * y ^ 2 * a * σ ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * x * y * σ * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ ^ 2 * M ^ 2 + 6 * r ^ 3 * S ^ 3 * x * y * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 3 * z ^ 2 * a * M + 4 * r ^ 3 * S ^ 3 * a * M + r * S ^ 2 * z ^ 2 * a * M
    - 3 * r * S ^ 2 * a * M) * hσ

theorem chr_202 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 0 2 = (G σ M a 2 0 2).ev r S x y z := by
  vac_unfold [g202]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x * y * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2) * hn
    + (4 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 4 * M ^ 2 + 4 * r ^ 3 * S ^ 3 * y ^ 2 * σ ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2
    + 2 * r * S ^ 2 * y ^ 2 * σ * M ^ 2) * hS + (-8 * r ^ 4 * S ^ 4 * x * y * a * σ ^ 2 * M ^ 2
    - 8 * r ^ 5 * S ^ 4 * y ^ 2 * σ * M ^ 2 + 6 * r ^ 2 * S ^ 3 * x * y * a * σ ^ 2 * M ^ 2
    + 6 * r ^ 3 * S ^ 3 * y ^ 2 * σ * M ^ 2) * hσ

theorem chr_203 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 0 3 = (G σ M a 2 0 3).ev r S x y z := by
  vac_unfold [g203]
  linear_combination
    (8 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * σ * M ^ 2
    - 2 * r * S ^ 3 * y * z * a ^ 2 * σ * M ^ 2) * hn + (4 * r ^ 3 * S ^ 3 * y * z * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y * z * σ * M ^ 2 - 2 * r * S ^ 2 * x * z * a * σ ^ 2 * M
    + 2 * r * S ^ 2 * y * z * σ * M ^ 2) * hS + (-8 * r ^ 5 * S ^ 4 * y * z * σ * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * σ * M ^ 2 + 6 * r ^ 3 * S ^ 3 * y * z * σ * M ^ 2
    + 2 * r * S ^ 3 * y * z * a ^ 2 * σ * M ^ 2 + 4 * r ^ 3 * S ^ 3 * x * z * a * M
    - r * S ^ 2 * x * z * a * M) * hσ

theorem chr_211 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 1 1 = (G σ M a 2 1 1).ev r S x y z := by
  vac_unfold [g211]
  linear_combination
    (8 * r ^ 2 * S ^ 4 * x * y ^ 2 * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x ^ 2 * y * z ^ 2 * a ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * y * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * x * y ^ 2 * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x ^ 2 * y * M ^ 2
    - 12 * r ^ 3 * S ^ 4 * y * z ^ 2 * a ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * y * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 3 * x * z ^ 2 * a ^ 3 * σ * M + 4 * r ^ 5 * S ^ 4 * y * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2 + 2 * r ^ 2 * S ^ 3 * y * z ^ 2 * a ^ 2 * M
    + 2 * r ^ 3 * S ^ 3 * x ^ 2 * y * M ^ 2 + 2 * r * S ^ 3 * y * z ^ 2 * a ^ 2 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * x * a * σ * M - 2 * r ^ 4 * S ^ 3 * y * M
    - 2 * r ^ 3 * S ^ 3 * y * M ^ 2 - r * S ^ 2 * x * a * σ * M - r ^ 2 * S ^ 2 * y * M) * hn
    + (-8 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y ^ 3 * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y * z ^ 2 * σ ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2 + 12 * r ^ 3 * S ^ 3 * y ^ 3 * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * x * y ^ 2 * a * σ * M + 2 * r * S ^ 2 * x * z ^ 2 * a * σ * M
    - 12 * r ^ 3 * S ^ 3 * y * M ^ 2 - 2 * r ^ 2 * S ^ 2 * y ^ 3 * M
    - 2 * r ^ 2 * S ^ 2 * y * z ^ 2 * M - 2 * r * S ^ 2 * y ^ 3 * M ^ 2
    - 2 * r * S ^ 2 * y * z ^ 2 * M ^ 2 - 2 * r * S ^ 2 * x * a * σ * M
    + 2 * r ^ 2 * S ^ 2 * y * M + 2 * r * S ^ 2 * y * M ^ 2) * hS
    + (16 * r ^ 4 * S ^ 4 * x * y ^ 2 * a * σ * M ^ 2 + 16 * r ^ 5 * S ^ 4 * y ^ 3 * M ^ 2
    + 16 * r ^ 5 * S ^ 4 * y * z ^ 2 * M ^ 2 - 16 * r ^ 5 * S ^ 4 * y * M ^ 2
    - 12 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2 + 12 * r ^ 3 * S ^ 3 * y * M ^ 2) * hσ

theorem chr_212 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 1 2 = (G σ M a 2 1 2).ev r S x y z := by
  vac_unfold [g212]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x ^ 2 * y * z ^ 2 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * y ^ 3 * z ^ 2 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 3 * σ ^ 3 * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x ^ 2 * y * a * σ * M ^ 2 - 4 * r ^ 4 * S ^ 4 * y ^ 3 * a * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * y * a * σ ^ 3 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x * y ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * y * a * σ * M ^ 2 - 2 * r ^ 2 * S ^ 3 * x ^ 2 * y * a * σ * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ * M ^ 2 + 2 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2 - 2 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2) * hn
    + (-8 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y ^ 2 * σ ^ 2 * M ^ 2 + 8 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 + 4 * r ^ 2 * S ^ 3 * y * a * σ ^ 3 * M ^ 2
    - 12 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2 - 4 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2
    - 2 * r * S ^ 2 * y ^ 3 * a * σ * M + 2 * r ^ 2 * S ^ 2 * x * y ^ 2 * M
    + 2 * r * S ^ 2 * x * y ^ 2 * M ^ 2) * hS + (16 * r ^ 4 * S ^ 4 * y ^ 3 * a * σ * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * y * z ^ 2 * a * σ * M ^ 2 - 16 * r ^ 5 * S ^ 4 * x * y ^ 2 * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * y * a * σ * M ^ 2 - 12 * r ^ 2 * S ^ 3 * y ^ 3 * a * σ * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 3 * x * y ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * y * a * σ * M ^ 2) * hσ

theorem chr_213 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 1 3 = (G σ M a 2 1 3).ev r S x y z := by
  vac_unfold [g213]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 3 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x * y * z ^ 3 * a ^ 2 * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * y ^ 2 * z * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x * y * z * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * x * y * z * a ^ 2 * M ^ 2 - 2 * r * S ^ 3 * z ^ 3 * a ^ 3 * σ * M
    + 2 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 + 2 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2
    - 2 * r * S ^ 3 * x * y * z * a ^ 2 * M ^ 2 + 2 * r ^ 3 * S ^ 3 * z * a * σ * M
    + r * S ^ 2 * z * a * σ * M) * hn + (-4 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y * z * σ ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 - 12 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2
    + 2 * r * S ^ 2 * z ^ 3 * a * σ * M + 2 * r ^ 2 * S ^ 2 * x * y * z * M
    + 2 * r * S ^ 2 * x * y * z * M ^ 2 - 2 * r * S ^ 2 * z * a * σ * M) * hS
    + (8 * r ^ 4 * S ^ 4 * y ^ 2 * z * a * σ * M ^ 2 - 16 * r ^ 5 * S ^ 4 * x * y * z * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * x * y * z * a ^ 2 * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2
    + 2 * r * S ^ 3 * x * y * z * a ^ 2 * M ^ 2) * hσ

theorem chr_222 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 2 2 = (G σ M a 2 2 2).ev r S x y z := by
  vac_unfold [g222]
  linear_combination
    (-8 * r ^ 2 * S ^ 4 * x * y ^ 2 * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * y ^ 3 * z ^ 2 * a ^ 2 * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * x * y ^ 2 * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * y ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2 + 2 * r ^ 3 * S ^ 3 * y ^ 3 * M ^ 2
    - 4 * r ^ 3 * S ^ 3 * y * M ^ 2) * hn + (8 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y ^ 3 * σ ^ 2 * M ^ 2 - 8 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2
    - 12 * r ^ 3 * S ^ 3 * y ^ 3 * M ^ 2 + 2 * r * S ^ 2 * x * y ^ 2 * a * σ * M
    + 2 * r ^ 2 * S ^ 2 * y ^ 3 * M + 2 * r * S ^ 2 * y ^ 3 * M ^ 2) * hS
    + (-16 * r ^ 4 * S ^ 4 * x * y ^ 2 * a * σ * M ^ 2 - 16 * r ^ 5 * S ^ 4 * y ^ 3 * M ^ 2
    + 12 * r ^ 2 * S ^ 3 * x * y ^ 2 * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y ^ 3 * M ^ 2
    + 4 * r ^ 3 * S ^ 3 * y * M ^ 2) * hσ

theorem chr_223 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 2 3 = (G σ M a 2 2 3).ev r S x y z := by
  vac_unfold [g223]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x * y * z ^ 3 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 3 * a ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * y ^ 2 * z * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * y ^ 2 * z * a ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 + 2 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    - 2 * r * S ^ 3 * y ^ 2 * z * a ^ 2 * M ^ 2) * hn
    + (4 * r ^ 2 * S ^ 3 * x * y * z * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * σ ^ 2 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 - 12 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    + 2 * r ^ 2 * S ^ 2 * y ^ 2 * z * M + 2 * r * S ^ 2 * y ^ 2 * z * M ^ 2) * hS
    + (-8 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2 - 16 * r ^ 5 * S ^ 4 * y ^ 2 * z * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * y ^ 2 * z * a ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    + 2 * r * S ^ 3 * y ^ 2 * z * a ^ 2 * M ^ 2) * hσ

theorem chr_233 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 2 3 3 = (G σ M a 2 3 3).ev r S x y z := by
  vac_unfold [g233]
  linear_combination
    (-4 * r ^ 3 * S ^ 4 * y * z ^ 4 * a ^ 2 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * y * z ^ 2 * M ^ 2
    + 16 * r ^ 3 * S ^ 4 * y * z ^ 2 * a ^ 2 * M ^ 2 + 2 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2
    - 4 * r * S ^ 3 * y * z ^ 2 * a ^ 2 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * y * M ^ 2) * hn
    + (8 * r ^ 3 * S ^ 3 * y * z ^ 2 * σ ^ 2 * M ^ 2 - 12 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2
    - 16 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2 - 2 * r * S ^ 2 * x * z ^ 2 * a * σ * M
    + 16 * r ^ 3 * S ^ 3 * y * M ^ 2 + 2 * r ^ 2 * S ^ 2 * y * z ^ 2 * M
    + 2 * r * S ^ 2 * y * z ^ 2 * M ^ 2 + 4 * r * S ^ 2 * y * σ ^ 2 * M ^ 2
    - 8 * r ^ 2 * S ^ 2 * y * M - 4 * r * S ^ 2 * y * M ^ 2 + 2 * S * y * M) * hS
    + (-16 * r ^ 5 * S ^ 4 * y * z ^ 2 * M ^ 2 + 16 * r ^ 5 * S ^ 4 * y * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2 - 16 * r ^ 3 * S ^ 3 * y * M ^ 2
    + 4 * r * S ^ 2 * y * M ^ 2) * hσ

theorem chr_300 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 0 0 = (G σ M a 3 0 0).ev r S x y z := by
  vac_unfold [g300]
  linear_combination
    (4 * r ^ 3 * S ^ 4 * z ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2 - 4 * r ^ 5 * S ^ 4 * z * σ ^ 2 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * z * σ ^ 2 * M ^ 2) * hn + (-4 * r ^ 3 * S ^ 3 * z * σ ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 2 * z * σ ^ 2 * M + 2 * r * S ^ 2 * z * σ ^ 2 * M ^ 2) * hS
    + (4 * r ^ 4 * S ^ 3 * z * M + 4 * r ^ 2 * S ^ 3 * z * a ^ 2 * M
    - 4 * r ^ 3 * S ^ 3 * z * M ^ 2 - 3 * r ^ 2 * S ^ 2 * z * M - S ^ 2 * z * a ^ 2 * M
    + 2 * r * S ^ 2 * z * M ^ 2) * hσ

theorem chr_301 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 0 1 = (G σ M a 3 0 1).ev r S x y z := by
  vac_unfold [g301]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * y * z ^ 3 * a ^ 3 * σ ^ 2 * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * y * z * a * σ ^ 2 * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 2 * M ^ 2) * hn
    + (-4 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 4 * M ^ 2 + 4 * r ^ 3 * S ^ 3 * x * z * σ ^ 3 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * x * z * σ * M ^ 2
    - 2 * r * S ^ 2 * y * z * a * σ ^ 2 * M + 2 * r * S ^ 2 * x * z * σ * M ^ 2) * hS
    + (8 * r ^ 4 * S ^ 4 * y * z * a * σ ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * x * z * σ * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * y * z * a * σ ^ 2 * M ^ 2 + 6 * r ^ 3 * S ^ 3 * x * z * σ * M ^ 2
    + 4 * r ^ 3 * S ^ 3 * y * z * a * M - r * S ^ 2 * y * z * a * M) * hσ

theorem chr_302 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 0 2 = (G σ M a 3 0 2).ev r S x y z := by
  vac_unfold [g302]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x * z ^ 3 * a ^ 3 * σ ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x * z * a * σ ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 2 * M ^ 2) * hn
    + (4 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 4 * M ^ 2 + 4 * r ^ 3 * S ^ 3 * y * z * σ ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y * z * σ * M ^ 2
    + 2 * r * S ^ 2 * x * z * a * σ ^ 2 * M + 2 * r * S ^ 2 * y * z * σ * M ^ 2) * hS
    + (-8 * r ^ 4 * S ^ 4 * x * z * a * σ ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * y * z * σ * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * x * z * a * σ ^ 2 * M ^ 2 + 6 * r ^ 3 * S ^ 3 * y * z * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 3 * x * z * a * M + r * S ^ 2 * x * z * a * M) * hσ

theorem chr_303 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 0 3 = (G σ M a 3 0 3).ev r S x y z := by
  vac_unfold [g303]
  linear_combination
    (8 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ * M ^ 2
    - 2 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ * M ^ 2) * hn + (4 * r ^ 3 * S ^ 3 * z ^ 2 * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * σ * M ^ 2 + 2 * r * S ^ 2 * z ^ 2 * σ * M ^ 2
    + 2 * r * S ^ 2 * σ ^ 3 * M ^ 2 - 2 * r * S ^ 2 * σ * M ^ 2) * hS
    + (-8 * r ^ 5 * S ^ 4 * z ^ 2 * σ * M ^ 2 + 8 * r ^ 5 * S ^ 4 * σ * M ^ 2
    + 6 * r ^ 3 * S ^ 3 * z ^ 2 * σ * M ^ 2 - 10 * r ^ 3 * S ^ 3 * σ * M ^ 2
    + 2 * r * S ^ 2 * σ * M ^ 2) * hσ

theorem chr_311 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 1 1 = (G σ M a 3 1 1).ev r S x y z := by
  vac_unfold [g311]
  linear_combination
    (8 * r ^ 2 * S ^ 4 * x * y * z ^ 3 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x ^ 2 * z ^ 3 * a ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * z ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2
    - 8 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x ^ 2 * z * M ^ 2
    - 12 * r ^ 3 * S ^ 4 * z ^ 3 * a ^ 2 * M ^ 2 - 8 * r ^ 5 * S ^ 4 * z * σ ^ 2 * M ^ 2
    + 4 * r ^ 5 * S ^ 4 * z * M ^ 2 + 4 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * z ^ 3 * a ^ 2 * M + 2 * r ^ 3 * S ^ 3 * x ^ 2 * z * M ^ 2
    + 2 * r * S ^ 3 * z ^ 3 * a ^ 2 * M ^ 2 - 2 * r ^ 4 * S ^ 3 * z * M
    + 4 * r ^ 2 * S ^ 3 * z * a ^ 2 * M - 2 * r ^ 3 * S ^ 3 * z * M ^ 2 - r ^ 2 * S ^ 2 * z * M
    - S ^ 2 * z * a ^ 2 * M) * hn + (-8 * r ^ 2 * S ^ 3 * x * y * z * a * σ ^ 3 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 3 * z ^ 3 * σ ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 + 12 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    + 12 * r ^ 3 * S ^ 3 * z ^ 3 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * z * σ ^ 2 * M ^ 2
    - 4 * r * S ^ 2 * x * y * z * a * σ * M - 12 * r ^ 3 * S ^ 3 * z * M ^ 2
    - 2 * r ^ 2 * S ^ 2 * y ^ 2 * z * M - 2 * r ^ 2 * S ^ 2 * z ^ 3 * M
    - 2 * r * S ^ 2 * y ^ 2 * z * M ^ 2 - 2 * r * S ^ 2 * z ^ 3 * M ^ 2
    - 2 * r ^ 2 * S ^ 2 * z * M + 2 * r * S ^ 2 * z * M ^ 2 + S * z * M) * hS
    + (16 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2 + 16 * r ^ 5 * S ^ 4 * y ^ 2 * z * M ^ 2
    + 16 * r ^ 5 * S ^ 4 * z ^ 3 * M ^ 2 - 16 * r ^ 5 * S ^ 4 * z * M ^ 2
    - 12 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 - 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * z ^ 3 * M ^ 2 + 12 * r ^ 3 * S ^ 3 * z * M ^ 2) * hσ

theorem chr_312 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 1 2 = (G σ M a 3 1 2).ev r S x y z := by
  vac_unfold [g312]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x ^ 2 * z ^ 3 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 3 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * z ^ 3 * a ^ 3 * σ ^ 3 * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x * y * z ^ 3 * a ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x ^ 2 * z * a * σ * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * y ^ 2 * z * a * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * z ^ 3 * a ^ 3 * σ * M ^ 2 - 4 * r ^ 4 * S ^ 4 * z * a * σ ^ 3 * M ^ 2
    + 4 * r ^ 5 * S ^ 4 * x * y * z * M ^ 2 + 4 * r ^ 4 * S ^ 4 * z * a * σ * M ^ 2
    + 2 * r * S ^ 3 * z ^ 3 * a ^ 3 * σ * M - 2 * r ^ 2 * S ^ 3 * x ^ 2 * z * a * σ * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 + 2 * r ^ 2 * S ^ 3 * z * a * σ ^ 3 * M ^ 2
    + 2 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2 - 2 * r ^ 3 * S ^ 3 * z * a * σ * M
    - 2 * r ^ 2 * S ^ 3 * z * a * σ * M ^ 2 - r * S ^ 2 * z * a * σ * M) * hn
    + (-8 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ ^ 3 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * z ^ 3 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y * z * σ ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 + 4 * r ^ 2 * S ^ 3 * z ^ 3 * a * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * z * a * σ ^ 3 * M ^ 2 - 12 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * z * a * σ * M ^ 2 - 4 * r * S ^ 2 * y ^ 2 * z * a * σ * M
    - 2 * r * S ^ 2 * z ^ 3 * a * σ * M + 2 * r ^ 2 * S ^ 2 * x * y * z * M
    + 2 * r * S ^ 2 * x * y * z * M ^ 2 + 2 * r * S ^ 2 * z * a * σ * M) * hS
    + (16 * r ^ 4 * S ^ 4 * y ^ 2 * z * a * σ * M ^ 2 + 8 * r ^ 4 * S ^ 4 * z ^ 3 * a * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * x * y * z * M ^ 2 - 8 * r ^ 4 * S ^ 4 * z * a * σ * M ^ 2
    - 12 * r ^ 2 * S ^ 3 * y ^ 2 * z * a * σ * M ^ 2 - 6 * r ^ 2 * S ^ 3 * z ^ 3 * a * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y * z * M ^ 2 + 6 * r ^ 2 * S ^ 3 * z * a * σ * M ^ 2) * hσ

theorem chr_313 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 1 3 = (G σ M a 3 1 3).ev r S x y z := by
  vac_unfold [g313]
  linear_combination
    (4 * r ^ 2 * S ^ 4 * y * z ^ 4 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * x * z ^ 4 * a ^ 2 * M ^ 2
    - 4 * r ^ 4 * S ^ 4 * y * z ^ 2 * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * x * z ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * x * z ^ 2 * a ^ 2 * M ^ 2
    + 2 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 + 2 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2
    - 2 * r * S ^ 3 * x * z ^ 2 * a ^ 2 * M ^ 2) * hn
    + (-4 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * z ^ 2 * σ ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 - 12 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * x * σ ^ 2 * M ^ 2 - 2 * r * S ^ 2 * y * z ^ 2 * a * σ * M
    + 8 * r ^ 3 * S ^ 3 * x * M ^ 2 + 2 * r ^ 2 * S ^ 2 * x * z ^ 2 * M
    + 2 * r * S ^ 2 * x * z ^ 2 * M ^ 2 + 2 * r * S ^ 2 * x * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * x * M ^ 2) * hS + (8 * r ^ 4 * S ^ 4 * y * z ^ 2 * a * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * x * z ^ 2 * M ^ 2 + 8 * r ^ 5 * S ^ 4 * x * M ^ 2
    - 6 * r ^ 2 * S ^ 3 * y * z ^ 2 * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 3 * x * z ^ 2 * M ^ 2
    - 10 * r ^ 3 * S ^ 3 * x * M ^ 2 + 2 * r * S ^ 2 * x * M ^ 2) * hσ

theorem chr_322 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 2 2 = (G σ M a 3 2 2).ev r S x y z := by
  vac_unfold [g322]
  linear_combination
    (-8 * r ^ 2 * S ^ 4 * x * y * z ^ 3 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 3 * a ^ 2 * M ^ 2
    + 8 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * y ^ 2 * z * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 + 2 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    - 4 * r ^ 3 * S ^ 3 * z * M ^ 2) * hn + (8 * r ^ 2 * S ^ 3 * x * y * z * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * σ ^ 2 * M ^ 2
    - 8 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2 - 12 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2
    + 4 * r * S ^ 2 * x * y * z * a * σ * M + 2 * r ^ 2 * S ^ 2 * y ^ 2 * z * M
    + 2 * r * S ^ 2 * y ^ 2 * z * M ^ 2) * hS + (-16 * r ^ 4 * S ^ 4 * x * y * z * a * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * y ^ 2 * z * M ^ 2 + 12 * r ^ 2 * S ^ 3 * x * y * z * a * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y ^ 2 * z * M ^ 2 + 4 * r ^ 3 * S ^ 3 * z * M ^ 2) * hσ

theorem chr_323 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 2 3 = (G σ M a 3 2 3).ev r S x y z := by
  vac_unfold [g323]
  linear_combination
    (-4 * r ^ 2 * S ^ 4 * x * z ^ 4 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * y * z ^ 4 * a ^ 2 * M ^ 2
    + 4 * r ^ 4 * S ^ 4 * x * z ^ 2 * a * σ * M ^ 2 + 4 * r ^ 5 * S ^ 4 * y * z ^ 2 * M ^ 2
    + 8 * r ^ 3 * S ^ 4 * y * z ^ 2 * a ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 3 * x * z ^ 2 * a * σ * M ^ 2 + 2 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2
    - 2 * r * S ^ 3 * y * z ^ 2 * a ^ 2 * M ^ 2) * hn
    + (4 * r ^ 2 * S ^ 3 * x * z ^ 2 * a * σ ^ 3 * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y * z ^ 2 * σ ^ 2 * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * x * z ^ 2 * a * σ * M ^ 2 - 12 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y * σ ^ 2 * M ^ 2 + 2 * r * S ^ 2 * x * z ^ 2 * a * σ * M
    + 8 * r ^ 3 * S ^ 3 * y * M ^ 2 + 2 * r ^ 2 * S ^ 2 * y * z ^ 2 * M
    + 2 * r * S ^ 2 * y * z ^ 2 * M ^ 2 + 2 * r * S ^ 2 * y * σ ^ 2 * M ^ 2
    - 2 * r * S ^ 2 * y * M ^ 2) * hS + (-8 * r ^ 4 * S ^ 4 * x * z ^ 2 * a * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 4 * y * z ^ 2 * M ^ 2 + 8 * r ^ 5 * S ^ 4 * y * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * x * z ^ 2 * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y * z ^ 2 * M ^ 2
    - 10 * r ^ 3 * S ^ 3 * y * M ^ 2 + 2 * r * S ^ 2 * y * M ^ 2) * hσ

theorem chr_333 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    chr σ M a r S x y z 3 3 3 = (G σ M a 3 3 3).ev r S x y z := by
  vac_unfold [g333]
  linear_combination
    (-4 * r ^ 3 * S ^ 4 * z ^ 5 * a ^ 2 * M ^ 2 + 4 * r ^ 5 * S ^ 4 * z ^ 3 * M ^ 2
    + 16 * r ^ 3 * S ^ 4 * z ^ 3 * a ^ 2 * M ^ 2 + 2 * r ^ 3 * S ^ 3 * z ^ 3 * M ^ 2
    - 4 * r * S ^ 3 * z ^ 3 * a ^ 2 * M ^ 2 - 4 * r ^ 3 * S ^ 3 * z * M ^ 2) * hn
    + (8 * r ^ 3 * S ^ 3 * z ^ 3 * σ ^ 2 * M ^ 2 - 12 * r ^ 3 * S ^ 3 * z ^ 3 * M ^ 2
    - 16 * r ^ 3 * S ^ 3 * z * σ ^ 2 * M ^ 2 + 16 * r ^ 3 * S ^ 3 * z * M ^ 2
    + 2 * r ^ 2 * S ^ 2 * z ^ 3 * M + 2 * r * S ^ 2 * z ^ 3 * M ^ 2
    + 4 * r * S ^ 2 * z * σ ^ 2 * M ^ 2 - 4 * r ^ 2 * S ^ 2 * z * M - 4 * r * S ^ 2 * z * M ^ 2
    + S * z * M) * hS + (-16 * r ^ 5 * S ^ 4 * z ^ 3 * M ^ 2 + 16 * r ^ 5 * S ^ 4 * z * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * z ^ 3 * M ^ 2 - 16 * r ^ 3 * S ^ 3 * z * M ^ 2
    + 4 * r * S ^ 2 * z * M ^ 2) * hσ

/-! ### The trace `Γᵏᵢₖ = 0` -/

theorem trace_0 :
    (trG σ M a 0).ev r S x y z = 0 := by
  vac_unfold [g000, g101, g202, g303]
  ring

theorem trace_1 :
    (trG σ M a 1).ev r S x y z = 0 := by
  vac_unfold [g001, g111, g212, g313]
  ring

theorem trace_2 :
    (trG σ M a 2).ev r S x y z = 0 := by
  vac_unfold [g002, g112, g222, g323]
  ring

theorem trace_3 :
    (trG σ M a 3).ev r S x y z = 0 := by
  vac_unfold [g003, g113, g223, g333]
  ring

/-! ### The Ricci tensor `∂ₖ Γᵏᵢⱼ - Γᵏⱼₘ Γᵐᵢₖ = 0` -/

theorem ric_00 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 0 0 = 0 := by
  vac_unfold [g000, g001, g002, g003, g100, g101, g102, g103, g200, g201, g202, g203, g300, g301, g302,
    g303]
  linear_combination
    (32 * r ^ 4 * S ^ 6 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * y ^ 2 * σ ^ 2 * M ^ 4 - 32 * r ^ 6 * S ^ 6 * z ^ 2 * σ ^ 2 * M ^ 4
    + 32 * r ^ 6 * S ^ 6 * z ^ 2 * a ^ 2 * M ^ 2 - 32 * r ^ 6 * S ^ 6 * a ^ 2 * σ ^ 2 * M ^ 2
    + 24 * r ^ 3 * S ^ 5 * z ^ 2 * a ^ 4 * σ ^ 2 * M
    - 16 * r ^ 2 * S ^ 5 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * y ^ 2 * σ ^ 2 * M ^ 4 + 32 * r ^ 4 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 4
    - 32 * r ^ 8 * S ^ 6 * M ^ 2 + 32 * r ^ 6 * S ^ 6 * M ^ 4
    + 24 * r ^ 5 * S ^ 5 * z ^ 2 * a ^ 2 * M - 24 * r ^ 5 * S ^ 5 * a ^ 2 * σ ^ 2 * M
    - 40 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * M ^ 2 + 48 * r ^ 4 * S ^ 5 * a ^ 2 * σ ^ 2 * M ^ 2
    - 12 * r * S ^ 4 * z ^ 2 * a ^ 4 * σ ^ 2 * M + 2 * S ^ 4 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2
    - 8 * r ^ 2 * S ^ 4 * y ^ 2 * σ ^ 2 * M ^ 4 - 8 * r ^ 2 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 4
    - 24 * r ^ 7 * S ^ 5 * M + 72 * r ^ 6 * S ^ 5 * M ^ 2 - 32 * r ^ 4 * S ^ 5 * M ^ 4
    - 12 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * M + 24 * r ^ 3 * S ^ 4 * a ^ 2 * σ ^ 2 * M
    + 10 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * M ^ 2 - 18 * r ^ 2 * S ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    + 24 * r ^ 5 * S ^ 4 * M - 34 * r ^ 4 * S ^ 4 * M ^ 2 + 8 * r ^ 2 * S ^ 4 * M ^ 4
    - 3 * r * S ^ 3 * a ^ 2 * σ ^ 2 * M - 3 * r ^ 3 * S ^ 3 * M) * hn
    + (-32 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 + 64 * r ^ 6 * S ^ 5 * σ ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * a ^ 2 * σ ^ 2 * M ^ 2 - 24 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    + 16 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 96 * r ^ 6 * S ^ 5 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * a ^ 2 * M ^ 2 + 24 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * M
    + 48 * r ^ 5 * S ^ 4 * σ ^ 2 * M + 24 * r ^ 3 * S ^ 4 * a ^ 2 * σ ^ 2 * M
    - 96 * r ^ 4 * S ^ 4 * σ ^ 2 * M ^ 2 - 16 * r ^ 2 * S ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    + 12 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M - 2 * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 72 * r ^ 5 * S ^ 4 * M - 48 * r ^ 3 * S ^ 4 * a ^ 2 * M + 136 * r ^ 4 * S ^ 4 * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * a ^ 2 * M ^ 2 - 4 * r * S ^ 3 * z ^ 2 * a ^ 2 * M
    - 52 * r ^ 3 * S ^ 3 * σ ^ 2 * M - 12 * r * S ^ 3 * a ^ 2 * σ ^ 2 * M
    + 36 * r ^ 2 * S ^ 3 * σ ^ 2 * M ^ 2 + 2 * S ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2
    + 64 * r ^ 3 * S ^ 3 * M + 16 * r * S ^ 3 * a ^ 2 * M - 42 * r ^ 2 * S ^ 3 * M ^ 2
    - 2 * S ^ 3 * a ^ 2 * M ^ 2 + 9 * r * S ^ 2 * σ ^ 2 * M - 2 * S ^ 2 * σ ^ 2 * M ^ 2
    - 9 * r * S ^ 2 * M + 2 * S ^ 2 * M ^ 2) * hS + (-64 * r ^ 8 * S ^ 6 * M ^ 2
    - 64 * r ^ 6 * S ^ 6 * a ^ 2 * M ^ 2 - 32 * r ^ 6 * S ^ 6 * M ^ 4 - 48 * r ^ 7 * S ^ 5 * M
    - 48 * r ^ 5 * S ^ 5 * a ^ 2 * M + 160 * r ^ 6 * S ^ 5 * M ^ 2
    + 96 * r ^ 4 * S ^ 5 * a ^ 2 * M ^ 2 + 32 * r ^ 4 * S ^ 5 * M ^ 4 + 100 * r ^ 5 * S ^ 4 * M
    + 60 * r ^ 3 * S ^ 4 * a ^ 2 * M - 132 * r ^ 4 * S ^ 4 * M ^ 2
    - 36 * r ^ 2 * S ^ 4 * a ^ 2 * M ^ 2 - 8 * r ^ 2 * S ^ 4 * M ^ 4 - 61 * r ^ 3 * S ^ 3 * M
    - 15 * r * S ^ 3 * a ^ 2 * M + 38 * r ^ 2 * S ^ 3 * M ^ 2 + 2 * S ^ 3 * a ^ 2 * M ^ 2
    + 9 * r * S ^ 2 * M - 2 * S ^ 2 * M ^ 2) * hσ

theorem ric_01 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 0 1 = 0 := by
  vac_unfold [g000, g001, g002, g003, g011, g012, g013, g100, g101, g102, g103, g111, g112, g113, g200,
    g201, g202, g203, g211, g212, g213, g300, g301, g302, g303, g311, g312, g313]
  linear_combination
    (32 * r ^ 5 * S ^ 6 * y * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * y ^ 3 * a * σ ^ 2 * M ^ 3
    + 32 * r ^ 6 * S ^ 6 * y * z ^ 2 * a * σ ^ 2 * M ^ 3
    - 32 * r ^ 5 * S ^ 6 * y * z ^ 2 * a ^ 3 * M ^ 2 - 32 * r ^ 7 * S ^ 6 * y * a * σ ^ 2 * M ^ 2
    - 32 * r ^ 3 * S ^ 5 * y * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    - 40 * r ^ 4 * S ^ 5 * y ^ 3 * a * σ ^ 2 * M ^ 3
    - 40 * r ^ 4 * S ^ 5 * y * z ^ 2 * a * σ ^ 2 * M ^ 3 + 32 * r ^ 7 * S ^ 6 * y * a * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * y * a * M ^ 3 + 16 * r ^ 3 * S ^ 5 * y * z ^ 2 * a ^ 3 * M ^ 2
    + 64 * r ^ 5 * S ^ 5 * y * a * σ ^ 2 * M ^ 2
    + 8 * r * S ^ 4 * y * z ^ 2 * a ^ 3 * σ ^ 2 * M ^ 2
    + 12 * r ^ 2 * S ^ 4 * y ^ 3 * a * σ ^ 2 * M ^ 3
    + 12 * r ^ 2 * S ^ 4 * y * z ^ 2 * a * σ ^ 2 * M ^ 3 - 48 * r ^ 5 * S ^ 5 * y * a * M ^ 2
    + 40 * r ^ 4 * S ^ 5 * y * a * M ^ 3 - 2 * r * S ^ 4 * y * z ^ 2 * a ^ 3 * M ^ 2
    - 32 * r ^ 3 * S ^ 4 * y * a * σ ^ 2 * M ^ 2 + 18 * r ^ 3 * S ^ 4 * y * a * M ^ 2
    - 12 * r ^ 2 * S ^ 4 * y * a * M ^ 3 + 2 * r * S ^ 3 * y * a * σ ^ 2 * M ^ 2) * hn
    + (32 * r ^ 5 * S ^ 5 * y * z ^ 2 * a * M ^ 2 - 32 * r ^ 6 * S ^ 5 * x * σ * M ^ 2
    - 16 * r ^ 3 * S ^ 4 * y * z ^ 2 * a * M ^ 2 + 8 * r ^ 3 * S ^ 4 * y * a * σ ^ 2 * M ^ 2
    - 24 * r ^ 3 * S ^ 4 * x * a ^ 2 * σ * M + 40 * r ^ 4 * S ^ 4 * x * σ * M ^ 2
    - 24 * r ^ 4 * S ^ 4 * y * a * M - 8 * r ^ 3 * S ^ 4 * y * a * M ^ 2
    - 4 * r ^ 2 * S ^ 3 * y * a * σ ^ 2 * M + 2 * r * S ^ 3 * y * z ^ 2 * a * M ^ 2
    - 2 * r * S ^ 3 * y * a * σ ^ 2 * M ^ 2 + 4 * r * S ^ 3 * x * a ^ 2 * σ * M
    - 6 * r ^ 2 * S ^ 3 * x * σ * M ^ 2 + 8 * r ^ 2 * S ^ 3 * y * a * M
    + 2 * r * S ^ 3 * y * a * M ^ 2 + S ^ 2 * y * a * σ ^ 2 * M - S ^ 2 * y * a * M) * hS
    + (32 * r ^ 6 * S ^ 6 * y * a * M ^ 3 - 16 * r ^ 5 * S ^ 5 * y * a * M ^ 2
    - 40 * r ^ 4 * S ^ 5 * y * a * M ^ 3 + 4 * r ^ 4 * S ^ 4 * y * a * M
    + 16 * r ^ 3 * S ^ 4 * y * a * M ^ 2 + 12 * r ^ 2 * S ^ 4 * y * a * M ^ 3
    - 5 * r ^ 2 * S ^ 3 * y * a * M - 2 * r * S ^ 3 * y * a * M ^ 2 + S ^ 2 * y * a * M) * hσ

theorem ric_02 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 0 2 = 0 := by
  vac_unfold [g000, g001, g002, g003, g012, g022, g023, g100, g101, g102, g103, g112, g122, g123, g200,
    g201, g202, g203, g212, g222, g223, g300, g301, g302, g303, g312, g322, g323]
  linear_combination
    (32 * r ^ 6 * S ^ 6 * y * z ^ 2 * a ^ 2 * σ * M ^ 2
    + 32 * r ^ 4 * S ^ 6 * y * z ^ 2 * a ^ 4 * σ * M ^ 2 - 32 * r ^ 7 * S ^ 6 * y ^ 3 * σ * M ^ 3
    - 32 * r ^ 7 * S ^ 6 * y * z ^ 2 * σ * M ^ 3 - 32 * r ^ 6 * S ^ 6 * y ^ 3 * σ * M ^ 4
    - 32 * r ^ 6 * S ^ 6 * y * z ^ 2 * σ * M ^ 4 - 32 * r ^ 8 * S ^ 6 * y * σ * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * y * a ^ 2 * σ * M ^ 2 + 32 * r ^ 7 * S ^ 6 * y * σ * M ^ 3
    + 32 * r ^ 6 * S ^ 6 * y * σ * M ^ 4 - 32 * r ^ 4 * S ^ 5 * y * z ^ 2 * a ^ 2 * σ * M ^ 2
    - 16 * r ^ 2 * S ^ 5 * y * z ^ 2 * a ^ 4 * σ * M ^ 2 + 24 * r ^ 5 * S ^ 5 * y ^ 3 * σ * M ^ 3
    + 24 * r ^ 5 * S ^ 5 * y * z ^ 2 * σ * M ^ 3 + 32 * r ^ 4 * S ^ 5 * y ^ 3 * σ * M ^ 4
    + 32 * r ^ 4 * S ^ 5 * y * z ^ 2 * σ * M ^ 4 + 64 * r ^ 6 * S ^ 5 * y * σ * M ^ 2
    + 48 * r ^ 4 * S ^ 5 * y * a ^ 2 * σ * M ^ 2 - 24 * r ^ 5 * S ^ 5 * y * σ * M ^ 3
    - 32 * r ^ 4 * S ^ 5 * y * σ * M ^ 4 + 8 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 2 * σ * M ^ 2
    + 2 * S ^ 4 * y * z ^ 2 * a ^ 4 * σ * M ^ 2 - 4 * r ^ 3 * S ^ 4 * y ^ 3 * σ * M ^ 3
    - 4 * r ^ 3 * S ^ 4 * y * z ^ 2 * σ * M ^ 3 - 8 * r ^ 2 * S ^ 4 * y ^ 3 * σ * M ^ 4
    - 8 * r ^ 2 * S ^ 4 * y * z ^ 2 * σ * M ^ 4 - 24 * r ^ 4 * S ^ 4 * y * σ * M ^ 2
    - 18 * r ^ 2 * S ^ 4 * y * a ^ 2 * σ * M ^ 2 + 4 * r ^ 3 * S ^ 4 * y * σ * M ^ 3
    + 8 * r ^ 2 * S ^ 4 * y * σ * M ^ 4 - 2 * r ^ 2 * S ^ 3 * y * σ * M ^ 2) * hn
    + (-32 * r ^ 4 * S ^ 5 * y * z ^ 2 * a ^ 2 * σ * M ^ 2 - 32 * r ^ 6 * S ^ 5 * y * σ * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * y * z ^ 2 * a ^ 2 * σ * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * x * a * σ ^ 2 * M ^ 2 - 24 * r ^ 3 * S ^ 4 * y * a ^ 2 * σ * M
    + 40 * r ^ 4 * S ^ 4 * y * σ * M ^ 2 + 24 * r ^ 4 * S ^ 4 * x * a * M
    + 8 * r ^ 3 * S ^ 4 * x * a * M ^ 2 - 2 * S ^ 3 * y * z ^ 2 * a ^ 2 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * x * a * σ ^ 2 * M + 2 * r * S ^ 3 * x * a * σ ^ 2 * M ^ 2
    + 4 * r * S ^ 3 * y * a ^ 2 * σ * M - 6 * r ^ 2 * S ^ 3 * y * σ * M ^ 2
    - 8 * r ^ 2 * S ^ 3 * x * a * M - 2 * r * S ^ 3 * x * a * M ^ 2 - S ^ 2 * x * a * σ ^ 2 * M
    + S ^ 2 * x * a * M) * hS + (-32 * r ^ 6 * S ^ 6 * x * a * M ^ 3
    + 16 * r ^ 5 * S ^ 5 * x * a * M ^ 2 + 40 * r ^ 4 * S ^ 5 * x * a * M ^ 3
    - 4 * r ^ 4 * S ^ 4 * x * a * M - 16 * r ^ 3 * S ^ 4 * x * a * M ^ 2
    - 12 * r ^ 2 * S ^ 4 * x * a * M ^ 3 + 5 * r ^ 2 * S ^ 3 * x * a * M
    + 2 * r * S ^ 3 * x * a * M ^ 2 - S ^ 2 * x * a * M) * hσ

theorem ric_03 (_hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 0 3 = 0 := by
  vac_unfold [g000, g001, g002, g003, g013, g023, g033, g100, g101, g102, g103, g113, g123, g133, g200,
    g201, g202, g203, g213, g223, g233, g300, g301, g302, g303, g313, g323, g333]
  linear_combination
    (32 * r ^ 6 * S ^ 6 * z ^ 3 * a ^ 2 * σ * M ^ 2 - 32 * r ^ 7 * S ^ 6 * y ^ 2 * z * σ * M ^ 3
    - 32 * r ^ 7 * S ^ 6 * z ^ 3 * σ * M ^ 3 - 32 * r ^ 5 * S ^ 6 * y ^ 2 * z * a ^ 2 * σ * M ^ 3
    - 32 * r ^ 6 * S ^ 6 * y ^ 2 * z * σ * M ^ 4 - 32 * r ^ 6 * S ^ 6 * z ^ 3 * σ * M ^ 4
    - 32 * r ^ 8 * S ^ 6 * z * σ * M ^ 2 - 64 * r ^ 6 * S ^ 6 * z * a ^ 2 * σ * M ^ 2
    + 64 * r ^ 7 * S ^ 6 * z * σ * M ^ 3 + 32 * r ^ 5 * S ^ 6 * z * a ^ 2 * σ * M ^ 3
    + 32 * r ^ 6 * S ^ 6 * z * σ * M ^ 4 - 32 * r ^ 4 * S ^ 5 * z ^ 3 * a ^ 2 * σ * M ^ 2
    + 24 * r ^ 5 * S ^ 5 * y ^ 2 * z * σ * M ^ 3 + 24 * r ^ 5 * S ^ 5 * z ^ 3 * σ * M ^ 3
    + 24 * r ^ 3 * S ^ 5 * y ^ 2 * z * a ^ 2 * σ * M ^ 3
    + 32 * r ^ 4 * S ^ 5 * y ^ 2 * z * σ * M ^ 4 + 32 * r ^ 4 * S ^ 5 * z ^ 3 * σ * M ^ 4
    + 64 * r ^ 6 * S ^ 5 * z * σ * M ^ 2 + 80 * r ^ 4 * S ^ 5 * z * a ^ 2 * σ * M ^ 2
    - 80 * r ^ 5 * S ^ 5 * z * σ * M ^ 3 - 24 * r ^ 3 * S ^ 5 * z * a ^ 2 * σ * M ^ 3
    - 32 * r ^ 4 * S ^ 5 * z * σ * M ^ 4 + 8 * r ^ 2 * S ^ 4 * z ^ 3 * a ^ 2 * σ * M ^ 2
    - 4 * r ^ 3 * S ^ 4 * y ^ 2 * z * σ * M ^ 3 - 4 * r ^ 3 * S ^ 4 * z ^ 3 * σ * M ^ 3
    - 4 * r * S ^ 4 * y ^ 2 * z * a ^ 2 * σ * M ^ 3 - 8 * r ^ 2 * S ^ 4 * y ^ 2 * z * σ * M ^ 4
    - 8 * r ^ 2 * S ^ 4 * z ^ 3 * σ * M ^ 4 + 8 * r ^ 3 * S ^ 4 * z * a ^ 2 * σ * M
    - 24 * r ^ 4 * S ^ 4 * z * σ * M ^ 2 - 28 * r ^ 2 * S ^ 4 * z * a ^ 2 * σ * M ^ 2
    + 32 * r ^ 3 * S ^ 4 * z * σ * M ^ 3 + 4 * r * S ^ 4 * z * a ^ 2 * σ * M ^ 3
    + 8 * r ^ 2 * S ^ 4 * z * σ * M ^ 4 - 2 * r * S ^ 3 * z * a ^ 2 * σ * M
    - 2 * r ^ 2 * S ^ 3 * z * σ * M ^ 2 + 2 * S ^ 3 * z * a ^ 2 * σ * M ^ 2
    - 4 * r * S ^ 3 * z * σ * M ^ 3) * hn + (16 * r ^ 5 * S ^ 5 * y ^ 2 * z * σ * M ^ 3
    - 16 * r ^ 5 * S ^ 5 * z * σ * M ^ 3 - 12 * r ^ 3 * S ^ 4 * y ^ 2 * z * σ * M ^ 3
    + 8 * r ^ 4 * S ^ 4 * z * σ * M ^ 2 + 12 * r ^ 3 * S ^ 4 * z * σ * M ^ 3
    + 2 * r * S ^ 3 * y ^ 2 * z * σ * M ^ 3 - 2 * r * S ^ 3 * z * σ * M ^ 3) * hS

theorem ric_11 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 1 1 = 0 := by
  vac_unfold [g001, g011, g012, g013, g101, g111, g112, g113, g201, g211, g212, g213, g301, g311, g312,
    g313]
  linear_combination
    (-32 * r ^ 6 * S ^ 6 * y ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * z ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2 - 32 * r ^ 8 * S ^ 6 * y ^ 4 * M ^ 2
    - 64 * r ^ 8 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 2 - 32 * r ^ 8 * S ^ 6 * z ^ 4 * M ^ 2
    + 32 * r ^ 4 * S ^ 6 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    - 128 * r ^ 6 * S ^ 6 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 6 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2 - 64 * r ^ 7 * S ^ 6 * y ^ 4 * M ^ 3
    - 128 * r ^ 7 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 3 - 64 * r ^ 7 * S ^ 6 * z ^ 4 * M ^ 3
    + 64 * r ^ 7 * S ^ 6 * y ^ 2 * σ ^ 2 * M ^ 3 + 64 * r ^ 7 * S ^ 6 * z ^ 2 * σ ^ 2 * M ^ 3
    - 32 * r ^ 6 * S ^ 6 * y ^ 4 * M ^ 4 - 64 * r ^ 6 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 4
    - 32 * r ^ 6 * S ^ 6 * z ^ 4 * M ^ 4 + 32 * r ^ 6 * S ^ 6 * y ^ 2 * σ ^ 2 * M ^ 4
    + 32 * r ^ 6 * S ^ 6 * z ^ 2 * σ ^ 2 * M ^ 4
    + 24 * r ^ 3 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 4 * σ ^ 2 * M
    - 24 * r ^ 3 * S ^ 5 * z ^ 4 * a ^ 4 * σ ^ 2 * M
    + 48 * r ^ 4 * S ^ 5 * y ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    + 48 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 8 * S ^ 6 * y ^ 2 * M ^ 2 + 32 * r ^ 8 * S ^ 6 * z ^ 2 * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * a ^ 2 * σ ^ 2 * M ^ 2 + 64 * r ^ 7 * S ^ 6 * y ^ 2 * M ^ 3
    + 64 * r ^ 7 * S ^ 6 * z ^ 2 * M ^ 3 + 32 * r ^ 6 * S ^ 6 * y ^ 2 * M ^ 4
    + 32 * r ^ 6 * S ^ 6 * z ^ 2 * M ^ 4 + 24 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M
    + 24 * r ^ 5 * S ^ 5 * z ^ 4 * a ^ 2 * M - 24 * r ^ 5 * S ^ 5 * y ^ 2 * a ^ 2 * σ ^ 2 * M
    + 24 * r ^ 5 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    + 24 * r ^ 3 * S ^ 5 * z ^ 2 * a ^ 4 * σ ^ 2 * M + 16 * r ^ 6 * S ^ 5 * y ^ 4 * M ^ 2
    + 32 * r ^ 6 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 2 + 16 * r ^ 6 * S ^ 5 * z ^ 4 * M ^ 2
    + 24 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 24 * r ^ 4 * S ^ 5 * z ^ 4 * a ^ 2 * M ^ 2
    - 16 * r ^ 2 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    + 96 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 16 * r ^ 2 * S ^ 5 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2 + 48 * r ^ 5 * S ^ 5 * y ^ 4 * M ^ 3
    + 96 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 3 + 48 * r ^ 5 * S ^ 5 * z ^ 4 * M ^ 3
    - 64 * r ^ 5 * S ^ 5 * y ^ 2 * σ ^ 2 * M ^ 3 - 64 * r ^ 5 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 3
    + 32 * r ^ 4 * S ^ 5 * y ^ 4 * M ^ 4 + 64 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 4
    + 32 * r ^ 4 * S ^ 5 * z ^ 4 * M ^ 4 - 32 * r ^ 4 * S ^ 5 * y ^ 2 * σ ^ 2 * M ^ 4
    - 32 * r ^ 4 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 4
    - 12 * r * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 4 * σ ^ 2 * M
    - 4 * r * S ^ 4 * z ^ 4 * a ^ 4 * σ ^ 2 * M - 32 * r ^ 8 * S ^ 6 * M ^ 2
    - 18 * r ^ 2 * S ^ 4 * y ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    - 20 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 4 * z ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2 - 64 * r ^ 7 * S ^ 6 * M ^ 3
    - 32 * r ^ 6 * S ^ 6 * M ^ 4 - 24 * r ^ 7 * S ^ 5 * y ^ 2 * M - 24 * r ^ 7 * S ^ 5 * z ^ 2 * M
    - 24 * r ^ 5 * S ^ 5 * z ^ 2 * a ^ 2 * M - 24 * r ^ 5 * S ^ 5 * a ^ 2 * σ ^ 2 * M
    - 56 * r ^ 6 * S ^ 5 * y ^ 2 * M ^ 2 - 56 * r ^ 6 * S ^ 5 * z ^ 2 * M ^ 2
    - 24 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * M ^ 2 - 48 * r ^ 4 * S ^ 5 * a ^ 2 * σ ^ 2 * M ^ 2
    - 64 * r ^ 5 * S ^ 5 * y ^ 2 * M ^ 3 - 64 * r ^ 5 * S ^ 5 * z ^ 2 * M ^ 3
    - 32 * r ^ 4 * S ^ 5 * y ^ 2 * M ^ 4 - 32 * r ^ 4 * S ^ 5 * z ^ 2 * M ^ 4
    - 4 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M - 4 * r ^ 3 * S ^ 4 * z ^ 4 * a ^ 2 * M
    + 24 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * σ ^ 2 * M
    + 8 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M - 12 * r * S ^ 4 * z ^ 2 * a ^ 4 * σ ^ 2 * M
    - 2 * r ^ 4 * S ^ 4 * y ^ 4 * M ^ 2 - 4 * r ^ 4 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 2
    - 2 * r ^ 4 * S ^ 4 * z ^ 4 * M ^ 2 - 8 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    - 8 * r ^ 2 * S ^ 4 * z ^ 4 * a ^ 2 * M ^ 2 + 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    - 8 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 2 * S ^ 4 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 4 * y ^ 4 * M ^ 3
    - 16 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 3 - 8 * r ^ 3 * S ^ 4 * z ^ 4 * M ^ 3
    + 16 * r ^ 3 * S ^ 4 * y ^ 2 * σ ^ 2 * M ^ 3 + 16 * r ^ 3 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 3
    - 8 * r ^ 2 * S ^ 4 * y ^ 4 * M ^ 4 - 16 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 4
    - 8 * r ^ 2 * S ^ 4 * z ^ 4 * M ^ 4 + 8 * r ^ 2 * S ^ 4 * y ^ 2 * σ ^ 2 * M ^ 4
    + 8 * r ^ 2 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 4 + 24 * r ^ 7 * S ^ 5 * M
    + 72 * r ^ 6 * S ^ 5 * M ^ 2 + 80 * r ^ 5 * S ^ 5 * M ^ 3 + 32 * r ^ 4 * S ^ 5 * M ^ 4
    + 8 * r ^ 5 * S ^ 4 * y ^ 2 * M + 8 * r ^ 5 * S ^ 4 * z ^ 2 * M
    + 12 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * M + 24 * r ^ 3 * S ^ 4 * a ^ 2 * σ ^ 2 * M
    + 14 * r ^ 4 * S ^ 4 * y ^ 2 * M ^ 2 + 14 * r ^ 4 * S ^ 4 * z ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * M ^ 2 + 18 * r ^ 2 * S ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    + 16 * r ^ 3 * S ^ 4 * y ^ 2 * M ^ 3 + 16 * r ^ 3 * S ^ 4 * z ^ 2 * M ^ 3
    + 8 * r ^ 2 * S ^ 4 * y ^ 2 * M ^ 4 + 8 * r ^ 2 * S ^ 4 * z ^ 2 * M ^ 4
    - 3 * r * S ^ 3 * y ^ 2 * a ^ 2 * σ ^ 2 * M - r * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    - 24 * r ^ 5 * S ^ 4 * M - 34 * r ^ 4 * S ^ 4 * M ^ 2 - 24 * r ^ 3 * S ^ 4 * M ^ 3
    - 8 * r ^ 2 * S ^ 4 * M ^ 4 + r ^ 3 * S ^ 3 * y ^ 2 * M + r ^ 3 * S ^ 3 * z ^ 2 * M
    - 3 * r * S ^ 3 * a ^ 2 * σ ^ 2 * M + 4 * r ^ 2 * S ^ 3 * y ^ 2 * M ^ 2
    + 4 * r ^ 2 * S ^ 3 * z ^ 2 * M ^ 2 + 3 * r ^ 3 * S ^ 3 * M) * hn
    + (64 * r ^ 5 * S ^ 5 * x * y * z ^ 2 * a * σ * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 96 * r ^ 6 * S ^ 5 * y ^ 2 * σ ^ 2 * M ^ 2 + 96 * r ^ 6 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 24 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    + 24 * r ^ 3 * S ^ 4 * z ^ 4 * a ^ 2 * σ ^ 2 * M - 64 * r ^ 6 * S ^ 5 * y ^ 2 * M ^ 2
    - 32 * r ^ 6 * S ^ 5 * z ^ 2 * M ^ 2 - 32 * r ^ 4 * S ^ 5 * y ^ 2 * a ^ 2 * M ^ 2
    - 16 * r ^ 3 * S ^ 4 * x * y * z ^ 2 * a * σ * M ^ 2 - 160 * r ^ 6 * S ^ 5 * σ ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * a ^ 2 * σ ^ 2 * M ^ 2 - 24 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M
    - 48 * r ^ 5 * S ^ 4 * y ^ 2 * σ ^ 2 * M - 48 * r ^ 5 * S ^ 4 * z ^ 2 * σ ^ 2 * M
    - 24 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * σ ^ 2 * M
    - 48 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    + 16 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    - 80 * r ^ 4 * S ^ 4 * y ^ 2 * σ ^ 2 * M ^ 2 - 80 * r ^ 4 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 2
    - 16 * r ^ 2 * S ^ 4 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 16 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 48 * r ^ 4 * S ^ 4 * x * y * a * σ * M
    + 4 * r * S ^ 3 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    + 4 * r * S ^ 3 * z ^ 4 * a ^ 2 * σ ^ 2 * M + 128 * r ^ 6 * S ^ 5 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * a ^ 2 * M ^ 2 + 24 * r ^ 5 * S ^ 4 * y ^ 2 * M
    + 48 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * M + 24 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * M
    + 96 * r ^ 5 * S ^ 4 * σ ^ 2 * M + 24 * r ^ 3 * S ^ 4 * a ^ 2 * σ ^ 2 * M
    + 40 * r ^ 4 * S ^ 4 * y ^ 2 * M ^ 2 + 8 * r ^ 4 * S ^ 4 * z ^ 2 * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * y ^ 2 * a ^ 2 * M ^ 2 + 176 * r ^ 4 * S ^ 4 * σ ^ 2 * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2 + 4 * r * S ^ 3 * y ^ 2 * z ^ 2 * a ^ 2 * M
    + 12 * r ^ 3 * S ^ 3 * y ^ 2 * σ ^ 2 * M + 12 * r ^ 3 * S ^ 3 * z ^ 2 * σ ^ 2 * M
    + 12 * r * S ^ 3 * y ^ 2 * a ^ 2 * σ ^ 2 * M + 8 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    - 2 * S ^ 3 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2 + 6 * r ^ 2 * S ^ 3 * y ^ 2 * σ ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 3 * z ^ 2 * σ ^ 2 * M ^ 2 + 2 * S ^ 3 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 2 * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 72 * r ^ 5 * S ^ 4 * M
    - 48 * r ^ 3 * S ^ 4 * a ^ 2 * M + 8 * r ^ 2 * S ^ 3 * x * y * a * σ * M
    - 136 * r ^ 4 * S ^ 4 * M ^ 2 - 16 * r ^ 2 * S ^ 4 * a ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 3 * y ^ 2 * M - 16 * r * S ^ 3 * y ^ 2 * a ^ 2 * M
    - 4 * r * S ^ 3 * z ^ 2 * a ^ 2 * M - 72 * r ^ 3 * S ^ 3 * σ ^ 2 * M
    - 12 * r * S ^ 3 * a ^ 2 * σ ^ 2 * M + 14 * r ^ 2 * S ^ 3 * z ^ 2 * M ^ 2
    - 2 * S ^ 3 * y ^ 2 * a ^ 2 * M ^ 2 - 42 * r ^ 2 * S ^ 3 * σ ^ 2 * M ^ 2
    - 2 * S ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2 + r * S ^ 2 * y ^ 2 * σ ^ 2 * M
    + r * S ^ 2 * z ^ 2 * σ ^ 2 * M + 64 * r ^ 3 * S ^ 3 * M + 16 * r * S ^ 3 * a ^ 2 * M
    + 36 * r ^ 2 * S ^ 3 * M ^ 2 + 2 * S ^ 3 * a ^ 2 * M ^ 2 - r * S ^ 2 * y ^ 2 * M
    + 10 * r * S ^ 2 * σ ^ 2 * M - 2 * S ^ 2 * z ^ 2 * M ^ 2 + 2 * S ^ 2 * σ ^ 2 * M ^ 2
    - 11 * r * S ^ 2 * M - 2 * S ^ 2 * M ^ 2) * hS + (-96 * r ^ 8 * S ^ 6 * y ^ 2 * M ^ 2
    - 96 * r ^ 8 * S ^ 6 * z ^ 2 * M ^ 2 - 96 * r ^ 6 * S ^ 6 * y ^ 2 * a ^ 2 * M ^ 2
    - 64 * r ^ 7 * S ^ 6 * y ^ 2 * M ^ 3 - 64 * r ^ 7 * S ^ 6 * z ^ 2 * M ^ 3
    - 32 * r ^ 6 * S ^ 6 * y ^ 2 * M ^ 4 - 32 * r ^ 6 * S ^ 6 * z ^ 2 * M ^ 4
    + 160 * r ^ 8 * S ^ 6 * M ^ 2 + 64 * r ^ 6 * S ^ 6 * a ^ 2 * M ^ 2
    + 64 * r ^ 7 * S ^ 6 * M ^ 3 + 32 * r ^ 6 * S ^ 6 * M ^ 4 + 48 * r ^ 7 * S ^ 5 * y ^ 2 * M
    + 48 * r ^ 7 * S ^ 5 * z ^ 2 * M + 48 * r ^ 5 * S ^ 5 * y ^ 2 * a ^ 2 * M
    + 176 * r ^ 6 * S ^ 5 * y ^ 2 * M ^ 2 + 176 * r ^ 6 * S ^ 5 * z ^ 2 * M ^ 2
    + 144 * r ^ 4 * S ^ 5 * y ^ 2 * a ^ 2 * M ^ 2 + 80 * r ^ 5 * S ^ 5 * y ^ 2 * M ^ 3
    + 80 * r ^ 5 * S ^ 5 * z ^ 2 * M ^ 3 + 32 * r ^ 4 * S ^ 5 * y ^ 2 * M ^ 4
    + 32 * r ^ 4 * S ^ 5 * z ^ 2 * M ^ 4 - 96 * r ^ 7 * S ^ 5 * M - 48 * r ^ 5 * S ^ 5 * a ^ 2 * M
    - 336 * r ^ 6 * S ^ 5 * M ^ 2 - 96 * r ^ 4 * S ^ 5 * a ^ 2 * M ^ 2
    - 80 * r ^ 5 * S ^ 5 * M ^ 3 - 32 * r ^ 4 * S ^ 5 * M ^ 4 - 60 * r ^ 5 * S ^ 4 * y ^ 2 * M
    - 60 * r ^ 5 * S ^ 4 * z ^ 2 * M - 60 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * M
    - 86 * r ^ 4 * S ^ 4 * y ^ 2 * M ^ 2 - 86 * r ^ 4 * S ^ 4 * z ^ 2 * M ^ 2
    - 54 * r ^ 2 * S ^ 4 * y ^ 2 * a ^ 2 * M ^ 2 - 24 * r ^ 3 * S ^ 4 * y ^ 2 * M ^ 3
    - 24 * r ^ 3 * S ^ 4 * z ^ 2 * M ^ 3 - 8 * r ^ 2 * S ^ 4 * y ^ 2 * M ^ 4
    - 8 * r ^ 2 * S ^ 4 * z ^ 2 * M ^ 4 + 168 * r ^ 5 * S ^ 4 * M + 60 * r ^ 3 * S ^ 4 * a ^ 2 * M
    + 218 * r ^ 4 * S ^ 4 * M ^ 2 + 36 * r ^ 2 * S ^ 4 * a ^ 2 * M ^ 2
    + 24 * r ^ 3 * S ^ 4 * M ^ 3 + 8 * r ^ 2 * S ^ 4 * M ^ 4 + 11 * r ^ 3 * S ^ 3 * y ^ 2 * M
    + 11 * r ^ 3 * S ^ 3 * z ^ 2 * M + 15 * r * S ^ 3 * y ^ 2 * a ^ 2 * M
    + 6 * r ^ 2 * S ^ 3 * y ^ 2 * M ^ 2 + 6 * r ^ 2 * S ^ 3 * z ^ 2 * M ^ 2
    + 2 * S ^ 3 * y ^ 2 * a ^ 2 * M ^ 2 - 82 * r ^ 3 * S ^ 3 * M - 15 * r * S ^ 3 * a ^ 2 * M
    - 44 * r ^ 2 * S ^ 3 * M ^ 2 - 2 * S ^ 3 * a ^ 2 * M ^ 2 + r * S ^ 2 * y ^ 2 * M
    + r * S ^ 2 * z ^ 2 * M + 10 * r * S ^ 2 * M + 2 * S ^ 2 * M ^ 2) * hσ

theorem ric_12 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 1 2 = 0 := by
  vac_unfold [g001, g002, g011, g012, g013, g022, g023, g101, g102, g111, g112, g113, g122, g123, g201,
    g202, g211, g212, g213, g222, g223, g301, g302, g311, g312, g313, g322, g323]
  linear_combination
    (-32 * r ^ 7 * S ^ 6 * y ^ 2 * z ^ 2 * a * σ * M ^ 2
    - 32 * r ^ 7 * S ^ 6 * z ^ 4 * a * σ * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * y ^ 2 * z ^ 2 * a * σ * M ^ 3
    - 32 * r ^ 6 * S ^ 6 * z ^ 4 * a * σ * M ^ 3 + 32 * r ^ 7 * S ^ 6 * y ^ 2 * a * σ * M ^ 2
    + 64 * r ^ 7 * S ^ 6 * z ^ 2 * a * σ * M ^ 2 + 32 * r ^ 6 * S ^ 6 * y ^ 2 * a * σ * M ^ 3
    + 64 * r ^ 6 * S ^ 6 * z ^ 2 * a * σ * M ^ 3 + 24 * r ^ 4 * S ^ 5 * z ^ 4 * a ^ 3 * σ * M
    + 16 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * a * σ * M ^ 2
    + 16 * r ^ 5 * S ^ 5 * z ^ 4 * a * σ * M ^ 2
    - 24 * r ^ 3 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 3 * σ * M ^ 2
    + 24 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a * σ * M ^ 3
    + 24 * r ^ 4 * S ^ 5 * z ^ 4 * a * σ * M ^ 3 - 32 * r ^ 7 * S ^ 6 * a * σ * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * a * σ * M ^ 3 - 24 * r ^ 6 * S ^ 5 * z ^ 2 * a * σ * M
    - 24 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 3 * σ * M - 24 * r ^ 5 * S ^ 5 * y ^ 2 * a * σ * M ^ 2
    - 48 * r ^ 5 * S ^ 5 * z ^ 2 * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 5 * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 40 * r ^ 4 * S ^ 5 * y ^ 2 * a * σ * M ^ 3 - 64 * r ^ 4 * S ^ 5 * z ^ 2 * a * σ * M ^ 3
    - 8 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 3 * σ * M
    - 4 * r ^ 2 * S ^ 4 * z ^ 4 * a ^ 3 * σ * M
    - 2 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a * σ * M ^ 2
    - 2 * r ^ 3 * S ^ 4 * z ^ 4 * a * σ * M ^ 2
    + 8 * r * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 3 * σ * M ^ 2
    - 4 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a * σ * M ^ 3
    - 4 * r ^ 2 * S ^ 4 * z ^ 4 * a * σ * M ^ 3 + 24 * r ^ 6 * S ^ 5 * a * σ * M
    + 40 * r ^ 5 * S ^ 5 * a * σ * M ^ 2 + 40 * r ^ 4 * S ^ 5 * a * σ * M ^ 3
    - 8 * r ^ 4 * S ^ 4 * y ^ 2 * a * σ * M + 16 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 3 * σ * M
    - 2 * r ^ 3 * S ^ 4 * y ^ 2 * a * σ * M ^ 2 + 8 * r ^ 3 * S ^ 4 * z ^ 2 * a * σ * M ^ 2
    - 2 * r * S ^ 4 * z ^ 2 * a ^ 3 * σ * M ^ 2 + 12 * r ^ 2 * S ^ 4 * y ^ 2 * a * σ * M ^ 3
    + 16 * r ^ 2 * S ^ 4 * z ^ 2 * a * σ * M ^ 3 - 20 * r ^ 4 * S ^ 4 * a * σ * M
    - 12 * r ^ 3 * S ^ 4 * a * σ * M ^ 2 - 12 * r ^ 2 * S ^ 4 * a * σ * M ^ 3
    + 8 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ * M + 3 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ * M
    - S ^ 3 * z ^ 2 * a ^ 3 * σ * M + 2 * r * S ^ 3 * y ^ 2 * a * σ * M ^ 2
    + 2 * r * S ^ 3 * z ^ 2 * a * σ * M ^ 2) * hn
    + (32 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * a * σ * M ^ 2
    - 96 * r ^ 6 * S ^ 5 * x * y * σ ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * x * y * a ^ 2 * σ ^ 2 * M ^ 2
    - 24 * r ^ 3 * S ^ 4 * x * y * z ^ 2 * a ^ 2 * σ ^ 2 * M + 64 * r ^ 6 * S ^ 5 * x * y * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * x * y * a ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a * σ * M ^ 2
    + 24 * r ^ 3 * S ^ 4 * x * y * z ^ 2 * a ^ 2 * M + 48 * r ^ 5 * S ^ 4 * x * y * σ ^ 2 * M
    + 24 * r ^ 3 * S ^ 4 * x * y * a ^ 2 * σ ^ 2 * M + 80 * r ^ 4 * S ^ 4 * x * y * σ ^ 2 * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * x * y * a ^ 2 * σ ^ 2 * M ^ 2 - 48 * r ^ 4 * S ^ 4 * y ^ 2 * a * σ * M
    - 24 * r ^ 4 * S ^ 4 * z ^ 2 * a * σ * M - 4 * r * S ^ 3 * x * y * z ^ 2 * a ^ 2 * σ ^ 2 * M
    - 8 * r ^ 3 * S ^ 4 * z ^ 2 * a * σ * M ^ 2 - 24 * r ^ 5 * S ^ 4 * x * y * M
    - 48 * r ^ 3 * S ^ 4 * x * y * a ^ 2 * M - 40 * r ^ 4 * S ^ 4 * x * y * M ^ 2
    - 16 * r ^ 2 * S ^ 4 * x * y * a ^ 2 * M ^ 2 - 4 * r * S ^ 3 * x * y * z ^ 2 * a ^ 2 * M
    + 24 * r ^ 4 * S ^ 4 * a * σ * M - 12 * r ^ 3 * S ^ 3 * x * y * σ ^ 2 * M
    - 12 * r * S ^ 3 * x * y * a ^ 2 * σ ^ 2 * M - 6 * r ^ 2 * S ^ 3 * x * y * σ ^ 2 * M ^ 2
    - 2 * S ^ 3 * x * y * a ^ 2 * σ ^ 2 * M ^ 2 + 8 * r ^ 2 * S ^ 3 * y ^ 2 * a * σ * M
    + 4 * r ^ 2 * S ^ 3 * z ^ 2 * a * σ * M + 2 * r * S ^ 3 * z ^ 2 * a * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * x * y * M + 16 * r * S ^ 3 * x * y * a ^ 2 * M
    + 2 * S ^ 3 * x * y * a ^ 2 * M ^ 2 - 4 * r ^ 2 * S ^ 3 * a * σ * M
    - r * S ^ 2 * x * y * σ ^ 2 * M + r * S ^ 2 * x * y * M) * hS
    + (96 * r ^ 8 * S ^ 6 * x * y * M ^ 2 + 96 * r ^ 6 * S ^ 6 * x * y * a ^ 2 * M ^ 2
    + 64 * r ^ 7 * S ^ 6 * x * y * M ^ 3 + 32 * r ^ 6 * S ^ 6 * x * y * M ^ 4
    - 48 * r ^ 7 * S ^ 5 * x * y * M - 48 * r ^ 5 * S ^ 5 * x * y * a ^ 2 * M
    - 176 * r ^ 6 * S ^ 5 * x * y * M ^ 2 - 144 * r ^ 4 * S ^ 5 * x * y * a ^ 2 * M ^ 2
    - 80 * r ^ 5 * S ^ 5 * x * y * M ^ 3 - 32 * r ^ 4 * S ^ 5 * x * y * M ^ 4
    + 60 * r ^ 5 * S ^ 4 * x * y * M + 60 * r ^ 3 * S ^ 4 * x * y * a ^ 2 * M
    + 86 * r ^ 4 * S ^ 4 * x * y * M ^ 2 + 54 * r ^ 2 * S ^ 4 * x * y * a ^ 2 * M ^ 2
    + 24 * r ^ 3 * S ^ 4 * x * y * M ^ 3 + 8 * r ^ 2 * S ^ 4 * x * y * M ^ 4
    - 11 * r ^ 3 * S ^ 3 * x * y * M - 15 * r * S ^ 3 * x * y * a ^ 2 * M
    - 6 * r ^ 2 * S ^ 3 * x * y * M ^ 2 - 2 * S ^ 3 * x * y * a ^ 2 * M ^ 2
    - r * S ^ 2 * x * y * M) * hσ

theorem ric_13 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 1 3 = 0 := by
  vac_unfold [g001, g003, g011, g012, g013, g023, g033, g101, g103, g111, g112, g113, g123, g133, g201,
    g203, g211, g212, g213, g223, g233, g301, g303, g311, g312, g313, g323, g333]
  linear_combination
    (32 * r ^ 7 * S ^ 6 * y ^ 3 * z * a * σ * M ^ 2
    + 32 * r ^ 7 * S ^ 6 * y * z ^ 3 * a * σ * M ^ 2
    + 32 * r ^ 5 * S ^ 6 * y ^ 3 * z * a ^ 3 * σ * M ^ 2
    - 32 * r ^ 5 * S ^ 6 * y * z ^ 3 * a ^ 3 * σ * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * y ^ 3 * z * a * σ * M ^ 3
    + 32 * r ^ 6 * S ^ 6 * y * z ^ 3 * a * σ * M ^ 3 - 96 * r ^ 7 * S ^ 6 * y * z * a * σ * M ^ 2
    - 32 * r ^ 5 * S ^ 6 * y * z * a ^ 3 * σ * M ^ 2 - 32 * r ^ 6 * S ^ 6 * y * z * a * σ * M ^ 3
    - 24 * r ^ 4 * S ^ 5 * y * z ^ 3 * a ^ 3 * σ * M
    - 24 * r ^ 2 * S ^ 5 * y * z ^ 3 * a ^ 5 * σ * M
    - 16 * r ^ 5 * S ^ 5 * y ^ 3 * z * a * σ * M ^ 2
    - 16 * r ^ 5 * S ^ 5 * y * z ^ 3 * a * σ * M ^ 2
    - 32 * r ^ 3 * S ^ 5 * y ^ 3 * z * a ^ 3 * σ * M ^ 2
    - 24 * r ^ 3 * S ^ 5 * y * z ^ 3 * a ^ 3 * σ * M ^ 2
    - 24 * r ^ 4 * S ^ 5 * y ^ 3 * z * a * σ * M ^ 3
    - 24 * r ^ 4 * S ^ 5 * y * z ^ 3 * a * σ * M ^ 3 + 24 * r ^ 6 * S ^ 5 * y * z * a * σ * M
    + 24 * r ^ 4 * S ^ 5 * y * z * a ^ 3 * σ * M + 120 * r ^ 5 * S ^ 5 * y * z * a * σ * M ^ 2
    + 32 * r ^ 3 * S ^ 5 * y * z * a ^ 3 * σ * M ^ 2 + 24 * r ^ 4 * S ^ 5 * y * z * a * σ * M ^ 3
    - 4 * r ^ 2 * S ^ 4 * y * z ^ 3 * a ^ 3 * σ * M + 4 * S ^ 4 * y * z ^ 3 * a ^ 5 * σ * M
    + 2 * r ^ 3 * S ^ 4 * y ^ 3 * z * a * σ * M ^ 2
    + 2 * r ^ 3 * S ^ 4 * y * z ^ 3 * a * σ * M ^ 2
    + 6 * r * S ^ 4 * y ^ 3 * z * a ^ 3 * σ * M ^ 2
    + 10 * r * S ^ 4 * y * z ^ 3 * a ^ 3 * σ * M ^ 2
    + 4 * r ^ 2 * S ^ 4 * y ^ 3 * z * a * σ * M ^ 3
    + 4 * r ^ 2 * S ^ 4 * y * z ^ 3 * a * σ * M ^ 3 - 8 * r ^ 4 * S ^ 4 * y * z * a * σ * M
    - 8 * r ^ 2 * S ^ 4 * y * z * a ^ 3 * σ * M - 46 * r ^ 3 * S ^ 4 * y * z * a * σ * M ^ 2
    - 6 * r * S ^ 4 * y * z * a ^ 3 * σ * M ^ 2 - 4 * r ^ 2 * S ^ 4 * y * z * a * σ * M ^ 3
    + 5 * r ^ 2 * S ^ 3 * y * z * a * σ * M - S ^ 3 * y * z * a ^ 3 * σ * M
    + 4 * r * S ^ 3 * y * z * a * σ * M ^ 2) * hn
    + (-16 * r ^ 5 * S ^ 5 * y ^ 3 * z * a * σ * M ^ 2
    + 32 * r ^ 5 * S ^ 5 * y * z ^ 3 * a * σ * M ^ 2 + 16 * r ^ 6 * S ^ 5 * x * y ^ 2 * z * M ^ 2
    - 96 * r ^ 6 * S ^ 5 * x * z * σ ^ 2 * M ^ 2 + 16 * r ^ 5 * S ^ 5 * x * y ^ 2 * z * M ^ 3
    - 32 * r ^ 5 * S ^ 5 * x * z * σ ^ 2 * M ^ 3
    - 24 * r ^ 3 * S ^ 4 * x * z ^ 3 * a ^ 2 * σ ^ 2 * M
    + 16 * r ^ 5 * S ^ 5 * y * z * a * σ * M ^ 2 + 24 * r ^ 2 * S ^ 4 * y * z ^ 3 * a ^ 3 * σ * M
    + 48 * r ^ 6 * S ^ 5 * x * z * M ^ 2 + 16 * r ^ 3 * S ^ 4 * y ^ 3 * z * a * σ * M ^ 2
    + 16 * r ^ 5 * S ^ 5 * x * z * M ^ 3 + 48 * r ^ 5 * S ^ 4 * x * z * σ ^ 2 * M
    + 24 * r ^ 3 * S ^ 4 * x * z * a ^ 2 * σ ^ 2 * M - 8 * r ^ 4 * S ^ 4 * x * y ^ 2 * z * M ^ 2
    + 80 * r ^ 4 * S ^ 4 * x * z * σ ^ 2 * M ^ 2 - 12 * r ^ 3 * S ^ 4 * x * y ^ 2 * z * M ^ 3
    + 24 * r ^ 3 * S ^ 4 * x * z * σ ^ 2 * M ^ 3 - 48 * r ^ 4 * S ^ 4 * y * z * a * σ * M
    - 4 * r * S ^ 3 * x * z ^ 3 * a ^ 2 * σ ^ 2 * M - 16 * r ^ 3 * S ^ 4 * y * z * a * σ * M ^ 2
    - 24 * r ^ 3 * S ^ 4 * x * z * a ^ 2 * M - 4 * S ^ 3 * y * z ^ 3 * a ^ 3 * σ * M
    - 16 * r ^ 4 * S ^ 4 * x * z * M ^ 2 - 3 * r * S ^ 3 * y ^ 3 * z * a * σ * M ^ 2
    - 2 * r * S ^ 3 * y * z ^ 3 * a * σ * M ^ 2 - 12 * r ^ 3 * S ^ 4 * x * z * M ^ 3
    - 12 * r ^ 3 * S ^ 3 * x * z * σ ^ 2 * M - 4 * r * S ^ 3 * x * z * a ^ 2 * σ ^ 2 * M
    + r ^ 2 * S ^ 3 * x * y ^ 2 * z * M ^ 2 - 6 * r ^ 2 * S ^ 3 * x * z * σ ^ 2 * M ^ 2
    + 2 * r * S ^ 3 * x * y ^ 2 * z * M ^ 3 - 4 * r * S ^ 3 * x * z * σ ^ 2 * M ^ 3
    + 12 * r ^ 2 * S ^ 3 * y * z * a * σ * M + 3 * r * S ^ 3 * y * z * a * σ * M ^ 2
    + 4 * r * S ^ 3 * x * z * a ^ 2 * M - 13 * r ^ 2 * S ^ 3 * x * z * M ^ 2
    + 2 * r * S ^ 3 * x * z * M ^ 3 - r * S ^ 2 * x * z * σ ^ 2 * M + S ^ 2 * y * z * a * σ * M
    + 2 * S ^ 2 * x * z * M ^ 2) * hS + (96 * r ^ 8 * S ^ 6 * x * z * M ^ 2
    + 96 * r ^ 6 * S ^ 6 * x * z * a ^ 2 * M ^ 2 + 64 * r ^ 7 * S ^ 6 * x * z * M ^ 3
    + 32 * r ^ 5 * S ^ 6 * x * z * a ^ 2 * M ^ 3 + 32 * r ^ 6 * S ^ 6 * x * z * M ^ 4
    - 48 * r ^ 7 * S ^ 5 * x * z * M - 48 * r ^ 5 * S ^ 5 * x * z * a ^ 2 * M
    - 176 * r ^ 6 * S ^ 5 * x * z * M ^ 2 - 112 * r ^ 4 * S ^ 5 * x * z * a ^ 2 * M ^ 2
    - 80 * r ^ 5 * S ^ 5 * x * z * M ^ 3 - 24 * r ^ 3 * S ^ 5 * x * z * a ^ 2 * M ^ 3
    - 32 * r ^ 4 * S ^ 5 * x * z * M ^ 4 + 60 * r ^ 5 * S ^ 4 * x * z * M
    + 40 * r ^ 3 * S ^ 4 * x * z * a ^ 2 * M + 86 * r ^ 4 * S ^ 4 * x * z * M ^ 2
    + 34 * r ^ 2 * S ^ 4 * x * z * a ^ 2 * M ^ 2 + 24 * r ^ 3 * S ^ 4 * x * z * M ^ 3
    + 4 * r * S ^ 4 * x * z * a ^ 2 * M ^ 3 + 8 * r ^ 2 * S ^ 4 * x * z * M ^ 4
    - 11 * r ^ 3 * S ^ 3 * x * z * M - 4 * r * S ^ 3 * x * z * a ^ 2 * M
    - 6 * r ^ 2 * S ^ 3 * x * z * M ^ 2 - 2 * S ^ 3 * x * z * a ^ 2 * M ^ 2
    - r * S ^ 2 * x * z * M) * hσ

theorem ric_22 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 2 2 = 0 := by
  vac_unfold [g002, g012, g022, g023, g102, g112, g122, g123, g202, g212, g222, g223, g302, g312, g322,
    g323]
  linear_combination
    (-32 * r ^ 6 * S ^ 6 * y ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * z ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2 - 32 * r ^ 8 * S ^ 6 * y ^ 4 * M ^ 2
    - 32 * r ^ 8 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 6 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 64 * r ^ 7 * S ^ 6 * y ^ 4 * M ^ 3
    - 64 * r ^ 7 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 3 + 64 * r ^ 7 * S ^ 6 * y ^ 2 * σ ^ 2 * M ^ 3
    - 32 * r ^ 6 * S ^ 6 * y ^ 4 * M ^ 4 - 32 * r ^ 6 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 4
    + 32 * r ^ 6 * S ^ 6 * y ^ 2 * σ ^ 2 * M ^ 4
    - 24 * r ^ 3 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 4 * σ ^ 2 * M
    + 48 * r ^ 4 * S ^ 5 * y ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    + 64 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 16 * r ^ 4 * S ^ 5 * z ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * z ^ 2 * a ^ 2 * M ^ 2 - 32 * r ^ 6 * S ^ 6 * a ^ 2 * σ ^ 2 * M ^ 2
    - 24 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M
    + 24 * r ^ 5 * S ^ 5 * y ^ 2 * a ^ 2 * σ ^ 2 * M + 16 * r ^ 6 * S ^ 5 * y ^ 4 * M ^ 2
    + 16 * r ^ 6 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 2
    - 24 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    - 16 * r ^ 2 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    - 48 * r ^ 4 * S ^ 5 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 + 48 * r ^ 5 * S ^ 5 * y ^ 4 * M ^ 3
    + 48 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 3 - 64 * r ^ 5 * S ^ 5 * y ^ 2 * σ ^ 2 * M ^ 3
    + 32 * r ^ 4 * S ^ 5 * y ^ 4 * M ^ 4 + 32 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 4
    - 32 * r ^ 4 * S ^ 5 * y ^ 2 * σ ^ 2 * M ^ 4
    + 12 * r * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 4 * σ ^ 2 * M
    - 18 * r ^ 2 * S ^ 4 * y ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    - 14 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 4 * z ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2 + 24 * r ^ 7 * S ^ 5 * y ^ 2 * M
    + 40 * r ^ 6 * S ^ 5 * y ^ 2 * M ^ 2 - 32 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * M ^ 2
    + 48 * r ^ 4 * S ^ 5 * a ^ 2 * σ ^ 2 * M ^ 2 + 16 * r ^ 5 * S ^ 5 * y ^ 2 * M ^ 3
    + 4 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M
    - 24 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * σ ^ 2 * M
    - 8 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M - 2 * r ^ 4 * S ^ 4 * y ^ 4 * M ^ 2
    - 2 * r ^ 4 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    + 18 * r ^ 2 * S ^ 4 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 4 * y ^ 4 * M ^ 3
    - 8 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 3 + 16 * r ^ 3 * S ^ 4 * y ^ 2 * σ ^ 2 * M ^ 3
    - 8 * r ^ 2 * S ^ 4 * y ^ 4 * M ^ 4 - 8 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 4
    + 8 * r ^ 2 * S ^ 4 * y ^ 2 * σ ^ 2 * M ^ 4 - 8 * r ^ 5 * S ^ 4 * y ^ 2 * M
    + 8 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * M - 12 * r ^ 4 * S ^ 4 * y ^ 2 * M ^ 2
    + 6 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * M ^ 2 - 18 * r ^ 2 * S ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    - 8 * r ^ 3 * S ^ 4 * y ^ 2 * M ^ 3 + 3 * r * S ^ 3 * y ^ 2 * a ^ 2 * σ ^ 2 * M
    + 2 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M - 8 * r ^ 5 * S ^ 4 * M
    - r ^ 3 * S ^ 3 * y ^ 2 * M - 4 * r ^ 2 * S ^ 3 * y ^ 2 * M ^ 2 + 2 * r ^ 3 * S ^ 3 * M) * hn
    + (-32 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    - 96 * r ^ 6 * S ^ 5 * y ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 24 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M + 64 * r ^ 6 * S ^ 5 * y ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * y ^ 2 * a ^ 2 * M ^ 2 + 32 * r ^ 6 * S ^ 5 * σ ^ 2 * M ^ 2
    + 24 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M + 48 * r ^ 5 * S ^ 4 * y ^ 2 * σ ^ 2 * M
    + 24 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * σ ^ 2 * M
    + 16 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 80 * r ^ 4 * S ^ 4 * y ^ 2 * σ ^ 2 * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 + 48 * r ^ 4 * S ^ 4 * x * y * a * σ * M
    - 4 * r * S ^ 3 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M - 32 * r ^ 6 * S ^ 5 * M ^ 2
    - 24 * r ^ 5 * S ^ 4 * y ^ 2 * M - 48 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * M
    - 40 * r ^ 4 * S ^ 4 * y ^ 2 * M ^ 2 - 16 * r ^ 2 * S ^ 4 * y ^ 2 * a ^ 2 * M ^ 2
    - 48 * r ^ 4 * S ^ 4 * σ ^ 2 * M ^ 2 - 4 * r * S ^ 3 * y ^ 2 * z ^ 2 * a ^ 2 * M
    - 12 * r ^ 3 * S ^ 3 * y ^ 2 * σ ^ 2 * M - 12 * r * S ^ 3 * y ^ 2 * a ^ 2 * σ ^ 2 * M
    - 2 * S ^ 3 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2 - 6 * r ^ 2 * S ^ 3 * y ^ 2 * σ ^ 2 * M ^ 2
    - 2 * S ^ 3 * y ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 - 8 * r ^ 2 * S ^ 3 * x * y * a * σ * M
    + 48 * r ^ 4 * S ^ 4 * M ^ 2 + 8 * r ^ 3 * S ^ 3 * y ^ 2 * M
    + 16 * r * S ^ 3 * y ^ 2 * a ^ 2 * M + 2 * S ^ 3 * y ^ 2 * a ^ 2 * M ^ 2
    + 18 * r ^ 2 * S ^ 3 * σ ^ 2 * M ^ 2 - r * S ^ 2 * y ^ 2 * σ ^ 2 * M - 8 * r ^ 3 * S ^ 3 * M
    - 18 * r ^ 2 * S ^ 3 * M ^ 2 + r * S ^ 2 * y ^ 2 * M - 4 * r * S ^ 2 * σ ^ 2 * M
    + 4 * r * S ^ 2 * M) * hS + (96 * r ^ 8 * S ^ 6 * y ^ 2 * M ^ 2
    + 96 * r ^ 6 * S ^ 6 * y ^ 2 * a ^ 2 * M ^ 2 + 64 * r ^ 7 * S ^ 6 * y ^ 2 * M ^ 3
    + 32 * r ^ 6 * S ^ 6 * y ^ 2 * M ^ 4 - 32 * r ^ 8 * S ^ 6 * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * a ^ 2 * M ^ 2 - 48 * r ^ 7 * S ^ 5 * y ^ 2 * M
    - 48 * r ^ 5 * S ^ 5 * y ^ 2 * a ^ 2 * M - 176 * r ^ 6 * S ^ 5 * y ^ 2 * M ^ 2
    - 144 * r ^ 4 * S ^ 5 * y ^ 2 * a ^ 2 * M ^ 2 - 80 * r ^ 5 * S ^ 5 * y ^ 2 * M ^ 3
    - 32 * r ^ 4 * S ^ 5 * y ^ 2 * M ^ 4 + 80 * r ^ 6 * S ^ 5 * M ^ 2
    + 48 * r ^ 4 * S ^ 5 * a ^ 2 * M ^ 2 + 60 * r ^ 5 * S ^ 4 * y ^ 2 * M
    + 60 * r ^ 3 * S ^ 4 * y ^ 2 * a ^ 2 * M + 86 * r ^ 4 * S ^ 4 * y ^ 2 * M ^ 2
    + 54 * r ^ 2 * S ^ 4 * y ^ 2 * a ^ 2 * M ^ 2 + 24 * r ^ 3 * S ^ 4 * y ^ 2 * M ^ 3
    + 8 * r ^ 2 * S ^ 4 * y ^ 2 * M ^ 4 - 66 * r ^ 4 * S ^ 4 * M ^ 2
    - 18 * r ^ 2 * S ^ 4 * a ^ 2 * M ^ 2 - 11 * r ^ 3 * S ^ 3 * y ^ 2 * M
    - 15 * r * S ^ 3 * y ^ 2 * a ^ 2 * M - 6 * r ^ 2 * S ^ 3 * y ^ 2 * M ^ 2
    - 2 * S ^ 3 * y ^ 2 * a ^ 2 * M ^ 2 + 4 * r ^ 3 * S ^ 3 * M + 18 * r ^ 2 * S ^ 3 * M ^ 2
    - r * S ^ 2 * y ^ 2 * M - 4 * r * S ^ 2 * M) * hσ

theorem ric_23 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 2 3 = 0 := by
  vac_unfold [g002, g003, g012, g013, g022, g023, g033, g102, g103, g112, g113, g122, g123, g133, g202,
    g203, g212, g213, g222, g223, g233, g302, g303, g312, g313, g322, g323, g333]
  linear_combination
    (32 * r ^ 6 * S ^ 6 * y * z ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 8 * S ^ 6 * y ^ 3 * z * M ^ 2 - 32 * r ^ 8 * S ^ 6 * y * z ^ 3 * M ^ 2
    - 32 * r ^ 6 * S ^ 6 * y ^ 3 * z * a ^ 2 * M ^ 2
    + 32 * r ^ 6 * S ^ 6 * y * z * a ^ 2 * σ ^ 2 * M ^ 2 - 64 * r ^ 7 * S ^ 6 * y ^ 3 * z * M ^ 3
    - 64 * r ^ 7 * S ^ 6 * y * z ^ 3 * M ^ 3 - 32 * r ^ 5 * S ^ 6 * y ^ 3 * z * a ^ 2 * M ^ 3
    + 64 * r ^ 7 * S ^ 6 * y * z * σ ^ 2 * M ^ 3
    + 32 * r ^ 5 * S ^ 6 * y * z * a ^ 2 * σ ^ 2 * M ^ 3 - 32 * r ^ 6 * S ^ 6 * y ^ 3 * z * M ^ 4
    - 32 * r ^ 6 * S ^ 6 * y * z ^ 3 * M ^ 4 + 32 * r ^ 6 * S ^ 6 * y * z * σ ^ 2 * M ^ 4
    + 16 * r ^ 4 * S ^ 5 * y ^ 3 * z * a ^ 2 * σ ^ 2 * M ^ 2
    + 16 * r ^ 4 * S ^ 5 * y * z ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2 + 32 * r ^ 8 * S ^ 6 * y * z * M ^ 2
    - 64 * r ^ 6 * S ^ 6 * y * z * a ^ 2 * M ^ 2 + 32 * r ^ 7 * S ^ 6 * y * z * M ^ 3
    - 24 * r ^ 5 * S ^ 5 * y * z ^ 3 * a ^ 2 * M - 24 * r ^ 3 * S ^ 5 * y * z ^ 3 * a ^ 4 * M
    + 16 * r ^ 6 * S ^ 5 * y ^ 3 * z * M ^ 2 + 16 * r ^ 6 * S ^ 5 * y * z ^ 3 * M ^ 2
    + 16 * r ^ 4 * S ^ 5 * y ^ 3 * z * a ^ 2 * M ^ 2
    - 24 * r ^ 4 * S ^ 5 * y * z ^ 3 * a ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * y * z * a ^ 2 * σ ^ 2 * M ^ 2 + 48 * r ^ 5 * S ^ 5 * y ^ 3 * z * M ^ 3
    + 48 * r ^ 5 * S ^ 5 * y * z ^ 3 * M ^ 3 + 24 * r ^ 3 * S ^ 5 * y ^ 3 * z * a ^ 2 * M ^ 3
    - 64 * r ^ 5 * S ^ 5 * y * z * σ ^ 2 * M ^ 3
    - 24 * r ^ 3 * S ^ 5 * y * z * a ^ 2 * σ ^ 2 * M ^ 3 + 32 * r ^ 4 * S ^ 5 * y ^ 3 * z * M ^ 4
    + 32 * r ^ 4 * S ^ 5 * y * z ^ 3 * M ^ 4 - 32 * r ^ 4 * S ^ 5 * y * z * σ ^ 2 * M ^ 4
    + 8 * r * S ^ 4 * y * z ^ 3 * a ^ 4 * σ ^ 2 * M
    - 12 * r ^ 2 * S ^ 4 * y ^ 3 * z * a ^ 2 * σ ^ 2 * M ^ 2
    - 6 * r ^ 2 * S ^ 4 * y * z ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2 + 24 * r ^ 7 * S ^ 5 * y * z * M
    + 24 * r ^ 5 * S ^ 5 * y * z * a ^ 2 * M - 8 * r ^ 6 * S ^ 5 * y * z * M ^ 2
    + 80 * r ^ 4 * S ^ 5 * y * z * a ^ 2 * M ^ 2 - 40 * r ^ 5 * S ^ 5 * y * z * M ^ 3
    + 4 * r ^ 3 * S ^ 4 * y * z ^ 3 * a ^ 2 * M + 4 * r * S ^ 4 * y * z ^ 3 * a ^ 4 * M
    - 8 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * σ ^ 2 * M - 2 * r ^ 4 * S ^ 4 * y ^ 3 * z * M ^ 2
    - 2 * r ^ 4 * S ^ 4 * y * z ^ 3 * M ^ 2 - 2 * r ^ 2 * S ^ 4 * y ^ 3 * z * a ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 4 * y * z ^ 3 * a ^ 2 * M ^ 2
    + 10 * r ^ 2 * S ^ 4 * y * z * a ^ 2 * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 4 * y ^ 3 * z * M ^ 3
    - 8 * r ^ 3 * S ^ 4 * y * z ^ 3 * M ^ 3 - 4 * r * S ^ 4 * y ^ 3 * z * a ^ 2 * M ^ 3
    + 16 * r ^ 3 * S ^ 4 * y * z * σ ^ 2 * M ^ 3 + 4 * r * S ^ 4 * y * z * a ^ 2 * σ ^ 2 * M ^ 3
    - 8 * r ^ 2 * S ^ 4 * y ^ 3 * z * M ^ 4 - 8 * r ^ 2 * S ^ 4 * y * z ^ 3 * M ^ 4
    + 8 * r ^ 2 * S ^ 4 * y * z * σ ^ 2 * M ^ 4 - 8 * r ^ 5 * S ^ 4 * y * z * M
    + 6 * r ^ 4 * S ^ 4 * y * z * M ^ 2 - 24 * r ^ 2 * S ^ 4 * y * z * a ^ 2 * M ^ 2
    + 20 * r ^ 3 * S ^ 4 * y * z * M ^ 3 - r ^ 3 * S ^ 3 * y * z * M
    - 3 * r * S ^ 3 * y * z * a ^ 2 * M - 6 * r ^ 2 * S ^ 3 * y * z * M ^ 2
    + 2 * S ^ 3 * y * z * a ^ 2 * M ^ 2 - 4 * r * S ^ 3 * y * z * M ^ 3) * hn
    + (16 * r ^ 5 * S ^ 5 * x * y ^ 2 * z * a * σ * M ^ 2 + 16 * r ^ 6 * S ^ 5 * y ^ 3 * z * M ^ 2
    - 96 * r ^ 6 * S ^ 5 * y * z * σ ^ 2 * M ^ 2 + 16 * r ^ 5 * S ^ 5 * y ^ 3 * z * M ^ 3
    - 32 * r ^ 5 * S ^ 5 * y * z * σ ^ 2 * M ^ 3
    - 24 * r ^ 3 * S ^ 4 * y * z ^ 3 * a ^ 2 * σ ^ 2 * M
    - 16 * r ^ 5 * S ^ 5 * x * z * a * σ * M ^ 2 + 80 * r ^ 6 * S ^ 5 * y * z * M ^ 2
    - 16 * r ^ 3 * S ^ 4 * x * y ^ 2 * z * a * σ * M ^ 2 + 16 * r ^ 5 * S ^ 5 * y * z * M ^ 3
    + 24 * r ^ 3 * S ^ 4 * y * z ^ 3 * a ^ 2 * M + 48 * r ^ 5 * S ^ 4 * y * z * σ ^ 2 * M
    + 24 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * σ ^ 2 * M - 8 * r ^ 4 * S ^ 4 * y ^ 3 * z * M ^ 2
    + 80 * r ^ 4 * S ^ 4 * y * z * σ ^ 2 * M ^ 2 - 12 * r ^ 3 * S ^ 4 * y ^ 3 * z * M ^ 3
    + 24 * r ^ 3 * S ^ 4 * y * z * σ ^ 2 * M ^ 3 + 24 * r ^ 4 * S ^ 4 * x * z * a * σ * M
    - 4 * r * S ^ 3 * y * z ^ 3 * a ^ 2 * σ ^ 2 * M + 16 * r ^ 3 * S ^ 4 * x * z * a * σ * M ^ 2
    - 24 * r ^ 5 * S ^ 4 * y * z * M - 24 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * M
    - 64 * r ^ 4 * S ^ 4 * y * z * M ^ 2 + 3 * r * S ^ 3 * x * y ^ 2 * z * a * σ * M ^ 2
    - 12 * r ^ 3 * S ^ 4 * y * z * M ^ 3 - 4 * r * S ^ 3 * y * z ^ 3 * a ^ 2 * M
    - 12 * r ^ 3 * S ^ 3 * y * z * σ ^ 2 * M - 4 * r * S ^ 3 * y * z * a ^ 2 * σ ^ 2 * M
    + r ^ 2 * S ^ 3 * y ^ 3 * z * M ^ 2 - 6 * r ^ 2 * S ^ 3 * y * z * σ ^ 2 * M ^ 2
    + 2 * r * S ^ 3 * y ^ 3 * z * M ^ 3 - 4 * r * S ^ 3 * y * z * σ ^ 2 * M ^ 3
    - 4 * r ^ 2 * S ^ 3 * x * z * a * σ * M - 3 * r * S ^ 3 * x * z * a * σ * M ^ 2
    + 8 * r ^ 3 * S ^ 3 * y * z * M + 4 * r * S ^ 3 * y * z * a ^ 2 * M
    + 5 * r ^ 2 * S ^ 3 * y * z * M ^ 2 + 2 * r * S ^ 3 * y * z * M ^ 3
    - r * S ^ 2 * y * z * σ ^ 2 * M + r * S ^ 2 * y * z * M) * hS
    + (96 * r ^ 8 * S ^ 6 * y * z * M ^ 2 + 96 * r ^ 6 * S ^ 6 * y * z * a ^ 2 * M ^ 2
    + 64 * r ^ 7 * S ^ 6 * y * z * M ^ 3 + 32 * r ^ 5 * S ^ 6 * y * z * a ^ 2 * M ^ 3
    + 32 * r ^ 6 * S ^ 6 * y * z * M ^ 4 - 48 * r ^ 7 * S ^ 5 * y * z * M
    - 48 * r ^ 5 * S ^ 5 * y * z * a ^ 2 * M - 176 * r ^ 6 * S ^ 5 * y * z * M ^ 2
    - 112 * r ^ 4 * S ^ 5 * y * z * a ^ 2 * M ^ 2 - 80 * r ^ 5 * S ^ 5 * y * z * M ^ 3
    - 24 * r ^ 3 * S ^ 5 * y * z * a ^ 2 * M ^ 3 - 32 * r ^ 4 * S ^ 5 * y * z * M ^ 4
    + 60 * r ^ 5 * S ^ 4 * y * z * M + 40 * r ^ 3 * S ^ 4 * y * z * a ^ 2 * M
    + 86 * r ^ 4 * S ^ 4 * y * z * M ^ 2 + 34 * r ^ 2 * S ^ 4 * y * z * a ^ 2 * M ^ 2
    + 24 * r ^ 3 * S ^ 4 * y * z * M ^ 3 + 4 * r * S ^ 4 * y * z * a ^ 2 * M ^ 3
    + 8 * r ^ 2 * S ^ 4 * y * z * M ^ 4 - 11 * r ^ 3 * S ^ 3 * y * z * M
    - 4 * r * S ^ 3 * y * z * a ^ 2 * M - 6 * r ^ 2 * S ^ 3 * y * z * M ^ 2
    - 2 * S ^ 3 * y * z * a ^ 2 * M ^ 2 - r * S ^ 2 * y * z * M) * hσ

theorem ric_33 (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) :
    ric σ M a r S x y z 3 3 = 0 := by
  vac_unfold [g003, g013, g023, g033, g103, g113, g123, g133, g203, g213, g223, g233, g303, g313, g323,
    g333]
  linear_combination
    (32 * r ^ 6 * S ^ 6 * z ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 8 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 2 - 32 * r ^ 8 * S ^ 6 * z ^ 4 * M ^ 2
    - 64 * r ^ 6 * S ^ 6 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 6 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    + 64 * r ^ 6 * S ^ 6 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 6 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2
    - 64 * r ^ 7 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 3 - 64 * r ^ 7 * S ^ 6 * z ^ 4 * M ^ 3
    - 64 * r ^ 5 * S ^ 6 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 3
    + 64 * r ^ 7 * S ^ 6 * z ^ 2 * σ ^ 2 * M ^ 3
    + 64 * r ^ 5 * S ^ 6 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 3
    - 32 * r ^ 6 * S ^ 6 * y ^ 2 * z ^ 2 * M ^ 4 - 32 * r ^ 6 * S ^ 6 * z ^ 4 * M ^ 4
    + 32 * r ^ 6 * S ^ 6 * z ^ 2 * σ ^ 2 * M ^ 4 + 24 * r ^ 3 * S ^ 5 * z ^ 4 * a ^ 4 * σ ^ 2 * M
    + 64 * r ^ 8 * S ^ 6 * z ^ 2 * M ^ 2 - 32 * r ^ 6 * S ^ 6 * z ^ 2 * a ^ 2 * M ^ 2
    + 64 * r ^ 7 * S ^ 6 * z ^ 2 * M ^ 3 - 24 * r ^ 5 * S ^ 5 * z ^ 4 * a ^ 2 * M
    - 24 * r ^ 5 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M + 16 * r ^ 6 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 2
    + 16 * r ^ 6 * S ^ 5 * z ^ 4 * M ^ 2 + 32 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    - 24 * r ^ 4 * S ^ 5 * z ^ 4 * a ^ 2 * M ^ 2
    + 16 * r ^ 2 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    - 48 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 16 * r ^ 2 * S ^ 5 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2
    + 48 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 3 + 48 * r ^ 5 * S ^ 5 * z ^ 4 * M ^ 3
    + 48 * r ^ 3 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 3
    - 64 * r ^ 5 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 3
    - 48 * r ^ 3 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 3
    + 32 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 4 + 32 * r ^ 4 * S ^ 5 * z ^ 4 * M ^ 4
    - 32 * r ^ 4 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 4 + 4 * r * S ^ 4 * z ^ 4 * a ^ 4 * σ ^ 2 * M
    - 8 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 2 * r ^ 2 * S ^ 4 * z ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2 + 24 * r ^ 7 * S ^ 5 * z ^ 2 * M
    + 48 * r ^ 5 * S ^ 5 * z ^ 2 * a ^ 2 * M - 56 * r ^ 6 * S ^ 5 * z ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * M ^ 2 - 96 * r ^ 5 * S ^ 5 * z ^ 2 * M ^ 3
    + 4 * r ^ 3 * S ^ 4 * z ^ 4 * a ^ 2 * M - 2 * r ^ 4 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 2
    - 2 * r ^ 4 * S ^ 4 * z ^ 4 * M ^ 2 - 4 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 8 * r ^ 2 * S ^ 4 * z ^ 4 * a ^ 2 * M ^ 2 - 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 4 * M ^ 2
    + 8 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 2 * S ^ 4 * z ^ 2 * a ^ 4 * σ ^ 2 * M ^ 2 - 8 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 3
    - 8 * r ^ 3 * S ^ 4 * z ^ 4 * M ^ 3 - 8 * r * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 3
    + 16 * r ^ 3 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 3 + 8 * r * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 3
    - 8 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 4 - 8 * r ^ 2 * S ^ 4 * z ^ 4 * M ^ 4
    + 8 * r ^ 2 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 4 - 48 * r ^ 7 * S ^ 5 * M
    - 8 * r ^ 5 * S ^ 4 * z ^ 2 * M - 32 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * M
    + 24 * r ^ 4 * S ^ 4 * z ^ 2 * M ^ 2 - 6 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * M ^ 2
    + 48 * r ^ 3 * S ^ 4 * z ^ 2 * M ^ 3 - r * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M
    + 56 * r ^ 5 * S ^ 4 * M - r ^ 3 * S ^ 3 * z ^ 2 * M + 4 * r * S ^ 3 * z ^ 2 * a ^ 2 * M
    - 8 * r ^ 2 * S ^ 3 * z ^ 2 * M ^ 2 - 8 * r * S ^ 3 * z ^ 2 * M ^ 3 - 12 * r ^ 3 * S ^ 3 * M
    - 2 * r * S ^ 2 * M) * hn + (32 * r ^ 6 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    - 96 * r ^ 6 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    + 32 * r ^ 5 * S ^ 5 * y ^ 2 * z ^ 2 * M ^ 3 - 64 * r ^ 5 * S ^ 5 * z ^ 2 * σ ^ 2 * M ^ 3
    - 24 * r ^ 3 * S ^ 4 * z ^ 4 * a ^ 2 * σ ^ 2 * M + 64 * r ^ 6 * S ^ 5 * z ^ 2 * M ^ 2
    - 16 * r ^ 3 * S ^ 4 * x * y * z ^ 2 * a * σ * M ^ 2 + 128 * r ^ 6 * S ^ 5 * σ ^ 2 * M ^ 2
    + 32 * r ^ 4 * S ^ 5 * a ^ 2 * σ ^ 2 * M ^ 2 + 32 * r ^ 5 * S ^ 5 * z ^ 2 * M ^ 3
    + 64 * r ^ 5 * S ^ 5 * σ ^ 2 * M ^ 3 + 48 * r ^ 5 * S ^ 4 * z ^ 2 * σ ^ 2 * M
    + 24 * r ^ 3 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M - 16 * r ^ 4 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 2
    - 16 * r ^ 2 * S ^ 4 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2
    + 80 * r ^ 4 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2
    - 24 * r ^ 3 * S ^ 4 * y ^ 2 * z ^ 2 * M ^ 3 + 48 * r ^ 3 * S ^ 4 * z ^ 2 * σ ^ 2 * M ^ 3
    - 4 * r * S ^ 3 * z ^ 4 * a ^ 2 * σ ^ 2 * M - 128 * r ^ 6 * S ^ 5 * M ^ 2
    - 32 * r ^ 4 * S ^ 5 * a ^ 2 * M ^ 2 - 64 * r ^ 5 * S ^ 5 * M ^ 3
    - 48 * r ^ 5 * S ^ 4 * σ ^ 2 * M - 24 * r ^ 4 * S ^ 4 * z ^ 2 * M ^ 2
    + 4 * r * S ^ 3 * x * y * z ^ 2 * a * σ * M ^ 2 - 128 * r ^ 4 * S ^ 4 * σ ^ 2 * M ^ 2
    - 16 * r ^ 2 * S ^ 4 * a ^ 2 * σ ^ 2 * M ^ 2 - 24 * r ^ 3 * S ^ 4 * z ^ 2 * M ^ 3
    - 48 * r ^ 3 * S ^ 4 * σ ^ 2 * M ^ 3 - 12 * r ^ 3 * S ^ 3 * z ^ 2 * σ ^ 2 * M
    + 4 * r * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M + 2 * r ^ 2 * S ^ 3 * y ^ 2 * z ^ 2 * M ^ 2
    + 2 * S ^ 3 * y ^ 2 * z ^ 2 * a ^ 2 * M ^ 2 - 6 * r ^ 2 * S ^ 3 * z ^ 2 * σ ^ 2 * M ^ 2
    - 2 * S ^ 3 * z ^ 2 * a ^ 2 * σ ^ 2 * M ^ 2 + 4 * r * S ^ 3 * y ^ 2 * z ^ 2 * M ^ 3
    - 8 * r * S ^ 3 * z ^ 2 * σ ^ 2 * M ^ 3 + 128 * r ^ 4 * S ^ 4 * M ^ 2
    + 16 * r ^ 2 * S ^ 4 * a ^ 2 * M ^ 2 + 48 * r ^ 3 * S ^ 4 * M ^ 3
    + 20 * r ^ 3 * S ^ 3 * σ ^ 2 * M - 12 * r ^ 2 * S ^ 3 * z ^ 2 * M ^ 2
    + 32 * r ^ 2 * S ^ 3 * σ ^ 2 * M ^ 2 + 2 * S ^ 3 * a ^ 2 * σ ^ 2 * M ^ 2
    + 4 * r * S ^ 3 * z ^ 2 * M ^ 3 + 8 * r * S ^ 3 * σ ^ 2 * M ^ 3
    - r * S ^ 2 * z ^ 2 * σ ^ 2 * M + 8 * r ^ 3 * S ^ 3 * M - 32 * r ^ 2 * S ^ 3 * M ^ 2
    - 2 * S ^ 3 * a ^ 2 * M ^ 2 - 8 * r * S ^ 3 * M ^ 3 + 3 * r * S ^ 2 * σ ^ 2 * M
    + 2 * S ^ 2 * z ^ 2 * M ^ 2 - 2 * S ^ 2 * σ ^ 2 * M ^ 2 - 6 * r * S ^ 2 * M
    + 2 * S ^ 2 * M ^ 2) * hS + (96 * r ^ 8 * S ^ 6 * z ^ 2 * M ^ 2
    + 64 * r ^ 7 * S ^ 6 * z ^ 2 * M ^ 3 + 32 * r ^ 6 * S ^ 6 * z ^ 2 * M ^ 4
    - 128 * r ^ 8 * S ^ 6 * M ^ 2 - 32 * r ^ 6 * S ^ 6 * a ^ 2 * M ^ 2
    - 64 * r ^ 7 * S ^ 6 * M ^ 3 - 48 * r ^ 7 * S ^ 5 * z ^ 2 * M
    - 176 * r ^ 6 * S ^ 5 * z ^ 2 * M ^ 2 - 80 * r ^ 5 * S ^ 5 * z ^ 2 * M ^ 3
    - 32 * r ^ 4 * S ^ 5 * z ^ 2 * M ^ 4 + 48 * r ^ 7 * S ^ 5 * M + 256 * r ^ 6 * S ^ 5 * M ^ 2
    + 48 * r ^ 4 * S ^ 5 * a ^ 2 * M ^ 2 + 112 * r ^ 5 * S ^ 5 * M ^ 3
    + 60 * r ^ 5 * S ^ 4 * z ^ 2 * M + 86 * r ^ 4 * S ^ 4 * z ^ 2 * M ^ 2
    + 24 * r ^ 3 * S ^ 4 * z ^ 2 * M ^ 3 + 8 * r ^ 2 * S ^ 4 * z ^ 2 * M ^ 4
    - 68 * r ^ 5 * S ^ 4 * M - 160 * r ^ 4 * S ^ 4 * M ^ 2 - 18 * r ^ 2 * S ^ 4 * a ^ 2 * M ^ 2
    - 56 * r ^ 3 * S ^ 4 * M ^ 3 - 11 * r ^ 3 * S ^ 3 * z ^ 2 * M
    - 6 * r ^ 2 * S ^ 3 * z ^ 2 * M ^ 2 + 17 * r ^ 3 * S ^ 3 * M + 34 * r ^ 2 * S ^ 3 * M ^ 2
    + 2 * S ^ 3 * a ^ 2 * M ^ 2 + 8 * r * S ^ 3 * M ^ 3 - r * S ^ 2 * z ^ 2 * M
    + 3 * r * S ^ 2 * M - 2 * S ^ 2 * M ^ 2) * hσ

end Certificates

/-! ### Back to Kerr–Schild space -/

theorem D_gm_symm (σ M a r S x y z : ℝ) (m i j : Fin 4) :
    D σ a r S x y z m (gm σ M i j) = D σ a r S x y z m (gm σ M j i) := by
  rcases eq_or_ne i j with h | h
  · rw [h]
  · simp only [gm, D, KPoly.ev, KPoly.dv, ite_eq_right h, ite_eq_right h.symm]
    ring

theorem chr_symm (σ M a r S x y z : ℝ) (k i j : Fin 4) :
    chr σ M a r S x y z k i j = chr σ M a r S x y z k j i := by
  unfold chr
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [D_gm_symm σ M a r S x y z m i j]
  ring

theorem chr_eq {σ M a r S x y z : ℝ} (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) (k i j : Fin 4) :
    chr σ M a r S x y z k i j = (G σ M a k i j).ev r S x y z := by
  have key : ∀ i j : Fin 4, i ≤ j →
      chr σ M a r S x y z k i j = (G σ M a k i j).ev r S x y z := by
    intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j
    · exact chr_000 hσ hn hS
    · exact chr_001 hσ hn hS
    · exact chr_002 hσ hn hS
    · exact chr_003 hσ hn hS
    · exact absurd hij (by decide)
    · exact chr_011 hσ hn hS
    · exact chr_012 hσ hn hS
    · exact chr_013 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_022 hσ hn hS
    · exact chr_023 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_033 hσ hn hS
    · exact chr_100 hσ hn hS
    · exact chr_101 hσ hn hS
    · exact chr_102 hσ hn hS
    · exact chr_103 hσ hn hS
    · exact absurd hij (by decide)
    · exact chr_111 hσ hn hS
    · exact chr_112 hσ hn hS
    · exact chr_113 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_122 hσ hn hS
    · exact chr_123 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_133 hσ hn hS
    · exact chr_200 hσ hn hS
    · exact chr_201 hσ hn hS
    · exact chr_202 hσ hn hS
    · exact chr_203 hσ hn hS
    · exact absurd hij (by decide)
    · exact chr_211 hσ hn hS
    · exact chr_212 hσ hn hS
    · exact chr_213 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_222 hσ hn hS
    · exact chr_223 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_233 hσ hn hS
    · exact chr_300 hσ hn hS
    · exact chr_301 hσ hn hS
    · exact chr_302 hσ hn hS
    · exact chr_303 hσ hn hS
    · exact absurd hij (by decide)
    · exact chr_311 hσ hn hS
    · exact chr_312 hσ hn hS
    · exact chr_313 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_322 hσ hn hS
    · exact chr_323 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact chr_333 hσ hn hS
  rcases le_total i j with h | h
  · exact key i j h
  · rw [chr_symm, G_symm]
    exact key j i h

theorem trG_eq (σ M a r S x y z : ℝ) (i : Fin 4) : (trG σ M a i).ev r S x y z = 0 := by
  fin_cases i
  exacts [trace_0, trace_1, trace_2, trace_3]

theorem ric_symm (σ M a r S x y z : ℝ) (i j : Fin 4) :
    ric σ M a r S x y z i j = ric σ M a r S x y z j i := by
  unfold ric
  congr 1
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [G_symm]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

theorem ric_eq {σ M a r S x y z : ℝ} (hσ : σ ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hS : S * (r ^ 2 + a ^ 2 * z ^ 2) = 1) (i j : Fin 4) :
    ric σ M a r S x y z i j = 0 := by
  have key : ∀ i j : Fin 4, i ≤ j → ric σ M a r S x y z i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact ric_00 hσ hn hS
    · exact ric_01 hσ hn hS
    · exact ric_02 hσ hn hS
    · exact ric_03 hσ hn hS
    · exact absurd hij (by decide)
    · exact ric_11 hσ hn hS
    · exact ric_12 hσ hn hS
    · exact ric_13 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ric_22 hσ hn hS
    · exact ric_23 hσ hn hS
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact ric_33 hσ hn hS
  rcases le_total i j with h | h
  · exact key i j h
  · rw [ric_symm]
    exact key j i h

theorem comp_eq (σ M a : ℝ) (i j : Fin 4) :
    comp (kerrG σ M a) i j = fun q ↦ at' σ a q (gm σ M i j) := by
  funext q
  have hl : ∀ i, at' σ a q (l σ i) = ![σ, kerrN σ a q 0, kerrN σ a q 1, kerrN σ a q 2] i := by
    intro i
    fin_cases i <;> rfl
  rw [comp_kerrG, ← hl, ← hl]
  rfl

/-- The Christoffel symbols of the Kerr metric are those of the table. -/
theorem christoffel_eq {σ a : ℝ} {p : E4} (M : ℝ) (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p)
    (k i j : Fin 4) :
    christoffel (kerrG σ M a) k i j p = at' σ a p (G σ M a k i j) := by
  refine Eq.trans ?_ (chr_eq hσ (kerrN_norm hσ hr) (kerrS_mul σ hr) k i j)
  simp only [christoffel, compInv_kerrG hσ hr, comp_eq, pd_at hσ hr]
  rfl

theorem pd_christoffel {σ a : ℝ} {p : E4} (M : ℝ) (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p)
    (m k i j : Fin 4) :
    pd m (christoffel (kerrG σ M a) k i j) p = Dat σ a p m (G σ M a k i j) := by
  have h : christoffel (kerrG σ M a) k i j =ᶠ[𝓝 p] fun q ↦ at' σ a q (G σ M a k i j) := by
    filter_upwards [(isOpen_kerrDomain a).mem_nhds hr] with q hq
    exact christoffel_eq M hσ hq k i j
  rw [pd, h.fderiv_eq]
  exact pd_at hσ hr m _

theorem ricci_eq {σ a : ℝ} {p : E4} (M : ℝ) (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (i j : Fin 4) :
    ricci (kerrG σ M a) i j p =
      ric σ M a (kerrR a p) (kerrS a p) (kerrN σ a p 0) (kerrN σ a p 1) (kerrN σ a p 2) i j := by
  have h1 : ∑ k, Dat σ a p j (G σ M a k i k) = 0 := by
    have h : (fun q ↦ at' σ a q (trG σ M a i)) = fun _ ↦ 0 := funext fun q ↦ trG_eq ..
    have h' := pd_at hσ hr j (trG σ M a i)
    rw [h] at h'
    rw [Fin.sum_univ_four]
    refine h'.symm.trans ?_
    simp [pd]
  have h2 : ∑ k, ∑ m, at' σ a p (G σ M a k k m) * at' σ a p (G σ M a m i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← Finset.sum_mul]
    have h : ∑ k, at' σ a p (G σ M a k k m) = 0 := by
      refine Eq.trans ?_ (trG_eq σ M a (kerrR a p) (kerrS a p) (kerrN σ a p 0) (kerrN σ a p 1)
        (kerrN σ a p 2) m)
      simp only [G_symm σ M a _ _ m, Fin.sum_univ_four]
      rfl
    rw [h, zero_mul]
  simp only [ricci, pd_christoffel M hσ hr, christoffel_eq M hσ hr, Finset.sum_sub_distrib]
  rw [h1, h2, sub_zero, zero_sub, ← sub_eq_add_neg]
  rfl

end Vac

/-- **The Kerr metric is Ricci-flat** on the whole region `r > 0`, across both horizons and
including the rotation axis. -/
theorem kerrG_isVacuumOn {σ : ℝ} (hσ : σ ^ 2 = 1) (M a : ℝ) :
    IsVacuumOn (kerrG σ M a) (kerrDomain a) := by
  intro p hp i j
  rw [Vac.ricci_eq M hσ hp]
  exact Vac.ric_eq hσ (kerrN_norm hσ hp) (kerrS_mul σ hp) i j

/-- `g⁻¹(dr, dr) = Δ/Σ`. -/
theorem gradNormSq_kerrR {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    gradNormSq (kerrG σ M a) (kerrR a) p = Delta M a (kerrR a p) * kerrS a p := by
  have hn := kerrN_norm hσ hr
  have hS := kerrS_mul σ hr
  simp only [gradNormSq, compInv_kerrG hσ hr, pd_kerrR hσ hr, Fin.sum_univ_four, kerrH, Delta,
    etaSign, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false]
  generalize kerrR a p = r at *
  generalize kerrS a p = S at *
  generalize kerrN σ a p 0 = x at *
  generalize kerrN σ a p 1 = y at *
  generalize kerrN σ a p 2 = z at *
  linear_combination
    (-2 * r ^ 5 * S ^ 3 * x ^ 2 * M - 2 * r ^ 5 * S ^ 3 * y ^ 2 * M
    - 2 * r ^ 5 * S ^ 3 * z ^ 2 * M - 4 * r ^ 3 * S ^ 3 * z ^ 2 * a ^ 2 * M
    - 2 * r ^ 5 * S ^ 3 * M + r ^ 2 * S ^ 2 * a ^ 2 * σ ^ 2 + r ^ 4 * S ^ 2) * hn
    + (-2 * r * S ^ 2 * z ^ 2 * a ^ 2 * M - 2 * r ^ 3 * S ^ 2 * M - r ^ 2 * S * σ ^ 2
    + 2 * r ^ 2 * S + S * a ^ 2 - 2 * r * S * M) * hS + (r ^ 4 * S ^ 2 + r ^ 2 * S ^ 2 * a ^ 2
    - r ^ 2 * S) * hσ

/-- The differential of `r` does not vanish on `r > 0`. -/
theorem fderiv_kerrR_ne_zero {a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    fderiv ℝ (kerrR a) p ≠ 0 := by
  intro h0
  have hσ : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hn := kerrN_norm hσ hr
  have hS := kerrS_mul 1 hr
  have hpos := kerrS_pos hr
  have hz : ∀ i, pd i (kerrR a) p = 0 := fun i ↦ by rw [pd, h0]; rfl
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  rw [pd_kerrR hσ hr] at h1 h2 h3
  simp only [Matrix.cons_val] at h1 h2 h3
  have h3' : kerrN 1 a p 2 = 0 := by
    have : (kerrR a p ^ 2 + a ^ 2) * kerrS a p ≠ 0 := by positivity
    rw [mul_assoc] at h3
    exact (mul_eq_zero.mp h3).resolve_right this
  have hrS : kerrR a p * kerrS a p ≠ 0 := by positivity
  have h1' := (mul_eq_zero.mp h1).resolve_left hrS
  have h2' := (mul_eq_zero.mp h2).resolve_left hrS
  have h4 : kerrR a p ^ 2 + a ^ 2 = 0 := by
    linear_combination -(kerrR a p ^ 2 + a ^ 2) * hn + (kerrR a p ^ 2 + a ^ 2) * kerrN 1 a p 2 * h3'
      + (kerrR a p * kerrN 1 a p 0 - a * kerrN 1 a p 1) * h1'
      + (kerrR a p * kerrN 1 a p 1 + a * kerrN 1 a p 0) * h2'
  have : 0 < kerrR a p ^ 2 + a ^ 2 := by positivity
  exact this.ne' h4

end KerrCH
