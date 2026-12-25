import Mathlib

/-!
# Certificates for the Einstein–Maxwell equations of Kerr–Newman

In ingoing coordinates `(v, r, θ, φ)`, where `Σ ≠ 0` and `sin θ ≠ 0`, every component of the
Kerr–Newman metric, of its inverse, of the Christoffel symbols and of the electromagnetic field is a
polynomial in the five functions `r, c = cos θ, s = sin θ, S = 1/Σ, T = 1/sin θ`, with coefficients
depending on `M, a, Q`. These polynomials are represented by formal expressions (`EM.Ex`), which are
differentiated formally; the resulting identities are checked modulo the relations
`c² + s² = 1`, `S (r² + a² (1 - s²)) = 1` and `T s = 1`.

The tables and the cofactors in the `linear_combination` calls were computed by a computer algebra
system; Lean checks them. The link with the actual metric and its derivatives, and the final
theorems, are in `Smarr.EinsteinMaxwell`.
-/

noncomputable section

namespace Smarr
namespace KerrNewman
namespace EM

/-- Formal polynomials in the functions `r, cos θ, sin θ, 1/Σ, 1/sin θ`. -/
inductive Ex : Type
  | k (t : ℝ) : Ex
  | R : Ex
  | C : Ex
  | N : Ex
  | S : Ex
  | T : Ex
  | add (e f : Ex) : Ex
  | mul (e f : Ex) : Ex
  | pow (e : Ex) (n : ℕ) : Ex

local infixl:65 " +ₑ " => Ex.add
local infixl:70 " *ₑ " => Ex.mul

namespace Ex

/-- Evaluation. -/
def ev (r c s S T : ℝ) : Ex → ℝ
  | k t => t
  | R => r
  | C => c
  | N => s
  | Ex.S => S
  | Ex.T => T
  | add e f => ev r c s S T e + ev r c s S T f
  | mul e f => ev r c s S T e * ev r c s S T f
  | pow e n => ev r c s S T e ^ n

/-- The derivative, given the derivatives of the five functions. -/
def dv (r c s S T r' c' s' S' T' : ℝ) : Ex → ℝ
  | k _ => 0
  | R => r'
  | C => c'
  | N => s'
  | Ex.S => S'
  | Ex.T => T'
  | add e f => dv r c s S T r' c' s' S' T' e + dv r c s S T r' c' s' S' T' f
  | mul e f => dv r c s S T r' c' s' S' T' e * ev r c s S T f
      + ev r c s S T e * dv r c s S T r' c' s' S' T' f
  | pow e n => n * ev r c s S T e ^ (n - 1) * dv r c s S T r' c' s' S' T' e

end Ex

/-- The partial derivative `∂ᵢ` of a formal polynomial, in the coordinates `(v, r, θ, φ)`. -/
def D (a r c s S T : ℝ) (i : Fin 4) (e : Ex) : ℝ :=
  e.dv r c s S T (![0, 1, 0, 0] i) (![0, 0, -s, 0] i) (![0, 0, c, 0] i)
    (![0, -2 * r * S ^ 2, 2 * a ^ 2 * c * s * S ^ 2, 0] i) (![0, 0, -c * T ^ 2, 0] i)

/-! ### Tables -/

section Tables

set_option linter.unusedVariables false

/-- The metric components. -/
def gm (M a Q : ℝ) : Fin 4 → Fin 4 → Ex :=
  ![![.k (2 * M) *ₑ .R *ₑ .S +ₑ .k (-Q ^ 2) *ₑ .S +ₑ .k (-1),
      .k (1),
      .k 0,
      .k (-2 * M * a) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ .k (Q ^ 2 * a) *ₑ .S *ₑ .pow .N 2],
    ![.k (1), .k 0, .k 0, .k (-a) *ₑ .pow .N 2],
    ![.k 0, .k 0, .k (a ^ 2) *ₑ .pow .C 2 +ₑ .pow .R 2, .k 0],
    ![.k (-2 * M * a) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ .k (Q ^ 2 * a) *ₑ .S *ₑ .pow .N 2,
      .k (-a) *ₑ .pow .N 2,
      .k 0,
      .pow .R 2 *ₑ .pow .N 2 +ₑ .k (2 * M * a ^ 2) *ₑ .R *ₑ .S *ₑ .pow .N 4 +ₑ .k (-Q ^ 2 * a
        ^ 2) *ₑ .S *ₑ .pow .N 4 +ₑ .k (a ^ 2) *ₑ .pow .N 2]]

/-- The inverse metric components. -/
def gi (M a Q : ℝ) : Fin 4 → Fin 4 → Ex :=
  ![![.k (a ^ 2) *ₑ .S *ₑ .pow .N 2, .pow .R 2 *ₑ .S +ₑ .k (a ^ 2) *ₑ .S, .k 0, .k (a) *ₑ .S],
    ![.pow .R 2 *ₑ .S +ₑ .k (a ^ 2) *ₑ .S,
      .pow .R 2 *ₑ .S +ₑ .k (-2 * M) *ₑ .R *ₑ .S +ₑ .k (Q ^ 2 + a ^ 2) *ₑ .S,
      .k 0,
      .k (a) *ₑ .S],
    ![.k 0, .k 0, .S, .k 0],
    ![.k (a) *ₑ .S, .k (a) *ₑ .S, .k 0, .pow .T 2 *ₑ .S]]

/-- The electromagnetic potential. -/
def pot (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (-Q) *ₑ .R *ₑ .S, .k 0, .k 0, .k (Q * a) *ₑ .R *ₑ .S *ₑ .pow .N 2]

/-- The field `F_{bc}`. -/
def Fd (M a Q : ℝ) : Fin 4 → Fin 4 → Ex :=
  ![![.k 0,
      .k (-2 * Q * a ^ 2) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (2 * Q * a ^ 2) *ₑ .pow .S 2 +ₑ .k
        (-Q) *ₑ .S,
      .k (2 * Q * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .N,
      .k 0],
    ![.k (2 * Q * a ^ 2) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-2 * Q * a ^ 2) *ₑ .pow .S 2 +ₑ .k
        (Q) *ₑ .S,
      .k 0,
      .k 0,
      .k (-2 * Q * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (2 * Q * a ^ 3) *ₑ .pow .S 2 *ₑ .pow
        .N 2 +ₑ .k (-Q * a) *ₑ .S *ₑ .pow .N 2],
    ![.k (-2 * Q * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .N,
      .k 0,
      .k 0,
      .k (2 * Q * a ^ 3) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .pow .N 3 +ₑ .k (2 * Q * a) *ₑ .C *ₑ .R
        *ₑ .S *ₑ .N],
    ![.k 0,
      .k (2 * Q * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (-2 * Q * a ^ 3) *ₑ .pow .S 2 *ₑ .pow
        .N 2 +ₑ .k (Q * a) *ₑ .S *ₑ .pow .N 2,
      .k (-2 * Q * a ^ 3) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .pow .N 3 +ₑ .k (-2 * Q * a) *ₑ .C *ₑ .R
        *ₑ .S *ₑ .N,
      .k 0]]

/-- The field `F^{bc}`. -/
def Fu (M a Q : ℝ) : Fin 4 → Fin 4 → Ex :=
  ![![.k 0,
      .k (2 * Q * a ^ 4) *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (-2 * Q * a ^ 4) *ₑ .pow .S 3 *ₑ .pow
        .N 2 +ₑ .k (3 * Q * a ^ 2) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-2 * Q * a ^ 2) *ₑ .pow .S 2
        +ₑ .k (Q) *ₑ .S,
      .k (-2 * Q * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 3 *ₑ .N,
      .k 0],
    ![.k (-2 * Q * a ^ 4) *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (2 * Q * a ^ 4) *ₑ .pow .S 3 *ₑ .pow
        .N 2 +ₑ .k (-3 * Q * a ^ 2) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (2 * Q * a ^ 2) *ₑ .pow .S 2
        +ₑ .k (-Q) *ₑ .S,
      .k 0,
      .k 0,
      .k (-2 * Q * a ^ 3) *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (2 * Q * a ^ 3) *ₑ .pow .S 3 +ₑ .k
        (-Q * a) *ₑ .pow .S 2],
    ![.k (2 * Q * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 3 *ₑ .N,
      .k 0,
      .k 0,
      .k (2 * Q * a) *ₑ .C *ₑ .R *ₑ .T *ₑ .pow .S 3],
    ![.k 0,
      .k (2 * Q * a ^ 3) *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-2 * Q * a ^ 3) *ₑ .pow .S 3 +ₑ .k
        (Q * a) *ₑ .pow .S 2,
      .k (-2 * Q * a) *ₑ .C *ₑ .R *ₑ .T *ₑ .pow .S 3,
      .k 0]]

/-- The invariant `F_{bc} F^{bc}`. -/
def fsq (M a Q : ℝ) : Ex :=
  .k (-16 * Q ^ 2 * a ^ 4) *ₑ .pow .S 4 *ₑ .pow .N 4 +ₑ .k (32 * Q ^ 2 * a ^ 4) *ₑ .pow .S 4 *ₑ
  .pow .N 2 +ₑ .k (-16 * Q ^ 2 * a ^ 4) *ₑ .pow .S 4 +ₑ .k (-16 * Q ^ 2 * a ^ 2) *ₑ .pow .S 3 *ₑ
  .pow .N 2 +ₑ .k (16 * Q ^ 2 * a ^ 2) *ₑ .pow .S 3 +ₑ .k (-2 * Q ^ 2) *ₑ .pow .S 2

/-- The trace `Γᵃ_{ba}`. -/
def tr (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k 0, .k (2) *ₑ .R *ₑ .S, .C *ₑ .T +ₑ .k (-2 * a ^ 2) *ₑ .C *ₑ .S *ₑ .N, .k 0]

/-- The Christoffel symbols `Γ^0_{0c}`. -/
def G00 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (-Q ^ 2 * a ^ 2) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-Q ^ 2) *ₑ .R *ₑ .pow .S 2 +ₑ
      .k (2 * M * a ^ 4) *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (-2 * M * a ^ 4) *ₑ .pow .S 3 *ₑ .pow
      .N 2 +ₑ .k (3 * M * a ^ 2) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-2 * M * a ^ 2) *ₑ .pow .S 2
      +ₑ .k (M) *ₑ .S,
    .k 0,
    .k (-2 * M * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .N +ₑ .k (Q ^ 2 * a ^ 2) *ₑ .C *ₑ .pow .S
      2 *ₑ .N,
    .k (Q ^ 2 * a ^ 3) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (Q ^ 2 * a) *ₑ .R *ₑ .pow .S 2 *ₑ
      .pow .N 2 +ₑ .k (-2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ .k (2 * M * a ^ 5) *ₑ .pow
      .S 3 *ₑ .pow .N 4 +ₑ .k (-3 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (2 * M * a ^ 3)
      *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-M * a) *ₑ .S *ₑ .pow .N 2]

/-- The Christoffel symbols `Γ^0_{1c}`. -/
def G01 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k 0, .k 0, .k (-a ^ 2) *ₑ .C *ₑ .S *ₑ .N, .k (a) *ₑ .R *ₑ .S *ₑ .pow .N 2]

/-- The Christoffel symbols `Γ^0_{2c}`. -/
def G02 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (-2 * M * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .N +ₑ .k (Q ^ 2 * a ^ 2) *ₑ .C *ₑ .pow .S
      2 *ₑ .N,
    .k (-a ^ 2) *ₑ .C *ₑ .S *ₑ .N,
    .k (-a ^ 2) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ .k (-1) *ₑ .R,
    .k (2 * M * a ^ 3) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .pow .N 3 +ₑ .k (-Q ^ 2 * a ^ 3) *ₑ .C *ₑ
      .pow .S 2 *ₑ .pow .N 3]

/-- The Christoffel symbols `Γ^0_{3c}`. -/
def G03 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (Q ^ 2 * a ^ 3) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (Q ^ 2 * a) *ₑ .R *ₑ .pow .S 2 *ₑ
      .pow .N 2 +ₑ .k (-2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ .k (2 * M * a ^ 5) *ₑ .pow
      .S 3 *ₑ .pow .N 4 +ₑ .k (-3 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (2 * M * a ^ 3)
      *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-M * a) *ₑ .S *ₑ .pow .N 2,
    .k (a) *ₑ .R *ₑ .S *ₑ .pow .N 2,
    .k (2 * M * a ^ 3) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .pow .N 3 +ₑ .k (-Q ^ 2 * a ^ 3) *ₑ .C *ₑ
      .pow .S 2 *ₑ .pow .N 3,
    .k (-Q ^ 2 * a ^ 4) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ .k (-Q ^ 2 * a ^ 2) *ₑ .R *ₑ .pow
      .S 2 *ₑ .pow .N 4 +ₑ .k (-a ^ 2) *ₑ .R *ₑ .S *ₑ .pow .N 4 +ₑ .k (-1) *ₑ .R *ₑ .pow .N 2 +ₑ
      .k (2 * M * a ^ 6) *ₑ .pow .S 3 *ₑ .pow .N 8 +ₑ .k (-2 * M * a ^ 6) *ₑ .pow .S 3 *ₑ .pow
      .N 6 +ₑ .k (3 * M * a ^ 4) *ₑ .pow .S 2 *ₑ .pow .N 6 +ₑ .k (-2 * M * a ^ 4) *ₑ .pow .S 2
      *ₑ .pow .N 4 +ₑ .k (M * a ^ 2) *ₑ .S *ₑ .pow .N 4]

/-- The Christoffel symbols `Γ^1_{0c}`. -/
def G10 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (-4 * M ^ 2 * a ^ 2 - Q ^ 2 * a ^ 2) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (4 * M ^ 2 *
      a ^ 2 - Q ^ 4) *ₑ .R *ₑ .pow .S 3 +ₑ .k (-2 * M ^ 2 - Q ^ 2) *ₑ .R *ₑ .pow .S 2 +ₑ .k (2 *
      M * a ^ 4) *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (4 * M * Q ^ 2 * a ^ 2 - 2 * M * a ^ 4) *ₑ .pow
      .S 3 *ₑ .pow .N 2 +ₑ .k (-4 * M * Q ^ 2 * a ^ 2) *ₑ .pow .S 3 +ₑ .k (3 * M * a ^ 2) *ₑ
      .pow .S 2 *ₑ .pow .N 2 +ₑ .k (3 * M * Q ^ 2 - 2 * M * a ^ 2) *ₑ .pow .S 2 +ₑ .k (M) *ₑ .S,
    .k (Q ^ 2) *ₑ .R *ₑ .pow .S 2 +ₑ .k (-2 * M * a ^ 2) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (2 *
      M * a ^ 2) *ₑ .pow .S 2 +ₑ .k (-M) *ₑ .S,
    .k 0,
    .k (4 * M ^ 2 * a ^ 3 + Q ^ 2 * a ^ 3) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (-4 * M ^ 2 *
      a ^ 3 + Q ^ 4 * a) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (2 * M ^ 2 * a + Q ^ 2 * a) *ₑ .R
      *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ .k (-4 * M *
      Q ^ 2 * a ^ 3 + 2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (4 * M * Q ^ 2 * a ^ 3) *ₑ
      .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-3 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (-3 * M * Q
      ^ 2 * a + 2 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-M * a) *ₑ .S *ₑ .pow .N 2]

/-- The Christoffel symbols `Γ^1_{1c}`. -/
def G11 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (Q ^ 2) *ₑ .R *ₑ .pow .S 2 +ₑ .k (-2 * M * a ^ 2) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (2 *
      M * a ^ 2) *ₑ .pow .S 2 +ₑ .k (-M) *ₑ .S,
    .k 0,
    .k (-a ^ 2) *ₑ .C *ₑ .S *ₑ .N,
    .k (-Q ^ 2 * a) *ₑ .R *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (a) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ .k
      (2 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (-2 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 2
      +ₑ .k (M * a) *ₑ .S *ₑ .pow .N 2]

/-- The Christoffel symbols `Γ^1_{2c}`. -/
def G12 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k 0,
    .k (-a ^ 2) *ₑ .C *ₑ .S *ₑ .N,
    .k (-a ^ 2) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ .k (-Q ^ 2) *ₑ .R *ₑ .S +ₑ .k (-1) *ₑ .R +ₑ .k (2
      * M * a ^ 2) *ₑ .S *ₑ .pow .N 2 +ₑ .k (-2 * M * a ^ 2) *ₑ .S +ₑ .k (2 * M),
    .k 0]

/-- The Christoffel symbols `Γ^1_{3c}`. -/
def G13 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (4 * M ^ 2 * a ^ 3 + Q ^ 2 * a ^ 3) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (-4 * M ^ 2 *
      a ^ 3 + Q ^ 4 * a) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (2 * M ^ 2 * a + Q ^ 2 * a) *ₑ .R
      *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ .k (-4 * M *
      Q ^ 2 * a ^ 3 + 2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (4 * M * Q ^ 2 * a ^ 3) *ₑ
      .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-3 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (-3 * M * Q
      ^ 2 * a + 2 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (-M * a) *ₑ .S *ₑ .pow .N 2,
    .k (-Q ^ 2 * a) *ₑ .R *ₑ .pow .S 2 *ₑ .pow .N 2 +ₑ .k (a) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ .k
      (2 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (-2 * M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 2
      +ₑ .k (M * a) *ₑ .S *ₑ .pow .N 2,
    .k 0,
    .k (-4 * M ^ 2 * a ^ 4 - Q ^ 2 * a ^ 4) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ .k (4 * M ^ 2 *
      a ^ 4 - Q ^ 4 * a ^ 2) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (-2 * M ^ 2 * a ^ 2 - Q ^ 2 *
      a ^ 2) *ₑ .R *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k (-a ^ 2) *ₑ .R *ₑ .S *ₑ .pow .N 4 +ₑ .k (-Q ^
      2) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ .k (-1) *ₑ .R *ₑ .pow .N 2 +ₑ .k (2 * M * a ^ 6) *ₑ .pow .S
      3 *ₑ .pow .N 8 +ₑ .k (4 * M * Q ^ 2 * a ^ 4 - 2 * M * a ^ 6) *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ
      .k (-4 * M * Q ^ 2 * a ^ 4) *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (3 * M * a ^ 4) *ₑ .pow .S 2
      *ₑ .pow .N 6 +ₑ .k (3 * M * Q ^ 2 * a ^ 2 - 2 * M * a ^ 4) *ₑ .pow .S 2 *ₑ .pow .N 4 +ₑ .k
      (3 * M * a ^ 2) *ₑ .S *ₑ .pow .N 4 +ₑ .k (-2 * M * a ^ 2) *ₑ .S *ₑ .pow .N 2 +ₑ .k (2 * M)
      *ₑ .pow .N 2]

/-- The Christoffel symbols `Γ^2_{0c}`. -/
def G20 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (-2 * M * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 3 *ₑ .N +ₑ .k (Q ^ 2 * a ^ 2) *ₑ .C *ₑ .pow .S
      3 *ₑ .N,
    .k 0,
    .k 0,
    .k (2 * M * a ^ 3) *ₑ .C *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 3 +ₑ .k (2 * M * a) *ₑ .C *ₑ .R *ₑ
      .pow .S 2 *ₑ .N +ₑ .k (-Q ^ 2 * a ^ 3) *ₑ .C *ₑ .pow .S 3 *ₑ .pow .N 3 +ₑ .k (-Q ^ 2 * a)
      *ₑ .C *ₑ .pow .S 2 *ₑ .N]

/-- The Christoffel symbols `Γ^2_{1c}`. -/
def G21 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k 0, .k 0, .R *ₑ .S, .k (a) *ₑ .C *ₑ .S *ₑ .N]

/-- The Christoffel symbols `Γ^2_{2c}`. -/
def G22 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k 0, .R *ₑ .S, .k (-a ^ 2) *ₑ .C *ₑ .S *ₑ .N, .k 0]

/-- The Christoffel symbols `Γ^2_{3c}`. -/
def G23 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (2 * M * a ^ 3) *ₑ .C *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 3 +ₑ .k (2 * M * a) *ₑ .C *ₑ .R *ₑ
      .pow .S 2 *ₑ .N +ₑ .k (-Q ^ 2 * a ^ 3) *ₑ .C *ₑ .pow .S 3 *ₑ .pow .N 3 +ₑ .k (-Q ^ 2 * a)
      *ₑ .C *ₑ .pow .S 2 *ₑ .N,
    .k (a) *ₑ .C *ₑ .S *ₑ .N,
    .k 0,
    .k (-2 * M * a ^ 4) *ₑ .C *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 5 +ₑ .k (-4 * M * a ^ 2) *ₑ .C *ₑ
      .R *ₑ .pow .S 2 *ₑ .pow .N 3 +ₑ .k (Q ^ 2 * a ^ 4) *ₑ .C *ₑ .pow .S 3 *ₑ .pow .N 5 +ₑ .k
      (2 * Q ^ 2 * a ^ 2) *ₑ .C *ₑ .pow .S 2 *ₑ .pow .N 3 +ₑ .k (-a ^ 2) *ₑ .C *ₑ .S *ₑ .pow .N
      3 +ₑ .k (-1) *ₑ .C *ₑ .N]

/-- The Christoffel symbols `Γ^3_{0c}`. -/
def G30 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (-Q ^ 2 * a) *ₑ .R *ₑ .pow .S 3 +ₑ .k (2 * M * a ^ 3) *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k
      (-2 * M * a ^ 3) *ₑ .pow .S 3 +ₑ .k (M * a) *ₑ .pow .S 2,
    .k 0,
    .k (-2 * M * a) *ₑ .C *ₑ .R *ₑ .T *ₑ .pow .S 2 +ₑ .k (Q ^ 2 * a) *ₑ .C *ₑ .T *ₑ .pow .S 2,
    .k (Q ^ 2 * a ^ 2) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-2 * M * a ^ 4) *ₑ .pow .S 3 *ₑ
      .pow .N 4 +ₑ .k (2 * M * a ^ 4) *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-M * a ^ 2) *ₑ .pow .S 2
      *ₑ .pow .N 2]

/-- The Christoffel symbols `Γ^3_{1c}`. -/
def G31 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k 0, .k 0, .k (-a) *ₑ .C *ₑ .T *ₑ .S, .R *ₑ .S]

/-- The Christoffel symbols `Γ^3_{2c}`. -/
def G32 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (-2 * M * a) *ₑ .C *ₑ .R *ₑ .T *ₑ .pow .S 2 +ₑ .k (Q ^ 2 * a) *ₑ .C *ₑ .T *ₑ .pow .S 2,
    .k (-a) *ₑ .C *ₑ .T *ₑ .S,
    .k (-a) *ₑ .R *ₑ .S,
    .k (2 * M * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .N +ₑ .C *ₑ .T +ₑ .k (-Q ^ 2 * a ^ 2) *ₑ .C
      *ₑ .pow .S 2 *ₑ .N]

/-- The Christoffel symbols `Γ^3_{3c}`. -/
def G33 (M a Q : ℝ) : Fin 4 → Ex :=
  ![.k (Q ^ 2 * a ^ 2) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-2 * M * a ^ 4) *ₑ .pow .S 3 *ₑ
      .pow .N 4 +ₑ .k (2 * M * a ^ 4) *ₑ .pow .S 3 *ₑ .pow .N 2 +ₑ .k (-M * a ^ 2) *ₑ .pow .S 2
      *ₑ .pow .N 2,
    .R *ₑ .S,
    .k (2 * M * a ^ 2) *ₑ .C *ₑ .R *ₑ .pow .S 2 *ₑ .N +ₑ .C *ₑ .T +ₑ .k (-Q ^ 2 * a ^ 2) *ₑ .C
      *ₑ .pow .S 2 *ₑ .N,
    .k (-Q ^ 2 * a ^ 3) *ₑ .R *ₑ .pow .S 3 *ₑ .pow .N 4 +ₑ .k (-a) *ₑ .R *ₑ .S *ₑ .pow .N 2 +ₑ
      .k (2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow .N 6 +ₑ .k (-2 * M * a ^ 5) *ₑ .pow .S 3 *ₑ .pow
      .N 4 +ₑ .k (M * a ^ 3) *ₑ .pow .S 2 *ₑ .pow .N 4]

/-- The Christoffel symbols `Γᵃ_{bc}`. -/
def G (M a Q : ℝ) : Fin 4 → Fin 4 → Fin 4 → Ex :=
  ![![G00 M a Q, G01 M a Q, G02 M a Q, G03 M a Q],
    ![G10 M a Q, G11 M a Q, G12 M a Q, G13 M a Q],
    ![G20 M a Q, G21 M a Q, G22 M a Q, G23 M a Q],
    ![G30 M a Q, G31 M a Q, G32 M a Q, G33 M a Q]]

end Tables

/-! ### The formulas to be checked -/

/-- The Christoffel symbols, computed from the metric. -/
def chr (M a Q r c s S T : ℝ) (i j k : Fin 4) : ℝ :=
  1 / 2 * ∑ d, (gi M a Q i d).ev r c s S T *
    (D a r c s S T j (gm M a Q d k) + D a r c s S T k (gm M a Q d j) - D a r c s S T d (gm M a Q j k))

/-- The Ricci tensor, computed from the table of Christoffel symbols. -/
def ric (M a Q r c s S T : ℝ) (i j : Fin 4) : ℝ :=
  ∑ k, D a r c s S T k (G M a Q k i j) - D a r c s S T j (tr M a Q i)
    + (∑ d, (tr M a Q d).ev r c s S T * (G M a Q d i j).ev r c s S T
      - ∑ k, ∑ d, (G M a Q k j d).ev r c s S T * (G M a Q d i k).ev r c s S T)

/-- The right side `2 (F_{ik} F_j{}^k - ¼ g_{ij} F²)` of the Einstein equation. -/
def str (M a Q r c s S T : ℝ) (i j : Fin 4) : ℝ :=
  2 * (∑ k, ∑ l, (gi M a Q k l).ev r c s S T * (Fd M a Q i k).ev r c s S T
        * (Fd M a Q j l).ev r c s S T
      - 1 / 4 * (gm M a Q i j).ev r c s S T * (fsq M a Q).ev r c s S T)

/-- The divergence `∂_μ F^{μν} + Γ^α_{μα} F^{μν}`. -/
def dvg (M a Q r c s S T : ℝ) (j : Fin 4) : ℝ :=
  ∑ m, D a r c s S T m (Fu M a Q m j) + ∑ m, (tr M a Q m).ev r c s S T * (Fu M a Q m j).ev r c s S T

/-- Unfold the definitions above at numerical indices. -/
local macro "em_unfold" : tactic => `(tactic|
  simp only [chr, ric, str, dvg, Fin.sum_univ_four, gm, gi, pot, Fd, Fu, fsq, tr, G, G00, G01, G02, G03, G10, G11,
    G12, G13, G20, G21, G22, G23, G30, G31, G32, G33, D, Ex.ev, Ex.dv, Matrix.cons_val])

/-! ### Certificates -/

section Certificates

set_option linter.unusedVariables false

variable {M a Q r c s S T : ℝ}

private theorem gi_mul_00 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 0 k).ev r c s S T * (gi M a Q k 0).ev r c s S T = 1 := by
  em_unfold
  linear_combination
    (1) * hS

private theorem gi_mul_01 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 0 k).ev r c s S T * (gi M a Q k 1).ev r c s S T = 0 := by
  em_unfold
  linear_combination
    (2 * r * S * M - S * Q ^ 2) * hS

private theorem gi_mul_02 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 0 k).ev r c s S T * (gi M a Q k 2).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_03 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 0 k).ev r c s S T * (gi M a Q k 3).ev r c s S T = 0 := by
  em_unfold
  linear_combination
    (-2 * r * T * S ^ 2 * s * M * a - 2 * r * S ^ 2 * M * a + T * S ^ 2 * s * Q ^ 2 * a + S ^ 2
    * Q ^ 2 * a) * hT

private theorem gi_mul_10 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 1 k).ev r c s S T * (gi M a Q k 0).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_11 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 1 k).ev r c s S T * (gi M a Q k 1).ev r c s S T = 1 := by
  em_unfold
  linear_combination
    (1) * hS

private theorem gi_mul_12 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 1 k).ev r c s S T * (gi M a Q k 2).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_13 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 1 k).ev r c s S T * (gi M a Q k 3).ev r c s S T = 0 := by
  em_unfold
  linear_combination
    (-T * S * s * a - S * a) * hT

private theorem gi_mul_20 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 2 k).ev r c s S T * (gi M a Q k 0).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_21 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 2 k).ev r c s S T * (gi M a Q k 1).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_22 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 2 k).ev r c s S T * (gi M a Q k 2).ev r c s S T = 1 := by
  em_unfold
  linear_combination
    (S * a ^ 2) * hc + (1) * hS

private theorem gi_mul_23 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 2 k).ev r c s S T * (gi M a Q k 3).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_30 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 3 k).ev r c s S T * (gi M a Q k 0).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_31 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 3 k).ev r c s S T * (gi M a Q k 1).ev r c s S T = 0 := by
  em_unfold
  linear_combination
    (-2 * r * S * s ^ 2 * M * a + S * s ^ 2 * Q ^ 2 * a) * hS

private theorem gi_mul_32 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 3 k).ev r c s S T * (gi M a Q k 2).ev r c s S T = 0 := by
  em_unfold
  ring

private theorem gi_mul_33 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (gm M a Q 3 k).ev r c s S T * (gi M a Q k 3).ev r c s S T = 1 := by
  em_unfold
  linear_combination
    (T ^ 2 * s ^ 2) * hS + (2 * r * T * S ^ 2 * s ^ 3 * M * a ^ 2 + 2 * r * S ^ 2 * s ^ 2 * M *
    a ^ 2 - T * S ^ 2 * s ^ 3 * Q ^ 2 * a ^ 2 + T * S * s ^ 3 * a ^ 2 + T * s - S ^ 2 * s ^ 2 *
    Q ^ 2 * a ^ 2 + S * s ^ 2 * a ^ 2 + 1) * hT

/-- `g g⁻¹ = 1`. -/
theorem gi_mul (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i j : Fin 4) :
    ∑ k, (gm M a Q i k).ev r c s S T * (gi M a Q k j).ev r c s S T = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j
  · exact gi_mul_00 hc hS hT
  · exact gi_mul_01 hc hS hT
  · exact gi_mul_02 hc hS hT
  · exact gi_mul_03 hc hS hT
  · exact gi_mul_10 hc hS hT
  · exact gi_mul_11 hc hS hT
  · exact gi_mul_12 hc hS hT
  · exact gi_mul_13 hc hS hT
  · exact gi_mul_20 hc hS hT
  · exact gi_mul_21 hc hS hT
  · exact gi_mul_22 hc hS hT
  · exact gi_mul_23 hc hS hT
  · exact gi_mul_30 hc hS hT
  · exact gi_mul_31 hc hS hT
  · exact gi_mul_32 hc hS hT
  · exact gi_mul_33 hc hS hT

private theorem chr_eq_000 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 0 0 = (G M a Q 0 0 0).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * r ^ 2 * S ^ 2 * M - r * S ^ 2 * Q ^ 2 + 2 * S ^ 2 * s ^ 2 * M * a ^ 2 + S * M) * hS

private theorem chr_eq_001 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 0 1 = (G M a Q 0 0 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_002 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 0 2 = (G M a Q 0 0 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_003 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 0 3 = (G M a Q 0 0 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * r ^ 2 * S ^ 2 * s ^ 2 * M * a + r * S ^ 2 * s ^ 2 * Q ^ 2 * a - 2 * S ^ 2 * s ^ 4 * M
    * a ^ 3 - S * s ^ 2 * M * a) * hS

private theorem chr_eq_010 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 1 0 = (G M a Q 0 1 0).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_011 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 1 1 = (G M a Q 0 1 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_012 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 1 2 = (G M a Q 0 1 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_013 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 1 3 = (G M a Q 0 1 3).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_020 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 2 0 = (G M a Q 0 2 0).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_021 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 2 1 = (G M a Q 0 2 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_022 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 2 2 = (G M a Q 0 2 2).ev r c s S T := by
  em_unfold
  linear_combination
    (-r) * hS

private theorem chr_eq_023 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 2 3 = (G M a Q 0 2 3).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_030 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 3 0 = (G M a Q 0 3 0).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * r ^ 2 * S ^ 2 * s ^ 2 * M * a + r * S ^ 2 * s ^ 2 * Q ^ 2 * a - 2 * S ^ 2 * s ^ 4 * M
    * a ^ 3 - S * s ^ 2 * M * a) * hS

private theorem chr_eq_031 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 3 1 = (G M a Q 0 3 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_032 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 3 2 = (G M a Q 0 3 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_033 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 0 3 3 = (G M a Q 0 3 3).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * r ^ 2 * S ^ 2 * s ^ 4 * M * a ^ 2 - r * S ^ 2 * s ^ 4 * Q ^ 2 * a ^ 2 - r * s ^ 2 + 2 *
    S ^ 2 * s ^ 6 * M * a ^ 4 + S * s ^ 4 * M * a ^ 2) * hS

private theorem chr_eq_100 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 0 0 = (G M a Q 1 0 0).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * r ^ 2 * S ^ 2 * M - 4 * r * S ^ 2 * M ^ 2 - r * S ^ 2 * Q ^ 2 + 2 * S ^ 2 * s ^ 2 * M *
    a ^ 2 + 4 * S ^ 2 * M * Q ^ 2 + S * M) * hS

private theorem chr_eq_101 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 0 1 = (G M a Q 1 0 1).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * r ^ 2 * S ^ 2 * M + r * S ^ 2 * Q ^ 2 - S * M) * hS

private theorem chr_eq_102 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 0 2 = (G M a Q 1 0 2).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * c * r * S ^ 2 * s * M * a ^ 2 - c * S ^ 2 * s * Q ^ 2 * a ^ 2) * hS

private theorem chr_eq_103 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 0 3 = (G M a Q 1 0 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * r ^ 2 * S ^ 2 * s ^ 2 * M * a + 4 * r * S ^ 2 * s ^ 2 * M ^ 2 * a + r * S ^ 2 * s ^ 2
    * Q ^ 2 * a - 2 * S ^ 2 * s ^ 4 * M * a ^ 3 - 4 * S ^ 2 * s ^ 2 * M * Q ^ 2 * a - S * s ^ 2
    * M * a) * hS

private theorem chr_eq_110 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 1 0 = (G M a Q 1 1 0).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * r ^ 2 * S ^ 2 * M + r * S ^ 2 * Q ^ 2 - S * M) * hS

private theorem chr_eq_111 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 1 1 = (G M a Q 1 1 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_112 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 1 2 = (G M a Q 1 1 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_113 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 1 3 = (G M a Q 1 1 3).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * r ^ 2 * S ^ 2 * s ^ 2 * M * a - r * S ^ 2 * s ^ 2 * Q ^ 2 * a + S * s ^ 2 * M * a) * hS

private theorem chr_eq_120 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 2 0 = (G M a Q 1 2 0).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * c * r * S ^ 2 * s * M * a ^ 2 - c * S ^ 2 * s * Q ^ 2 * a ^ 2) * hS

private theorem chr_eq_121 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 2 1 = (G M a Q 1 2 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_122 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 2 2 = (G M a Q 1 2 2).ev r c s S T := by
  em_unfold
  linear_combination
    (-r + 2 * M) * hS

private theorem chr_eq_123 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 2 3 = (G M a Q 1 2 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * c * r * S ^ 2 * s ^ 3 * M * a ^ 3 - 2 * c * r * S * s * M * a + c * S ^ 2 * s ^ 3 * Q
    ^ 2 * a ^ 3 + c * S * s * Q ^ 2 * a) * hS

private theorem chr_eq_130 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 3 0 = (G M a Q 1 3 0).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * r ^ 2 * S ^ 2 * s ^ 2 * M * a + 4 * r * S ^ 2 * s ^ 2 * M ^ 2 * a + r * S ^ 2 * s ^ 2
    * Q ^ 2 * a - 2 * S ^ 2 * s ^ 4 * M * a ^ 3 - 4 * S ^ 2 * s ^ 2 * M * Q ^ 2 * a - S * s ^ 2
    * M * a) * hS

private theorem chr_eq_131 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 3 1 = (G M a Q 1 3 1).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * r ^ 2 * S ^ 2 * s ^ 2 * M * a - r * S ^ 2 * s ^ 2 * Q ^ 2 * a + S * s ^ 2 * M * a) * hS

private theorem chr_eq_132 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 3 2 = (G M a Q 1 3 2).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * c * r * S ^ 2 * s ^ 3 * M * a ^ 3 - 2 * c * r * S * s * M * a + c * S ^ 2 * s ^ 3 * Q
    ^ 2 * a ^ 3 + c * S * s * Q ^ 2 * a) * hS

private theorem chr_eq_133 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 1 3 3 = (G M a Q 1 3 3).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * r ^ 2 * S ^ 2 * s ^ 4 * M * a ^ 2 - 4 * r * S ^ 2 * s ^ 4 * M ^ 2 * a ^ 2 - r * S ^ 2 *
    s ^ 4 * Q ^ 2 * a ^ 2 - r * s ^ 2 + 2 * S ^ 2 * s ^ 6 * M * a ^ 4 + 4 * S ^ 2 * s ^ 4 * M *
    Q ^ 2 * a ^ 2 + S * s ^ 4 * M * a ^ 2 + 2 * s ^ 2 * M) * hS

private theorem chr_eq_200 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 0 0 = (G M a Q 2 0 0).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_201 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 0 1 = (G M a Q 2 0 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_202 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 0 2 = (G M a Q 2 0 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_203 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 0 3 = (G M a Q 2 0 3).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_210 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 1 0 = (G M a Q 2 1 0).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_211 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 1 1 = (G M a Q 2 1 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_212 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 1 2 = (G M a Q 2 1 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_213 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 1 3 = (G M a Q 2 1 3).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_220 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 2 0 = (G M a Q 2 2 0).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_221 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 2 1 = (G M a Q 2 2 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_222 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 2 2 = (G M a Q 2 2 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_223 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 2 3 = (G M a Q 2 2 3).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_230 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 3 0 = (G M a Q 2 3 0).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_231 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 3 1 = (G M a Q 2 3 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_232 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 3 2 = (G M a Q 2 3 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_233 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 2 3 3 = (G M a Q 2 3 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-c * s) * hS

private theorem chr_eq_300 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 0 0 = (G M a Q 3 0 0).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * S ^ 2 * M * a) * hS

private theorem chr_eq_301 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 0 1 = (G M a Q 3 0 1).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * T ^ 2 * S ^ 2 * s ^ 2 * M * a - 2 * S ^ 2 * M * a) * hS + (-r * T * S ^ 3 * s * Q ^ 2 *
    a - r * S ^ 3 * Q ^ 2 * a + 2 * T * S ^ 3 * s ^ 3 * M * a ^ 3 - 2 * T * S ^ 3 * s * M * a ^
    3 + T * S ^ 2 * s * M * a + 2 * S ^ 3 * s ^ 2 * M * a ^ 3 - 2 * S ^ 3 * M * a ^ 3 + S ^ 2 *
    M * a) * hT

private theorem chr_eq_302 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 0 2 = (G M a Q 3 0 2).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * c * r * T * S ^ 3 * s ^ 2 * M * a ^ 3 - 2 * c * r * T * S ^ 2 * M * a - 2 * c * r * S
    ^ 3 * s * M * a ^ 3 + c * T * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3 + c * T * S ^ 2 * Q ^ 2 * a + c
    * S ^ 3 * s * Q ^ 2 * a ^ 3) * hT

private theorem chr_eq_303 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 0 3 = (G M a Q 3 0 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * S ^ 2 * s ^ 2 * M * a ^ 2) * hS

private theorem chr_eq_310 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 1 0 = (G M a Q 3 1 0).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * T ^ 2 * S ^ 2 * s ^ 2 * M * a - 2 * S ^ 2 * M * a) * hS + (-r * T * S ^ 3 * s * Q ^ 2 *
    a - r * S ^ 3 * Q ^ 2 * a + 2 * T * S ^ 3 * s ^ 3 * M * a ^ 3 - 2 * T * S ^ 3 * s * M * a ^
    3 + T * S ^ 2 * s * M * a + 2 * S ^ 3 * s ^ 2 * M * a ^ 3 - 2 * S ^ 3 * M * a ^ 3 + S ^ 2 *
    M * a) * hT

private theorem chr_eq_311 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 1 1 = (G M a Q 3 1 1).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_312 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 1 2 = (G M a Q 3 1 2).ev r c s S T := by
  em_unfold
  linear_combination
    (-c * T * S * a) * hT

private theorem chr_eq_313 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 1 3 = (G M a Q 3 1 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * T ^ 2 * S ^ 2 * s ^ 4 * M * a ^ 2 + 2 * S ^ 2 * s ^ 2 * M * a ^ 2) * hS + (r * T * S ^
    3 * s ^ 3 * Q ^ 2 * a ^ 2 + r * T * S * s + r * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + r * S - 2 *
    T * S ^ 3 * s ^ 5 * M * a ^ 4 + 2 * T * S ^ 3 * s ^ 3 * M * a ^ 4 - T * S ^ 2 * s ^ 3 * M *
    a ^ 2 - 2 * S ^ 3 * s ^ 4 * M * a ^ 4 + 2 * S ^ 3 * s ^ 2 * M * a ^ 4 - S ^ 2 * s ^ 2 * M *
    a ^ 2) * hT

private theorem chr_eq_320 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 2 0 = (G M a Q 3 2 0).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * c * r * T * S ^ 3 * s ^ 2 * M * a ^ 3 - 2 * c * r * T * S ^ 2 * M * a - 2 * c * r * S
    ^ 3 * s * M * a ^ 3 + c * T * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3 + c * T * S ^ 2 * Q ^ 2 * a + c
    * S ^ 3 * s * Q ^ 2 * a ^ 3) * hT

private theorem chr_eq_321 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 2 1 = (G M a Q 3 2 1).ev r c s S T := by
  em_unfold
  linear_combination
    (-c * T * S * a) * hT

private theorem chr_eq_322 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 2 2 = (G M a Q 3 2 2).ev r c s S T := by
  em_unfold
  ring

private theorem chr_eq_323 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 2 3 = (G M a Q 3 2 3).ev r c s S T := by
  em_unfold
  linear_combination
    (c * T ^ 2 * s) * hS + (2 * c * r * T * S ^ 3 * s ^ 4 * M * a ^ 4 + 4 * c * r * T * S ^ 2 *
    s ^ 2 * M * a ^ 2 + 2 * c * r * S ^ 3 * s ^ 3 * M * a ^ 4 + 4 * c * r * S ^ 2 * s * M * a ^
    2 - c * T * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 4 - 2 * c * T * S ^ 2 * s ^ 2 * Q ^ 2 * a ^ 2 + c *
    T * S * s ^ 2 * a ^ 2 + c * T - c * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 4 - 2 * c * S ^ 2 * s * Q ^
    2 * a ^ 2 + c * S * s * a ^ 2) * hT

private theorem chr_eq_330 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 3 0 = (G M a Q 3 3 0).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * S ^ 2 * s ^ 2 * M * a ^ 2) * hS

private theorem chr_eq_331 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 3 1 = (G M a Q 3 3 1).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * T ^ 2 * S ^ 2 * s ^ 4 * M * a ^ 2 + 2 * S ^ 2 * s ^ 2 * M * a ^ 2) * hS + (r * T * S ^
    3 * s ^ 3 * Q ^ 2 * a ^ 2 + r * T * S * s + r * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + r * S - 2 *
    T * S ^ 3 * s ^ 5 * M * a ^ 4 + 2 * T * S ^ 3 * s ^ 3 * M * a ^ 4 - T * S ^ 2 * s ^ 3 * M *
    a ^ 2 - 2 * S ^ 3 * s ^ 4 * M * a ^ 4 + 2 * S ^ 3 * s ^ 2 * M * a ^ 4 - S ^ 2 * s ^ 2 * M *
    a ^ 2) * hT

private theorem chr_eq_332 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 3 2 = (G M a Q 3 3 2).ev r c s S T := by
  em_unfold
  linear_combination
    (c * T ^ 2 * s) * hS + (2 * c * r * T * S ^ 3 * s ^ 4 * M * a ^ 4 + 4 * c * r * T * S ^ 2 *
    s ^ 2 * M * a ^ 2 + 2 * c * r * S ^ 3 * s ^ 3 * M * a ^ 4 + 4 * c * r * S ^ 2 * s * M * a ^
    2 - c * T * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 4 - 2 * c * T * S ^ 2 * s ^ 2 * Q ^ 2 * a ^ 2 + c *
    T * S * s ^ 2 * a ^ 2 + c * T - c * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 4 - 2 * c * S ^ 2 * s * Q ^
    2 * a ^ 2 + c * S * s * a ^ 2) * hT

private theorem chr_eq_333 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    chr M a Q r c s S T 3 3 3 = (G M a Q 3 3 3).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * S ^ 2 * s ^ 4 * M * a ^ 3) * hS

/-- Verification of the table of Christoffel symbols. -/
theorem chr_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i j k : Fin 4) :
    chr M a Q r c s S T i j k = (G M a Q i j k).ev r c s S T := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact chr_eq_000 hc hS hT
  · exact chr_eq_001 hc hS hT
  · exact chr_eq_002 hc hS hT
  · exact chr_eq_003 hc hS hT
  · exact chr_eq_010 hc hS hT
  · exact chr_eq_011 hc hS hT
  · exact chr_eq_012 hc hS hT
  · exact chr_eq_013 hc hS hT
  · exact chr_eq_020 hc hS hT
  · exact chr_eq_021 hc hS hT
  · exact chr_eq_022 hc hS hT
  · exact chr_eq_023 hc hS hT
  · exact chr_eq_030 hc hS hT
  · exact chr_eq_031 hc hS hT
  · exact chr_eq_032 hc hS hT
  · exact chr_eq_033 hc hS hT
  · exact chr_eq_100 hc hS hT
  · exact chr_eq_101 hc hS hT
  · exact chr_eq_102 hc hS hT
  · exact chr_eq_103 hc hS hT
  · exact chr_eq_110 hc hS hT
  · exact chr_eq_111 hc hS hT
  · exact chr_eq_112 hc hS hT
  · exact chr_eq_113 hc hS hT
  · exact chr_eq_120 hc hS hT
  · exact chr_eq_121 hc hS hT
  · exact chr_eq_122 hc hS hT
  · exact chr_eq_123 hc hS hT
  · exact chr_eq_130 hc hS hT
  · exact chr_eq_131 hc hS hT
  · exact chr_eq_132 hc hS hT
  · exact chr_eq_133 hc hS hT
  · exact chr_eq_200 hc hS hT
  · exact chr_eq_201 hc hS hT
  · exact chr_eq_202 hc hS hT
  · exact chr_eq_203 hc hS hT
  · exact chr_eq_210 hc hS hT
  · exact chr_eq_211 hc hS hT
  · exact chr_eq_212 hc hS hT
  · exact chr_eq_213 hc hS hT
  · exact chr_eq_220 hc hS hT
  · exact chr_eq_221 hc hS hT
  · exact chr_eq_222 hc hS hT
  · exact chr_eq_223 hc hS hT
  · exact chr_eq_230 hc hS hT
  · exact chr_eq_231 hc hS hT
  · exact chr_eq_232 hc hS hT
  · exact chr_eq_233 hc hS hT
  · exact chr_eq_300 hc hS hT
  · exact chr_eq_301 hc hS hT
  · exact chr_eq_302 hc hS hT
  · exact chr_eq_303 hc hS hT
  · exact chr_eq_310 hc hS hT
  · exact chr_eq_311 hc hS hT
  · exact chr_eq_312 hc hS hT
  · exact chr_eq_313 hc hS hT
  · exact chr_eq_320 hc hS hT
  · exact chr_eq_321 hc hS hT
  · exact chr_eq_322 hc hS hT
  · exact chr_eq_323 hc hS hT
  · exact chr_eq_330 hc hS hT
  · exact chr_eq_331 hc hS hT
  · exact chr_eq_332 hc hS hT
  · exact chr_eq_333 hc hS hT

private theorem tr_eq_0 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (G M a Q k 0 k).ev r c s S T = (tr M a Q 0).ev r c s S T := by
  em_unfold
  ring

private theorem tr_eq_1 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (G M a Q k 1 k).ev r c s S T = (tr M a Q 1).ev r c s S T := by
  em_unfold
  ring

private theorem tr_eq_2 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (G M a Q k 2 k).ev r c s S T = (tr M a Q 2).ev r c s S T := by
  em_unfold
  ring

private theorem tr_eq_3 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ k, (G M a Q k 3 k).ev r c s S T = (tr M a Q 3).ev r c s S T := by
  em_unfold
  ring

/-- Verification of the trace. -/
theorem tr_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i : Fin 4) :
    ∑ k, (G M a Q k i k).ev r c s S T = (tr M a Q i).ev r c s S T := by
  fin_cases i
  · exact tr_eq_0 hc hS hT
  · exact tr_eq_1 hc hS hT
  · exact tr_eq_2 hc hS hT
  · exact tr_eq_3 hc hS hT

private theorem Fd_eq_00 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (pot M a Q 0) - D a r c s S T 0 (pot M a Q 0)
      = (Fd M a Q 0 0).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_01 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (pot M a Q 1) - D a r c s S T 1 (pot M a Q 0)
      = (Fd M a Q 0 1).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * S * Q) * hS

private theorem Fd_eq_02 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (pot M a Q 2) - D a r c s S T 2 (pot M a Q 0)
      = (Fd M a Q 0 2).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_03 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (pot M a Q 3) - D a r c s S T 3 (pot M a Q 0)
      = (Fd M a Q 0 3).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_10 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (pot M a Q 0) - D a r c s S T 0 (pot M a Q 1)
      = (Fd M a Q 1 0).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * S * Q) * hS

private theorem Fd_eq_11 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (pot M a Q 1) - D a r c s S T 1 (pot M a Q 1)
      = (Fd M a Q 1 1).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_12 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (pot M a Q 2) - D a r c s S T 2 (pot M a Q 1)
      = (Fd M a Q 1 2).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_13 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (pot M a Q 3) - D a r c s S T 3 (pot M a Q 1)
      = (Fd M a Q 1 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * S * s ^ 2 * Q * a) * hS

private theorem Fd_eq_20 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (pot M a Q 0) - D a r c s S T 0 (pot M a Q 2)
      = (Fd M a Q 2 0).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_21 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (pot M a Q 1) - D a r c s S T 1 (pot M a Q 2)
      = (Fd M a Q 2 1).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_22 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (pot M a Q 2) - D a r c s S T 2 (pot M a Q 2)
      = (Fd M a Q 2 2).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_23 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (pot M a Q 3) - D a r c s S T 3 (pot M a Q 2)
      = (Fd M a Q 2 3).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_30 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (pot M a Q 0) - D a r c s S T 0 (pot M a Q 3)
      = (Fd M a Q 3 0).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_31 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (pot M a Q 1) - D a r c s S T 1 (pot M a Q 3)
      = (Fd M a Q 3 1).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * S * s ^ 2 * Q * a) * hS

private theorem Fd_eq_32 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (pot M a Q 2) - D a r c s S T 2 (pot M a Q 3)
      = (Fd M a Q 3 2).ev r c s S T := by
  em_unfold
  ring

private theorem Fd_eq_33 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (pot M a Q 3) - D a r c s S T 3 (pot M a Q 3)
      = (Fd M a Q 3 3).ev r c s S T := by
  em_unfold
  ring

/-- `F = dA`. -/
theorem Fd_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i j : Fin 4) :
    D a r c s S T i (pot M a Q j) - D a r c s S T j (pot M a Q i)
      = (Fd M a Q i j).ev r c s S T := by
  fin_cases i <;> fin_cases j
  · exact Fd_eq_00 hc hS hT
  · exact Fd_eq_01 hc hS hT
  · exact Fd_eq_02 hc hS hT
  · exact Fd_eq_03 hc hS hT
  · exact Fd_eq_10 hc hS hT
  · exact Fd_eq_11 hc hS hT
  · exact Fd_eq_12 hc hS hT
  · exact Fd_eq_13 hc hS hT
  · exact Fd_eq_20 hc hS hT
  · exact Fd_eq_21 hc hS hT
  · exact Fd_eq_22 hc hS hT
  · exact Fd_eq_23 hc hS hT
  · exact Fd_eq_30 hc hS hT
  · exact Fd_eq_31 hc hS hT
  · exact Fd_eq_32 hc hS hT
  · exact Fd_eq_33 hc hS hT

private theorem Fu_eq_00 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 0 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 0 l).ev r c s S T = (Fu M a Q 0 0).ev r c s S T := by
  em_unfold
  ring

private theorem Fu_eq_01 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 0 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 1 l).ev r c s S T = (Fu M a Q 0 1).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * r ^ 2 * S ^ 3 * s ^ 2 * Q * a ^ 2 - 2 * r ^ 2 * S ^ 3 * Q * a ^ 2 + r ^ 2 * S ^ 2 * Q +
    2 * S ^ 3 * s ^ 2 * Q * a ^ 4 - 2 * S ^ 3 * Q * a ^ 4 + 2 * S ^ 2 * s ^ 2 * Q * a ^ 2 - S ^
    2 * Q * a ^ 2 + S * Q) * hS

private theorem Fu_eq_02 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 0 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 2 l).ev r c s S T = (Fu M a Q 0 2).ev r c s S T := by
  em_unfold
  ring

private theorem Fu_eq_03 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 0 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 3 l).ev r c s S T = (Fu M a Q 0 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * T ^ 2 * S ^ 3 * s ^ 4 * Q * a ^ 3 + 2 * T ^ 2 * S ^ 3 * s ^ 2 * Q * a ^ 3 - T ^ 2 * S
    ^ 2 * s ^ 2 * Q * a + 2 * S ^ 3 * s ^ 2 * Q * a ^ 3 - 2 * S ^ 3 * Q * a ^ 3 + S ^ 2 * Q * a)
    * hS + (-2 * T * S ^ 4 * s ^ 5 * Q * a ^ 5 + 2 * T * S ^ 4 * s ^ 3 * Q * a ^ 5 - 3 * T * S ^
    3 * s ^ 3 * Q * a ^ 3 + 2 * T * S ^ 3 * s * Q * a ^ 3 - T * S ^ 2 * s * Q * a - 2 * S ^ 4 *
    s ^ 4 * Q * a ^ 5 + 2 * S ^ 4 * s ^ 2 * Q * a ^ 5 - 3 * S ^ 3 * s ^ 2 * Q * a ^ 3 + 2 * S ^
    3 * Q * a ^ 3 - S ^ 2 * Q * a) * hT

private theorem Fu_eq_10 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 1 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 0 l).ev r c s S T = (Fu M a Q 1 0).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * r ^ 2 * S ^ 3 * s ^ 2 * Q * a ^ 2 + 2 * r ^ 2 * S ^ 3 * Q * a ^ 2 - r ^ 2 * S ^ 2 * Q
    - 2 * S ^ 3 * s ^ 2 * Q * a ^ 4 + 2 * S ^ 3 * Q * a ^ 4 - 2 * S ^ 2 * s ^ 2 * Q * a ^ 2 + S
    ^ 2 * Q * a ^ 2 - S * Q) * hS

private theorem Fu_eq_11 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 1 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 1 l).ev r c s S T = (Fu M a Q 1 1).ev r c s S T := by
  em_unfold
  ring

private theorem Fu_eq_12 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 1 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 2 l).ev r c s S T = (Fu M a Q 1 2).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * c * r * S ^ 3 * s * Q * a ^ 2) * hS

private theorem Fu_eq_13 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 1 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 3 l).ev r c s S T = (Fu M a Q 1 3).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * T ^ 2 * S ^ 3 * s ^ 4 * Q * a ^ 3 + 2 * T ^ 2 * S ^ 3 * s ^ 2 * Q * a ^ 3 - T ^ 2 * S
    ^ 2 * s ^ 2 * Q * a) * hS + (4 * r * T * S ^ 4 * s ^ 3 * M * Q * a ^ 3 - 4 * r * T * S ^ 4 *
    s * M * Q * a ^ 3 + 2 * r * T * S ^ 3 * s * M * Q * a + 4 * r * S ^ 4 * s ^ 2 * M * Q * a ^
    3 - 4 * r * S ^ 4 * M * Q * a ^ 3 + 2 * r * S ^ 3 * M * Q * a - 2 * T * S ^ 4 * s ^ 5 * Q *
    a ^ 5 - 2 * T * S ^ 4 * s ^ 3 * Q ^ 3 * a ^ 3 + 2 * T * S ^ 4 * s ^ 3 * Q * a ^ 5 + 2 * T *
    S ^ 4 * s * Q ^ 3 * a ^ 3 - 3 * T * S ^ 3 * s ^ 3 * Q * a ^ 3 - T * S ^ 3 * s * Q ^ 3 * a +
    2 * T * S ^ 3 * s * Q * a ^ 3 - T * S ^ 2 * s * Q * a - 2 * S ^ 4 * s ^ 4 * Q * a ^ 5 - 2 *
    S ^ 4 * s ^ 2 * Q ^ 3 * a ^ 3 + 2 * S ^ 4 * s ^ 2 * Q * a ^ 5 + 2 * S ^ 4 * Q ^ 3 * a ^ 3 -
    3 * S ^ 3 * s ^ 2 * Q * a ^ 3 - S ^ 3 * Q ^ 3 * a + 2 * S ^ 3 * Q * a ^ 3 - S ^ 2 * Q * a) *
    hT

private theorem Fu_eq_20 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 2 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 0 l).ev r c s S T = (Fu M a Q 2 0).ev r c s S T := by
  em_unfold
  ring

private theorem Fu_eq_21 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 2 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 1 l).ev r c s S T = (Fu M a Q 2 1).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * c * r * S ^ 3 * s * Q * a ^ 2) * hS

private theorem Fu_eq_22 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 2 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 2 l).ev r c s S T = (Fu M a Q 2 2).ev r c s S T := by
  em_unfold
  ring

private theorem Fu_eq_23 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 2 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 3 l).ev r c s S T = (Fu M a Q 2 3).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * c * r * T * S ^ 4 * s ^ 2 * Q * a ^ 3 + 2 * c * r * T * S ^ 3 * Q * a + 2 * c * r * S ^
    4 * s * Q * a ^ 3) * hT

private theorem Fu_eq_30 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 3 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 0 l).ev r c s S T = (Fu M a Q 3 0).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * T ^ 2 * S ^ 3 * s ^ 4 * Q * a ^ 3 - 2 * T ^ 2 * S ^ 3 * s ^ 2 * Q * a ^ 3 + T ^ 2 * S ^
    2 * s ^ 2 * Q * a - 2 * S ^ 3 * s ^ 2 * Q * a ^ 3 + 2 * S ^ 3 * Q * a ^ 3 - S ^ 2 * Q * a) *
    hS + (2 * T * S ^ 4 * s ^ 5 * Q * a ^ 5 - 2 * T * S ^ 4 * s ^ 3 * Q * a ^ 5 + 3 * T * S ^ 3
    * s ^ 3 * Q * a ^ 3 - 2 * T * S ^ 3 * s * Q * a ^ 3 + T * S ^ 2 * s * Q * a + 2 * S ^ 4 * s
    ^ 4 * Q * a ^ 5 - 2 * S ^ 4 * s ^ 2 * Q * a ^ 5 + 3 * S ^ 3 * s ^ 2 * Q * a ^ 3 - 2 * S ^ 3
    * Q * a ^ 3 + S ^ 2 * Q * a) * hT

private theorem Fu_eq_31 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 3 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 1 l).ev r c s S T = (Fu M a Q 3 1).ev r c s S T := by
  em_unfold
  linear_combination
    (2 * T ^ 2 * S ^ 3 * s ^ 4 * Q * a ^ 3 - 2 * T ^ 2 * S ^ 3 * s ^ 2 * Q * a ^ 3 + T ^ 2 * S ^
    2 * s ^ 2 * Q * a) * hS + (-4 * r * T * S ^ 4 * s ^ 3 * M * Q * a ^ 3 + 4 * r * T * S ^ 4 *
    s * M * Q * a ^ 3 - 2 * r * T * S ^ 3 * s * M * Q * a - 4 * r * S ^ 4 * s ^ 2 * M * Q * a ^
    3 + 4 * r * S ^ 4 * M * Q * a ^ 3 - 2 * r * S ^ 3 * M * Q * a + 2 * T * S ^ 4 * s ^ 5 * Q *
    a ^ 5 + 2 * T * S ^ 4 * s ^ 3 * Q ^ 3 * a ^ 3 - 2 * T * S ^ 4 * s ^ 3 * Q * a ^ 5 - 2 * T *
    S ^ 4 * s * Q ^ 3 * a ^ 3 + 3 * T * S ^ 3 * s ^ 3 * Q * a ^ 3 + T * S ^ 3 * s * Q ^ 3 * a -
    2 * T * S ^ 3 * s * Q * a ^ 3 + T * S ^ 2 * s * Q * a + 2 * S ^ 4 * s ^ 4 * Q * a ^ 5 + 2 *
    S ^ 4 * s ^ 2 * Q ^ 3 * a ^ 3 - 2 * S ^ 4 * s ^ 2 * Q * a ^ 5 - 2 * S ^ 4 * Q ^ 3 * a ^ 3 +
    3 * S ^ 3 * s ^ 2 * Q * a ^ 3 + S ^ 3 * Q ^ 3 * a - 2 * S ^ 3 * Q * a ^ 3 + S ^ 2 * Q * a) *
    hT

private theorem Fu_eq_32 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 3 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 2 l).ev r c s S T = (Fu M a Q 3 2).ev r c s S T := by
  em_unfold
  linear_combination
    (-2 * c * r * T * S ^ 4 * s ^ 2 * Q * a ^ 3 - 2 * c * r * T * S ^ 3 * Q * a - 2 * c * r * S
    ^ 4 * s * Q * a ^ 3) * hT

private theorem Fu_eq_33 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ l, ∑ k, (gi M a Q 3 k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q 3 l).ev r c s S T = (Fu M a Q 3 3).ev r c s S T := by
  em_unfold
  ring

/-- Raising the indices of `F`. -/
theorem Fu_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i j : Fin 4) :
    ∑ l, ∑ k, (gi M a Q i k).ev r c s S T * (Fd M a Q k l).ev r c s S T * (gi M a Q j l).ev r c s S T = (Fu M a Q i j).ev r c s S T := by
  fin_cases i <;> fin_cases j
  · exact Fu_eq_00 hc hS hT
  · exact Fu_eq_01 hc hS hT
  · exact Fu_eq_02 hc hS hT
  · exact Fu_eq_03 hc hS hT
  · exact Fu_eq_10 hc hS hT
  · exact Fu_eq_11 hc hS hT
  · exact Fu_eq_12 hc hS hT
  · exact Fu_eq_13 hc hS hT
  · exact Fu_eq_20 hc hS hT
  · exact Fu_eq_21 hc hS hT
  · exact Fu_eq_22 hc hS hT
  · exact Fu_eq_23 hc hS hT
  · exact Fu_eq_30 hc hS hT
  · exact Fu_eq_31 hc hS hT
  · exact Fu_eq_32 hc hS hT
  · exact Fu_eq_33 hc hS hT

/-- The invariant `F²`. -/
theorem fsq_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ∑ i, ∑ j, (Fd M a Q i j).ev r c s S T * (Fu M a Q i j).ev r c s S T = (fsq M a Q).ev r c s S T := by
  em_unfold
  linear_combination
    (8 * r ^ 2 * T * S ^ 5 * s ^ 3 * Q ^ 2 * a ^ 4 + 8 * r ^ 2 * T * S ^ 4 * s * Q ^ 2 * a ^ 2 -
    8 * r ^ 2 * S ^ 5 * s ^ 2 * Q ^ 2 * a ^ 4) * hc + (-8 * T * S ^ 4 * s ^ 5 * Q ^ 2 * a ^ 4 +
    8 * T * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 - 8 * T * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 2 + 8 * T * S ^
    3 * s * Q ^ 2 * a ^ 2 + 8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 - 8 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^
    4) * hS + (-8 * S ^ 5 * s ^ 6 * Q ^ 2 * a ^ 6 + 16 * S ^ 5 * s ^ 4 * Q ^ 2 * a ^ 6 - 8 * S ^
    5 * s ^ 2 * Q ^ 2 * a ^ 6 - 16 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 + 24 * S ^ 4 * s ^ 2 * Q ^ 2
    * a ^ 4 - 8 * S ^ 4 * Q ^ 2 * a ^ 4 - 8 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + 8 * S ^ 3 * Q ^ 2
    * a ^ 2) * hT

private theorem div_eq_0 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    dvg M a Q r c s S T 0 = 0 := by
  em_unfold
  linear_combination
    (2 * r * T * S ^ 3 * s * Q * a ^ 2 + 8 * r * S ^ 4 * s ^ 2 * Q * a ^ 4 + 2 * r * S ^ 3 * Q *
    a ^ 2) * hc + (-2 * r * S ^ 3 * s ^ 2 * Q * a ^ 2 + 2 * r * S ^ 3 * Q * a ^ 2) * hT

private theorem div_eq_1 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    dvg M a Q r c s S T 1 = 0 := by
  em_unfold
  ring

private theorem div_eq_2 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    dvg M a Q r c s S T 2 = 0 := by
  em_unfold
  ring

private theorem div_eq_3 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    dvg M a Q r c s S T 3 = 0 := by
  em_unfold
  linear_combination
    (8 * r * T * S ^ 4 * s * Q * a ^ 3) * hc + (-8 * r * S ^ 4 * s ^ 2 * Q * a ^ 3 + 8 * r * S ^
    4 * Q * a ^ 3 - 2 * r * S ^ 3 * Q * a) * hT

/-- `∇_μ F^{μν} = 0`. -/
theorem div_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i : Fin 4) :
    dvg M a Q r c s S T i = 0 := by
  fin_cases i
  · exact div_eq_0 hc hS hT
  · exact div_eq_1 hc hS hT
  · exact div_eq_2 hc hS hT
  · exact div_eq_3 hc hS hT

private theorem ein_eq_00 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 0 0 = str M a Q r c s S T 0 0 := by
  em_unfold
  linear_combination
    (8 * r ^ 2 * T * S ^ 5 * s ^ 3 * M ^ 2 * a ^ 4 + 8 * r ^ 2 * T * S ^ 4 * s * M ^ 2 * a ^ 2 -
    8 * r ^ 2 * S ^ 5 * s ^ 2 * M ^ 2 * a ^ 4 - 8 * r ^ 2 * S ^ 5 * s ^ 2 * Q ^ 2 * a ^ 4 - 8 *
    r * T * S ^ 5 * s ^ 3 * M * Q ^ 2 * a ^ 4 - 8 * r * T * S ^ 4 * s * M * Q ^ 2 * a ^ 2 - 2 *
    r * T * S ^ 3 * s * M * a ^ 2 + 8 * r * S ^ 5 * s ^ 2 * M * Q ^ 2 * a ^ 4 - 8 * r * S ^ 4 *
    s ^ 2 * M * a ^ 4 - 2 * r * S ^ 3 * M * a ^ 2 + 2 * T * S ^ 5 * s ^ 3 * Q ^ 4 * a ^ 4 + 2 *
    T * S ^ 4 * s * Q ^ 4 * a ^ 2 + T * S ^ 3 * s * Q ^ 2 * a ^ 2 - 2 * S ^ 5 * s ^ 2 * Q ^ 4 *
    a ^ 4 + 4 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4 + S ^ 3 * Q ^ 2 * a ^ 2) * hc + (-8 * T * S ^ 4 *
    s ^ 5 * M ^ 2 * a ^ 4 + 8 * T * S ^ 4 * s ^ 3 * M ^ 2 * a ^ 4 - 8 * T * S ^ 3 * s ^ 3 * M ^
    2 * a ^ 2 + 8 * T * S ^ 3 * s * M ^ 2 * a ^ 2 + 8 * S ^ 4 * s ^ 4 * M ^ 2 * a ^ 4 - 8 * S ^
    4 * s ^ 2 * M ^ 2 * a ^ 4 + 8 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4 - 8 * S ^ 4 * Q ^ 2 * a ^ 4 +
    16 * S ^ 3 * s ^ 2 * M ^ 2 * a ^ 2 - 4 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 - 16 * S ^ 3 * M ^ 2
    * a ^ 2 + 2 * S ^ 3 * Q ^ 4 + 8 * S ^ 3 * Q ^ 2 * a ^ 2 + 4 * S ^ 2 * M ^ 2) * hS + (8 * r *
    S ^ 5 * s ^ 4 * M * Q ^ 2 * a ^ 4 - 8 * r * S ^ 5 * s ^ 2 * M * Q ^ 2 * a ^ 4 + 8 * r * S ^
    4 * s ^ 2 * M * Q ^ 2 * a ^ 2 - 8 * r * S ^ 4 * M * Q ^ 2 * a ^ 2 + 2 * r * S ^ 3 * s ^ 2 *
    M * a ^ 2 - 2 * r * S ^ 3 * M * a ^ 2 - 8 * S ^ 5 * s ^ 6 * M ^ 2 * a ^ 6 + 16 * S ^ 5 * s ^
    4 * M ^ 2 * a ^ 6 - 2 * S ^ 5 * s ^ 4 * Q ^ 4 * a ^ 4 - 8 * S ^ 5 * s ^ 2 * M ^ 2 * a ^ 6 +
    2 * S ^ 5 * s ^ 2 * Q ^ 4 * a ^ 4 - 16 * S ^ 4 * s ^ 4 * M ^ 2 * a ^ 4 + 24 * S ^ 4 * s ^ 2
    * M ^ 2 * a ^ 4 - 2 * S ^ 4 * s ^ 2 * Q ^ 4 * a ^ 2 - 8 * S ^ 4 * M ^ 2 * a ^ 4 + 2 * S ^ 4
    * Q ^ 4 * a ^ 2 - 8 * S ^ 3 * s ^ 2 * M ^ 2 * a ^ 2 - S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + 8 * S
    ^ 3 * M ^ 2 * a ^ 2 + S ^ 3 * Q ^ 2 * a ^ 2) * hT

private theorem ein_eq_01 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 0 1 = str M a Q r c s S T 0 1 := by
  em_unfold
  linear_combination
    (2 * r * T * S ^ 4 * s ^ 3 * M * a ^ 4 + 4 * r * T * S ^ 3 * s * M * a ^ 2 - 2 * r * S ^ 4 *
    s ^ 2 * M * a ^ 4 - T * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 - 2 * T * S ^ 3 * s * Q ^ 2 * a ^ 2 +
    S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4) * hc + (8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 - 16 * S ^ 4 * s ^
    2 * Q ^ 2 * a ^ 4 + 8 * S ^ 4 * Q ^ 2 * a ^ 4 + 8 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 - 8 * S ^
    3 * Q ^ 2 * a ^ 2) * hS + (-2 * r * S ^ 4 * s ^ 4 * M * a ^ 4 + 2 * r * S ^ 4 * s ^ 2 * M *
    a ^ 4 - 4 * r * S ^ 3 * s ^ 2 * M * a ^ 2 + 4 * r * S ^ 3 * M * a ^ 2 + S ^ 4 * s ^ 4 * Q ^
    2 * a ^ 4 - S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4 + 2 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 - 2 * S ^ 3 *
    Q ^ 2 * a ^ 2) * hT

private theorem ein_eq_02 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 0 2 = str M a Q r c s S T 0 2 := by
  em_unfold
  linear_combination
    (-8 * c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 + 8 * c * r * S ^ 4 * s * Q ^ 2 * a ^ 4 - 4 * c
    * r * S ^ 3 * s * Q ^ 2 * a ^ 2 + 2 * c * T * S ^ 4 * s ^ 4 * M * Q ^ 2 * a ^ 4 + 2 * c * T
    * S ^ 3 * s ^ 2 * M * Q ^ 2 * a ^ 2 - 2 * c * S ^ 4 * s ^ 3 * M * Q ^ 2 * a ^ 4 - 2 * c * S
    ^ 3 * s * M * Q ^ 2 * a ^ 2) * hS + (-4 * c * r * S ^ 5 * s ^ 5 * M ^ 2 * a ^ 6 + 4 * c * r
    * S ^ 5 * s ^ 3 * M ^ 2 * a ^ 6 - c * r * S ^ 5 * s ^ 3 * Q ^ 4 * a ^ 4 - 2 * c * r * S ^ 4
    * s ^ 3 * M ^ 2 * a ^ 4 + c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 + 4 * c * S ^ 5 * s ^ 5 * M
    * Q ^ 2 * a ^ 6 - 4 * c * S ^ 5 * s ^ 3 * M * Q ^ 2 * a ^ 6 - 2 * c * S ^ 4 * s ^ 5 * M * a
    ^ 6 + 3 * c * S ^ 4 * s ^ 3 * M * Q ^ 2 * a ^ 4 + 2 * c * S ^ 4 * s ^ 3 * M * a ^ 6 - c * S
    ^ 3 * s ^ 3 * M * a ^ 4) * hT

private theorem ein_eq_03 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 0 3 = str M a Q r c s S T 0 3 := by
  em_unfold
  linear_combination
    (-4 * r ^ 2 * T * S ^ 5 * s ^ 5 * M ^ 2 * a ^ 5 - 8 * r ^ 2 * T * S ^ 4 * s ^ 3 * M ^ 2 * a
    ^ 3 + 4 * r ^ 2 * S ^ 5 * s ^ 4 * M ^ 2 * a ^ 5 + 8 * r ^ 2 * S ^ 5 * s ^ 4 * Q ^ 2 * a ^ 5
    + 8 * r ^ 2 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 3 + 4 * r * T * S ^ 5 * s ^ 5 * M * Q ^ 2 * a ^ 5
    + 8 * r * T * S ^ 4 * s ^ 3 * M * Q ^ 2 * a ^ 3 - 2 * r * T * S ^ 3 * s ^ 3 * M * a ^ 3 - 2
    * r * T * S ^ 2 * s * M * a - 4 * r * S ^ 5 * s ^ 4 * M * Q ^ 2 * a ^ 5 + 8 * r * S ^ 4 * s
    ^ 4 * M * a ^ 5 + 10 * r * S ^ 3 * s ^ 2 * M * a ^ 3 + 2 * r * S ^ 2 * M * a - T * S ^ 5 * s
    ^ 5 * Q ^ 4 * a ^ 5 - 2 * T * S ^ 4 * s ^ 3 * Q ^ 4 * a ^ 3 + T * S ^ 3 * s ^ 3 * Q ^ 2 * a
    ^ 3 + T * S ^ 2 * s * Q ^ 2 * a + S ^ 5 * s ^ 4 * Q ^ 4 * a ^ 5 - 4 * S ^ 4 * s ^ 4 * Q ^ 2
    * a ^ 5 - 5 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3 - S ^ 2 * Q ^ 2 * a) * hc + (4 * T * S ^ 4 * s ^
    7 * M ^ 2 * a ^ 5 - 4 * T * S ^ 4 * s ^ 5 * M ^ 2 * a ^ 5 + 8 * T * S ^ 3 * s ^ 5 * M ^ 2 *
    a ^ 3 - 8 * T * S ^ 3 * s ^ 3 * M ^ 2 * a ^ 3 - 4 * S ^ 4 * s ^ 6 * M ^ 2 * a ^ 5 + 4 * S ^
    4 * s ^ 4 * M ^ 2 * a ^ 5 - 8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 5 + 8 * S ^ 4 * s ^ 2 * Q ^ 2 *
    a ^ 5 - 16 * S ^ 3 * s ^ 4 * M ^ 2 * a ^ 3 - 4 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 3 + 16 * S ^ 3
    * s ^ 2 * M ^ 2 * a ^ 3 - 2 * S ^ 3 * s ^ 2 * Q ^ 4 * a - 4 * S ^ 2 * s ^ 2 * M ^ 2 * a - 2
    * S ^ 2 * s ^ 2 * Q ^ 2 * a) * hS + (-4 * r * S ^ 5 * s ^ 6 * M * Q ^ 2 * a ^ 5 + 4 * r * S
    ^ 5 * s ^ 4 * M * Q ^ 2 * a ^ 5 - 8 * r * S ^ 4 * s ^ 4 * M * Q ^ 2 * a ^ 3 + 8 * r * S ^ 4
    * s ^ 2 * M * Q ^ 2 * a ^ 3 + 2 * r * S ^ 3 * s ^ 4 * M * a ^ 3 - 2 * r * S ^ 3 * s ^ 2 * M
    * a ^ 3 + 2 * r * S ^ 2 * s ^ 2 * M * a - 2 * r * S ^ 2 * M * a + 4 * S ^ 5 * s ^ 8 * M ^ 2
    * a ^ 7 - 8 * S ^ 5 * s ^ 6 * M ^ 2 * a ^ 7 + S ^ 5 * s ^ 6 * Q ^ 4 * a ^ 5 + 4 * S ^ 5 * s
    ^ 4 * M ^ 2 * a ^ 7 - S ^ 5 * s ^ 4 * Q ^ 4 * a ^ 5 + 12 * S ^ 4 * s ^ 6 * M ^ 2 * a ^ 5 -
    20 * S ^ 4 * s ^ 4 * M ^ 2 * a ^ 5 + 2 * S ^ 4 * s ^ 4 * Q ^ 4 * a ^ 3 + 8 * S ^ 4 * s ^ 2 *
    M ^ 2 * a ^ 5 - 2 * S ^ 4 * s ^ 2 * Q ^ 4 * a ^ 3 + 8 * S ^ 3 * s ^ 4 * M ^ 2 * a ^ 3 - S ^
    3 * s ^ 4 * Q ^ 2 * a ^ 3 - 8 * S ^ 3 * s ^ 2 * M ^ 2 * a ^ 3 + S ^ 3 * s ^ 2 * Q ^ 2 * a ^
    3 - S ^ 2 * s ^ 2 * Q ^ 2 * a + S ^ 2 * Q ^ 2 * a) * hT

private theorem ein_eq_10 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 1 0 = str M a Q r c s S T 1 0 := by
  em_unfold
  linear_combination
    (2 * r * T * S ^ 4 * s ^ 3 * M * a ^ 4 + 4 * r * T * S ^ 3 * s * M * a ^ 2 - 2 * r * S ^ 4 *
    s ^ 2 * M * a ^ 4 - T * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 - 2 * T * S ^ 3 * s * Q ^ 2 * a ^ 2 +
    S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4) * hc + (8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 - 16 * S ^ 4 * s ^
    2 * Q ^ 2 * a ^ 4 + 8 * S ^ 4 * Q ^ 2 * a ^ 4 + 8 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 - 8 * S ^
    3 * Q ^ 2 * a ^ 2) * hS + (-2 * r * S ^ 4 * s ^ 4 * M * a ^ 4 + 2 * r * S ^ 4 * s ^ 2 * M *
    a ^ 4 - 4 * r * S ^ 3 * s ^ 2 * M * a ^ 2 + 4 * r * S ^ 3 * M * a ^ 2 + S ^ 4 * s ^ 4 * Q ^
    2 * a ^ 4 - S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4 + 2 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 - 2 * S ^ 3 *
    Q ^ 2 * a ^ 2) * hT

private theorem ein_eq_11 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 1 1 = str M a Q r c s S T 1 1 := by
  em_unfold
  linear_combination
    (2 * T * S ^ 2 * s * a ^ 2) * hc + (2 * S) * hS + (-8 * T * S ^ 5 * s ^ 7 * Q ^ 2 * a ^ 6 +
    16 * T * S ^ 5 * s ^ 5 * Q ^ 2 * a ^ 6 - 8 * T * S ^ 5 * s ^ 3 * Q ^ 2 * a ^ 6 - 8 * T * S ^
    4 * s ^ 5 * Q ^ 2 * a ^ 4 + 8 * T * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 - 2 * T * S ^ 3 * s ^ 3 *
    Q ^ 2 * a ^ 2 - 8 * S ^ 5 * s ^ 6 * Q ^ 2 * a ^ 6 + 16 * S ^ 5 * s ^ 4 * Q ^ 2 * a ^ 6 - 8 *
    S ^ 5 * s ^ 2 * Q ^ 2 * a ^ 6 - 8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 + 8 * S ^ 4 * s ^ 2 * Q ^
    2 * a ^ 4 - 2 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 - 2 * S ^ 2 * s ^ 2 * a ^ 2 + 2 * S ^ 2 * a ^
    2) * hT

private theorem ein_eq_12 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 1 2 = str M a Q r c s S T 1 2 := by
  em_unfold
  linear_combination
    (2 * c * T * S ^ 2 * s ^ 2 * M * a ^ 2 - 2 * c * S ^ 2 * s * M * a ^ 2) * hS + (8 * c * r *
    T * S ^ 5 * s ^ 6 * Q ^ 2 * a ^ 6 - 8 * c * r * T * S ^ 5 * s ^ 4 * Q ^ 2 * a ^ 6 + 12 * c *
    r * T * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 - 8 * c * r * T * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4 + 4 *
    c * r * T * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + 8 * c * r * S ^ 5 * s ^ 5 * Q ^ 2 * a ^ 6 - 8 *
    c * r * S ^ 5 * s ^ 3 * Q ^ 2 * a ^ 6 + 12 * c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 - 8 * c *
    r * S ^ 4 * s * Q ^ 2 * a ^ 4 + 2 * c * r * S ^ 3 * s * Q ^ 2 * a ^ 2 + c * r * S ^ 2 * s *
    a ^ 2 + 4 * c * S ^ 3 * s ^ 3 * M * a ^ 4 - 4 * c * S ^ 3 * s * M * a ^ 4 + 3 * c * S ^ 2 *
    s * M * a ^ 2) * hT

private theorem ein_eq_13 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 1 3 = str M a Q r c s S T 1 3 := by
  em_unfold
  linear_combination
    (-2 * r * T * S ^ 4 * s ^ 5 * M * a ^ 5 - 4 * r * T * S ^ 3 * s ^ 3 * M * a ^ 3 + 2 * r * S
    ^ 4 * s ^ 4 * M * a ^ 5 + T * S ^ 4 * s ^ 5 * Q ^ 2 * a ^ 5 + 2 * T * S ^ 3 * s ^ 3 * Q ^ 2
    * a ^ 3 - T * S ^ 2 * s ^ 3 * a ^ 3 - T * S * s * a - S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 5 + S ^ 2
    * s ^ 2 * a ^ 3 + S * a) * hc + (-8 * S ^ 4 * s ^ 6 * Q ^ 2 * a ^ 5 + 16 * S ^ 4 * s ^ 4 * Q
    ^ 2 * a ^ 5 - 8 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 5 - 8 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 3 + 8 * S
    ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3) * hS + (2 * r * S ^ 4 * s ^ 6 * M * a ^ 5 - 2 * r * S ^ 4 * s ^
    4 * M * a ^ 5 + 4 * r * S ^ 3 * s ^ 4 * M * a ^ 3 - 4 * r * S ^ 3 * s ^ 2 * M * a ^ 3 - S ^
    4 * s ^ 6 * Q ^ 2 * a ^ 5 + S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 5 - 2 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^
    3 + 2 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3 + S ^ 2 * s ^ 4 * a ^ 3 - S ^ 2 * s ^ 2 * a ^ 3 + S *
    s ^ 2 * a - S * a) * hT

private theorem ein_eq_20 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 2 0 = str M a Q r c s S T 2 0 := by
  em_unfold
  linear_combination
    (-8 * c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 + 8 * c * r * S ^ 4 * s * Q ^ 2 * a ^ 4 - 4 * c
    * r * S ^ 3 * s * Q ^ 2 * a ^ 2 + 2 * c * T * S ^ 4 * s ^ 4 * M * Q ^ 2 * a ^ 4 + 2 * c * T
    * S ^ 3 * s ^ 2 * M * Q ^ 2 * a ^ 2 - 2 * c * S ^ 4 * s ^ 3 * M * Q ^ 2 * a ^ 4 - 2 * c * S
    ^ 3 * s * M * Q ^ 2 * a ^ 2) * hS + (-4 * c * r * S ^ 5 * s ^ 5 * M ^ 2 * a ^ 6 + 4 * c * r
    * S ^ 5 * s ^ 3 * M ^ 2 * a ^ 6 - c * r * S ^ 5 * s ^ 3 * Q ^ 4 * a ^ 4 - 2 * c * r * S ^ 4
    * s ^ 3 * M ^ 2 * a ^ 4 + c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 + 4 * c * S ^ 5 * s ^ 5 * M
    * Q ^ 2 * a ^ 6 - 4 * c * S ^ 5 * s ^ 3 * M * Q ^ 2 * a ^ 6 - 2 * c * S ^ 4 * s ^ 5 * M * a
    ^ 6 + 3 * c * S ^ 4 * s ^ 3 * M * Q ^ 2 * a ^ 4 + 2 * c * S ^ 4 * s ^ 3 * M * a ^ 6 - c * S
    ^ 3 * s ^ 3 * M * a ^ 4) * hT

private theorem ein_eq_21 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 2 1 = str M a Q r c s S T 2 1 := by
  em_unfold
  linear_combination
    (2 * c * T * S ^ 2 * s ^ 2 * M * a ^ 2 - 2 * c * S ^ 2 * s * M * a ^ 2) * hS + (8 * c * r *
    T * S ^ 5 * s ^ 6 * Q ^ 2 * a ^ 6 - 8 * c * r * T * S ^ 5 * s ^ 4 * Q ^ 2 * a ^ 6 + 12 * c *
    r * T * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 - 8 * c * r * T * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4 + 4 *
    c * r * T * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + 8 * c * r * S ^ 5 * s ^ 5 * Q ^ 2 * a ^ 6 - 8 *
    c * r * S ^ 5 * s ^ 3 * Q ^ 2 * a ^ 6 + 12 * c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 4 - 8 * c *
    r * S ^ 4 * s * Q ^ 2 * a ^ 4 + 2 * c * r * S ^ 3 * s * Q ^ 2 * a ^ 2 + c * r * S ^ 2 * s *
    a ^ 2 + 4 * c * S ^ 3 * s ^ 3 * M * a ^ 4 - 4 * c * S ^ 3 * s * M * a ^ 4 + 3 * c * S ^ 2 *
    s * M * a ^ 2) * hT

private theorem ein_eq_22 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 2 2 = str M a Q r c s S T 2 2 := by
  em_unfold
  linear_combination
    (-8 * r ^ 2 * T ^ 2 * S ^ 5 * s ^ 6 * Q ^ 2 * a ^ 6 - 16 * r ^ 2 * T ^ 2 * S ^ 4 * s ^ 4 * Q
    ^ 2 * a ^ 4 - 8 * r ^ 2 * T ^ 2 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + 8 * r ^ 2 * T * S ^ 4 * s
    ^ 3 * M ^ 2 * a ^ 4 + 8 * r ^ 2 * S ^ 5 * s ^ 4 * Q ^ 2 * a ^ 6 - 8 * r ^ 2 * S ^ 4 * s ^ 2
    * M ^ 2 * a ^ 4 + 16 * r ^ 2 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 4 - 8 * r * T * S ^ 4 * s ^ 3 * M
    * Q ^ 2 * a ^ 4 - 4 * r * T * S ^ 2 * s * M * a ^ 2 + 8 * r * S ^ 4 * s ^ 2 * M * Q ^ 2 * a
    ^ 4 + 2 * T * S ^ 4 * s ^ 3 * Q ^ 4 * a ^ 4 + 2 * T * S ^ 2 * s * Q ^ 2 * a ^ 2 - T * S * s
    * a ^ 2 - 8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 6 - 2 * S ^ 4 * s ^ 2 * Q ^ 4 * a ^ 4 + 16 * S ^ 4
    * s ^ 2 * Q ^ 2 * a ^ 6 - 8 * S ^ 4 * Q ^ 2 * a ^ 6 - 8 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 4 + 8
    * S ^ 3 * Q ^ 2 * a ^ 4 + 2 * S ^ 2 * s ^ 2 * a ^ 4 - S ^ 2 * Q ^ 2 * a ^ 2 + S * a ^ 2) *
    hc + (8 * T ^ 2 * S ^ 4 * s ^ 8 * Q ^ 2 * a ^ 6 - 8 * T ^ 2 * S ^ 4 * s ^ 6 * Q ^ 2 * a ^ 6
    + 16 * T ^ 2 * S ^ 3 * s ^ 6 * Q ^ 2 * a ^ 4 - 16 * T ^ 2 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 4 +
    8 * T ^ 2 * S ^ 2 * s ^ 4 * Q ^ 2 * a ^ 2 - 8 * T ^ 2 * S ^ 2 * s ^ 2 * Q ^ 2 * a ^ 2 - 8 *
    T * S ^ 3 * s ^ 5 * M ^ 2 * a ^ 4 + 8 * T * S ^ 3 * s ^ 3 * M ^ 2 * a ^ 4 - 8 * S ^ 4 * s ^
    6 * Q ^ 2 * a ^ 6 + 8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 6 + 8 * S ^ 3 * s ^ 4 * M ^ 2 * a ^ 4 -
    24 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 4 - 8 * S ^ 3 * s ^ 2 * M ^ 2 * a ^ 4 + 32 * S ^ 3 * s ^ 2
    * Q ^ 2 * a ^ 4 - 8 * S ^ 3 * Q ^ 2 * a ^ 4 - 8 * S ^ 2 * s ^ 2 * Q ^ 2 * a ^ 2 + 8 * S ^ 2
    * Q ^ 2 * a ^ 2 + 2 * S * s ^ 2 * a ^ 2 + S * Q ^ 2) * hS + (8 * r * S ^ 4 * s ^ 4 * M * Q ^
    2 * a ^ 4 - 8 * r * S ^ 4 * s ^ 2 * M * Q ^ 2 * a ^ 4 + 4 * r * S ^ 2 * s ^ 2 * M * a ^ 2 -
    4 * r * S ^ 2 * M * a ^ 2 + 8 * T * S ^ 5 * s ^ 9 * Q ^ 2 * a ^ 8 - 16 * T * S ^ 5 * s ^ 7 *
    Q ^ 2 * a ^ 8 + 8 * T * S ^ 5 * s ^ 5 * Q ^ 2 * a ^ 8 + 24 * T * S ^ 4 * s ^ 7 * Q ^ 2 * a ^
    6 - 40 * T * S ^ 4 * s ^ 5 * Q ^ 2 * a ^ 6 + 16 * T * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 6 + 24 * T
    * S ^ 3 * s ^ 5 * Q ^ 2 * a ^ 4 - 32 * T * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 4 + 8 * T * S ^ 3 * s
    * Q ^ 2 * a ^ 4 + 8 * T * S ^ 2 * s ^ 3 * Q ^ 2 * a ^ 2 - 8 * T * S ^ 2 * s * Q ^ 2 * a ^ 2
    + 8 * S ^ 5 * s ^ 8 * Q ^ 2 * a ^ 8 - 16 * S ^ 5 * s ^ 6 * Q ^ 2 * a ^ 8 + 8 * S ^ 5 * s ^ 4
    * Q ^ 2 * a ^ 8 - 8 * S ^ 4 * s ^ 6 * M ^ 2 * a ^ 6 + 24 * S ^ 4 * s ^ 6 * Q ^ 2 * a ^ 6 +
    16 * S ^ 4 * s ^ 4 * M ^ 2 * a ^ 6 - 2 * S ^ 4 * s ^ 4 * Q ^ 4 * a ^ 4 - 40 * S ^ 4 * s ^ 4
    * Q ^ 2 * a ^ 6 - 8 * S ^ 4 * s ^ 2 * M ^ 2 * a ^ 6 + 2 * S ^ 4 * s ^ 2 * Q ^ 4 * a ^ 4 + 16
    * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 6 - 8 * S ^ 3 * s ^ 4 * M ^ 2 * a ^ 4 + 24 * S ^ 3 * s ^ 4 * Q
    ^ 2 * a ^ 4 + 8 * S ^ 3 * s ^ 2 * M ^ 2 * a ^ 4 - 32 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 4 + 8 * S
    ^ 3 * Q ^ 2 * a ^ 4 + 6 * S ^ 2 * s ^ 2 * Q ^ 2 * a ^ 2 - 6 * S ^ 2 * Q ^ 2 * a ^ 2 + S * s
    ^ 2 * a ^ 2 - S * a ^ 2 + 1) * hT

private theorem ein_eq_23 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 2 3 = str M a Q r c s S T 2 3 := by
  em_unfold
  linear_combination
    (8 * c * r * S ^ 4 * s ^ 5 * Q ^ 2 * a ^ 5 - 8 * c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 5 + 4 *
    c * r * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 3 - 2 * c * T * S ^ 4 * s ^ 6 * M * Q ^ 2 * a ^ 5 - 2 *
    c * T * S ^ 3 * s ^ 4 * M * Q ^ 2 * a ^ 3 - 2 * c * T * S ^ 2 * s ^ 4 * M * a ^ 3 - 2 * c *
    T * S * s ^ 2 * M * a + 2 * c * S ^ 4 * s ^ 5 * M * Q ^ 2 * a ^ 5 + 2 * c * S ^ 3 * s ^ 3 *
    M * Q ^ 2 * a ^ 3 + 2 * c * S ^ 2 * s ^ 3 * M * a ^ 3 + 2 * c * S * s * M * a) * hS + (4 * c
    * r * S ^ 5 * s ^ 7 * M ^ 2 * a ^ 7 - 4 * c * r * S ^ 5 * s ^ 5 * M ^ 2 * a ^ 7 + c * r * S
    ^ 5 * s ^ 5 * Q ^ 4 * a ^ 5 + 2 * c * r * S ^ 4 * s ^ 5 * M ^ 2 * a ^ 5 - c * r * S ^ 4 * s
    ^ 5 * Q ^ 2 * a ^ 5 + c * r * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 3 - c * r * S ^ 2 * s ^ 3 * a ^ 3
    - 4 * c * S ^ 5 * s ^ 7 * M * Q ^ 2 * a ^ 7 + 4 * c * S ^ 5 * s ^ 5 * M * Q ^ 2 * a ^ 7 + 2
    * c * S ^ 4 * s ^ 7 * M * a ^ 7 - 3 * c * S ^ 4 * s ^ 5 * M * Q ^ 2 * a ^ 5 - 2 * c * S ^ 4
    * s ^ 5 * M * a ^ 7 - c * S ^ 3 * s ^ 5 * M * a ^ 5 + 2 * c * S ^ 3 * s ^ 3 * M * a ^ 5 - 2
    * c * S ^ 2 * s ^ 3 * M * a ^ 3) * hT

private theorem ein_eq_30 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 3 0 = str M a Q r c s S T 3 0 := by
  em_unfold
  linear_combination
    (-4 * r ^ 2 * T * S ^ 5 * s ^ 5 * M ^ 2 * a ^ 5 - 8 * r ^ 2 * T * S ^ 4 * s ^ 3 * M ^ 2 * a
    ^ 3 + 4 * r ^ 2 * S ^ 5 * s ^ 4 * M ^ 2 * a ^ 5 + 8 * r ^ 2 * S ^ 5 * s ^ 4 * Q ^ 2 * a ^ 5
    + 8 * r ^ 2 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 3 + 4 * r * T * S ^ 5 * s ^ 5 * M * Q ^ 2 * a ^ 5
    + 8 * r * T * S ^ 4 * s ^ 3 * M * Q ^ 2 * a ^ 3 - 2 * r * T * S ^ 3 * s ^ 3 * M * a ^ 3 - 2
    * r * T * S ^ 2 * s * M * a - 4 * r * S ^ 5 * s ^ 4 * M * Q ^ 2 * a ^ 5 + 8 * r * S ^ 4 * s
    ^ 4 * M * a ^ 5 + 10 * r * S ^ 3 * s ^ 2 * M * a ^ 3 + 2 * r * S ^ 2 * M * a - T * S ^ 5 * s
    ^ 5 * Q ^ 4 * a ^ 5 - 2 * T * S ^ 4 * s ^ 3 * Q ^ 4 * a ^ 3 + T * S ^ 3 * s ^ 3 * Q ^ 2 * a
    ^ 3 + T * S ^ 2 * s * Q ^ 2 * a + S ^ 5 * s ^ 4 * Q ^ 4 * a ^ 5 - 4 * S ^ 4 * s ^ 4 * Q ^ 2
    * a ^ 5 - 5 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3 - S ^ 2 * Q ^ 2 * a) * hc + (4 * T * S ^ 4 * s ^
    7 * M ^ 2 * a ^ 5 - 4 * T * S ^ 4 * s ^ 5 * M ^ 2 * a ^ 5 + 8 * T * S ^ 3 * s ^ 5 * M ^ 2 *
    a ^ 3 - 8 * T * S ^ 3 * s ^ 3 * M ^ 2 * a ^ 3 - 4 * S ^ 4 * s ^ 6 * M ^ 2 * a ^ 5 + 4 * S ^
    4 * s ^ 4 * M ^ 2 * a ^ 5 - 8 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 5 + 8 * S ^ 4 * s ^ 2 * Q ^ 2 *
    a ^ 5 - 16 * S ^ 3 * s ^ 4 * M ^ 2 * a ^ 3 - 4 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 3 + 16 * S ^ 3
    * s ^ 2 * M ^ 2 * a ^ 3 - 2 * S ^ 3 * s ^ 2 * Q ^ 4 * a - 4 * S ^ 2 * s ^ 2 * M ^ 2 * a - 2
    * S ^ 2 * s ^ 2 * Q ^ 2 * a) * hS + (-4 * r * S ^ 5 * s ^ 6 * M * Q ^ 2 * a ^ 5 + 4 * r * S
    ^ 5 * s ^ 4 * M * Q ^ 2 * a ^ 5 - 8 * r * S ^ 4 * s ^ 4 * M * Q ^ 2 * a ^ 3 + 8 * r * S ^ 4
    * s ^ 2 * M * Q ^ 2 * a ^ 3 + 2 * r * S ^ 3 * s ^ 4 * M * a ^ 3 - 2 * r * S ^ 3 * s ^ 2 * M
    * a ^ 3 + 2 * r * S ^ 2 * s ^ 2 * M * a - 2 * r * S ^ 2 * M * a + 4 * S ^ 5 * s ^ 8 * M ^ 2
    * a ^ 7 - 8 * S ^ 5 * s ^ 6 * M ^ 2 * a ^ 7 + S ^ 5 * s ^ 6 * Q ^ 4 * a ^ 5 + 4 * S ^ 5 * s
    ^ 4 * M ^ 2 * a ^ 7 - S ^ 5 * s ^ 4 * Q ^ 4 * a ^ 5 + 12 * S ^ 4 * s ^ 6 * M ^ 2 * a ^ 5 -
    20 * S ^ 4 * s ^ 4 * M ^ 2 * a ^ 5 + 2 * S ^ 4 * s ^ 4 * Q ^ 4 * a ^ 3 + 8 * S ^ 4 * s ^ 2 *
    M ^ 2 * a ^ 5 - 2 * S ^ 4 * s ^ 2 * Q ^ 4 * a ^ 3 + 8 * S ^ 3 * s ^ 4 * M ^ 2 * a ^ 3 - S ^
    3 * s ^ 4 * Q ^ 2 * a ^ 3 - 8 * S ^ 3 * s ^ 2 * M ^ 2 * a ^ 3 + S ^ 3 * s ^ 2 * Q ^ 2 * a ^
    3 - S ^ 2 * s ^ 2 * Q ^ 2 * a + S ^ 2 * Q ^ 2 * a) * hT

private theorem ein_eq_31 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 3 1 = str M a Q r c s S T 3 1 := by
  em_unfold
  linear_combination
    (-2 * r * T * S ^ 4 * s ^ 5 * M * a ^ 5 - 4 * r * T * S ^ 3 * s ^ 3 * M * a ^ 3 + 2 * r * S
    ^ 4 * s ^ 4 * M * a ^ 5 + T * S ^ 4 * s ^ 5 * Q ^ 2 * a ^ 5 + 2 * T * S ^ 3 * s ^ 3 * Q ^ 2
    * a ^ 3 - T * S ^ 2 * s ^ 3 * a ^ 3 - T * S * s * a - S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 5 + S ^ 2
    * s ^ 2 * a ^ 3 + S * a) * hc + (-8 * S ^ 4 * s ^ 6 * Q ^ 2 * a ^ 5 + 16 * S ^ 4 * s ^ 4 * Q
    ^ 2 * a ^ 5 - 8 * S ^ 4 * s ^ 2 * Q ^ 2 * a ^ 5 - 8 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 3 + 8 * S
    ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3) * hS + (2 * r * S ^ 4 * s ^ 6 * M * a ^ 5 - 2 * r * S ^ 4 * s ^
    4 * M * a ^ 5 + 4 * r * S ^ 3 * s ^ 4 * M * a ^ 3 - 4 * r * S ^ 3 * s ^ 2 * M * a ^ 3 - S ^
    4 * s ^ 6 * Q ^ 2 * a ^ 5 + S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 5 - 2 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^
    3 + 2 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 3 + S ^ 2 * s ^ 4 * a ^ 3 - S ^ 2 * s ^ 2 * a ^ 3 + S *
    s ^ 2 * a - S * a) * hT

private theorem ein_eq_32 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 3 2 = str M a Q r c s S T 3 2 := by
  em_unfold
  linear_combination
    (8 * c * r * S ^ 4 * s ^ 5 * Q ^ 2 * a ^ 5 - 8 * c * r * S ^ 4 * s ^ 3 * Q ^ 2 * a ^ 5 + 4 *
    c * r * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 3 - 2 * c * T * S ^ 4 * s ^ 6 * M * Q ^ 2 * a ^ 5 - 2 *
    c * T * S ^ 3 * s ^ 4 * M * Q ^ 2 * a ^ 3 - 2 * c * T * S ^ 2 * s ^ 4 * M * a ^ 3 - 2 * c *
    T * S * s ^ 2 * M * a + 2 * c * S ^ 4 * s ^ 5 * M * Q ^ 2 * a ^ 5 + 2 * c * S ^ 3 * s ^ 3 *
    M * Q ^ 2 * a ^ 3 + 2 * c * S ^ 2 * s ^ 3 * M * a ^ 3 + 2 * c * S * s * M * a) * hS + (4 * c
    * r * S ^ 5 * s ^ 7 * M ^ 2 * a ^ 7 - 4 * c * r * S ^ 5 * s ^ 5 * M ^ 2 * a ^ 7 + c * r * S
    ^ 5 * s ^ 5 * Q ^ 4 * a ^ 5 + 2 * c * r * S ^ 4 * s ^ 5 * M ^ 2 * a ^ 5 - c * r * S ^ 4 * s
    ^ 5 * Q ^ 2 * a ^ 5 + c * r * S ^ 3 * s ^ 3 * Q ^ 2 * a ^ 3 - c * r * S ^ 2 * s ^ 3 * a ^ 3
    - 4 * c * S ^ 5 * s ^ 7 * M * Q ^ 2 * a ^ 7 + 4 * c * S ^ 5 * s ^ 5 * M * Q ^ 2 * a ^ 7 + 2
    * c * S ^ 4 * s ^ 7 * M * a ^ 7 - 3 * c * S ^ 4 * s ^ 5 * M * Q ^ 2 * a ^ 5 - 2 * c * S ^ 4
    * s ^ 5 * M * a ^ 7 - c * S ^ 3 * s ^ 5 * M * a ^ 5 + 2 * c * S ^ 3 * s ^ 3 * M * a ^ 5 - 2
    * c * S ^ 2 * s ^ 3 * M * a ^ 3) * hT

private theorem ein_eq_33 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    ric M a Q r c s S T 3 3 = str M a Q r c s S T 3 3 := by
  em_unfold
  linear_combination
    (-8 * r ^ 2 * S ^ 5 * s ^ 6 * Q ^ 2 * a ^ 6 + 8 * r ^ 2 * S ^ 4 * s ^ 4 * M ^ 2 * a ^ 4 - 16
    * r ^ 2 * S ^ 4 * s ^ 4 * Q ^ 2 * a ^ 4 - 8 * r ^ 2 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 2 + 2 * r
    * T * S ^ 3 * s ^ 5 * M * a ^ 4 + 4 * r * T * S ^ 2 * s ^ 3 * M * a ^ 2 - 8 * r * S ^ 4 * s
    ^ 6 * M * a ^ 6 - 8 * r * S ^ 4 * s ^ 4 * M * Q ^ 2 * a ^ 4 - 14 * r * S ^ 3 * s ^ 4 * M * a
    ^ 4 - 8 * r * S ^ 2 * s ^ 2 * M * a ^ 2 - T * S ^ 3 * s ^ 5 * Q ^ 2 * a ^ 4 - 2 * T * S ^ 2
    * s ^ 3 * Q ^ 2 * a ^ 2 + T * S * s ^ 3 * a ^ 2 + T * s + 4 * S ^ 4 * s ^ 6 * Q ^ 2 * a ^ 6
    + 2 * S ^ 4 * s ^ 4 * Q ^ 4 * a ^ 4 + 7 * S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 4 + 4 * S ^ 2 * s ^ 2
    * Q ^ 2 * a ^ 2 - S * s ^ 2 * a ^ 2 - 1) * hc + (8 * S ^ 4 * s ^ 6 * Q ^ 2 * a ^ 6 - 8 * S ^
    4 * s ^ 4 * Q ^ 2 * a ^ 6 + 8 * S ^ 3 * s ^ 6 * M ^ 2 * a ^ 4 + 4 * S ^ 3 * s ^ 6 * Q ^ 2 *
    a ^ 4 - 8 * S ^ 3 * s ^ 4 * M ^ 2 * a ^ 4 + 2 * S ^ 3 * s ^ 4 * Q ^ 4 * a ^ 2 + 8 * S ^ 3 *
    s ^ 4 * Q ^ 2 * a ^ 4 - 8 * S ^ 3 * s ^ 2 * Q ^ 2 * a ^ 4 + 4 * S ^ 2 * s ^ 4 * M ^ 2 * a ^
    2 + 4 * S ^ 2 * s ^ 4 * Q ^ 2 * a ^ 2 + S * s ^ 2 * Q ^ 2) * hS + (-2 * r * S ^ 3 * s ^ 6 *
    M * a ^ 4 + 2 * r * S ^ 3 * s ^ 4 * M * a ^ 4 - 4 * r * S ^ 2 * s ^ 4 * M * a ^ 2 + 4 * r *
    S ^ 2 * s ^ 2 * M * a ^ 2 + S ^ 3 * s ^ 6 * Q ^ 2 * a ^ 4 - S ^ 3 * s ^ 4 * Q ^ 2 * a ^ 4 +
    2 * S ^ 2 * s ^ 4 * Q ^ 2 * a ^ 2 - 2 * S ^ 2 * s ^ 2 * Q ^ 2 * a ^ 2 - S * s ^ 4 * a ^ 2 +
    S * s ^ 2 * a ^ 2 - s ^ 2 + 1) * hT

/-- The Einstein equation. -/
theorem ein_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i j : Fin 4) :
    ric M a Q r c s S T i j = str M a Q r c s S T i j := by
  fin_cases i <;> fin_cases j
  · exact ein_eq_00 hc hS hT
  · exact ein_eq_01 hc hS hT
  · exact ein_eq_02 hc hS hT
  · exact ein_eq_03 hc hS hT
  · exact ein_eq_10 hc hS hT
  · exact ein_eq_11 hc hS hT
  · exact ein_eq_12 hc hS hT
  · exact ein_eq_13 hc hS hT
  · exact ein_eq_20 hc hS hT
  · exact ein_eq_21 hc hS hT
  · exact ein_eq_22 hc hS hT
  · exact ein_eq_23 hc hS hT
  · exact ein_eq_30 hc hS hT
  · exact ein_eq_31 hc hS hT
  · exact ein_eq_32 hc hS hT
  · exact ein_eq_33 hc hS hT

private theorem dF_eq_000 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 0 0) + D a r c s S T 0 (Fd M a Q 0 0)
      + D a r c s S T 0 (Fd M a Q 0 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_001 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 0 1) + D a r c s S T 0 (Fd M a Q 1 0)
      + D a r c s S T 1 (Fd M a Q 0 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_002 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 0 2) + D a r c s S T 0 (Fd M a Q 2 0)
      + D a r c s S T 2 (Fd M a Q 0 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_003 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 0 3) + D a r c s S T 0 (Fd M a Q 3 0)
      + D a r c s S T 3 (Fd M a Q 0 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_010 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 1 0) + D a r c s S T 1 (Fd M a Q 0 0)
      + D a r c s S T 0 (Fd M a Q 0 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_011 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 1 1) + D a r c s S T 1 (Fd M a Q 1 0)
      + D a r c s S T 1 (Fd M a Q 0 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_012 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 1 2) + D a r c s S T 1 (Fd M a Q 2 0)
      + D a r c s S T 2 (Fd M a Q 0 1) = 0 := by
  em_unfold
  linear_combination
    (8 * c * S ^ 2 * s * Q * a ^ 2) * hS

private theorem dF_eq_013 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 1 3) + D a r c s S T 1 (Fd M a Q 3 0)
      + D a r c s S T 3 (Fd M a Q 0 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_020 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 2 0) + D a r c s S T 2 (Fd M a Q 0 0)
      + D a r c s S T 0 (Fd M a Q 0 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_021 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 2 1) + D a r c s S T 2 (Fd M a Q 1 0)
      + D a r c s S T 1 (Fd M a Q 0 2) = 0 := by
  em_unfold
  linear_combination
    (-8 * c * S ^ 2 * s * Q * a ^ 2) * hS

private theorem dF_eq_022 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 2 2) + D a r c s S T 2 (Fd M a Q 2 0)
      + D a r c s S T 2 (Fd M a Q 0 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_023 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 2 3) + D a r c s S T 2 (Fd M a Q 3 0)
      + D a r c s S T 3 (Fd M a Q 0 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_030 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 3 0) + D a r c s S T 3 (Fd M a Q 0 0)
      + D a r c s S T 0 (Fd M a Q 0 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_031 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 3 1) + D a r c s S T 3 (Fd M a Q 1 0)
      + D a r c s S T 1 (Fd M a Q 0 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_032 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 3 2) + D a r c s S T 3 (Fd M a Q 2 0)
      + D a r c s S T 2 (Fd M a Q 0 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_033 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 0 (Fd M a Q 3 3) + D a r c s S T 3 (Fd M a Q 3 0)
      + D a r c s S T 3 (Fd M a Q 0 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_100 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 0 0) + D a r c s S T 0 (Fd M a Q 0 1)
      + D a r c s S T 0 (Fd M a Q 1 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_101 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 0 1) + D a r c s S T 0 (Fd M a Q 1 1)
      + D a r c s S T 1 (Fd M a Q 1 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_102 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 0 2) + D a r c s S T 0 (Fd M a Q 2 1)
      + D a r c s S T 2 (Fd M a Q 1 0) = 0 := by
  em_unfold
  linear_combination
    (-8 * c * S ^ 2 * s * Q * a ^ 2) * hS

private theorem dF_eq_103 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 0 3) + D a r c s S T 0 (Fd M a Q 3 1)
      + D a r c s S T 3 (Fd M a Q 1 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_110 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 1 0) + D a r c s S T 1 (Fd M a Q 0 1)
      + D a r c s S T 0 (Fd M a Q 1 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_111 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 1 1) + D a r c s S T 1 (Fd M a Q 1 1)
      + D a r c s S T 1 (Fd M a Q 1 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_112 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 1 2) + D a r c s S T 1 (Fd M a Q 2 1)
      + D a r c s S T 2 (Fd M a Q 1 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_113 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 1 3) + D a r c s S T 1 (Fd M a Q 3 1)
      + D a r c s S T 3 (Fd M a Q 1 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_120 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 2 0) + D a r c s S T 2 (Fd M a Q 0 1)
      + D a r c s S T 0 (Fd M a Q 1 2) = 0 := by
  em_unfold
  linear_combination
    (8 * c * S ^ 2 * s * Q * a ^ 2) * hS

private theorem dF_eq_121 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 2 1) + D a r c s S T 2 (Fd M a Q 1 1)
      + D a r c s S T 1 (Fd M a Q 1 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_122 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 2 2) + D a r c s S T 2 (Fd M a Q 2 1)
      + D a r c s S T 2 (Fd M a Q 1 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_123 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 2 3) + D a r c s S T 2 (Fd M a Q 3 1)
      + D a r c s S T 3 (Fd M a Q 1 2) = 0 := by
  em_unfold
  linear_combination
    (-8 * c * S ^ 2 * s ^ 3 * Q * a ^ 3 - 4 * c * S * s * Q * a) * hS

private theorem dF_eq_130 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 3 0) + D a r c s S T 3 (Fd M a Q 0 1)
      + D a r c s S T 0 (Fd M a Q 1 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_131 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 3 1) + D a r c s S T 3 (Fd M a Q 1 1)
      + D a r c s S T 1 (Fd M a Q 1 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_132 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 3 2) + D a r c s S T 3 (Fd M a Q 2 1)
      + D a r c s S T 2 (Fd M a Q 1 3) = 0 := by
  em_unfold
  linear_combination
    (8 * c * S ^ 2 * s ^ 3 * Q * a ^ 3 + 4 * c * S * s * Q * a) * hS

private theorem dF_eq_133 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 1 (Fd M a Q 3 3) + D a r c s S T 3 (Fd M a Q 3 1)
      + D a r c s S T 3 (Fd M a Q 1 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_200 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 0 0) + D a r c s S T 0 (Fd M a Q 0 2)
      + D a r c s S T 0 (Fd M a Q 2 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_201 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 0 1) + D a r c s S T 0 (Fd M a Q 1 2)
      + D a r c s S T 1 (Fd M a Q 2 0) = 0 := by
  em_unfold
  linear_combination
    (8 * c * S ^ 2 * s * Q * a ^ 2) * hS

private theorem dF_eq_202 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 0 2) + D a r c s S T 0 (Fd M a Q 2 2)
      + D a r c s S T 2 (Fd M a Q 2 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_203 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 0 3) + D a r c s S T 0 (Fd M a Q 3 2)
      + D a r c s S T 3 (Fd M a Q 2 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_210 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 1 0) + D a r c s S T 1 (Fd M a Q 0 2)
      + D a r c s S T 0 (Fd M a Q 2 1) = 0 := by
  em_unfold
  linear_combination
    (-8 * c * S ^ 2 * s * Q * a ^ 2) * hS

private theorem dF_eq_211 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 1 1) + D a r c s S T 1 (Fd M a Q 1 2)
      + D a r c s S T 1 (Fd M a Q 2 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_212 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 1 2) + D a r c s S T 1 (Fd M a Q 2 2)
      + D a r c s S T 2 (Fd M a Q 2 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_213 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 1 3) + D a r c s S T 1 (Fd M a Q 3 2)
      + D a r c s S T 3 (Fd M a Q 2 1) = 0 := by
  em_unfold
  linear_combination
    (8 * c * S ^ 2 * s ^ 3 * Q * a ^ 3 + 4 * c * S * s * Q * a) * hS

private theorem dF_eq_220 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 2 0) + D a r c s S T 2 (Fd M a Q 0 2)
      + D a r c s S T 0 (Fd M a Q 2 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_221 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 2 1) + D a r c s S T 2 (Fd M a Q 1 2)
      + D a r c s S T 1 (Fd M a Q 2 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_222 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 2 2) + D a r c s S T 2 (Fd M a Q 2 2)
      + D a r c s S T 2 (Fd M a Q 2 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_223 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 2 3) + D a r c s S T 2 (Fd M a Q 3 2)
      + D a r c s S T 3 (Fd M a Q 2 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_230 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 3 0) + D a r c s S T 3 (Fd M a Q 0 2)
      + D a r c s S T 0 (Fd M a Q 2 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_231 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 3 1) + D a r c s S T 3 (Fd M a Q 1 2)
      + D a r c s S T 1 (Fd M a Q 2 3) = 0 := by
  em_unfold
  linear_combination
    (-8 * c * S ^ 2 * s ^ 3 * Q * a ^ 3 - 4 * c * S * s * Q * a) * hS

private theorem dF_eq_232 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 3 2) + D a r c s S T 3 (Fd M a Q 2 2)
      + D a r c s S T 2 (Fd M a Q 2 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_233 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 2 (Fd M a Q 3 3) + D a r c s S T 3 (Fd M a Q 3 2)
      + D a r c s S T 3 (Fd M a Q 2 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_300 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 0 0) + D a r c s S T 0 (Fd M a Q 0 3)
      + D a r c s S T 0 (Fd M a Q 3 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_301 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 0 1) + D a r c s S T 0 (Fd M a Q 1 3)
      + D a r c s S T 1 (Fd M a Q 3 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_302 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 0 2) + D a r c s S T 0 (Fd M a Q 2 3)
      + D a r c s S T 2 (Fd M a Q 3 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_303 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 0 3) + D a r c s S T 0 (Fd M a Q 3 3)
      + D a r c s S T 3 (Fd M a Q 3 0) = 0 := by
  em_unfold
  ring

private theorem dF_eq_310 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 1 0) + D a r c s S T 1 (Fd M a Q 0 3)
      + D a r c s S T 0 (Fd M a Q 3 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_311 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 1 1) + D a r c s S T 1 (Fd M a Q 1 3)
      + D a r c s S T 1 (Fd M a Q 3 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_312 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 1 2) + D a r c s S T 1 (Fd M a Q 2 3)
      + D a r c s S T 2 (Fd M a Q 3 1) = 0 := by
  em_unfold
  linear_combination
    (-8 * c * S ^ 2 * s ^ 3 * Q * a ^ 3 - 4 * c * S * s * Q * a) * hS

private theorem dF_eq_313 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 1 3) + D a r c s S T 1 (Fd M a Q 3 3)
      + D a r c s S T 3 (Fd M a Q 3 1) = 0 := by
  em_unfold
  ring

private theorem dF_eq_320 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 2 0) + D a r c s S T 2 (Fd M a Q 0 3)
      + D a r c s S T 0 (Fd M a Q 3 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_321 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 2 1) + D a r c s S T 2 (Fd M a Q 1 3)
      + D a r c s S T 1 (Fd M a Q 3 2) = 0 := by
  em_unfold
  linear_combination
    (8 * c * S ^ 2 * s ^ 3 * Q * a ^ 3 + 4 * c * S * s * Q * a) * hS

private theorem dF_eq_322 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 2 2) + D a r c s S T 2 (Fd M a Q 2 3)
      + D a r c s S T 2 (Fd M a Q 3 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_323 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 2 3) + D a r c s S T 2 (Fd M a Q 3 3)
      + D a r c s S T 3 (Fd M a Q 3 2) = 0 := by
  em_unfold
  ring

private theorem dF_eq_330 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 3 0) + D a r c s S T 3 (Fd M a Q 0 3)
      + D a r c s S T 0 (Fd M a Q 3 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_331 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 3 1) + D a r c s S T 3 (Fd M a Q 1 3)
      + D a r c s S T 1 (Fd M a Q 3 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_332 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 3 2) + D a r c s S T 3 (Fd M a Q 2 3)
      + D a r c s S T 2 (Fd M a Q 3 3) = 0 := by
  em_unfold
  ring

private theorem dF_eq_333 (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) :
    D a r c s S T 3 (Fd M a Q 3 3) + D a r c s S T 3 (Fd M a Q 3 3)
      + D a r c s S T 3 (Fd M a Q 3 3) = 0 := by
  em_unfold
  ring

/-- `dF = 0`. -/
theorem dF_eq (hc : c ^ 2 + s ^ 2 = 1) (hS : S * (r ^ 2 + a ^ 2 * (1 - s ^ 2)) = 1) (hT : T * s = 1) (i j k : Fin 4) :
    D a r c s S T i (Fd M a Q j k) + D a r c s S T j (Fd M a Q k i)
      + D a r c s S T k (Fd M a Q i j) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact dF_eq_000 hc hS hT
  · exact dF_eq_001 hc hS hT
  · exact dF_eq_002 hc hS hT
  · exact dF_eq_003 hc hS hT
  · exact dF_eq_010 hc hS hT
  · exact dF_eq_011 hc hS hT
  · exact dF_eq_012 hc hS hT
  · exact dF_eq_013 hc hS hT
  · exact dF_eq_020 hc hS hT
  · exact dF_eq_021 hc hS hT
  · exact dF_eq_022 hc hS hT
  · exact dF_eq_023 hc hS hT
  · exact dF_eq_030 hc hS hT
  · exact dF_eq_031 hc hS hT
  · exact dF_eq_032 hc hS hT
  · exact dF_eq_033 hc hS hT
  · exact dF_eq_100 hc hS hT
  · exact dF_eq_101 hc hS hT
  · exact dF_eq_102 hc hS hT
  · exact dF_eq_103 hc hS hT
  · exact dF_eq_110 hc hS hT
  · exact dF_eq_111 hc hS hT
  · exact dF_eq_112 hc hS hT
  · exact dF_eq_113 hc hS hT
  · exact dF_eq_120 hc hS hT
  · exact dF_eq_121 hc hS hT
  · exact dF_eq_122 hc hS hT
  · exact dF_eq_123 hc hS hT
  · exact dF_eq_130 hc hS hT
  · exact dF_eq_131 hc hS hT
  · exact dF_eq_132 hc hS hT
  · exact dF_eq_133 hc hS hT
  · exact dF_eq_200 hc hS hT
  · exact dF_eq_201 hc hS hT
  · exact dF_eq_202 hc hS hT
  · exact dF_eq_203 hc hS hT
  · exact dF_eq_210 hc hS hT
  · exact dF_eq_211 hc hS hT
  · exact dF_eq_212 hc hS hT
  · exact dF_eq_213 hc hS hT
  · exact dF_eq_220 hc hS hT
  · exact dF_eq_221 hc hS hT
  · exact dF_eq_222 hc hS hT
  · exact dF_eq_223 hc hS hT
  · exact dF_eq_230 hc hS hT
  · exact dF_eq_231 hc hS hT
  · exact dF_eq_232 hc hS hT
  · exact dF_eq_233 hc hS hT
  · exact dF_eq_300 hc hS hT
  · exact dF_eq_301 hc hS hT
  · exact dF_eq_302 hc hS hT
  · exact dF_eq_303 hc hS hT
  · exact dF_eq_310 hc hS hT
  · exact dF_eq_311 hc hS hT
  · exact dF_eq_312 hc hS hT
  · exact dF_eq_313 hc hS hT
  · exact dF_eq_320 hc hS hT
  · exact dF_eq_321 hc hS hT
  · exact dF_eq_322 hc hS hT
  · exact dF_eq_323 hc hS hT
  · exact dF_eq_330 hc hS hT
  · exact dF_eq_331 hc hS hT
  · exact dF_eq_332 hc hS hT
  · exact dF_eq_333 hc hS hT

end Certificates

end EM
end KerrNewman
end Smarr
