import LP.Statement
/-! Sanity checks on the hand-written definitions. -/
open LarsonPenston Set
open scoped InnerProductSpace Gradient Laplacian
-- divergence of the identity field is 3
example (x : E3) : divergence (fun z => z) x = 3 := by
  simp [divergence]
-- the Laplacian is the sum of the second partial derivatives in the standard basis
example (f : E3 → ℝ) (x : E3) :
    (Δ f) x = ∑ i : Fin 3, iteratedFDeriv ℝ 2 f x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
-- the gradient represents the derivative
example (f : E3 → ℝ) (x v : E3) (h : DifferentiableAt ℝ f x) :
    inner ℝ (∇ f x) v = fderiv ℝ f x v := by
  have := h.hasGradientAt.hasFDerivAt.fderiv
  rw [this]; simp
