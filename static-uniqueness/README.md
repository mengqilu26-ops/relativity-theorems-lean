# Static vacuum black hole uniqueness (Israel; Bunting–Masood-ul-Alam) in Lean 4

Statement taken from the page `israel-static-black-hole-uniqueness.md` of facebookresearch/atlas-lean pull request 41569.
Lean 4.35.0 with Mathlib v4.35.0. 43 files, no `sorry`, no added axiom. **The theorem has one unproved hypothesis**, described
under "Assumed".

## The result

`StaticUniqueness/Main.lean`:

    theorem static_black_hole_uniqueness (pmt : PositiveMassRigidity) (S : StaticVacuumBlackHole M) :
        0 < S.m ∧ IsConnected (boundary M) ∧ IsSchwarzschildSlice S.γ S.V S.m

`StaticVacuumBlackHole` requires a compact, non-empty, non-degenerate horizon (`V = 0`, `dV ≠ 0`), `V > 0` outside it, and one
asymptotically flat end with `γ = δ + O₂(1/|x|)` and `V = 1 - m/|x| + O₂(1/|x|²)`. Degenerate horizons are not covered.

`static_black_hole_uniqueness_areal` gives the form `γ = (1-2m/r)⁻¹dr² + r²dΩ²`, `V = √(1-2m/r)` on `[2m,∞) × S²`, and
`static_spacetime_uniqueness` the spacetime form `-(1-2m/r)dt² + (1-2m/r)⁻¹dr² + r²dΩ²` of the product metric `-V²dt² + γ`
on `ℝ × int M`. The theorem starts from the slice `(M, γ, V)`, not from a four-dimensional spacetime.

## Assumed

One hypothesis, `PositiveMassRigidity` (defined in `Defs.lean`): the rigidity case of the positive mass theorem for
manifolds built as in Bunting and Masood-ul-Alam, by gluing two scalar-flat metrics along a common boundary and adding a point.
It is assumed for every such pair of metrics; the proof uses it for `((1+V)/2)⁴γ` and `((1-V)/2)⁴γ`.
It is an explicit argument of the theorem, not an axiom.
It is not the textbook smooth theorem linked from the page: the glued metric is only C^{1,1} across the horizon and
Lipschitz at the added point. The version needed follows from Lee–LeFloch, arXiv:1408.4431, Theorem 1.1 (C⁰ ∩ W^{1,n} metrics on
spin manifolds; for a non-orientable manifold one passes to the orientation cover). That deduction is a pen-and-paper argument,
not checked in Lean.

## Proved without that hypothesis

- `StaticVacuumBlackHole.V_lt_one`, `mass_pos`: `V < 1` and `m > 0` (maximum principle and a barrier; the page suggests the Komar integral).
- `christoffel_horizon_eq_zero`: the horizon is totally geodesic. `secondFundamentalForm_opposite`: the two sheets match to first order.
- `isScalarFlat_gPlus`, `isScalarFlat_gMinus`, `gPlus_asymptotic`, `gPlus_hasADMMass_zero`, `gMinus_asymptotic`.
- `isSchwarzschildSlice_of_flat`: if `((1+V)/2)⁴γ` embeds isometrically in ℝ³, the solution is Schwarzschild with connected horizon.
- `ricciFlat_staticMetric_iff`: the static equations are equivalent to `Ric(-V²dt² + γ) = 0`.
- `exists_schwarzschild`: Schwarzschild satisfies the definition for every `m > 0`, so that definition is not vacuous.
  (This says nothing about `PositiveMassRigidity`.)

## Differences from the page

- The horizon is assumed non-empty. The page omits this, and flat space with `V = 1`, `m = 0` is then a counterexample to `m > 0`.
- The end is required to have compact complement for every large radius (automatic when the horizon is non-empty).
- Curvature is defined by the classical index formulas, and the equations are required in every coordinate system of the interior
  (`Covariance.lean` proves that these formulas transform as tensors).
- The page's intermediate facts "|∇V| is constant on each horizon component" and the Komar identity are not needed and not proved.

## Files

`Defs` all definitions in the statement; `Conformal` conformal change of curvature; `MaxPrinciple` Hopf maximum principle and exterior
barrier; `Charts` coordinates on manifolds with boundary; `Lapse`, `Boundary` properties of V and the horizon; `Decay`, `ADM` asymptotics
and zero mass; `FlatEndgame`, `Rigid` identification with Schwarzschild; `Areal`, `Main` final statements; `Spacetime`, `Covariance`,
`Model` checks of the definitions. The other files are helper modules.

## Building

See the [top-level README](../README.md). From the top folder: `lake build StaticUniqueness`. `Check.lean` prints the axioms used.
