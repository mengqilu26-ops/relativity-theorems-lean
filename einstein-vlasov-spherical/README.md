# Rein–Rendall theorem for the spherically symmetric Einstein–Vlasov system, in Lean 4

Both parts of the theorem on the roadmap page are proved. There is no `sorry` and no added axiom: Lean reports
only its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) for each theorem below.

## What is proved (`EV/Main.lean`; definitions in `EV/Defs.lean`)

| Theorem | Statement |
|---|---|
| `local_existence` | Spherically symmetric `0 ≤ f° ∈ C¹_c(ℝ⁶)` with `2m°(r) < r` for all `r > 0` has a `C¹` solution on some `[0,T)`, `T > 0`, with `f(0) = f°`. |
| `uniqueness` | Two solutions with the same `f(0)` have the same `f`, `λ` and `μ` on the common part of their time intervals. |
| `continuation` | A solution on `[0,T)`, `T < ∞`, whose momentum support stays bounded extends to a solution on some `[0,T')`, `T' > T`. |
| `maximal_solution` | Either the solution is global, or it lives on a finite `[0,T)` on which the momentum support is unbounded. |
| `small_data_global` | For fixed bounds `R`, `P` on the support there are `ε > 0` and `C` such that data with `0 ≤ f° ≤ ε` have a solution for all `t ≥ 0`, with `ρ, p ≤ C(1+t)⁻³`, support in `|x| ≤ R+t`, `|v| ≤ P+1`, and a future geodesically complete spacetime. |

## What is not formalised

The proof starts from the reduced system printed on the page (the Vlasov equation and the two field equations in
Schwarzschild coordinates). Steps 1 and 2 of the page's "Expansion" are not formalised: the general Einstein–Vlasov
system, `∇_μ T^{μν} = 0`, and the derivation of the reduced equations from `G_{μν} = 8π T_{μν}`. Nor is the converse: it is
not proved that a solution of the reduced system satisfies all components of Einstein's equations.

## How the statement was made precise

- Spherical symmetry means invariance under all linear isometries of ℝ³, that is `O(3)`, reflections included.
- A solution is by definition compactly supported in `(x,v)`, locally uniformly in time, and `C¹` in `(t,x,v)`; `λ`
  and `μ` are `C¹` on `[0,T) × [0,∞)`. Uniqueness is uniqueness in this class.
- Time derivatives at `t = 0` are one-sided.
- The Vlasov and field equations are required for `x ≠ 0`, because the page divides by `r`.
- "The matter disperses" is the bound `ρ, p ≤ C(1+t)⁻³`.
- "Future geodesically complete" covers all timelike and null geodesics in `t ≥ 0`. From every point and every
  future-directed causal velocity there starts a geodesic defined for all affine parameters `s ≥ 0`, and every
  such geodesic on some `[0,b)` extends to `[0,∞)`. The metric is written in Cartesian coordinates `(t,x)`, where it
  is shown to be `C¹` across the centre, and the geodesic equation is in Euler–Lagrange form.

## How it was checked

- All 47 files compile together in dependency order with Lean 4.35.0 and Mathlib 4.35.0 .
- `EV/Axioms.lean` prints the axioms of the five theorems.
- `leanchecker`, which replays each file's proofs in the Lean kernel, accepts all 47 files.

The atlas-lean repository pins Lean and Mathlib 4.36.0. The files have not been compiled with that version.

## Building

See the [top-level README](../README.md). From the top folder: `lake build EV`.

## Files

- `Defs`, `Main`, `Axioms`: definitions, theorems, axiom check. These are the files to read first.
- `Red`: the internal form of the system, with the metric eliminated in favour of `f`.
- `Flow*`, `QL*`: ordinary differential equations, and an abstract quasilinear transport equation.
- `Moments`, `Fields*`, `Estimates*`: velocity integrals, metric coefficients and their bounds.
- `Equiv*`: the page's system is equivalent to the internal form.
- `RedLocal*`, `Continue`, `GoodCont`: local existence, uniqueness, continuation.
- `Trick*`: the cancellation that controls derivatives along characteristics.
- `SmallData*`: dispersion and the bootstrap for small data.
- `Geodesic*`: geodesic completeness.
- `PROOF.md`: working notes on the mathematics, module by module. The Lean proofs may differ in detail.
