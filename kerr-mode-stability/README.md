# Kerr mode stability in Lean 4

For subextremal Kerr there are no exponentially growing modes: the Teukolsky equation has no nontrivial mode solution
with `Im ω > 0`. Real frequencies (`Im ω = 0`) are not covered.

## Proved

`whiting_mode_stability` in `Main.lean`: for `|a| < M` and `s ∈ {0, ±1, ±2}` there is no nontrivial
mode solution of the Teukolsky equation with `Im ω > 0`. `mode_stability` proves it for every
integer `s`. No `sorry`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`.
Built with Lean 4.35.0 and the matching Mathlib; every file also passed `leanchecker`.
Not tested on 4.36.0, which atlas-lean uses.

- `Defs.lean`: definitions, following the roadmap page (see the points of interpretation below). `Separation.lean`: modes solve
  Teukolsky's master equation.
- Proof: `Radial` (reduce to an equation with polynomial coefficients), `SpinFlip`
  (Teukolsky-Starobinsky, positive spin to negative), `Transform` and `Laplace` (Whiting's
  integral transform and its injectivity), `Angular` and `Energy` (sign of the energy current).

Points of interpretation:
- "Ingoing at the horizon" means that `Δ^s e^{i k r_*} R` is smooth up to `r = r₊`. For `s ≥ 1`
  the leading-order reading of the page's `~` would make the theorem false.
- The Kerr metric and the derivation of Teukolsky's equation are not formalized. The equations are
  definitions.

## Not covered

The case of real frequencies, for example that for `s = 0` and real `ω ≠ 0` there is no nontrivial mode
(Shlapentokh-Rothman 2015). It is not proved here for any `s`.

## Building

See the [top-level README](../README.md). From the top folder: `lake build KerrModeStability`.
