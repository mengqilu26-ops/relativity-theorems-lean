# Kerr mode stability in Lean 4

For subextremal Kerr there are no exponentially growing modes: the Teukolsky equation has no nontrivial mode solution
with `Im ω > 0`. For scalar waves (`s = 0`) there is also none with real `ω ≠ 0`.

## Proved

`whiting_mode_stability` in `Main.lean`: for `|a| < M` and `s ∈ {0, ±1, ±2}` there is no nontrivial
mode solution of the Teukolsky equation with `Im ω > 0`. `mode_stability` proves it for every
integer `s`. No `sorry`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`.
Built with Lean 4.35.0 and the matching Mathlib; every file also passed `leanchecker`.
Not tested on 4.36.0, which atlas-lean uses.

`scalar_mode_stability` in `RealFreqMain.lean`: for `|a| < M` and `s = 0` there is no nontrivial mode solution with
`Im ω ≥ 0`, `ω ≠ 0`. The new part, `real_mode_stability`, is real `ω ≠ 0` (a theorem of Shlapentokh-Rothman 2015), superradiant
frequencies and `ω = mΩ_H` included. It uses the same definition of a mode; the proof was not compared with the one in the paper.

- `Defs.lean`: definitions, following the roadmap page (see the points of interpretation below). `Separation.lean`: modes solve
  Teukolsky's master equation.
- Proof: `Radial` (reduce to an equation with polynomial coefficients), `SpinFlip`
  (Teukolsky-Starobinsky, positive spin to negative), `Transform` and `Laplace` (Whiting's
  integral transform and its injectivity), `Angular` and `Energy` (sign of the energy current).
- Real frequencies: `RealFreqAsymp` (decay from the outgoing condition), `RealFreqTransform` (the transform on the real axis),
  `RealFreqEnergy` (the conserved current there), `RealFreqMain`.

Points of interpretation:
- "Ingoing at the horizon" means that `Δ^s e^{i k r_*} R` is smooth up to `r = r₊`. For `s ≥ 1`
  the leading-order reading of the page's `~` would make the theorem false.
- The Kerr metric and the derivation of Teukolsky's equation are not formalized. The equations are
  definitions.

## Not covered

Real frequencies for `s ≠ 0`, the frequency `ω = 0`, the extremal case `|a| = M`, and quantitative estimates.

## Building

See the [top-level README](../README.md). From the top folder: `lake build KerrModeStability`.
