# Smarr's mass formula in Lean 4

Source statement: `smarr-mass-formula.md` in facebookresearch/atlas-lean pull request 41569.
Units `G = c = 1`, signature `(-,+,+,+)`. Checked with Lean 4.35.0 and Mathlib 4.35.0.
All files compile from a clean build with no `sorry`. `Audit.lean` shows that the main theorems use only Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## What is proved

1. **Kerr–Newman** (`KerrNewman.lean`, `KerrNewmanKomar.lean`), for `0 < M` and `a² + Q² ≤ M²`, extremal case included.
   - `smarr_formula_explicit`: `M = 2 Ω_H J + κ A / 4π + Φ_H Q` for the page's explicit formulas, with `J = aM`.
   - `smarr_formula_geometric`: the same formula with each quantity computed from the metric and the electromagnetic
     potential `A` (gauge `A → 0` at infinity). `M`, `J`, `Q` are flux integrals at infinity, `Ω_H` is the value that
     makes `∂_v + Ω ∂_φ` null on `r = r₊`, `κ` is defined by `∇(χ·χ) = -2κχ`, the area is the integral of the induced
     area element, and `Φ_H = -A(χ)`.
   - `metric_eq_metricBL`: the horizon-regular metric used here is the Boyer–Lindquist metric in new coordinates.
2. **Vacuum black holes** (Bardeen–Carter–Hawking): `M_K = 2 Ω_H J_K + κ A / 4π` for the Komar mass and angular momentum.
   - `smarr_formula_coordinates` (`Main.lean`): on an open region of `ℝ⁴`.
   - `OrientedSpacetime.smarr_formula` (`Manifold.lean`): on any oriented Lorentzian 4-manifold.
   - The proof includes `d ⋆ dξ♭ = 0` for a Killing field where `Ric = 0` (`Conservation.lean`), Stokes' theorem
     between two spheres (`Stokes.lean`), and the horizon integral
     `-(1/8π)∮⋆dχ♭ = κA/4π` (integrand in `Horizon.lean`, integral in `Main.lean`).
3. **Check on Schwarzschild** (`Schwarzschild.lean`, `ManifoldExample.lean`): Schwarzschild of mass `m > 0` satisfies every
   hypothesis of both vacuum theorems, with `κ = 1/(4m)`. In the coordinate version its horizon area is computed as
   `A = 16πm²`, and its Komar mass comes out as `m`.

4. **Kerr–Newman solves the source-free Einstein–Maxwell equations** (`EinsteinMaxwell.lean`, `isEinsteinMaxwellAt`), for the
   metric and potential of part 1 and all real `M, a, Q`: `∇_μ F^{μν} = 0` and `R_{μν} = 2 (F_{μα} F_ν{}^α - ¼ g_{μν} F²)` with `F = dA`,
   at every point with `Σ ≠ 0` and `sin θ ≠ 0`. The horizons are included. `EinsteinMaxwellCert.lean` holds generated tables and
   polynomial identities, which Lean checks.

## Hypotheses of the vacuum theorem

- Smooth Lorentzian metric, two smooth Killing fields `ξ` and `ψ`, and `Ric = 0` along the slice.
- The slice is the image of `{x ∈ ℝ³ : |x| ≥ 1}` under a smooth map `Φ`; `Φ{|x| = 1}` is the horizon cross-section.
- On that cross-section `χ = ξ + Ω_H ψ` is null, normal to the cross-section, and has constant surface gravity `κ`
  in the sense `∇(χ·χ) = -2κχ`.
- `outward`, `oriented`: on the cross-section, `χ · ∂Φ/∂|x| > 0`, and the frame `(χ, ∂₁Φ, ∂₂Φ, ∂₃Φ)` is positively oriented.
  For `χ` future-directed and a slice running into the exterior, this puts the cross-section on the future horizon and gives
  Schwarzschild positive mass. That the slice runs into the exterior is not itself a hypothesis. The two conditions also force
  `χ ≠ 0` on the cross-section, which excludes the bifurcation surface.

## What is assumed or left out

- `κ` constant on the horizon is a hypothesis, as on the page. The zeroth law, which gives it, is a separate page.
- One black hole with a spherical horizon: the slice is `S² × [1, ∞)`. Hawking's topology theorem and topological
  censorship (separate pages) make each horizon component a sphere and the exterior simply connected. That there is only one
  component is a further assumption. Other topologies and several black holes are not covered.
- Not required, because the proof does not need them: asymptotic flatness, `ξ` timelike at infinity, closed orbits of `ψ`,
  "event horizon" as opposed to Killing horizon, and the slice being spacelike, embedded or unbounded (`r → ∞` is the limit in
  the parameter `|x|`). The theorem is more general without them, but they give `M_K` and `J_K` their physical meaning.
- The Einstein–Maxwell equations for Kerr–Newman are proved in one coordinate chart. Nothing is claimed on the axis `sin θ = 0`, where the
  chart degenerates, or at the ring singularity `Σ = 0`.

## Remarks on the page

- The opening sentence says the vacuum formula holds for general stationary vacuum black holes. The theorem below it needs
  more: a second, axial Killing field (without it `J` is not defined) and a Killing horizon of `∂_t + Ω_H ∂_φ`.
- The vacuum half repeats item 4 of `komar-mass-and-angular-momentum.md` on the main branch. The charged Kerr–Newman
  formula is not on that page.
- The Kerr–Newman part needs `M > 0`, which the page leaves implicit: for `a = Q = 0`, `M < 0` the formulas give `r₊ = 0`.

## Building

See the [top-level README](../README.md). From the top folder: `lake build Smarr`. `Audit.lean` prints the axioms used.
