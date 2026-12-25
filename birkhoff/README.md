# Birkhoff's theorem in Lean 4

A complete Lean 4 proof of Birkhoff's theorem (Jebsen 1921, Birkhoff 1923) as stated on the page
`black-hole-uniqueness-and-mechanics/birkhoff-theorem.md` of
[facebookresearch/atlas-lean PR 41569](https://github.com/facebookresearch/atlas-lean/pull/41569).
There is no `sorry` and no added axiom: Lean reports only its three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The theorem is `Birkhoff.birkhoff`, at the end of `Birkhoff/Main.lean`. Every definition that its
statement uses is in `Birkhoff/Defs.lean`, so those two places are all you need to read to check what
is claimed.

## What is proved

Let `g` be a smooth Lorentzian metric with `Ric(g) = 0` on a smooth four-manifold `M`, and let `SO(3)`
act on `M` smoothly by isometries, so that every point is either fixed or lies on an orbit that is a
spacelike 2-sphere. Let `r` be the area radius and `m = (r/2)(1 - g⁻¹(dr, dr))` the Hawking mass. Then:

1. `m` is constant on every connected component of `{r > 0, dr ≠ 0}`.
2. Every point of `{r > 0, dr ≠ 0}` has a neighbourhood isometric to an open subset of the maximally
   extended Schwarzschild spacetime of mass `m`: Kruskal–Szekeres for `m > 0`, Minkowski space for
   `m = 0`, and the negative mass Schwarzschild metric on `r > 0` for `m < 0`.
3. Near every point where `dr` is spacelike,
   `g = -(1-2m/r) dt² + (1-2m/r)⁻¹ dr² + r² dΩ²` in coordinates `(t, r, n)` with `n` in the unit sphere
   and `r > 2m`. There `∂_t` is a timelike Killing field orthogonal to the level sets of `t`, so `g` is
   static.
4. Near every point with `r > 0`, `g = h + r² dΩ²` with `h` a Lorentzian metric in two dimensions, and
   `∇_a ∇_b r = (m/r²) h_ab`.
5. `m = r/2` wherever `dr = 0`.
6. `{r > 0, dr = 0}` has empty interior, so `{r > 0, dr ≠ 0}` is dense in `{r > 0}`.

The warped product form and the reduction of the Einstein equations are proved, not assumed. The only
hypotheses are the spherical symmetry (`IsSphericallySymmetric`) and `Ric(g) = 0` (`IsVacuum`).

## Where the formal statement differs from the page

- **Area radius.** The page defines `r` by `Area(orbit) = 4πr²`. Here `r² = ½ Σᵢ g(ξᵢ, ξᵢ)`, where the
  `ξᵢ` are the three rotation generators. `areaRadius_orbit` proves that the metric on each orbit is `r²`
  times the metric of the unit sphere, so this is the same `r`. The last step, that such a sphere has
  area `4πr²`, is not formalized.
- **Static region.** The Killing field in part 3 is given near each point. The proof does not join these
  local fields into one field on the whole region where `dr` is spacelike.
- **Orbit space.** The page writes `h` as a metric on the quotient `Q = U/SO(3)`. Here `h` lives on a
  local two-dimensional slice, and `Q` is not built as a manifold.
- **Points covered.** Local isometry to Schwarzschild is proved at points with `r > 0` and `dr ≠ 0`, as
  in the page's theorem. The page's opening sentence says it more loosely.
- **More general.** `M` need not be connected, time-oriented or Hausdorff.

## Checks

- Every file compiles with Lean 4.35.0 and the matching Mathlib, and Lean's kernel checker
  (`leanchecker`) accepts every compiled file. `CheckAxioms.lean` prints the axioms used.
- `Birkhoff/Example.lean` proves that Minkowski space satisfies the hypotheses and that its set
  `{r > 0, dr ≠ 0}` is not empty, so the theorem is not vacuous. There is no such example with `m ≠ 0`.
- `Birkhoff/SchwarzschildCheck.lean` tests the coordinate formulas on the Schwarzschild metric of any
  real mass `m`, at `r > 0`, `r ≠ 2m`: the two-dimensional formula for the Hawking mass (`planarMass`)
  gives `m`, and the coordinate Ricci tensor, computed at the origin of a stereographic chart on the
  sphere, vanishes in the plane-plane and sphere-sphere directions. The mixed directions are not
  covered, and `LorentzMetric.hawkingMass` itself is not evaluated.

atlas-lean itself uses Lean and Mathlib 4.36.0. These files were not compiled with that version.

## Building

See the [top-level README](../README.md). From the top folder: `lake build Birkhoff`.

## Files

| File | Content |
| --- | --- |
| `Defs.lean` | All definitions in the statement |
| `Coord.lean` | Levi-Civita connection and curvature in coordinates; change of coordinates |
| `ManifoldTools.lean` | Local diffeomorphisms; the Ricci tensor does not depend on the chart |
| `Rotations.lean`, `Action.lean` | Rotations of the sphere; regularity of the action and of `r` |
| `Slice.lean` | The warped product form `h + r² dΩ²` near a non-trivial orbit |
| `Warped.lean` | Ricci tensor of a warped product; the vacuum equations in the plane |
| `Planar.lean` | Constancy of `m`, the Hessian identity, Eddington–Finkelstein form |
| `Models.lean` | Kruskal, Schwarzschild and Minkowski metrics |
| `Static.lean` | The Schwarzschild form is static where `r > 2m` |
| `Main.lean` | The theorem |
| `Example.lean`, `SchwarzschildCheck.lean` | Checks described above |
