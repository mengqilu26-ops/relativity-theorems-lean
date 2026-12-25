# Christodoulou's trapped surface formation theorem in Lean 4

Statement taken from `christodoulou-trapped-surface-formation.md` in
[atlas-lean pull request 41569](https://github.com/facebookresearch/atlas-lean/pull/41569), on top of
that pull request's own Lean definitions of a spacetime, its Ricci curvature and a closed trapped surface.

**The full theorem is not proved.** What is proved is the implication

```lean
theorem ShortPulse.trappedSurfaceFormation_of_semiglobalExistence :
    SemiglobalExistence → TrappedSurfaceFormation
```

`TrappedSurfaceFormation` is the statement of the theorem for Christodoulou's class of data (smooth, and
Minkowskian for `v ≤ 0`; see "Choices in the statement" below). `SemiglobalExistence` is a hypothesis,
visible in the type, not an axiom. No file contains `sorry`.

## Assumed (`SemiglobalExistence`, in `Defs.lean`)

There is an order `m` (no value is given) such that the following holds for all `0 < a < r₀`, where `r₀` is
the radius of the initial sphere, and all `C > 0`. For data whose shear satisfies
`|(δ∂_v)^j ∇^k χ̂₀| ≤ C δ^{-1/2}` for `j + k ≤ m`, and for small `δ`, on the slab `0 ≤ u ≤ a`, `0 ≤ v ≤ δ`:

- the vacuum development exists;
- every development of the data in this double null gauge satisfies the pointwise bounds `SlabBounds`
  on the lapse, the connection coefficients, and one angular derivative of the torsion (`∇η`) and of
  the shear (`b·∇(Ω²|χ̂|²)`). This is true because the solution is unique in this gauge; uniqueness
  itself is not stated. The constant `K` depends only on `r₀`, `a` and `C`, not on `δ` or the datum.
  One of the bounds, `|Ω tr χ̲ + 2/(r₀-u)| ≤ K δ^{1/2}`, gives `tr χ̲ < 0` directly.

In content, after a rescaling and a change of the coordinates on the spheres, this is the existence theorem
of Christodoulou's monograph (Theorem 16.1 and its estimates), together with uniqueness in this gauge. The
existence theorem is several hundred pages of analysis of a quasilinear hyperbolic system. Mathlib has no existence theory for such
systems.

Compared with the page's outline, missing are steps 2 to 5, the rest of step 1 (the remaining null
structure equations and the Bianchi equations), the `tr χ̲` half of step 6, which is contained in the
assumed bounds, and step 7 (geodesic incompleteness by Penrose's theorem), which is not part of the
statement.

## Proved, from `Ric(g) = 0`, the definitions and, where stated, `SlabBounds`

| File | Result |
| --- | --- |
| `Raychaudhuri.lean` | `Ωχ = ½ ∂_v γ` and Raychaudhuri's equation for `Ω tr χ` |
| `CurvatureSymmetry.lean` | skew, Bianchi and pair symmetries of the curvature tensor |
| `NullStructure.lean` | transport equation of `Ω²\|χ̂\|²` along the incoming direction |
| `ShearEstimate.lean` | its error is at most `K' δ^{-1/2}` under `SlabBounds` |
| `Trapped.lean` | `S_{u,v}` is a closed trapped surface if and only if both null expansions are negative |
| `Focusing.lean` | the one-dimensional focusing estimates |
| `Main.lean` | in a development satisfying `SlabBounds` with constant `K`, `S_{a,δ}` is trapped once the pulse exceeds `2(r₀-a)/r₀²` and `δ` is small depending on `r₀`, `a`, `K` and the lower bound of the pulse; if `∫\|χ̂₀\|² ≤ M' < 2/r₀` and `δ` is small, no sphere `S_{0,v}` is trapped (this part uses no bounds, only that a development is given); the final implication |
| `Example.lean` | consistency check: the Minkowski light cone satisfies the conditions on the data |
| `FlatDevelopment.lean` | consistency check: flat space is a development of the light cone data, satisfies `SlabBounds` with a constant that does not depend on `δ`, and has no trapped sphere `S_{u,v}` (`exists_flat_development`) |

`FlatDevelopmentPullback.lean`, `FlatDevelopmentReparam.lean`, `Frames.lean`, `ShearAlgebra.lean`, `Regularity.lean` and `DataComparison.lean` hold supporting lemmas.

## Choices in the statement

- The spacetime is a metric in double null gauge on `ℝ × ℝ × S²`, Ricci flat on the slab.
- The data are smooth and Minkowskian for `v ≤ 0`, as in the monograph. The larger class of data of
  Klainerman and Rodnianski, and the page's closing remark on it, are not formalized.
- A datum is the family of metrics `γ_v` on the outgoing cone, with `Ω = 1` on both initial cones and
  the constraint equation as a condition. That every free shear gives such a family for small `δ` (an
  ordinary differential equation along the generators) is not proved in Lean.
- The only development constructed in Lean is flat space, `γ = (r₀-u+v)² γ̊`, `Ω = 1`, `b = 0` on the slab, for the light cone
  data. Its shear is zero.
- The threshold is proved to be below `2/r₀`, so both halves of the theorem can hold for the same data.
  That data with a non-zero pulse satisfying all the bounds exist is not proved in Lean.

## Building

See the [top-level README](../README.md). From the top folder: `lake build TrappedSurfaceFormation`. `Audit.lean` prints the axioms used.
Lean's definitions of a spacetime, its curvature and a trapped surface are the four files in
[`atlas-lean/MathlibExt`](../atlas-lean/), copied unchanged from atlas-lean.
