# Theorems of relativity in Lean 4

Lean 4 formalizations of thirteen theorems about black holes, gravitational collapse and relativistic matter. The
statements come from the roadmap pages in
[facebookresearch/atlas-lean pull request 41569](https://github.com/facebookresearch/atlas-lean/pull/41569).

**Not every theorem is proved in full.** Six are proved (for Kerr mode stability, growing modes
`Im ω > 0` for every spin, and real frequencies `ω ≠ 0` only for scalar waves, `s = 0`), three rest on stated hypotheses, and four are proved only in part. No
file uses `sorry` or adds an axiom: whatever is unproved is either an explicit hypothesis of the Lean theorem or is missing,
and the README in each folder says which.

## Proved

| Folder | Theorem | Main Lean name |
| --- | --- | --- |
| [`zeroth-law`](zeroth-law/) | Zeroth law of black hole mechanics (Bardeen–Carter–Hawking): the surface gravity of a connected Killing horizon is constant, given Einstein's equation and the dominant energy condition | `ZerothLaw.zeroth_law` |
| [`birkhoff`](birkhoff/) | Birkhoff's theorem: a spherically symmetric vacuum spacetime is locally Schwarzschild near every point where the area radius `r` has `r > 0` and `dr ≠ 0`; these points are dense in `{r > 0}` | `Birkhoff.birkhoff` |
| [`einstein-vlasov-spherical`](einstein-vlasov-spherical/) | Rein–Rendall: local existence, uniqueness, continuation and small-data global existence for the spherically symmetric Einstein–Vlasov system. Starts from the reduced equations | `EV.local_existence`, `EV.small_data_global` |
| [`larson-penston`](larson-penston/) | Guo–Hadžić–Jang: existence of the Larson–Penston self-similar collapse of an isothermal gas | `LarsonPenston.larson_penston_collapse` |
| [`kerr-mode-stability`](kerr-mode-stability/) | Whiting's mode stability of subextremal Kerr: no mode solution of the Teukolsky equation with `Im ω > 0`; for scalar waves (`s = 0`) also none with real `ω ≠ 0` (Shlapentokh-Rothman). Real frequencies for `s ≠ 0` are not covered | `KerrModeStability.whiting_mode_stability`, `KerrModeStability.scalar_mode_stability` |
| [`smarr-formula`](smarr-formula/) | Smarr's mass formula: `M = 2 Ω_H J + κA/4π + Φ_H Q` for Kerr–Newman black holes, and `M = 2 Ω_H J + κA/4π` for vacuum black holes with a second Killing field and one spherical horizon of constant surface gravity. Kerr–Newman is proved to solve the Einstein–Maxwell equations off the ring and the axis | `Smarr.KerrNewman.smarr_formula_geometric`, `Smarr.OrientedSpacetime.smarr_formula`, `Smarr.KerrNewman.isEinsteinMaxwellAt` |

## Proved from stated hypotheses

| Folder | Theorem | What is assumed |
| --- | --- | --- |
| [`static-uniqueness`](static-uniqueness/) | Israel; Bunting–Masood-ul-Alam: an asymptotically flat static vacuum black hole with non-degenerate horizon is Schwarzschild | The rigidity case of the positive mass theorem, for a metric of low regularity (`PositiveMassRigidity`) |
| [`hawking-radiation`](hawking-radiation/) | Hawking radiation: the late-time flux in each angular mode is thermal at temperature `κ/2π`, times the grey-body factor | The short-distance form of the two-point function at the horizon, and no incoming radiation. The four-dimensional quantum field is not constructed |
| [`trapped-surface-formation`](trapped-surface-formation/) | Christodoulou: a short, strong enough pulse of incoming gravitational waves forms a trapped surface | Christodoulou's existence theorem with its estimates (`SemiglobalExistence`), which is the longest part of his proof. What is proved is the last step: from those estimates, a trapped surface forms |

## Proved in part

| Folder | Target | What is proved | What is missing |
| --- | --- | --- | --- |
| [`euler-shock-formation`](euler-shock-formation/) | Christodoulou: shock formation for relativistic Euler fluids | An upper bound on the lifespan of smooth solutions with suitable small data. Data, small in amplitude but not in their derivatives, for which a shock forms (on the domain of dependence of a ball) | That the breakdown from small data in Christodoulou's sense is a shock; existence of the solutions up to that time; his condition on the data; his description of the singular boundary |
| [`kerr-cauchy-horizon`](kerr-cauchy-horizon/) | Dafermos–Luk: `C⁰` stability of the Kerr Cauchy horizon | The exact Kerr interior extends smoothly, as a vacuum metric, across `r = r₋`. Any small perturbation that obeys a decay estimate extends continuously across it | That vacuum perturbations obey such an estimate, which is the main part of the theorem |
| [`einstein-vlasov-minkowski`](einstein-vlasov-minkowski/) | Taylor, Lindblad–Taylor: stability of Minkowski space for Einstein–Vlasov | Geodesic completeness, and decay of matter, for metrics with the expected decay | Global existence and decay of the metric, which is the main part of the theorem |
| [`bdnk-hydrodynamics`](bdnk-hydrodynamics/) | Bemfica–Disconzi–Noronha: causal viscous relativistic hydrodynamics | Causality of the characteristics, strong hyperbolicity, and linear stability of plane waves on constant states | Local well-posedness of the nonlinear equations, and that their solutions propagate inside the light cone |

## Beyond the roadmap

[`bdnk-hydrodynamics/BDNK/Shock`](bdnk-hydrodynamics/BDNK/Shock/) proves a statement that is not on the roadmap pages: in the conformal BDNK fluid whose fastest
signal has exactly the speed of light, sufficiently strong shocks have no C¹ profile (`BDNK.Shock.no_profile_of_strong_shock`, for the parameter `e ∈ (0,1)`). The breakdown was known
from numerics. At the end point `e = 1` every shock has a smooth profile, unique up to translation (`BDNK.Shock.exists_smooth_profile`,
`BDNK.Shock.profile_unique`). We are not aware of an earlier proof of either; see [`SHOCKS.md`](bdnk-hydrodynamics/SHOCKS.md) for what was and was not checked.

[`bdnk-hydrodynamics/BDNK/Uniform`](bdnk-hydrodynamics/BDNK/Uniform/) proves that some smooth uniform fluids of the same kind break down in finite time
(`BDNK.Uniform.exists_breakdown`). Their energy `T⁰⁰` is negative, so they are not physically realistic.

## How far to trust this

The definitions, statements and proofs were written by Claude, an AI model. Lean checks that each proof is correct for the
statement as written in Lean. It does not check that the Lean statement says what the physics or mathematics literature means by the
theorem. For most of the folders no independent review of that has been completed, so read the definitions before relying on
a result. In most folders they are in a file called `Defs.lean`; in `larson-penston` they are in
`LP/Statement.lean`.

## Building

The repository is one Lake project, using Lean 4.35.0 and Mathlib v4.35.0.

```
lake exe cache get      # download prebuilt Mathlib
lake build              # build everything
lake build Birkhoff     # or build one; the names are in lakefile.toml
lake env lean Axioms.lean
```

`Axioms.lean` prints the axioms behind the main theorem of each folder. They should be only `propext`, `Classical.choice` and
`Quot.sound`, the standard axioms of Lean.

## Credits

The four files in `atlas-lean/MathlibExt` are copied unchanged from
[atlas-lean](https://github.com/facebookresearch/atlas-lean), copyright Meta Platforms, Inc. and affiliates. Their licence is in
[`atlas-lean/LICENSE`](atlas-lean/LICENSE). The theorems belong to the authors named above and in each folder.

## Contributors

- [mengqilu26-ops](https://github.com/mengqilu26-ops) started and directed the project.
- Claude, an AI model by Anthropic, wrote the definitions, statements and proofs.
