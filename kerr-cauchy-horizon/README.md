# C⁰-stability of the Kerr Cauchy horizon in Lean 4

Target: the page "Dafermos–Luk C⁰-stability of the Kerr Cauchy horizon" in
[facebookresearch/atlas-lean#41569](https://github.com/facebookresearch/atlas-lean/pull/41569),
based on M. Dafermos and J. Luk, *The interior of dynamical vacuum black holes I*,
Annals of Mathematics 202 (2025), 309–630 (arXiv:1710.01722).

**The full theorem is not proved here.** Its nonlinear PDE part is an assumption, described below.
Lean 4.35.0 with the matching Mathlib. No `sorry`, no added axioms.

## Proved with no assumptions beyond `0 < |a| < M`

`kerr_extends_across_cauchyHorizon` in `Main.lean`, about exact Kerr:

- Kerr is a vacuum solution, `Ric(g) = 0`, on the whole region `r > 0`, including both horizons and
  the rotation axis (`Vacuum.lean`).
- The metric used here is the Kerr metric of the reference page: it pulls back to the stated
  Boyer–Lindquist form (`kerrG_blToKS` in `Interior.lean`).
- The black hole interior `r₋ < r < r₊` embeds isometrically, as a proper open subset, in a larger
  vacuum spacetime with a smooth metric.
- The hypersurface `r = r₋` is non-empty, null and in the boundary of the interior, and the advanced
  time `v` tends to infinity on approach to it. This singles out the component of the Kerr Cauchy
  horizon that emanates from future timelike infinity. That the interior is globally hyperbolic, so
  that `r = r₋` bounds a domain of dependence, is standard but not proved here.

## Proved under an explicit hypothesis

`perturbed_kerr_extends_across_cauchyHorizon` in `Main.lean`. Fix `0 < |a| < M`, `r₋ < r₀ < r₊` and a
real `u_f`, and let `u = r - t` in outgoing Kerr–Schild coordinates. For every `δ > 0` there is
`ε₀ > 0`, which may depend on all of these, such that any Lorentzian metric on
`{r₋ < r < r₀, u < u_f}` satisfying `AprioriDecay` with `ε ≤ ε₀`:

- extends to a continuous Lorentzian metric across `r = r₋`, the Cauchy horizon of the background
  Kerr metric,
- stays within `(1 + 1/√δ) ε` of Kerr up to and beyond `r = r₋`.

`AprioriDecay` (in `Defs.lean`) says that the difference from Kerr is `ε`-small on one slice, and
that its derivative in advanced time `v` along the outgoing principal null rays of Kerr is `ε`-small
in `L²((1+|v|)^(1+2δ) dv)`. It is modelled on the estimates of Dafermos–Luk but is not one of them,
and it does not say that the metric settles down to Kerr as `u → -∞`.

`Sharpness.lean` shows that metrics other than Kerr satisfy this hypothesis, including some whose
derivative across `r = r₋` blows up.

The theorems also state that the regions are `C⁰`-extendible. By itself that is weak, because the
Kerr interior also extends through the event horizon. The content is the extension across `r = r₋`.

## Missing from the full theorem

1. The proof that vacuum developments of perturbed data satisfy `AprioriDecay`, in any gauge. This is
   the nonlinear PDE part of the theorem. Dafermos–Luk prove closely related estimates in Sections
   5–15 of the paper; deriving `AprioriDecay` from them would need a further argument.
2. The characteristic initial value problem, and the existence and uniqueness of the maximal
   globally hyperbolic development. No Lean statement here refers to initial data for the Einstein
   equations, or assumes or concludes that a perturbed metric is vacuum.
3. The norms and the double null gauge of the paper.
4. That `r = r₋` is null for the perturbed metric. This is proved here only for exact Kerr.
5. Any statement about strong cosmic censorship.

## Files

| File | Contents |
| --- | --- |
| `Defs.lean` | Main definitions: Lorentzian metrics, `C⁰`-extendibility, Kerr, Ricci tensor, decay hypothesis. The spacetimes in the theorems (`kerrInterior`, `kerrOutgoing`, …) are defined in `Main.lean`, using `LorentzMetric.ofField` from `Mfd.lean` |
| `Radius.lean` | The Kerr radius and angle functions, their derivatives, connectedness of the regions |
| `LorentzAlg.lean` | Signature criterion; Kerr is Lorentzian, stably under small perturbations |
| `Mfd.lean` | Metrics on open subsets of ℝ⁴ as manifolds; isometric embeddings |
| `Vacuum.lean` | `Ric = 0` for Kerr, nullness of the horizons |
| `Tortoise.lean` | The tortoise coordinate |
| `Interior.lean` | Boyer–Lindquist form; change of coordinates between the two horizons |
| `Decay.lean` | The continuous extension from integrable decay |
| `Main.lean` | The main theorems |
| `Sharpness.lean` | A perturbation satisfying the hypothesis with a blow-up at the horizon |

## Building

See the [top-level README](../README.md). From the top folder: `lake build KerrCauchyHorizon`. `check_axioms.lean` prints the
axioms used by the main theorems.
