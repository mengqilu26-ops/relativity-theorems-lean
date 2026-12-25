# Zeroth law of black hole mechanics in Lean 4

Bardeen–Carter–Hawking (1973): in a spacetime satisfying Einstein's equation `G = 8πT` with `T`
obeying the dominant energy condition, the surface gravity of a connected Killing horizon is constant.

The statement follows the page `zeroth-law-of-black-hole-mechanics.md` of
[atlas-lean pull request 41569](https://github.com/facebookresearch/atlas-lean/pull/41569).

## Main theorem (`ZerothLaw/Main.lean`)

```lean
theorem zeroth_law {T : StressEnergy I M} (hE : EinsteinEquation S T)
    (hT : DominantEnergyCondition S T) (h : IsKillingHorizon S K 𝓗) (hc : IsConnected 𝓗) :
    ∀ p ∈ 𝓗, ∀ q ∈ 𝓗, surfaceGravity S K p = surfaceGravity S K q
```

`zeroth_law_exists` is the same theorem with the surface gravity unfolded: there is exactly one real `κ`
with `K^ν ∇_ν K^μ = κ K^μ` and `∇_μ (K^ν K_ν) = -2 κ K_μ` at every point of `𝓗`.

## What is assumed

Only the hypotheses of the theorem. There is no `sorry` and no added axiom; `#print axioms` lists
`propext`, `Classical.choice`, `Quot.sound`, which are Lean's standard ones.

* `M` is a smooth Hausdorff manifold without boundary, of any finite dimension (not just 4).
* `S : Lorentzian.Spacetime I M` is a smooth metric of signature `(-,+,…,+)` with its Levi-Civita
  connection and a time orientation. This definition and the Ricci tensor are ATLAS's own, copied
  unchanged into [`atlas-lean/MathlibExt`](../atlas-lean/).
* The definitions of Killing field, Killing horizon, surface gravity, scalar curvature, Einstein's equation
  and the dominant energy condition are in `ZerothLaw/Defs.lean`.

## What is not covered

* The event horizon of a stationary black hole is not defined here (that needs future null infinity). The theorem
  applies to an event horizon that is a connected Killing horizon. Both of these are hypotheses. For analytic vacuum
  black holes Hawking's rigidity theorem says that the event horizon is a Killing horizon; that result is neither
  assumed nor proved here.
* Bifurcation surfaces. A Killing horizon here is an embedded hypersurface on which `K` vanishes nowhere, since `κ` is
  not determined where `K = 0`. The full horizon of the maximally extended Schwarzschild spacetime contains a sphere
  where `K = 0`: the theorem applies to each piece on either side of it, and does not compare the two values of `κ`.

## Files

| File | Content |
| --- | --- |
| `Defs` | All definitions needed for the statement |
| `CoordField`, `Regularity` | Coordinate fields, smoothness of `∇` on local fields |
| `Curvature` | Skewness, first Bianchi identity, pair symmetry, Ricci as a trace |
| `Ricci` | Ricci symmetric, scalar curvature independent of the basis, causal vectors |
| `Killing` | `∇²_{u,v} K = R(u,K)v` for a Killing field |
| `LocalAnalysis`, `Tangent` | Differentiating along a hypersurface; local constancy |
| `Horizon` | `K^⊥ = T𝓗`, `K_[μ ∇_ν K_ρ] = 0`, existence and derivative of `κ` |
| `Main` | `dκ(w) = -Ric(K,w)` on `T𝓗`, `Ric(K,K) = 0`, the zeroth law, the version with `Λ` |
| `FlatSpace`, `Example` | Check on the Rindler horizon of flat spacetime: hypotheses hold, `κ = 1` |

## Building

See the [top-level README](../README.md). From the top folder: `lake build ZerothLaw`. The files compile with Lean and Mathlib
4.35.0, which this repository uses, and with 4.36.0, which ATLAS uses. The files copied from ATLAS are in
[`atlas-lean`](../atlas-lean/), with their licence.
