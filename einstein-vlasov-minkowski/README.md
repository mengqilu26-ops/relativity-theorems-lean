# Einstein–Vlasov stability of Minkowski space in Lean 4

Lean 4.35.0 with matching Mathlib. 11 modules, no `sorry`. Every declaration uses only the axioms propext, Classical.choice and
Quot.sound (`Audit.lean` checks this).

## The full theorem is NOT proved
`MinkowskiStability m` (Basic.lean) is the full statement, as a definition. `minkowskiStability_of_globalDecay` (Main.lean)
proves it from the hypothesis `GlobalDecayingDevelopment m`: small admissible data have a global solution of the
Einstein–Vlasov system in coordinates where the metric perturbation decays at the rates `MetricDecay`.
For massive particles that hypothesis is the PDE core of the Lindblad–Taylor paper. For massless particles it is the analogous
statement, not the form in which Taylor proves his theorem. It is assumed, not proved.

## Proved
For any metric with the rates `MetricDecay`, with loss exponent 0 < δ ≤ 1/8 and small enough size ε (no field equations assumed):
- future causal geodesic completeness (`futureCausallyGeodesicallyComplete_of_decay`);
- each slice {t = τ}, τ > 0, is met exactly once by every inextendible causal curve in {t > 0} (`existsUnique_slice`);
- massive Vlasov matter with compactly supported data: |x| ≤ K + ct with c < 1, T = O(t^-3) (`massive_dispersal`);
- massless Vlasov matter with compactly supported data: support near the light cone, T = O(t^(-2+10δ)) (`massless_dispersal`).
The two matter results take a classical solution f of the Vlasov equation as given; its existence on a curved background is not proved.

Also: ∇^μ T_{μν} = 0 for massive Vlasov matter with locally bounded momentum support, for metrics close to Minkowski
(`divergence_energyMomentum`).
On Minkowski space: existence and uniqueness for the Vlasov equation with C¹ data; for bounded data of any size with compact
support in x and p, T = O(t^-3) (massive) and T = O(t^-2) (massless); and Minkowski space with no matter as a solution
(Flat.lean).

## Not done
- The PDE core above (local existence, gauge propagation, weighted energy estimates, L² estimates for the matter, bootstrap).
- No independent review of the definitions and of `MetricDecay` against the papers has been completed.
- There is no example of a non-flat metric satisfying `MetricDecay`.
- The case of non-compact momentum support (Fajman–Joudioux–Smulevici) is not stated.

## Building

See the [top-level README](../README.md). From the top folder: `lake build EinsteinVlasov`.
