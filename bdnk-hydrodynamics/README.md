# Bemfica–Disconzi–Noronha causal viscous hydrodynamics in Lean 4

Source statement: `bdnk-causal-relativistic-viscous-hydrodynamics.md` in
[atlas-lean PR 41569](https://github.com/facebookresearch/atlas-lean/pull/41569).
Lean 4.35.0, Mathlib v4.35.0. No `sorry`, no added axioms (`BDNK/Axioms.lean` prints the audit).

**The full theorem is not proved here**: see the rows marked "Not proved". No independent review of the statements has been
completed.

## What is proved

| Part of the theorem | Status | Lean name (`BDNK/Main.lean`) |
|---|---|---|
| (a) Nonlinear causality, fixed background | Proved, and the inequalities are shown to be necessary as well as sufficient | `bdnk_causality` |
| (a) Nonlinear causality, coupled to Einstein in harmonic gauge | Proved, same equivalence | `bdnk_causality` |
| (a) from the literal 2019 inequalities (6), (7a)–(7c), for the stress tensor on the page | Proved, assuming also `ζ ≥ 0`, `0 < c_s² < 1` and `β_ε = c_s² τ_Q` | `bdnk_causality_of_BDN2019` |
| (b) Strong hyperbolicity, with and without Einstein | Proved, in every timelike direction | `bdnk_stronglyHyperbolic` |
| (b) Cauchy problem linearized about a constant state at rest in Minkowski space, fluid only (no Einstein equations) | Proved well-posed in H^(s+1) × H^s for all s, on the Fourier side | `bdnk_linear_wellPosed`, `bdnk_mode_equation` |
| (b) Local well-posedness of the full nonlinear equations | **Not proved** | – |
| (b) Domain of dependence, propagation of the harmonic gauge | **Not proved** | – |
| (c) Linear stability of constant states in Minkowski space, fluid only | Proved for plane waves, in every inertial frame | `bdnk_linear_stability` |

"Causality" in (a) is the paper's definition: the roots of the characteristic equation are real, and
every characteristic covector is spacelike or null. The statement that nonlinear solutions
propagate inside the light cone needs the missing part of (b).

## How the statements are set up (`BDNK/Defs.lean`)

- The metric, energy density and velocity are functions on a coordinate chart. The Christoffel
  symbols, Ricci tensor, stress tensor `T^{mn}` and `∇_m T^{mn}` are defined from them by the usual
  formulas, exactly as on the page.
- The principal symbol is extracted from those operators: it is the change of the operator at `p` when
  `½ S² ψ` is added to the fields, with `S(p) = 0` and `dS(p) = ξ`. The closed formulas are theorems
  (`BDNK/Jet.lean`), not definitions.
- With `ρ = ε + P`, `V = ζ + 4η/3`, `A = ρ τ_ε τ_Q`, `B = τ_ε(ρ β_ε + V) + ρ τ_P τ_Q`,
  `D = β_ε(ρ τ_P − V)`, the causality inequalities are `η ≤ ρ τ_Q`, `B² ≥ 4AD`, `D ≥ 0`, `B ≥ 0`,
  `B ≤ 2A`, `B ≤ A + D`, given `ρ, τ_ε, τ_Q > 0` and `η ≥ 0`.
- Strong hyperbolicity and the linearized Cauchy problem use the strict versions with `η > 0`.
- The stability inequalities add `η > 0`, `ζ ≥ 0`, `c_s² > 0` and, with `s = τ_ε + τ_Q` and
  `G = V + ρ c_s² s`, the Routh–Hurwitz condition `ρ s B G ≥ A G² + ρ² s² D`.
- `bdnk_nonvacuous` gives an explicit fluid satisfying everything at once
  (`P = ε/3`, `η = 1`, `ζ = 0`, `τ_ε = τ_Q = 8`, `τ_P = 2`, `β_ε = 8/3`, at `ε = 3/4`).

## Shock profiles in the sharply causal fluid (`BDNK/Shock/`)

This part is not on the source page. It concerns the conformal fluid `P = ε/3`, `η = η₀ ε^{3/4}`, `ζ = 0` in the sharply causal case: the
fastest signal has exactly the speed of light. One parameter `e = 4η/(3μ)` in `(0,1]` remains.

**Theorem 1** (`BDNK.Shock.no_profile_of_strong_shock`). For every `e ∈ (0,1)` there is `V`, not depending on `η₀`, such that no standing shock with
upstream velocity `v₋ > V` (spatial part of the four-velocity) has a C¹ profile.

**Theorem 2** (`BDNK.Shock.exists_smooth_profile`, `BDNK.Shock.profile_unique`, in `Shock/E1/`). For `e = 1` every standing shock has a C^∞ profile, and any two
C¹ profiles of the same shock are translates of each other.

- A profile is a pair of C¹ functions `ε > 0`, `v` of `x¹` for which `T¹¹` and `T⁰¹`, computed from `Fields.stress`, are constant, and which tends to the
  two states of the shock.
- `no_stationary_solution_of_strong_shock` says the same as Theorem 1 for C² solutions of `∇_m T^{mn} = 0`. `exists_stationary_solution`: for `e = 1` the
  smooth profile solves these equations.
- `shock_exists`: for every `v₋ > 1/√2` there is a shock, so the theorems are not vacuous.
- `sharpFluid_causal`, `sharpFluid_quad`: the fluid is causal, and the squared sound speeds are `1` and `(1-e)/9`.
- Not covered: an explicit `V`, profiles that are not C¹, and stability in time.

The proofs on paper, with the earlier work and how it relates to it, is in [`SHOCKS.md`](SHOCKS.md). The breakdown was seen numerically in V. Pellhammer's
thesis (Konstanz 2024). We are not aware of an earlier proof, but some related work could not be checked. No expert has reviewed this.

## A uniform fluid that breaks down in finite time (`BDNK/Uniform/`)

This part is not on the source page either. It concerns the same conformal fluid (`Shock.sharpFluid`, any `e > 0`), at rest in Minkowski space with an energy density
`ε(t)` that depends on time only. The equations `∇_m T^{mn} = 0` then say that `E = T⁰⁰ = ε + (4η₀/e) (ε^{3/4})'` is constant.

- `exists_breakdown`: for all `ε₀ > 0` and `E < 0` there is a smooth solution with `ε(0) = ε₀` whose energy density tends to `0` at a finite time, while
  `ε''` tends to `+∞`.
- `lifetime_le`: every such solution with `ε > 0` of class C² lasts at most until `4 η₀ ε₀^{3/4} / (e |E|)`.
- `lower_bound_of_nonneg`: if `E ≥ 0`, then `ε(t) ≥ (ε₀^{-1/4} + e t/(12 η₀))^{-4}`, so this breakdown does not happen.

The data that break down have negative energy `T⁰⁰`, although `ε > 0`. This means that the viscous correction is larger than `ε` itself, which is not physically realistic.
The solutions fill all of space, so their total energy is infinite. The result says nothing about data with `T⁰⁰ > 0`, and `lifetime_le` is about uniform solutions only.

## Two remarks on the sources

1. The page says characteristic *hypersurfaces* are non-timelike. That is reversed: it is the
   characteristic *covectors* (normals) that are non-timelike, so the hypersurfaces are timelike or
   null. The Lean statement uses the correct version (`bdnk_characteristic_hypersurface`).
2. In the 2019 paper's more general family (`χ₁ ≠ χ₂`), inequalities (6), (7a)–(7c) do not by themselves
   keep the sound speeds below light speed; `BDN2019_general_needs_extra` is a counterexample with
   squared speed 2. The authors added the missing inequality as (7d) in version 3 of arXiv:1907.12695
   (February 2022), and it is also in their 2022 paper. For the stress tensor on the page, with
   `β_ε = c_s² τ_Q`, `0 < c_s² < 1` and `ζ ≥ 0`, (7d) follows from the others, so the page's theorem is not affected.
   (Docstrings in `BDNK/Defs.lean` and `BDNK/Causality.lean` do not mention (7d) yet.)

## Files

`Defs` definitions · `Rest` symbol in the rest frame · `Jet` principal symbols from the operators ·
`Frame` orthonormal frames · `Causality` (a) · `Strong`, `WellPosed` (b) · `Linearize`, `Stability` (c) ·
`Main` final statements · `Shock/` strong shocks, `Shock/E1/` the case `e = 1` ·
`Uniform/` breakdown of uniform fluids · `Axioms` audit.

## Building

See the [top-level README](../README.md). From the top folder: `lake build BDNK`. `BDNK/Axioms.lean` prints the axioms used.
