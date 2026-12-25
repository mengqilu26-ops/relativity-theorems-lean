# Relativistic Euler shock formation in Lean 4

Target: Christodoulou's shock formation theorem for 3D relativistic Euler fluids
(atlas-lean pull request 41569, page `christodoulou-relativistic-euler-shock-formation.md`).

**The full theorem is not proved here.** What is proved is a set of weaker, fully verified theorems about the same
equations, listed below. Everything compiles with no `sorry`; the main theorems depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`), which `EulerShock/All.lean` prints.

No independent review of the definitions and theorem statements against the page has been completed.

## Proved

Setting: a perfect fluid on Minkowski space with an arbitrary isentropic equation of state `ρ(n)`, `0 < c_s < 1`; equations
`∂_μ T^{μν} = 0`, `∂_μ(n u^μ) = 0` in three space dimensions; `C¹` solutions, no symmetry assumed. (`Defs.lean`)

| Lean name | Content |
|---|---|
| `finite_lifespan` (Theorem A) | Data constant outside the unit ball. If `F = (1-c_s²)/(h²c_s²)` is nonincreasing with `F'(n̄) < 0`, and for some direction `ω` and `q ∈ [-1,1)` the functional `S = ∫_{x·ω>q} (x·ω-q)² (ω_i T^{0i} + c̄_s(T⁰⁰-ρ̄)) dx` exceeds `Λ` times the relative energy of the data, then every `C¹` solution on `[0,T)×ℝ³` has `log(1+c̄_s T) ≤ C/S`. |
| `finite_lifespan_nonexceptional` (Theorem B) | The same with `S` replaced by `sS`, where `s = 1` if `dH/dn < 0` and `s = -1` if `dH/dn > 0` at the background, `H = (1-c_s²)/h²`, for every equation of state with `dH/dn ≠ 0` there, for solutions that stay within a fixed distance `δ` of the constant state. |
| `small_data_breakdown`, `small_data_breakdown_nonexceptional` | Explicit data meeting the condition: fluid at rest with density `n̄ + εη` (in the second, `n̄ + sεη` with the sign `s` of Theorem B), for any nonzero bump `η ≥ 0` in the unit ball. Breakdown (or, in the second, breakdown or leaving the `δ`-neighbourhood) by time `exp(C/ε)/c̄_s`, for every small `ε`. |
| `linearEOS_hypotheses` | The hypotheses of Theorem A hold for `p = kρ`, `0<k<1`, including radiation. |
| `exists_data_forming_shock` (Theorem C) | For a smooth equation of state with `dH/dn ≠ 0` at the background and every `ε > 0`: smooth, isentropic, irrotational data, constant outside the unit ball, within `ε` of the constant state, such that no `C¹` solution lives past `t = 1/16`, and at that time (if the solution reaches it) the fluid variables are bounded for `|x| + t < 1/2` and continuous up to a singular point, where `μ → 0` and `∂₁n` blows up. A solution doing this is constructed on the domain of dependence of the ball of radius `1/2`. |
| `finite_speed`, `lightcone_uniqueness` | Propagation at the background sound speed outside the perturbation; uniqueness of `C¹` solutions in backward light cones. |
| `euler_iff_wave`, `wave_eq_acoustical`, `acousticMetric_mul_inv` | For potential flow, Euler is equivalent to `∂_μ((n/h)∂^μφ) = 0`, whose principal part is the inverse acoustical metric. |

## Assumed

No axioms and no unproved lemmas. The hypotheses are the ones written in each theorem.

## Missing compared with the page

* **Existence.** No local well-posedness theorem is proved, so Theorems A and B say "a `C¹` solution cannot last longer than …", not
  that one exists until then. In Theorem C a solution is constructed only on the domain of dependence.
* **How the solution breaks down for Sobolev-small data.** Theorems A and B bound the lifespan but do not show that `μ → 0`,
  that the fluid variables stay bounded, or that first derivatives blow up. Theorem C shows all three, but its data are small only
  in amplitude: their first derivatives have size of order 1.
* **Christodoulou's own condition.** The page calls it "explicit" without writing it. It is written out in `Target.lean`
  (`christodoulouS`, `ChristodoulouShockFormation`) as a statement only. The condition in Theorems A and B is a different explicit one;
  neither is shown to imply the other.
* **The complete description of the maximal development** and of the geometry of the singular boundary.

The source for the explicit condition is J. Speck's restatement (arXiv:1407.6320, Theorem 1.11.2) of Theorem 14.1 of the book; the book itself
was not consulted.

## Building

See the [top-level README](../README.md). From the top folder: `lake build EulerShock`. atlas-lean pins Lean and Mathlib 4.36.0; the files have
not been compiled against that version. `BLUEPRINT.md` has proof sketches.
