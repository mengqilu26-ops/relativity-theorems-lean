import EulerShock.ShockDefs

/-!
# The full small-data theorem of Christodoulou, recorded as a statement only

**Nothing in this file is proved, and nothing else in this development uses it.**  It writes out, as a
`Prop`, the shock-formation part of Christodoulou's theorem with his explicit condition on the data
(Theorem 14.1 of *The Formation of Shocks in 3-Dimensional Fluids*, as restated in J. Speck, *Shock
formation in small-data solutions to 3D quasilinear wave equations*, arXiv:1407.6320, Theorem 1.11.2,
equations (1.11.36)-(1.11.41)), so that it can be compared with Theorems A, B and C.
In terms of the potential `φ` of the page, `∂_t φ = h u⁰` and `∂_i φ = -h U_i`.
-/

open MeasureTheory Set Filter Topology ContDiff

namespace RelEuler

/-- The variation `ψ₀ = ∂_t φ - h̄ = h u⁰ - h̄` of the data. -/
noncomputable def psi0 (eos : EOS) (nb : ℝ) (n₀ : E3 → ℝ) (U₀ : E3 → E3) (x : E3) : ℝ :=
  eos.h (n₀ x) * lorentz (U₀ x) - eos.h nb

/-- The radial derivative `∂_r φ = -h U_r` of the potential. -/
noncomputable def dphiRadial (eos : EOS) (n₀ : E3 → ℝ) (U₀ : E3 → E3) (x : E3) : ℝ :=
  -(eos.h (n₀ x) * inner ℝ (U₀ x) (‖x‖⁻¹ • x))

/-- The annulus `1 - a < |x| < 1` (where `0 < u < a`, `u = 1 - |x|`). -/
def annulus (a : ℝ) : Set E3 := {x | 1 - a < ‖x‖ ∧ ‖x‖ < 1}

/-- Christodoulou's functional
`S(a) = ∫_{|x|=1-a} r (ψ₀ - c̄_s ∂_r φ) dA + ∫_{1-a<|x|<1} (2ψ₀ - c̄_s ∂_r φ) d³x`. -/
noncomputable def christodoulouS (eos : EOS) (nb : ℝ) (n₀ : E3 → ℝ) (U₀ : E3 → E3) (a : ℝ) : ℝ :=
  (∫ x in Metric.sphere (0 : E3) (1 - a),
      ‖x‖ * (psi0 eos nb n₀ U₀ x - eos.cs nb * dphiRadial eos n₀ U₀ x) ∂(Measure.euclideanHausdorffMeasure 2))
    + ∫ x in annulus a, (2 * psi0 eos nb n₀ U₀ x - eos.cs nb * dphiRadial eos n₀ U₀ x)

/-- Squared Sobolev norm `H^N` over the annulus of the variations `ψ₀` and `h U_i`. -/
noncomputable def sobolevSq (eos : EOS) (nb : ℝ) (n₀ : E3 → ℝ) (U₀ : E3 → E3) (N : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), ∫ x in annulus a,
    (‖iteratedFDeriv ℝ j (psi0 eos nb n₀ U₀) x‖ ^ 2
      + ‖iteratedFDeriv ℝ j (fun y => eos.h (n₀ y) • U₀ y) x‖ ^ 2)

/-- First-order energy of the variations on the annulus (equivalent, up to constants that depend only on
the background, to the energy in Christodoulou's condition). -/
noncomputable def variationEnergy (eos : EOS) (nb : ℝ) (n₀ : E3 → ℝ) (U₀ : E3 → E3) (a : ℝ) : ℝ :=
  ∫ x in annulus a, (‖fderiv ℝ (psi0 eos nb n₀ U₀) x‖ ^ 2
    + ‖fderiv ℝ (fun y => eos.h (n₀ y) • U₀ y) x‖ ^ 2)

/-- STATEMENT ONLY, NOT PROVED HERE.  Shock formation for small irrotational data under
Christodoulou's explicit condition `s S(a) ≥ C · size · E(a)^{1/2} > 0`, where `s` is opposite to the sign of
`dH/dn`: the exterior solution, foliated by the outgoing acoustical null hypersurfaces `u = const`, `u = 1 - |x|`
at `t = 0`, breaks down at a time `Ts` with `log(1 + c̄_s Ts) ≤ C' a/(s S(a))`, at a point where the fluid variables
have limits, `μ → 0`, and the first derivatives are unbounded. -/
def ChristodoulouShockFormation (eos : EOS) (nb : ℝ) : Prop :=
  ∀ s : ℝ, ((s = 1 ∧ deriv eos.acousticalH nb < 0) ∨ (s = -1 ∧ 0 < deriv eos.acousticalH nb)) →
  ∃ (N : ℕ) (ε₀ C C' : ℝ), 0 < ε₀ ∧ 0 < C ∧ 0 < C' ∧
    ∀ (n₀ : E3 → ℝ) (U₀ : E3 → E3) (Φ₀ : E3 → ℝ) (a : ℝ), a ∈ Ioo (0 : ℝ) (1 / 2) →
      ContDiff ℝ ∞ n₀ → ContDiff ℝ ∞ U₀ → ContDiff ℝ ∞ Φ₀ → (∀ x, 0 < n₀ x) →
      (∀ x, ∀ i : Fin 3, eos.h (n₀ x) * U₀ x i = -fderiv ℝ Φ₀ x (EuclideanSpace.single i 1)) →
      ConstantOutsideUnitBall nb n₀ U₀ →
      √(sobolevSq eos nb n₀ U₀ N a) ≤ ε₀ →
      0 < s * christodoulouS eos nb n₀ U₀ a →
      C * √(sobolevSq eos nb n₀ U₀ N a) * √(variationEnergy eos nb n₀ U₀ a)
        ≤ s * christodoulouS eos nb n₀ U₀ a →
      ∃ (Ts : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) (u : ℝ × E3 → ℝ) (xs : E3),
        0 < Ts ∧ Real.log (1 + eos.cs nb * Ts) ≤ C' * a / (s * christodoulouS eos nb n₀ U₀ a) ∧
        -- `u` is the acoustical eikonal function with `u = 1 - |x|` at `t = 0`
        (∀ x, u (0, x) = 1 - ‖x‖) ∧ ContinuousOn u (slab Ts) ∧
        -- on the exterior region `u < a` the fields are a smooth solution with the given data
        (∀ x, 1 - a < ‖x‖ → n (0, x) = n₀ x ∧ U (0, x) = U₀ x) ∧
        (∀ z ∈ slab Ts, u z < a → 0 < n z ∧
          ContDiffWithinAt ℝ ∞ n (slab Ts) z ∧ ContDiffWithinAt ℝ ∞ U (slab Ts) z ∧
          ContDiffWithinAt ℝ ∞ u (slab Ts) z) ∧
        (∀ z ∈ slab Ts, 0 < z.1 → u z < a →
          (∀ ν, ∑ μ, pd μ (fun w => stress eos (n w) (U w) μ ν) z = 0) ∧
          (∑ μ, pd μ (fun w => current (n w) (U w) μ) z = 0) ∧
          IsEikonalAt eos n U u z ∧ 0 < inverseDensity eos n U u z) ∧
        -- shock formation at the point `(Ts, xs)` of the boundary
        ((Ts, xs) ∈ closure {z ∈ slab Ts | u z < a}) ∧
        (∃ nS, Tendsto n (𝓝[{z ∈ slab Ts | u z < a}] (Ts, xs)) (𝓝 nS)) ∧
        (∃ US, Tendsto U (𝓝[{z ∈ slab Ts | u z < a}] (Ts, xs)) (𝓝 US)) ∧
        Tendsto (inverseDensity eos n U u) (𝓝[{z ∈ slab Ts | u z < a}] (Ts, xs)) (𝓝 0) ∧
        Tendsto (fun z => ‖fderiv ℝ n z‖ + ‖fderiv ℝ U z‖)
          (𝓝[{z ∈ slab Ts | u z < a}] (Ts, xs)) atTop

end RelEuler
