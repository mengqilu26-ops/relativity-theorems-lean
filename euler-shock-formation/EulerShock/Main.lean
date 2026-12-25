import EulerShock.PointwiseGlobal
import EulerShock.PointwiseLocal
import EulerShock.Breakdown

/-!
# Finite-time breakdown of small three-dimensional relativistic Euler flows

No symmetry, no irrotationality; the data are a perturbation of a constant state supported in the
unit ball.
-/

open MeasureTheory Set

namespace RelEuler

/-- **Theorem A (finite-time breakdown, all amplitudes).**
Suppose `F = (1-c_s²)/(h² c_s²)` is nonincreasing, with nonzero derivative at the background
density `nb`.  There are constants `Λ, C > 0`, depending only on the equation of state and `nb`,
such that for all data equal to the constant state outside the unit ball: if for some direction `ω`
and some `q ∈ [-1,1)` the explicit functional
`S = ∫_{x·ω>q} (x·ω-q)² (ω_i T^{0i} + c̄_s (T⁰⁰-ρ̄)) dx` exceeds `Λ` times the (quadratic) relative
energy of the data, then no `C¹` solution exists beyond the time `T` with `log(1 + c̄_s T) = C/S`. -/
theorem finite_lifespan (eos : EOS) {nb : ℝ} (hnb : 0 < nb)
    (hF : AntitoneOn eos.acousticalF (Ioi 0)) (hF' : deriv eos.acousticalF nb < 0) :
    ∃ Λ C : ℝ, 0 < Λ ∧ 0 < C ∧
      ∀ (T : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), 0 < T → IsC1Solution eos T n U →
        ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)) →
        ∀ ω : E3, ‖ω‖ = 1 → ∀ q ∈ Ico (-1 : ℝ) 1,
          Λ * totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x))
            < shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x)) →
          Real.log (1 + eos.cs nb * T)
            ≤ C / shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x)) := by
  obtain ⟨K', C, hK', hC, key⟩ := keyIneq_global eos hnb hF hF'
  obtain ⟨Λ, C', hΛ, hC', H⟩ := breakdown_of_keyIneq eos hnb (Or.inl rfl)
    (by have := eos.cs_pos hnb; positivity) hK' hC key
  refine ⟨Λ, C', hΛ, hC', fun T n U hT sol hd ω hω q hq hS => ?_⟩
  simpa using H T n U hT sol hd (fun _ _ => trivial) ω hω q hq (by simpa using hS)

/-- **Theorem B (every non-exceptional equation of state).**
Suppose only that the genuine nonlinearity coefficient `dH/dn`, `H = (1-c_s²)/h²`, is nonzero at the
background density, and let `s = ∓1` be the opposite of its sign.  There are `Λ, C, δ > 0` such that if
`s S > Λ · (relative energy)`, then a `C¹` solution that stays within `δ` of the constant state
cannot exist beyond the time `T` with `log(1 + c̄_s T) = C/(s S)`. -/
theorem finite_lifespan_nonexceptional (eos : EOS) {nb : ℝ} (hnb : 0 < nb) {s : ℝ}
    (hs : (s = 1 ∧ deriv eos.acousticalH nb < 0) ∨ (s = -1 ∧ 0 < deriv eos.acousticalH nb)) :
    ∃ Λ C δ : ℝ, 0 < Λ ∧ 0 < C ∧ 0 < δ ∧
      ∀ (T : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), 0 < T → IsC1Solution eos T n U →
        ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)) →
        (∀ z ∈ slab T, |n z - nb| ≤ δ ∧ ‖U z‖ ≤ δ) →
        ∀ ω : E3, ‖ω‖ = 1 → ∀ q ∈ Ico (-1 : ℝ) 1,
          Λ * totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x))
            < s * shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x)) →
          Real.log (1 + eos.cs nb * T)
            ≤ C / (s * shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x))) := by
  obtain ⟨K, K', C, δ, hK, hK', hC, hδ, key⟩ := keyIneq_local eos hnb hs
  obtain ⟨Λ, C', hΛ, hC', H⟩ := breakdown_of_keyIneq eos hnb
    (hs.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hK hK' hC key
  refine ⟨Λ, C', δ, hΛ, hC', hδ, fun T n U hT sol hd hsm ω hω q hq hS => ?_⟩
  refine H T n U hT sol hd (fun z hz => ⟨(hsm z hz).1, ?_⟩) ω hω q hq hS
  have h1 : lorentz (U z) ^ 2 = 1 + ‖U z‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [h1]
  have := (hsm z hz).2
  gcongr

end RelEuler
