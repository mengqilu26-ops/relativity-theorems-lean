import BDNK.Shock.Defs
import BDNK.Linearize

/-! # Uniform fluids at rest: the stress tensor and the equations of motion -/

open Filter Topology Set
open scoped ContDiff

noncomputable section
namespace BDNK.Uniform
open BDNK BDNK.Shock

/-- A uniform fluid at rest in Minkowski space, with energy density `ε(x⁰)`. -/
def uniform (ε : ℝ → ℝ) : Fields where
  g := fun _ => mink
  ε := fun p => ε (p 0)
  u := fun _ => ![1, 0, 0, 0]

/-- `ε` gives a uniform solution of the equations of motion for times in `(a, T)`, of class C² and with
positive energy density. -/
structure IsSolution (C : Fluid) (a T : ℝ) (ε : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 ε (Ioo a T)
  pos : ∀ t ∈ Ioo a T, 0 < ε t
  eqs : ∀ n p, p 0 ∈ Ioo a T → (uniform ε).divStress C n p = 0

/-- The energy `T⁰⁰` at time `t`. -/
def energy (C : Fluid) (ε : ℝ → ℝ) (t : ℝ) : ℝ := (uniform ε).stress C 0 0 (fun _ => t)

/-! ### The stress tensor -/

theorem pd_time {f : ℝ → ℝ} {f' : ℝ} (i : Fin 4) (p : Pt) (hf : HasDerivAt f f' (p 0)) :
    pd i (fun y => f (y 0)) p = if i = 0 then f' else 0 := by
  have h1 : HasFDerivAt (fun y : Pt => y 0) (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).hasFDerivAt
  have h2 := (hf.comp_hasFDerivAt p h1).fderiv
  simp only [Function.comp_def] at h2
  unfold pd
  rw [h2]
  fin_cases i <;> simp

theorem pd_time_ne (f : ℝ → ℝ) {i : Fin 4} (hi : i ≠ 0) (p : Pt) : pd i (fun y => f (y 0)) p = 0 := by
  unfold pd
  by_cases h : DifferentiableAt ℝ (fun y : Pt => f (y 0)) p
  · have h1 := h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
    have h2 : HasLineDerivAt ℝ (fun y : Pt => f (y 0)) 0 p (Pi.single i 1) := by
      have : (fun t : ℝ => f ((p + t • (Pi.single i 1 : Pt)) 0)) = fun _ => f (p 0) := by
        funext t; simp [Pi.single_eq_of_ne hi.symm]
      unfold HasLineDerivAt; rw [this]; exact hasDerivAt_const _ _
    exact h1.unique h2
  · simp [fderiv_zero_of_not_differentiableAt h]

theorem uniform_covU (ε : ℝ → ℝ) (a m : Fin 4) (p : Pt) : (uniform ε).covU a m p = 0 := by
  have hc : ∀ l, christoffel (uniform ε).g m a l p = 0 := fun l => christoffel_const mink m a l p
  simp only [Fields.covU, hc, zero_mul, Finset.sum_const_zero, add_zero]
  exact pd_const _ _ _

/-- The stress tensor of a uniform fluid at rest. -/
theorem uniform_stress (C : Fluid) {ε : ℝ → ℝ} {D : ℝ} (p : Pt) (h : HasDerivAt ε D (p 0)) (m n : Fin 4) :
    (uniform ε).stress C m n p = if m = n then
      (if m = 0 then ε (p 0) + C.τε (ε (p 0)) * D else C.P (ε (p 0)) + C.τP (ε (p 0)) * D) else 0 := by
  have hexp : (uniform ε).expansion p = 0 := by simp [Fields.expansion, uniform_covU]
  have hpd : ∀ a, pd a (uniform ε).ε p = if a = 0 then D else 0 := fun a => pd_time a p h
  have hdot : (uniform ε).dotEps p = D := by
    simp only [Fields.dotEps, hpd]; simp [uniform]
  have hacc : ∀ m, (uniform ε).accel m p = 0 := by simp [Fields.accel, uniform_covU]
  have hpr : ∀ m n, (uniform ε).projUp m n p = if m = n then (if m = 0 then 0 else 1) else 0 := by
    intro m n
    simp only [Fields.projUp, uniform, mink_inv]
    fin_cases m <;> fin_cases n <;> simp [mink, Matrix.diagonal]
  have hsh : (uniform ε).shear m n p = 0 := by
    simp [Fields.shear, Fields.covULow, uniform_covU, hexp]
  have hQ : ∀ m, (uniform ε).corrQ C m p = 0 := by
    intro m
    simp only [Fields.corrQ, hacc, hpr, hpd]
    fin_cases m <;> simp
  have hu : ∀ m, (uniform ε).u p m = if m = 0 then 1 else 0 := by
    intro m; fin_cases m <;> simp [uniform]
  have hε : (uniform ε).ε p = ε (p 0) := rfl
  simp only [Fields.stress, hsh, hQ, Fields.corrA, Fields.corrPi, hexp, hdot, hpr, hu, hε]
  by_cases hmn : m = n
  · subst hmn; by_cases hm : m = 0 <;> simp [hm]
  · by_cases hm : m = 0
    · subst hm; simp [Ne.symm hmn, hmn]
    · simp [hmn, hm]

theorem energy_eq (C : Fluid) {ε : ℝ → ℝ} {D t : ℝ} (h : HasDerivAt ε D t) :
    energy C ε t = ε t + C.τε (ε t) * D := by
  unfold energy
  simpa using uniform_stress C (fun _ => t) h 0 0

/-- The equations of motion of a uniform fluid at rest: the energy is constant. -/
theorem uniform_divStress (C : Fluid) {ε : ℝ → ℝ} {E' : ℝ} (p : Pt)
    (h : ∀ᶠ t in 𝓝 (p 0), DifferentiableAt ℝ ε t) (hE : HasDerivAt (energy C ε) E' (p 0)) (n : Fin 4) :
    (uniform ε).divStress C n p = if n = 0 then E' else 0 := by
  have hc : ∀ l a b x, christoffel (uniform ε).g l a b x = 0 := fun l a b x => christoffel_const mink l a b x
  have hev : ∀ᶠ y : Pt in 𝓝 p, DifferentiableAt ℝ ε (y 0) :=
    (continuous_apply (0 : Fin 4)).continuousAt.eventually h
  have key : ∀ m, pd m ((uniform ε).stress C m n) p = if m = 0 ∧ n = 0 then E' else 0 := by
    intro m
    have h1 : (uniform ε).stress C m n =ᶠ[𝓝 p] fun y => (uniform ε).stress C m n (fun _ => y 0) := by
      filter_upwards [hev] with y hy
      rw [uniform_stress C y hy.hasDerivAt, uniform_stress C (fun _ => y 0) hy.hasDerivAt]
    unfold pd
    rw [h1.fderiv_eq]
    change pd m (fun y => (fun t => (uniform ε).stress C m n (fun _ => t)) (y 0)) p = _
    by_cases hm : m = 0
    · subst hm
      by_cases hn : n = 0
      · subst hn; simpa [energy] using pd_time 0 p hE
      · have h2 : HasDerivAt (fun t => (uniform ε).stress C 0 n (fun _ => t)) 0 (p 0) := by
          refine (hasDerivAt_const (p 0) (0 : ℝ)).congr_of_eventuallyEq ?_
          filter_upwards [h] with t ht
          rw [uniform_stress C (fun _ => t) ht.hasDerivAt]; simp [Ne.symm hn]
        simpa [hn] using pd_time 0 p h2
    · exact (pd_time_ne (fun t => (uniform ε).stress C m n (fun _ => t)) hm p).trans (by simp [hm])
  simp only [Fields.divStress, hc, zero_mul, Finset.sum_const_zero, add_zero, key]
  by_cases hn : n = 0 <;> simp [hn]

end BDNK.Uniform
