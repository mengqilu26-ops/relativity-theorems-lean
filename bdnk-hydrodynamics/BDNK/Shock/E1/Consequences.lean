import BDNK.Shock.E1.Main
import BDNK.Shock.Consequences

/-! # For `e = 1` the profile solves the equations of motion `∇_m T^{mn} = 0` -/

open Filter Topology
open scoped ContDiff
noncomputable section
namespace BDNK.Shock
open BDNK

private theorem stress_one_transverse {e η₀ : ℝ} {ε v : ℝ → ℝ} (dε : Differentiable ℝ ε)
    (dv : Differentiable ℝ v) (n : Fin 4) (hn : n = 2 ∨ n = 3) (p : Pt) :
    (planar ε v).stress (sharpFluid e η₀) 1 n p = 0 := by
  have hsh : (planar ε v).shear 1 n p = 0 := by
    simp only [Fields.shear, planar_projUp, planar_covULow p (ε := ε) (dv _).hasDerivAt, Fields.projLow,
      planar_uLow, planar_expansion p (ε := ε) (dv _).hasDerivAt]
    rcases hn with rfl | rfl <;> simp [planar, mink, Matrix.diagonal]
  simp only [Fields.stress, hsh, Fields.corrA, Fields.corrPi, Fields.corrQ,
    planar_accel p (ε := ε) (dv _).hasDerivAt, planar_projUp]
  have h2 : pd 2 (fun p : Pt => ε (p 1)) p = 0 := by simpa using pd_planar 2 p (dε _).hasDerivAt
  have h3 : pd 3 (fun p : Pt => ε (p 1)) p = 0 := by simpa using pd_planar 3 p (dε _).hasDerivAt
  rcases hn with rfl | rfl <;> simp [planar, mink, Matrix.diagonal, h2, h3]

/-- **Equations of motion form.** For `e = 1` every shock is joined by a smooth stationary plane-symmetric
solution of `∇_m T^{mn} = 0` with positive energy density. -/
theorem exists_stationary_solution {η₀ : ℝ} (hη : 0 < η₀) {εm vm εp vp : ℝ}
    (hs : IsShock (sharpFluid 1 η₀) εm vm εp vp) :
    ∃ ε v : ℝ → ℝ, ContDiff ℝ ∞ ε ∧ ContDiff ℝ ∞ v ∧ (∀ x, 0 < ε x) ∧
      (∀ n p, (planar ε v).divStress (sharpFluid 1 η₀) n p = 0) ∧
      Tendsto ε atBot (𝓝 εm) ∧ Tendsto v atBot (𝓝 vm) ∧
      Tendsto ε atTop (𝓝 εp) ∧ Tendsto v atTop (𝓝 vp) := by
  obtain ⟨ε, v, hε, hv, hp⟩ := exists_smooth_profile hη hs
  refine ⟨ε, v, hε, hv, hp.ε_pos, fun n p => ?_, hp.ε_bot, hp.v_bot, hp.ε_top, hp.v_top⟩
  have dε : Differentiable ℝ ε := hε.differentiable (by norm_num)
  have dv : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hc : ∀ l a b x, christoffel (planar ε v).g l a b x = 0 := fun l a b x =>
    christoffel_const mink l a b x
  have hk : ∃ k, ∀ p, (planar ε v).stress (sharpFluid 1 η₀) 1 n p = k := by
    obtain ⟨k1, h1⟩ := hp.flux11
    obtain ⟨k0, h0⟩ := hp.flux01
    fin_cases n
    · exact ⟨k0, fun p => (planar_symm p).trans (h0 p)⟩
    · exact ⟨k1, h1⟩
    · exact ⟨0, stress_one_transverse dε dv 2 (Or.inl rfl)⟩
    · exact ⟨0, stress_one_transverse dε dv 3 (Or.inr rfl)⟩
  obtain ⟨k, hk⟩ := hk
  simp only [Fields.divStress, hc, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (1 : Fin 4) (fun m _ hm =>
    pd_eq_zero_of_ne (planar_dep dε dv m n) hm _) (by simp),
    show (planar ε v).stress (sharpFluid 1 η₀) 1 n = fun _ => k from funext hk]
  exact pd_const _ _ _

end BDNK.Shock
