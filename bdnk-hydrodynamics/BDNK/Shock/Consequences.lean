import BDNK.Shock.Main
import BDNK.Shock.Causal

/-!
# Complements: the theorem is not vacuous, the fluid is causal, and the link to `∇_m T^{mn} = 0`
-/

open Filter Topology
noncomputable section
namespace BDNK.Shock
open BDNK

/-- For every upstream velocity `vm > 1/√2` there is a shock, with explicit downstream state. -/
theorem shock_exists {e η₀ εm vm : ℝ} (he : 0 < e) (he1 : e < 1) (h0 : 0 < εm) (hv : 0 < vm)
    (h : 1/2 < vm^2) :
    IsShock (sharpFluid e η₀) εm vm (εm*(8*vm^2-1)/3) (√((vm^2+1)/(8*vm^2-1))) := by
  have hd : 0 < 8*vm^2-1 := by linarith
  have hn : 8*vm^2-1 ≠ 0 := hd.ne'
  have hn' : vm^2*8-1 ≠ 0 := by linarith
  have hq : 0 < (vm^2+1)/(8*vm^2-1) := by positivity
  have hs := Real.sq_sqrt hq.le
  have dc {c t : ℝ} : DifferentiableAt ℝ (fun _ : ℝ => c) t := differentiableAt_const _
  have hE : 0 < εm*(8*vm^2-1)/3 := by positivity
  refine ⟨h0, hE, Real.sqrt_pos.2 hq, ?_, ?_, ?_⟩
  · rw [Real.sqrt_lt' hv, div_lt_iff₀ hd]; nlinarith
  · rw [planar_stress_one_one he he1 0 h0 dc dc, planar_stress_one_one he he1 0 hE dc dc]
    simp only [deriv_const, zero_div, mul_zero, add_zero]
    rw [hs]; field_simp; ring
  · rw [planar_stress_zero_one he he1 0 h0 dc dc, planar_stress_zero_one he he1 0 hE dc dc]
    simp only [deriv_const, zero_div, mul_zero, add_zero]
    rw [hs]
    have e1 : 1 + (vm^2+1)/(8*vm^2-1) = (3*vm)^2/(8*vm^2-1) := by field_simp; ring
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_sq (by positivity), add_comm (vm^2) 1]
    have h3 := Real.sq_sqrt hd.le
    have h4 := Real.sqrt_pos.2 hd
    generalize √(8*vm^2-1) = r at *
    have h5 := h4.ne'
    rw [← h3]
    field_simp

/-- The equations of `sharpFluid` are causal at every regular state of positive energy density. -/
theorem sharpFluid_causal {e η₀ : ℝ} (he : 0 < e) (he1 : e < 1) (hη : 0 < η₀) {φ : Fields} {p : Pt}
    (h : RegularAt (sharpFluid e η₀) φ p) (hE : 0 < φ.ε p) :
    Causal (φ.g p) (fluidSymbol (sharpFluid e η₀) φ p) (fluidTangent φ p) :=
  (fluid_causal_iff h (sharpFluid_basic he he1 hη hE)).2 (sharpFluid_causalIneq he he1 hη hE)

private theorem pd_eq_zero_of_ne {F : Pt → ℝ} (hF : ∀ p p' : Pt, p 1 = p' 1 → F p = F p')
    {m : Fin 4} (hm : m ≠ 1) (p : Pt) : pd m F p = 0 := by
  unfold pd
  by_cases h : DifferentiableAt ℝ F p
  · have h1 := h.hasFDerivAt.hasLineDerivAt (Pi.single m 1)
    have h2 : HasLineDerivAt ℝ F 0 p (Pi.single m 1) := by
      have : (fun t : ℝ => F (p + t • (Pi.single m 1 : Pt))) = fun _ => F p := by
        funext t; apply hF; simp [Pi.single_eq_of_ne hm.symm]
      unfold HasLineDerivAt; rw [this]; exact hasDerivAt_const _ _
    exact h1.unique h2
  · simp [fderiv_zero_of_not_differentiableAt h]

private theorem planar_dep {C : Fluid} {ε v : ℝ → ℝ} (dε : Differentiable ℝ ε) (dv : Differentiable ℝ v)
    (m n : Fin 4) (p p' : Pt) (h : p 1 = p' 1) :
    (planar ε v).stress C m n p = (planar ε v).stress C m n p' := by
  have h1 : ∀ i f, Differentiable ℝ f → pd i (fun y => f (y 1)) p = pd i (fun y => f (y 1)) p' := by
    intro i f hf
    rw [pd_planar i p (hf _).hasDerivAt, pd_planar i p' (hf _).hasDerivAt, h]
  have hU : ∀ a m, (planar ε v).covU a m p = (planar ε v).covU a m p' := by
    intro a m
    rw [planar_covU p (dv _).hasDerivAt, planar_covU p' (dv _).hasDerivAt, h]
  have he : ∀ i, pd i (planar ε v).ε p = pd i (planar ε v).ε p' := fun i => h1 i ε dε
  have hu : (planar ε v).u p = (planar ε v).u p' := by simp [planar, h]
  have hε : (planar ε v).ε p = (planar ε v).ε p' := by simp [planar, h]
  have hg : (planar ε v).g p = (planar ε v).g p' := rfl
  simp only [Fields.stress, Fields.corrA, Fields.corrPi, Fields.corrQ, Fields.shear, Fields.dotEps,
    Fields.expansion, Fields.accel, Fields.covULow, Fields.projUp, Fields.projLow, Fields.uLow, hU, he,
    hu, hε, hg]

private theorem planar_symm {C : Fluid} {ε v : ℝ → ℝ} (p : Pt) :
    (planar ε v).stress C 1 0 p = (planar ε v).stress C 0 1 p := by
  have hP : ∀ a b, (planar ε v).projUp a b p = (planar ε v).projUp b a p := by
    intro a b
    simp only [Fields.projUp, planar, mink_inv]
    rw [mul_comm]; congr 1
    simp only [mink, Matrix.diagonal_apply]; by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hL : ∀ a b, (planar ε v).projLow a b p = (planar ε v).projLow b a p := by
    intro a b
    simp only [Fields.projLow, planar]
    rw [mul_comm]; congr 1
    simp only [mink, Matrix.diagonal_apply]; by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hs : (planar ε v).shear 1 0 p = (planar ε v).shear 0 1 p := by
    unfold Fields.shear
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hL b a]; ring
  unfold Fields.stress
  rw [hs, hP 1 0]; ring

/-- For C² planar fields, the equations of motion `∇_m T^{mn} = 0` make `T¹¹` and `T⁰¹` constant. -/
theorem flux_const_of_divStress {e η₀ : ℝ} (he : 0 < e) (he1 : e < 1) {ε v : ℝ → ℝ}
    (hε : ContDiff ℝ 2 ε) (hv : ContDiff ℝ 2 v) (h0 : ∀ x, 0 < ε x)
    (h : ∀ n p, (planar ε v).divStress (sharpFluid e η₀) n p = 0) :
    (∃ k, ∀ p, (planar ε v).stress (sharpFluid e η₀) 1 1 p = k) ∧
      ∃ k, ∀ p, (planar ε v).stress (sharpFluid e η₀) 0 1 p = k := by
  have dε : Differentiable ℝ ε := hε.differentiable (by norm_num)
  have dv : Differentiable ℝ v := hv.differentiable (by norm_num)
  have dε' : Differentiable ℝ (deriv ε) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hε).2.2.differentiable (by norm_num)
  have dv' : Differentiable ℝ (deriv v) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 hv).2.2.differentiable (by norm_num)
  have key : ∀ n (f : ℝ → ℝ), Differentiable ℝ f →
      (∀ p, (planar ε v).stress (sharpFluid e η₀) 1 n p = f (p 1)) → ∀ x, f x = f 0 := by
    intro n f hf hs x
    refine is_const_of_deriv_eq_zero hf (fun y => ?_) x 0
    have h1 := h n (fun _ => y)
    have hc : ∀ l a b x, christoffel (planar ε v).g l a b x = 0 := fun l a b x =>
      christoffel_const mink l a b x
    simp only [Fields.divStress, hc, zero_mul, Finset.sum_const_zero, add_zero] at h1
    rw [Finset.sum_eq_single (1 : Fin 4) (fun m _ hm =>
      pd_eq_zero_of_ne (planar_dep dε dv m n) hm _) (by simp)] at h1
    rw [show (planar ε v).stress (sharpFluid e η₀) 1 n = fun p => f (p 1) from funext hs,
      pd_planar 1 _ (hf _).hasDerivAt] at h1
    simpa using h1
  have hsq : ∀ x, √(1 + v x ^ 2) ≠ 0 := fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  have he0 : e * (4 - e) ≠ 0 := mul_ne_zero he.ne' (by linarith)
  have hE : Differentiable ℝ fun x => ε x ^ (3 / 4 : ℝ) := fun x =>
    (dε x).rpow_const (Or.inl (h0 x).ne')
  have hS : Differentiable ℝ fun x => √(1 + v x ^ 2) := fun x =>
    ((dv x).fun_pow 2 |>.const_add 1).sqrt (by positivity)
  have hεne : ∀ x, 4 * ε x ≠ 0 := fun x => by have := h0 x; positivity
  constructor
  · have hs := fun p => planar_stress_one_one (η₀ := η₀) he he1 (ε := ε) (v := v) p (h0 _) (dε _) (dv _)
    refine ⟨_, fun p => (hs p).trans (key 1 (fun x => ε x * (4 * v x ^ 2 + 1) / 3 + η₀ * ε x ^ (3 / 4 : ℝ) *
        (4 * v x * S5 e (v x ^ 2) / (e * (4 - e)) * (deriv ε x / (4 * ε x))
          + 4 * P0 e (v x ^ 2) / (3 * (e * (4 - e))) * deriv v x)) ?_ hs (p 1))⟩
    have hd := dε'.fun_div (dε.const_mul 4) hεne
    unfold S5 P0
    fun_prop
  · have hs := fun p => planar_stress_zero_one (η₀ := η₀) he he1 (ε := ε) (v := v) p (h0 _) (dε _) (dv _)
    refine ⟨_, fun p => (hs p).trans (key 0 (fun x => 4 / 3 * ε x * v x * √(1 + v x ^ 2)
        + η₀ * ε x ^ (3 / 4 : ℝ) * (4 * √(1 + v x ^ 2) * S3 e (v x ^ 2) / (e * (4 - e))
            * (deriv ε x / (4 * ε x))
          + 4 * v x * P1 e (v x ^ 2) / (3 * (e * (4 - e)) * √(1 + v x ^ 2)) * deriv v x)) ?_
        (fun p => (planar_symm p).trans (hs p)) (p 1))⟩
    have hd := dε'.fun_div (dε.const_mul 4) hεne
    have hd2 : Differentiable ℝ fun x => 4 * v x * P1 e (v x ^ 2) / (3 * (e * (4 - e)) * √(1 + v x ^ 2)) := by
      refine Differentiable.fun_div ?_ (hS.const_mul _) fun x => mul_ne_zero (by simpa using he0) (hsq x)
      unfold P1; fun_prop
    unfold S3
    fun_prop

/-- **Equations of motion form.** For a strong shock there is no C² stationary plane-symmetric solution of
`∇_m T^{mn} = 0` with positive energy density that joins the two states. -/
theorem no_stationary_solution_of_strong_shock {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ V : ℝ, ∀ η₀ > 0, ∀ εm vm εp vp : ℝ, V < vm → IsShock (sharpFluid e η₀) εm vm εp vp →
      ¬ ∃ ε v : ℝ → ℝ, ContDiff ℝ 2 ε ∧ ContDiff ℝ 2 v ∧ (∀ x, 0 < ε x) ∧
        (∀ n p, (planar ε v).divStress (sharpFluid e η₀) n p = 0) ∧
        Tendsto ε atBot (𝓝 εm) ∧ Tendsto v atBot (𝓝 vm) ∧
        Tendsto ε atTop (𝓝 εp) ∧ Tendsto v atTop (𝓝 vp) := by
  obtain ⟨V, H⟩ := no_profile_of_strong_shock he he1
  refine ⟨V, fun η₀ hη εm vm εp vp hV hs => ?_⟩
  rintro ⟨ε, v, hε, hv, h0, hd, h1, h2, h3, h4⟩
  obtain ⟨k1, k2⟩ := flux_const_of_divStress he he1 hε hv h0 hd
  exact H η₀ hη _ _ _ _ hV hs ⟨ε, v, hε.of_le (by norm_num), hv.of_le (by norm_num), h0, k1, k2, h1, h2, h3, h4⟩

end BDNK.Shock
