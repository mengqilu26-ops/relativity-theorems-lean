import EulerShock.EOSLemmas

/-! # Conservation laws satisfied by a `C¹` solution, and the primitive form of the equations -/

open MeasureTheory Set

namespace RelEuler

variable {eos : EOS} {T : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}

theorem cons_lorentz_sq (U : E3) : lorentz U ^ 2 = 1 + (U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2) := by
  unfold lorentz
  rw [Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

theorem cons_lorentz_sq' (U : E3) : lorentz U ^ 2 = 1 + ‖U‖ ^ 2 := by
  unfold lorentz
  rw [Real.sq_sqrt (by positivity)]

theorem cons_fourVel_zero (U : E3) : fourVel U 0 = lorentz U := rfl

theorem cons_fourVel_succ (U : E3) (i : Fin 3) : fourVel U i.succ = U i := rfl

theorem cons_mink_zero_zero : mink 0 0 = -1 := by simp [mink]

theorem cons_mink_zero_succ (i : Fin 3) : mink 0 i.succ = 0 := by
  simp [mink, (Fin.succ_ne_zero i).symm]

theorem cons_mink_succ_zero (i : Fin 3) : mink i.succ 0 = 0 := by
  simp [mink]

theorem cons_mink_succ_succ (i j : Fin 3) : mink i.succ j.succ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [mink, Matrix.diagonal]

theorem cons_stress_symm (eos : EOS) (n : ℝ) (U : E3) (μ ν : Fin 4) :
    stress eos n U μ ν = stress eos n U ν μ := by
  have : mink μ ν = mink ν μ := by
    unfold mink
    rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : μ = ν
    · subst h; rfl
    · simp [h, Ne.symm h]
  unfold stress
  rw [this]; ring

theorem cons_rho_add_p (eos : EOS) (n : ℝ) : eos.rho n + eos.p n = n * eos.h n := by
  unfold EOS.p; ring

theorem cons_stress00 (eos : EOS) (n : ℝ) (U : E3) :
    stress eos n U 0 0 = n * eos.h n * lorentz U ^ 2 - eos.p n := by
  unfold stress
  rw [cons_rho_add_p, cons_mink_zero_zero, cons_fourVel_zero]; ring

theorem cons_stress0i (eos : EOS) (n : ℝ) (U : E3) (i : Fin 3) :
    stress eos n U 0 i.succ = n * eos.h n * lorentz U * U i := by
  unfold stress
  rw [cons_rho_add_p, cons_mink_zero_succ, cons_fourVel_zero, cons_fourVel_succ]; ring

theorem cons_stressij (eos : EOS) (n : ℝ) (U : E3) (i j : Fin 3) :
    stress eos n U i.succ j.succ
      = n * eos.h n * U i * U j + eos.p n * (if i = j then 1 else 0) := by
  unfold stress
  rw [cons_rho_add_p, cons_mink_succ_succ, cons_fourVel_succ, cons_fourVel_succ]

theorem cons_inner (U ω : E3) : inner ℝ U ω = U 0 * ω 0 + U 1 * ω 1 + U 2 * ω 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem one_le_lorentz (U : E3) : 1 ≤ lorentz U := by
  unfold lorentz
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg ‖U‖]

theorem cons_lorentz_pos (U : E3) : 0 < lorentz U := lt_of_lt_of_le one_pos (one_le_lorentz U)

/-- The four-velocity is a future-directed unit timelike vector. -/
theorem fourVel_unit (U : E3) :
    0 < fourVel U 0 ∧ ∑ μ, ∑ ν, mink μ ν * fourVel U μ * fourVel U ν = -1 := by
  refine ⟨cons_lorentz_pos U, ?_⟩
  have h := cons_lorentz_sq U
  simp only [Fin.sum_univ_succ (n := 3), cons_mink_zero_zero, cons_mink_zero_succ,
    cons_mink_succ_zero, cons_mink_succ_succ, cons_fourVel_zero, cons_fourVel_succ]
  simp [Fin.sum_univ_three]
  linarith

/-- Every future-directed unit timelike vector is a `fourVel`. -/
theorem exists_fourVel_eq (u : Fin 4 → ℝ) (h0 : 0 < u 0)
    (hu : ∑ μ, ∑ ν, mink μ ν * u μ * u ν = -1) : ∃ U : E3, u = fourVel U := by
  refine ⟨WithLp.toLp 2 (fun i => u i.succ), ?_⟩
  simp only [Fin.sum_univ_succ (n := 3), cons_mink_zero_zero, cons_mink_zero_succ,
    cons_mink_succ_zero, cons_mink_succ_succ] at hu
  simp [Fin.sum_univ_three] at hu
  funext μ
  refine Fin.cases ?_ (fun i => rfl) μ
  rw [cons_fourVel_zero]
  have h := cons_lorentz_sq (WithLp.toLp 2 (fun i => u i.succ))
  have h1 := cons_lorentz_pos (WithLp.toLp 2 (fun i => u i.succ))
  refine (pow_left_inj₀ h0.le h1.le two_ne_zero).1 ?_
  rw [h]
  simp
  linarith

theorem relEnergy_eq (eos : EOS) (nb n : ℝ) (U : E3) :
    relEnergy eos nb n U = relEnergyS eos nb n (lorentz U) := by
  unfold relEnergy relEnergyS current
  rw [cons_stress00, cons_fourVel_zero]
  have := cons_rho_add_p eos nb
  linear_combination -this

theorem chargeDens_eq (eos : EOS) (nb s K n : ℝ) (ω U : E3) :
    chargeDens eos nb ω s K n U = densS eos nb s K n (inner ℝ U ω) (lorentz U) := by
  unfold chargeDens densS outgoing
  rw [relEnergy_eq, cons_inner]
  simp only [cons_stress00, cons_stress0i, Fin.sum_univ_three]
  ring

theorem prod_eq (eos : EOS) {nb : ℝ} (hnb : 0 < nb) (s K n : ℝ) {ω : E3} (hω : ‖ω‖ = 1) (U : E3) :
    ∑ i, ω i * chargeFlux eos nb ω s K n U i - eos.cs nb * chargeDens eos nb ω s K n U
      = prodS eos nb s K n (inner ℝ U ω) (lorentz U) := by
  have hw : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq ω
    rw [hω, Fin.sum_univ_three] at this
    linarith
  have hc := eos.cs_sq hnb
  rw [chargeDens_eq, cons_inner]
  unfold chargeFlux densS prodS current
  simp only [cons_stress0i, cons_stressij, cons_mink_succ_succ, cons_fourVel_succ,
    Fin.sum_univ_three]
  simp
  generalize lorentz U = g
  generalize relEnergyS eos nb n g = R
  rw [← hc]
  linear_combination (s * (eos.p n - eos.p nb)) * hw

theorem inner_sq_add_one_le {ω : E3} (hω : ‖ω‖ = 1) (U : E3) :
    (inner ℝ U ω) ^ 2 + 1 ≤ lorentz U ^ 2 := by
  rw [cons_lorentz_sq']
  have h := abs_real_inner_le_norm U ω
  rw [hω, mul_one] at h
  have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  linarith

theorem cons_lorentz_zero : lorentz 0 = 1 := by simp [lorentz]

theorem chargeDens_const (eos : EOS) (nb s K : ℝ) (ω : E3) : chargeDens eos nb ω s K nb 0 = 0 := by
  rw [chargeDens_eq, cons_lorentz_zero, inner_zero_left]
  unfold densS relEnergyS EOS.p
  ring

theorem chargeFlux_const (eos : EOS) (nb s K : ℝ) (ω : E3) (i : Fin 3) :
    chargeFlux eos nb ω s K nb 0 i = 0 := by
  unfold chargeFlux current
  simp only [cons_stress0i, cons_stressij, cons_mink_succ_succ, cons_fourVel_succ]
  simp

theorem relEnergy_nonneg (eos : EOS) {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) (U : E3) :
    0 ≤ relEnergy eos nb n U := by
  rw [relEnergy_eq]
  exact eos.relEnergyS_nonneg hn hnb (one_le_lorentz U)

theorem cons_contDiff_lorentz {k : WithTop ℕ∞} : ContDiff ℝ k lorentz := by
  unfold lorentz
  refine ContDiff.sqrt (contDiff_const.add (contDiff_id.norm_sq ℝ)) (fun x => ?_)
  positivity

theorem cons_contDiff_fourVel {k : WithTop ℕ∞} (μ : Fin 4) :
    ContDiff ℝ k (fun U : E3 => fourVel U μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact cons_contDiff_lorentz
  · exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

namespace IsC1Solution

theorem cons_fourVel (sol : IsC1Solution eos T n U) (μ : Fin 4) :
    ContDiffOn ℝ 1 (fun z => fourVel (U z) μ) (slab T) :=
  (cons_contDiff_fourVel μ).comp_contDiffOn sol.contDiffOn_U

theorem cons_current (sol : IsC1Solution eos T n U) (μ : Fin 4) :
    ContDiffOn ℝ 1 (fun z => current (n z) (U z) μ) (slab T) :=
  sol.contDiffOn_n.mul (sol.cons_fourVel μ)

theorem cons_stress (sol : IsC1Solution eos T n U) (μ ν : Fin 4) :
    ContDiffOn ℝ 1 (fun z => stress eos (n z) (U z) μ ν) (slab T) := by
  have hp : ContDiffOn ℝ 1 (fun z => eos.p (n z)) (slab T) :=
    (eos.contDiffOn_p.of_le (by norm_num)).comp sol.contDiffOn_n (fun z hz => sol.pos z hz)
  have hr : ContDiffOn ℝ 1 (fun z => eos.rho (n z)) (slab T) :=
    (eos.contDiffOn.of_le (by norm_num)).comp sol.contDiffOn_n (fun z hz => sol.pos z hz)
  exact (((hr.add hp).mul (sol.cons_fourVel μ)).mul (sol.cons_fourVel ν)).add
    (hp.mul contDiffOn_const)

theorem contDiffOn_chargeDens (sol : IsC1Solution eos T n U) (nb s K : ℝ) (ω : E3) :
    ContDiffOn ℝ 1 (fun z => chargeDens eos nb ω s K (n z) (U z)) (slab T) := by
  unfold chargeDens outgoing relEnergy
  have h00 := sol.cons_stress 0 0
  have hj := sol.cons_current 0
  refine ContDiffOn.sub (contDiffOn_const.mul (ContDiffOn.add ?_ ?_)) (contDiffOn_const.mul ?_)
  · exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (sol.cons_stress 0 i.succ)
  · exact contDiffOn_const.mul (h00.sub contDiffOn_const)
  · exact (h00.sub contDiffOn_const).sub (contDiffOn_const.mul (hj.sub contDiffOn_const))

theorem contDiffOn_chargeFlux (sol : IsC1Solution eos T n U) (nb s K : ℝ) (ω : E3) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun z => chargeFlux eos nb ω s K (n z) (U z) i) (slab T) := by
  unfold chargeFlux
  have h00 := sol.cons_stress 0 i.succ
  have hj := sol.cons_current i.succ
  refine ContDiffOn.sub (contDiffOn_const.mul (ContDiffOn.add ?_ ?_)) (contDiffOn_const.mul ?_)
  · exact ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul ((sol.cons_stress i.succ j.succ).sub contDiffOn_const)
  · exact contDiffOn_const.mul h00
  · exact h00.sub (contDiffOn_const.mul hj)

theorem cons_slab_nhds {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) : slab T ∈ nhds z := by
  refine Filter.mem_of_superset (prod_mem_nhds (Ioo_mem_nhds hz.1 hz.2) Filter.univ_mem) ?_
  exact prod_mono Ioo_subset_Ico_self subset_rfl

theorem cons_hasFDerivAt {f : ℝ × E3 → ℝ} (hf : ContDiffOn ℝ 1 f (slab T)) {z : ℝ × E3}
    (hz : z.1 ∈ Ioo 0 T) : HasFDerivAt f (fderiv ℝ f z) z :=
  ((hf.contDiffAt (cons_slab_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt

/-- The charge is conserved. -/
theorem charge_conservation (sol : IsC1Solution eos T n U) (nb s K : ℝ) (ω : E3)
    {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) :
    pd 0 (fun z => chargeDens eos nb ω s K (n z) (U z)) z
      + ∑ i : Fin 3, pd i.succ (fun z => chargeFlux eos nb ω s K (n z) (U z) i) z = 0 := by
  have hT := fun μ ν => cons_hasFDerivAt (sol.cons_stress μ ν) hz
  have hJ := fun μ => cons_hasFDerivAt (sol.cons_current μ) hz
  have h0 : pd 0 (fun z => chargeDens eos nb ω s K (n z) (U z)) z
      = s * (∑ i : Fin 3, ω i * pd 0 (fun w => stress eos (n w) (U w) 0 i.succ) z
          + eos.cs nb * pd 0 (fun w => stress eos (n w) (U w) 0 0) z)
        - K * (pd 0 (fun w => stress eos (n w) (U w) 0 0) z
          - eos.h nb * pd 0 (fun w => current (n w) (U w) 0) z) := by
    have := (((HasFDerivAt.fun_sum (u := Finset.univ)
      (fun (i : Fin 3) _ => (hT 0 i.succ).const_mul (ω i))).add
      (((hT 0 0).sub_const (eos.rho nb)).const_mul (eos.cs nb))).const_mul s).sub
      ((((hT 0 0).sub_const (eos.rho nb)).sub
        (((hJ 0).sub_const nb).const_mul (eos.h nb))).const_mul K)
    unfold pd
    have h2 := this.fderiv
    refine (congrArg (fun L => L (e4 0)) h2).trans ?_
    simp [Fin.sum_univ_three]
    ring
  have hi : ∀ i : Fin 3, pd i.succ (fun z => chargeFlux eos nb ω s K (n z) (U z) i) z
      = s * (∑ j : Fin 3, ω j * pd i.succ (fun w => stress eos (n w) (U w) i.succ j.succ) z
          + eos.cs nb * pd i.succ (fun w => stress eos (n w) (U w) i.succ 0) z)
        - K * (pd i.succ (fun w => stress eos (n w) (U w) i.succ 0) z
          - eos.h nb * pd i.succ (fun w => current (n w) (U w) i.succ) z) := by
    intro i
    have := (((HasFDerivAt.fun_sum (u := Finset.univ)
      (fun (j : Fin 3) _ => ((hT i.succ j.succ).sub_const
        (eos.p nb * mink i.succ j.succ)).const_mul (ω j))).add
      ((hT 0 i.succ).const_mul (eos.cs nb))).const_mul s).sub
      (((hT 0 i.succ).sub ((hJ i.succ).const_mul (eos.h nb))).const_mul K)
    have hs : (fun w => stress eos (n w) (U w) i.succ 0)
        = (fun w => stress eos (n w) (U w) 0 i.succ) := by
      funext w; exact cons_stress_symm _ _ _ _ _
    rw [hs]
    unfold pd
    have h2 := this.fderiv
    refine (congrArg (fun L => L (e4 i.succ)) h2).trans ?_
    simp [Fin.sum_univ_three]
    ring
  have e := sol.energy_momentum z hz
  have q := sol.particle z hz
  have e0 := e 0
  have e1 := e (Fin.succ 0)
  have e2 := e (Fin.succ 1)
  have e3 := e (Fin.succ 2)
  rw [h0]
  simp only [hi]
  rw [Fin.sum_univ_succ] at e0 e1 e2 e3 q
  simp only [Fin.sum_univ_three] at e0 e1 e2 e3 q ⊢
  linear_combination (s * eos.cs nb - K) * e0 + s * ω 0 * e1 + s * ω 1 * e2 + s * ω 2 * e3
    + K * eos.h nb * q

theorem cons_U_apply (sol : IsC1Solution eos T n U) (i : Fin 3) :
    ContDiffOn ℝ 1 (fun z => U z i) (slab T) := sol.cons_fourVel i.succ

theorem cons_pd_lorentz (sol : IsC1Solution eos T n U) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T)
    (lam : Fin 4) : pd lam (fun w => fourVel (U w) 0) z
      = (∑ j : Fin 3, U z j * pd lam (fun w => U w j) z) / lorentz (U z) := by
  have hg := cons_hasFDerivAt (sol.cons_fourVel 0) hz
  have hU := fun j => cons_hasFDerivAt (sol.cons_U_apply j) hz
  have h1 := hg.mul hg
  have h2 := (((hU 0).mul (hU 0)).add ((hU 1).mul (hU 1))).add ((hU 2).mul (hU 2))
  have h3 := h2.const_add 1
  have heq : (fun w => fourVel (U w) 0) * (fun w => fourVel (U w) 0)
      = fun w => 1 + (((fun z => U z 0) * (fun z => U z 0) + (fun z => U z 1) * (fun z => U z 1)
        + (fun z => U z 2) * (fun z => U z 2)) w) := by
    funext w
    have := cons_lorentz_sq (U w)
    simp only [Pi.mul_apply, Pi.add_apply, cons_fourVel_zero]
    linarith
  rw [heq] at h1
  have h4 := congrArg (fun L => L (e4 lam)) (h1.unique h3)
  simp only [cons_fourVel_zero] at h4
  simp at h4
  rw [eq_div_iff (cons_lorentz_pos (U z)).ne']
  unfold pd
  rw [Fin.sum_univ_three]
  simp only [cons_fourVel_zero]
  linarith

theorem cons_pd_current (sol : IsC1Solution eos T n U) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T)
    (lam μ : Fin 4) : pd lam (fun w => current (n w) (U w) μ) z
      = pd lam n z * fourVel (U z) μ + n z * pd lam (fun w => fourVel (U w) μ) z := by
  have h := (cons_hasFDerivAt sol.contDiffOn_n hz).mul (cons_hasFDerivAt (sol.cons_fourVel μ) hz)
  unfold pd
  refine (congrArg (fun L => L (e4 lam)) h.fderiv).trans ?_
  simp
  ring

theorem cons_pd_stress (sol : IsC1Solution eos T n U) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T)
    (lam μ ν : Fin 4) : pd lam (fun w => stress eos (n w) (U w) μ ν) z
      = eos.h (n z) * fourVel (U z) ν * pd lam (fun w => current (n w) (U w) μ) z
        + n z * fourVel (U z) μ * (deriv eos.h (n z) * pd lam n z * fourVel (U z) ν
          + eos.h (n z) * pd lam (fun w => fourVel (U w) ν) z)
        + n z * deriv eos.h (n z) * pd lam n z * mink μ ν := by
  have hzs : z ∈ slab T := mem_of_mem_nhds (cons_slab_nhds hz)
  have hn := cons_hasFDerivAt sol.contDiffOn_n hz
  have hh := (eos.hasDerivAt_h (sol.pos z hzs)).comp_hasFDerivAt z hn
  have hp := (eos.hasDerivAt_p (sol.pos z hzs)).comp_hasFDerivAt z hn
  have h := ((hh.mul (cons_hasFDerivAt (sol.cons_fourVel ν) hz)).mul
    (cons_hasFDerivAt (sol.cons_current μ) hz)).add (hp.mul_const (mink μ ν))
  have heq : (fun w => stress eos (n w) (U w) μ ν)
      = ((eos.h ∘ n) * fun w => fourVel (U w) ν) * (fun w => current (n w) (U w) μ)
        + fun w => (eos.p ∘ n) w * mink μ ν := by
    funext w
    simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, stress, current, cons_rho_add_p]
    ring
  rw [heq]
  unfold pd
  refine (congrArg (fun L => L (e4 lam)) h.fderiv).trans ?_
  simp [current]
  ring

/-- Primitive form of particle conservation. -/
theorem primitive_particle (sol : IsC1Solution eos T n U) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) :
    lorentz (U z) * pd 0 n z + ∑ j : Fin 3, U z j * pd j.succ n z
      + n z * ((∑ j : Fin 3, U z j * pd 0 (fun w => U w j) z) / lorentz (U z)
        + ∑ j : Fin 3, pd j.succ (fun w => U w j) z) = 0 := by
  have q := sol.particle z hz
  simp only [sol.cons_pd_current hz] at q
  rw [Fin.sum_univ_succ, sol.cons_pd_lorentz hz] at q
  simp only [cons_fourVel_zero, cons_fourVel_succ] at q
  simp only [Fin.sum_univ_three] at q ⊢
  linear_combination q

/-- Primitive form of momentum conservation. -/
theorem primitive_momentum (sol : IsC1Solution eos T n U) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T)
    (i : Fin 3) :
    eos.h (n z) * (lorentz (U z) * pd 0 (fun w => U w i) z
        + ∑ j : Fin 3, U z j * pd j.succ (fun w => U w i) z)
      + deriv eos.h (n z) * U z i * (lorentz (U z) * pd 0 n z + ∑ j : Fin 3, U z j * pd j.succ n z)
      + deriv eos.h (n z) * pd i.succ n z = 0 := by
  have hzs : z ∈ slab T := mem_of_mem_nhds (cons_slab_nhds hz)
  have hn := sol.pos z hzs
  have q := sol.particle z hz
  have e := sol.energy_momentum z hz i.succ
  simp only [sol.cons_pd_stress hz] at e
  have hm : ∑ j : Fin 3, pd j.succ n z * mink j.succ i.succ = pd i.succ n z := by
    simp [cons_mink_succ_succ]
  rw [Fin.sum_univ_succ] at e q
  simp only [cons_fourVel_zero, cons_fourVel_succ, cons_mink_zero_succ] at e
  simp only [Fin.sum_univ_three] at e q hm ⊢
  refine (mul_eq_zero.1 (?_ : n z * _ = 0)).resolve_left hn.ne'
  linear_combination e - eos.h (n z) * U z i * q - n z * deriv eos.h (n z) * hm

end IsC1Solution
end RelEuler
