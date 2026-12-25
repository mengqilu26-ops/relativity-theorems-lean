import EulerShock.Conservation

/-! # Irrotational flow: the wave equation for the potential and the acoustical metric -/

open MeasureTheory Set

namespace RelEuler

/-- The inverse acoustical metric `η^{μν} - (c_s⁻² - 1) u^μ u^ν`. -/
noncomputable def acousticInv (eos : EOS) (n : ℝ) (U : E3) (μ ν : Fin 4) : ℝ :=
  mink μ ν - (1 / eos.cs2 n - 1) * fourVel U μ * fourVel U ν

/-- The four-velocity with lowered index, `u_μ = η_{μν} u^ν`. -/
noncomputable def fourVelLow (U : E3) (μ : Fin 4) : ℝ := ∑ ν, mink μ ν * fourVel U ν

/-- The acoustical metric `η_{μν} + (1 - c_s²) u_μ u_ν`. -/
noncomputable def acousticMetric (eos : EOS) (n : ℝ) (U : E3) (μ ν : Fin 4) : ℝ :=
  mink μ ν + (1 - eos.cs2 n) * fourVelLow U μ * fourVelLow U ν

/-- `φ` is a velocity potential for `(n,U)` on `(0,T) × ℝ³`: `h u_μ = -∂_μ φ`. -/
structure IsPotential (eos : EOS) (T : ℝ) (φ n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) : Prop where
  contDiffOn : ContDiffOn ℝ 2 φ (Ioo 0 T ×ˢ univ)
  eq : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T → ∀ μ, eos.h (n z) * fourVelLow (U z) μ = -pd μ φ z

/-! ### Helper lemmas -/

/-- The diagonal of the Minkowski metric. -/
def potSgn : Fin 4 → ℝ := ![-1, 1, 1, 1]

theorem pot_mink (μ ν : Fin 4) : mink μ ν = if μ = ν then potSgn μ else 0 := by
  simp only [mink, Matrix.diagonal_apply, potSgn]

theorem pot_mink_sum (μ : Fin 4) (f : Fin 4 → ℝ) : ∑ ν, mink μ ν * f ν = potSgn μ * f μ := by
  simp [pot_mink]

theorem pot_low (U : E3) (μ : Fin 4) : fourVelLow U μ = potSgn μ * fourVel U μ :=
  pot_mink_sum μ _

theorem pot_sgn_sq (μ : Fin 4) : potSgn μ * potSgn μ = 1 := by
  fin_cases μ <;> simp [potSgn]

theorem pot_unit (U : E3) : ∑ μ, potSgn μ * fourVel U μ * fourVel U μ = -1 := by
  rw [← (fourVel_unit U).2]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp [pot_mink]

theorem pot_isOpen (T : ℝ) : IsOpen (Ioo 0 T ×ˢ (univ : Set E3)) := isOpen_Ioo.prod isOpen_univ

theorem pot_slab_nhds {T : ℝ} {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) : slab T ∈ nhds z := by
  refine Filter.mem_of_superset ((pot_isOpen T).mem_nhds ⟨hz, mem_univ _⟩) ?_
  exact prod_mono Ioo_subset_Ico_self subset_rfl

theorem pot_ev {T : ℝ} {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) :
    ∀ᶠ w : ℝ × E3 in nhds z, w.1 ∈ Ioo 0 T :=
  Filter.mem_of_superset ((pot_isOpen T).mem_nhds ⟨hz, mem_univ _⟩) fun _ h => h.1

theorem pot_mem {T : ℝ} {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) : z ∈ slab T :=
  ⟨Ioo_subset_Ico_self hz, mem_univ _⟩

theorem pot_pd_congr {f g : ℝ × E3 → ℝ} {z : ℝ × E3} (h : f =ᶠ[nhds z] g) (μ : Fin 4) :
    pd μ f z = pd μ g z := by
  simp only [pd, h.fderiv_eq]

theorem pot_pd_mul {f g : ℝ × E3 → ℝ} {z : ℝ × E3} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (μ : Fin 4) :
    pd μ (fun w => f w * g w) z = f z * pd μ g z + g z * pd μ f z := by
  simp only [pd]
  rw [fderiv_fun_mul hf hg]
  simp

theorem pot_pd_add {f g : ℝ × E3 → ℝ} {z : ℝ × E3} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (μ : Fin 4) :
    pd μ (fun w => f w + g w) z = pd μ f z + pd μ g z := by
  simp only [pd]
  rw [fderiv_fun_add hf hg]
  simp

theorem pot_pd_neg {f : ℝ × E3 → ℝ} {z : ℝ × E3} (μ : Fin 4) :
    pd μ (fun w => -f w) z = -pd μ f z := by
  simp only [pd]
  rw [fderiv_fun_neg]
  simp

theorem pot_pd_const (c : ℝ) {z : ℝ × E3} (μ : Fin 4) :
    pd μ (fun _ => c) z = 0 := by
  simp [pd]

theorem pot_pd_comp {F : ℝ → ℝ} {F' : ℝ} {f : ℝ × E3 → ℝ} {z : ℝ × E3}
    (hF : HasDerivAt F F' (f z)) (hf : DifferentiableAt ℝ f z) (μ : Fin 4) :
    pd μ (fun w => F (f w)) z = F' * pd μ f z := by
  have := hF.comp_hasFDerivAt z hf.hasFDerivAt
  have h2 : fderiv ℝ (fun w => F (f w)) z = F' • fderiv ℝ f z := this.fderiv
  simp only [pd, h2]
  simp

theorem pot_diff_fourVel {U : ℝ × E3 → E3} {z : ℝ × E3} (hU : DifferentiableAt ℝ U z)
    (μ : Fin 4) : DifferentiableAt ℝ (fun w => fourVel (U w) μ) z := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp only [fourVel, Fin.cons_zero, lorentz]
    refine DifferentiableAt.sqrt ?_ (by positivity)
    exact (differentiableAt_const _).add (hU.norm_sq ℝ)
  · simp only [fourVel, Fin.cons_succ]
    exact (differentiableAt_euclidean.1 hU) i

/-- Differentiating `u·u = -1`. -/
theorem pot_unit_deriv {U : ℝ × E3 → E3} {z : ℝ × E3} (hU : DifferentiableAt ℝ U z)
    (μ : Fin 4) :
    ∑ ν, potSgn ν * fourVel (U z) ν * pd μ (fun w => fourVel (U w) ν) z = 0 := by
  have hd := pot_diff_fourVel hU
  have h1 : HasFDerivAt (fun w => ∑ ν, potSgn ν * (fourVel (U w) ν * fourVel (U w) ν))
      (∑ ν, potSgn ν • (fourVel (U z) ν • fderiv ℝ (fun w => fourVel (U w) ν) z
        + fourVel (U z) ν • fderiv ℝ (fun w => fourVel (U w) ν) z)) z :=
    HasFDerivAt.fun_sum fun ν _ =>
      ((hd ν).hasFDerivAt.mul (hd ν).hasFDerivAt).const_mul _
  have h2 : (fun w => ∑ ν, potSgn ν * (fourVel (U w) ν * fourVel (U w) ν)) = fun _ => (-1 : ℝ) := by
    funext w
    rw [← pot_unit (U w)]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_const (-1 : ℝ) z)
  have h4 := congrArg (fun L => L (e4 μ)) h3
  simp only [Fin.sum_univ_four, add_apply, smul_apply,
    smul_eq_mul, zero_apply] at h4
  simp only [Fin.sum_univ_four, pd]
  linear_combination h4 / 2

section
variable {eos : EOS} {T : ℝ} {φ n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}

theorem pot_symm (hφ : ContDiffOn ℝ 2 φ (Ioo 0 T ×ˢ univ)) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T)
    (μ ν : Fin 4) : pd μ (fun w => pd ν φ w) z = pd ν (fun w => pd μ φ w) z := by
  have hc : ContDiffAt ℝ 2 φ z := hφ.contDiffAt ((pot_isOpen T).mem_nhds ⟨hz, mem_univ _⟩)
  have hs : IsSymmSndFDerivAt ℝ φ z := hc.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ a b : Fin 4, pd a (fun w => pd b φ w) z = fderiv ℝ (fderiv ℝ φ) z (e4 a) (e4 b) := by
    intro a b
    simp only [pd]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

theorem pot_diffs (hpos : ∀ z ∈ slab T, 0 < n z) (hn : ContDiffOn ℝ 1 n (slab T))
    (hU : ContDiffOn ℝ 1 U (slab T)) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) :
    0 < n z ∧ DifferentiableAt ℝ n z ∧ DifferentiableAt ℝ U z :=
  ⟨hpos z (pot_mem hz), (hn.contDiffAt (pot_slab_nhds hz)).differentiableAt (by norm_num),
    (hU.contDiffAt (pot_slab_nhds hz)).differentiableAt (by norm_num)⟩

/-- Second derivatives of the potential. -/
theorem pot_second (hφ : IsPotential eos T φ n U) {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T)
    (hpos : 0 < n z) (hn : DifferentiableAt ℝ n z) (hU : DifferentiableAt ℝ U z) (μ ν : Fin 4) :
    pd μ (fun w => pd ν φ w) z = -(potSgn ν * (eos.h (n z) * pd μ (fun w => fourVel (U w) ν) z
      + fourVel (U z) ν * (deriv eos.h (n z) * pd μ n z))) := by
  have hu := pot_diff_fourVel hU ν
  have hh : DifferentiableAt ℝ (fun w => eos.h (n w)) z :=
    (eos.hasDerivAt_h hpos).differentiableAt.comp z hn
  have e1 : (fun w => pd ν φ w) =ᶠ[nhds z]
      fun w => -(potSgn ν * (eos.h (n w) * fourVel (U w) ν)) := by
    filter_upwards [pot_ev hz] with w hw
    have := hφ.eq w hw ν
    rw [pot_low] at this
    linear_combination this
  rw [pot_pd_congr e1, pot_pd_neg, pot_pd_mul (differentiableAt_const _) (hh.fun_mul hu),
    pot_pd_mul hh hu, pot_pd_const, pot_pd_comp (eos.hasDerivAt_h hpos) hn]
  ring

/-- The divergence of the particle current. -/
theorem pot_div_current {z : ℝ × E3} (hn : DifferentiableAt ℝ n z) (hU : DifferentiableAt ℝ U z)
    (μ : Fin 4) :
    pd μ (fun w => current (n w) (U w) μ) z
      = n z * pd μ (fun w => fourVel (U w) μ) z + fourVel (U z) μ * pd μ n z := by
  simp only [current]
  exact pot_pd_mul hn (pot_diff_fourVel hU μ) μ

/-- The wave operator is minus the divergence of the particle current. -/
theorem pot_wave_current (hpos : ∀ z ∈ slab T, 0 < n z) (hφ : IsPotential eos T φ n U)
    {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) (μ : Fin 4) :
    pd μ (fun w => n w / eos.h (n w) * ∑ ν, mink μ ν * pd ν φ w) z
      = -pd μ (fun w => current (n w) (U w) μ) z := by
  rw [← pot_pd_neg]
  refine pot_pd_congr ?_ μ
  filter_upwards [pot_ev hz] with w hw
  have h1 := hφ.eq w hw μ
  have h2 : eos.h (n w) ≠ 0 := (eos.h_pos (hpos w (pot_mem hw))).ne'
  rw [pot_low] at h1
  rw [pot_mink_sum, current]
  field_simp
  linear_combination (n w * potSgn μ) * h1
    - (n w * eos.h (n w) * fourVel (U w) μ) * pot_sgn_sq μ

/-- The derivative of the stress. -/
theorem pot_div_stress {z : ℝ × E3} (hpos : 0 < n z) (hn : DifferentiableAt ℝ n z)
    (hU : DifferentiableAt ℝ U z) (μ ν : Fin 4) :
    pd μ (fun w => stress eos (n w) (U w) μ ν) z
      = eos.h (n z) * fourVel (U z) ν * pd μ (fun w => current (n w) (U w) μ) z
        + n z * fourVel (U z) μ * (eos.h (n z) * pd μ (fun w => fourVel (U w) ν) z
          + fourVel (U z) ν * (deriv eos.h (n z) * pd μ n z))
        + mink μ ν * (n z * deriv eos.h (n z) * pd μ n z) := by
  have hu := pot_diff_fourVel hU
  have hh : DifferentiableAt ℝ (fun w => eos.h (n w)) z :=
    (eos.hasDerivAt_h hpos).differentiableAt.comp z hn
  have hp : DifferentiableAt ℝ (fun w => eos.p (n w)) z :=
    (eos.hasDerivAt_p hpos).differentiableAt.comp z hn
  have e1 : (fun w => stress eos (n w) (U w) μ ν) = fun w =>
      (n w * fourVel (U w) μ) * (eos.h (n w) * fourVel (U w) ν) + eos.p (n w) * mink μ ν := by
    funext w
    simp only [stress, EOS.p]
    ring
  rw [e1, pot_div_current hn hU, pot_pd_add ((hn.fun_mul (hu μ)).fun_mul (hh.fun_mul (hu ν)))
    (hp.fun_mul (differentiableAt_const _)), pot_pd_mul (hn.fun_mul (hu μ)) (hh.fun_mul (hu ν)),
    pot_pd_mul hn (hu μ), pot_pd_mul hh (hu ν), pot_pd_mul hp (differentiableAt_const _),
    pot_pd_const, pot_pd_comp (eos.hasDerivAt_h hpos) hn, pot_pd_comp (eos.hasDerivAt_p hpos) hn]
  ring

end

theorem pot_algebra {k h h' d m : ℝ} {u N : Fin 4 → ℝ} {W : Fin 4 → Fin 4 → ℝ}
    (hkh : k * h = m) (hkd : k * h' * d = 1) (hunit : ∑ μ, potSgn μ * u μ * u μ = -1)
    (hder : ∀ μ, ∑ ν, potSgn ν * u ν * W μ ν = 0) :
    ∑ μ, -(m * W μ μ + u μ * N μ)
      = k * ∑ μ, ∑ ν, (mink μ ν - (d - 1) * u μ * u ν)
          * -(potSgn ν * (h * W μ ν + u ν * (h' * N μ))) := by
  have e : ∀ μ, ∑ ν, (mink μ ν - (d - 1) * u μ * u ν)
      * -(potSgn ν * (h * W μ ν + u ν * (h' * N μ))) = -(h * W μ μ + d * u μ * h' * N μ)
        := by
    intro μ
    have e1 : ∀ ν, (mink μ ν - (d - 1) * u μ * u ν)
        * -(potSgn ν * (h * W μ ν + u ν * (h' * N μ)))
        = mink μ ν * -(potSgn ν * (h * W μ ν + u ν * (h' * N μ)))
          + ((d - 1) * u μ * h) * (potSgn ν * u ν * W μ ν)
          + ((d - 1) * u μ * h' * N μ) * (potSgn ν * u ν * u ν) := by
      intro ν
      ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, pot_mink_sum, hunit, hder]
    linear_combination (-(h * W μ μ + u μ * (h' * N μ))) * pot_sgn_sq μ
  simp only [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  linear_combination W μ μ * hkh + u μ * N μ * hkd

/-- The two forms of the acoustical metric are inverse to each other. -/
theorem acousticMetric_mul_inv (eos : EOS) {n : ℝ} (hn : 0 < n) (U : E3) (μ κ : Fin 4) :
    ∑ ν, acousticMetric eos n U μ ν * acousticInv eos n U ν κ = if μ = κ then 1 else 0 := by
  have hh := eos.h_pos hn
  have hc : eos.cs2 n ≠ 0 := (eos.cs2_pos hn).ne'
  have hu := pot_unit U
  have hsym : ∀ a b, mink a b = mink b a := fun a b => by
    rw [pot_mink, pot_mink]
    by_cases hab : a = b
    · subst hab; rfl
    · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
  simp only [acousticMetric, acousticInv, pot_low]
  generalize fourVel U = f at *
  generalize eos.cs2 n = c at *
  have hc' : c * (1 / c) = 1 := by field_simp
  generalize 1 / c = d at *
  have e : ∀ ν, (mink μ ν + (1 - c) * (potSgn μ * f μ) * (potSgn ν * f ν))
      * (mink ν κ - (d - 1) * f ν * f κ)
      = mink μ ν * mink κ ν - ((d - 1) * f κ) * (mink μ ν * f ν)
        + ((1 - c) * (potSgn μ * f μ)) * (mink κ ν * (potSgn ν * f ν))
        - ((1 - c) * (potSgn μ * f μ) * ((d - 1) * f κ)) * (potSgn ν * f ν * f ν) := by
    intro ν
    rw [hsym ν κ]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, pot_mink_sum, hu]
  have h1 := pot_sgn_sq κ
  by_cases hμ : μ = κ
  · subst hμ
    rw [pot_mink, ite_eq_left rfl, ite_eq_left rfl]
    linear_combination (1 + (1 - c) * potSgn μ * f μ * f μ) * h1 - potSgn μ * f μ * f μ * hc'
  · rw [pot_mink, ite_eq_right (Ne.symm hμ), ite_eq_right hμ]
    linear_combination ((1 - c) * potSgn μ * f μ * f κ) * h1 - potSgn μ * f μ * f κ * hc'

/-- For irrotational isentropic flow the relativistic Euler equations are equivalent to the
quasilinear wave equation `∂_μ ((n/h) ∂^μ φ) = 0`. -/
theorem euler_iff_wave {eos : EOS} {T : ℝ} {φ n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}
    (hpos : ∀ z ∈ slab T, 0 < n z) (hn : ContDiffOn ℝ 1 n (slab T))
    (hU : ContDiffOn ℝ 1 U (slab T)) (hφ : IsPotential eos T φ n U) :
    IsC1Solution eos T n U ↔ ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T →
      ∑ μ, pd μ (fun w => n w / eos.h (n w) * ∑ ν, mink μ ν * pd ν φ w) z = 0 := by
  constructor
  · intro sol z hz
    simp only [pot_wave_current hpos hφ hz, Finset.sum_neg_distrib, sol.particle z hz, neg_zero]
  · intro hw
    have hpart : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T →
        ∑ μ : Fin 4, pd μ (fun w => current (n w) (U w) μ) z = 0 := by
      intro z hz
      have := hw z hz
      simp only [pot_wave_current hpos hφ hz, Finset.sum_neg_distrib] at this
      linarith
    refine ⟨hpos, hn, hU, fun z hz ν => ?_, hpart⟩
    obtain ⟨p0, dn, dU⟩ := pot_diffs hpos hn hU hz
    have hP := hpart z hz
    have hunit := pot_unit (U z)
    have hder := pot_unit_deriv dU ν
    have hsym : ∀ μ, _ := fun μ => (pot_second hφ hz p0 dn dU μ ν).symm.trans
      ((pot_symm hφ.contDiffOn hz μ ν).trans (pot_second hφ hz p0 dn dU ν μ))
    have hs := pot_sgn_sq ν
    simp only [pot_div_stress p0 dn dU, Finset.sum_add_distrib, ← Finset.mul_sum, hP, pot_mink]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h0 := hsym 0
    have h1 := hsym 1
    have h2 := hsym 2
    have h3 := hsym 3
    simp only [Fin.sum_univ_four] at hunit hder ⊢
    linear_combination (-(n z * potSgn ν)) * (fourVel (U z) 0 * h0 + fourVel (U z) 1 * h1
        + fourVel (U z) 2 * h2 + fourVel (U z) 3 * h3)
      + (n z * potSgn ν * eos.h (n z)) * hder
      + (n z * potSgn ν * deriv eos.h (n z) * pd ν n z) * hunit
      - (n z * (fourVel (U z) 0 * (eos.h (n z) * pd 0 (fun w => fourVel (U w) ν) z
            + fourVel (U z) ν * (deriv eos.h (n z) * pd 0 n z))
          + fourVel (U z) 1 * (eos.h (n z) * pd 1 (fun w => fourVel (U w) ν) z
            + fourVel (U z) ν * (deriv eos.h (n z) * pd 1 n z))
          + fourVel (U z) 2 * (eos.h (n z) * pd 2 (fun w => fourVel (U w) ν) z
            + fourVel (U z) ν * (deriv eos.h (n z) * pd 2 n z))
          + fourVel (U z) 3 * (eos.h (n z) * pd 3 (fun w => fourVel (U w) ν) z
            + fourVel (U z) ν * (deriv eos.h (n z) * pd 3 n z)))) * hs

/-- The principal part of the wave equation is the inverse acoustical metric:
`∂_μ ((n/h) ∂^μ φ) = (n/h) g^{μν} ∂_μ ∂_ν φ`. -/
theorem wave_eq_acoustical {eos : EOS} {T : ℝ} {φ n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}
    (hpos : ∀ z ∈ slab T, 0 < n z) (hn : ContDiffOn ℝ 1 n (slab T))
    (hU : ContDiffOn ℝ 1 U (slab T)) (hφ : IsPotential eos T φ n U)
    {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) :
    ∑ μ, pd μ (fun w => n w / eos.h (n w) * ∑ ν, mink μ ν * pd ν φ w) z
      = n z / eos.h (n z) * ∑ μ, ∑ ν, acousticInv eos (n z) (U z) μ ν * pd μ (fun w => pd ν φ w) z := by
  obtain ⟨p0, dn, dU⟩ := pot_diffs hpos hn hU hz
  have hunit := pot_unit (U z)
  have hder := pot_unit_deriv dU
  have hh : eos.h (n z) ≠ 0 := (eos.h_pos p0).ne'
  have hh' : deriv eos.h (n z) ≠ 0 := (eos.deriv_h_pos p0).ne'
  simp only [pot_wave_current hpos hφ hz, pot_div_current dn dU, pot_second hφ hz p0 dn dU,
    acousticInv, EOS.cs2]
  have hkh : n z / eos.h (n z) * eos.h (n z) = n z := by field_simp
  have hkd : n z / eos.h (n z) * deriv eos.h (n z)
      * (1 / (n z * deriv eos.h (n z) / eos.h (n z))) = 1 := by
    have := p0.ne'
    field_simp
  generalize n z / eos.h (n z) = k at *
  generalize 1 / (n z * deriv eos.h (n z) / eos.h (n z)) = d at *
  generalize eos.h (n z) = h at *
  generalize deriv eos.h (n z) = h' at *
  exact pot_algebra hkh hkd hunit hder

end RelEuler
