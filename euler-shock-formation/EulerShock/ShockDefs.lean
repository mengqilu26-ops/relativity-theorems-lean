import EulerShock.PlaneWave
import EulerShock.Potential

/-! # Eikonal functions, their inverse density, and what it means to form a shock -/

open MeasureTheory Set Filter Topology ContDiff

namespace RelEuler

/-- `u` is an acoustical eikonal function at `z`: `g^{μν} ∂_μ u ∂_ν u = 0`. -/
def IsEikonalAt (eos : EOS) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) (u : ℝ × E3 → ℝ) (z : ℝ × E3) :
    Prop :=
  ∑ μ, ∑ ν, acousticInv eos (n z) (U z) μ ν * pd μ u z * pd ν u z = 0

/-- Christodoulou's inverse density `μ` of the foliation by level sets of `u`:
`1/μ = -g^{μν} ∂_μ t ∂_ν u`. -/
noncomputable def inverseDensity (eos : EOS) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) (u : ℝ × E3 → ℝ)
    (z : ℝ × E3) : ℝ :=
  1 / (-∑ ν, acousticInv eos (n z) (U z) 0 ν * pd ν u z)

/-- What happens at the first singular point `(Ts, γ Ts)`, `u` being the acoustical eikonal function:
the fluid variables stay within `ε` of the constant state and are continuous up to the singular point, the
inverse density `μ` of the outgoing characteristic hypersurfaces is positive before `Ts` and tends to `0`
at the singular point, and the first derivative `∂₁ n` blows up there. -/
structure FormsShock (eos : EOS) (nb ε Ts : ℝ) (γ : ℝ → E3) (u : ℝ × E3 → ℝ)
    (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) : Prop where
  bounded : ∀ t ∈ Ico 0 Ts, ∀ x : E3, ‖x‖ + t < 1 / 2 → |n (t, x) - nb| ≤ ε ∧ ‖U (t, x)‖ ≤ ε
  continuous_n : ∃ nS, Tendsto n (𝓝[slab Ts] (Ts, γ Ts)) (𝓝 nS)
  continuous_U : ∃ US, Tendsto U (𝓝[slab Ts] (Ts, γ Ts)) (𝓝 US)
  eikonal : ∀ t ∈ Ioo 0 Ts, ∀ x : E3, ‖x‖ + t < 1 / 2 → IsEikonalAt eos n U u (t, x)
  density_pos : ∀ t ∈ Ioo 0 Ts, ∀ x : E3, ‖x‖ + t < 1 / 2 → 0 < inverseDensity eos n U u (t, x)
  density_zero : Tendsto (fun t => inverseDensity eos n U u (t, γ t)) (𝓝[<] Ts) (𝓝 0)
  blowup : Tendsto (fun t => |pd 1 n (t, γ t)|) (𝓝[<] Ts) atTop

theorem shockDefs_fourVel (θ : ℝ) :
    fourVel (EuclideanSpace.single (0 : Fin 3) (Real.sinh θ)) = ![Real.cosh θ, Real.sinh θ, 0, 0] := by
  have e : lorentz (EuclideanSpace.single (0 : Fin 3) (Real.sinh θ)) = Real.cosh θ := by
    unfold lorentz
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, ← Real.cosh_sq',
      Real.sqrt_sq (Real.cosh_pos θ).le]
  unfold fourVel
  rw [e]
  ext μ
  fin_cases μ <;> simp [Fin.cons, Fin.cases, Fin.induction, Fin.induction.go]

theorem shockDefs_denom_pos (eos : EOS) (nb : ℝ) {n : ℝ} (hn : 0 < n) :
    0 < 1 + Real.tanh (rapidity eos nb n) * eos.cs n := by
  have h1 := Real.neg_one_lt_tanh (rapidity eos nb n)
  have h3 := eos.cs_pos hn
  have h4 := eos.cs_lt_one hn
  nlinarith

/-- The two algebraic identities behind `plane_eikonal`. -/
theorem shockDefs_algebra {c S C lam W : ℝ} (hc : c ≠ 0) (hD : C + S * c ≠ 0)
    (hCS : C ^ 2 = S ^ 2 + 1) (hlam : lam = (S + c * C) / (C + S * c)) :
    lam * W * (1 + (1 / c ^ 2 - 1) * C ^ 2) - (1 / c ^ 2 - 1) * C * S * W = W / c ∧
    -(lam * W) ^ 2 + W ^ 2 - (1 / c ^ 2 - 1) * (C * (-lam * W) + S * W) ^ 2 = 0 := by
  subst hlam
  constructor
  · field_simp
    linear_combination W * (c - c ^ 3) * C * hCS
  · have e : C * (-((S + c * C) / (C + S * c)) * W) + S * W = -(c * W) / (C + S * c) := by
      field_simp
      linear_combination (-c) * W * hCS
    rw [e]
    field_simp
    linear_combination W ^ 2 * (1 - c ^ 2) * hCS

/-- In a plane simple wave the function `-w` is eikonal and its inverse density is
`c_s (1 + t Λ')`. -/
theorem plane_eikonal (eos : EOS) {nb m : ℝ} (hnb : 0 < nb) (hm : 0 < m) {n : ℝ × E3 → ℝ}
    {U : ℝ × E3 → E3} {w : ℝ × E3 → ℝ} {z : ℝ × E3} {q : ℝ} (hq : 0 < q)
    (hn : n z = m) (hU : U z = EuclideanSpace.single 0 (Real.sinh (rapidity eos nb m)))
    (h1 : pd 1 w z = 1 / q) (h0 : pd 0 w z = -charSpeed eos nb m * pd 1 w z)
    (h2 : pd 2 w z = 0) (h3 : pd 3 w z = 0) :
    IsEikonalAt eos n U (fun z => -w z) z ∧
      inverseDensity eos n U (fun z => -w z) z = eos.cs m * q := by
  have _ := hnb
  have hneg : ∀ μ, pd μ (fun z => -w z) z = -pd μ w z := fun μ => by
    unfold pd; rw [fderiv_fun_neg]; rfl
  have hc := eos.cs_pos hm
  have hD := shockDefs_denom_pos eos nb hm
  have hC := Real.cosh_pos (rapidity eos nb m)
  have hCS := Real.cosh_sq (rapidity eos nb m)
  have hlam : charSpeed eos nb m = (Real.sinh (rapidity eos nb m) + eos.cs m *
      Real.cosh (rapidity eos nb m)) / (Real.cosh (rapidity eos nb m) +
        Real.sinh (rapidity eos nb m) * eos.cs m) := by
    unfold charSpeed
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hD' : Real.cosh (rapidity eos nb m) + Real.sinh (rapidity eos nb m) * eos.cs m ≠ 0 := by
    have := mul_pos hC hD
    rw [Real.tanh_eq_sinh_div_cosh] at this
    have e : Real.cosh (rapidity eos nb m) * (1 + Real.sinh (rapidity eos nb m) /
        Real.cosh (rapidity eos nb m) * eos.cs m) =
        Real.cosh (rapidity eos nb m) + Real.sinh (rapidity eos nb m) * eos.cs m := by
      field_simp
    rw [e] at this
    exact this.ne'
  obtain ⟨a1, a2⟩ := shockDefs_algebra (W := 1 / q) hc.ne' hD' hCS hlam
  constructor
  · unfold IsEikonalAt acousticInv
    rw [hn, hU, shockDefs_fourVel, ← eos.cs_sq hm]
    simp only [hneg, Fin.sum_univ_four, h0, h1, h2, h3, mink, Matrix.diagonal_apply]
    simp
    simp only [one_div] at a2
    linear_combination a2
  · unfold inverseDensity acousticInv
    rw [hn, hU, shockDefs_fourVel, ← eos.cs_sq hm]
    simp only [hneg, Fin.sum_univ_four, h0, h1, h2, h3, mink, Matrix.diagonal_apply]
    have e : eos.cs m * q = 1 / (1 / q / eos.cs m) := by field_simp
    rw [e, ← a1]
    congr 1
    simp
    ring

/-- For a smooth equation of state the enthalpy, the rapidity and the characteristic speed are smooth. -/
theorem smooth_h (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0)) :
    ContDiffOn ℝ ∞ eos.h (Ioi 0) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hsm).2

theorem shockDefs_smooth_cs (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0)) :
    ContDiffOn ℝ ∞ eos.cs (Ioi 0) := by
  have hh := smooth_h eos hsm
  have hh' := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).1 hh).2
  have h2 : ContDiffOn ℝ ∞ eos.cs2 (Ioi 0) :=
    (contDiffOn_id.mul hh').div hh (fun x hx => (eos.h_pos hx).ne')
  exact h2.sqrt (fun _ hx => (eos.cs2_pos hx).ne')

theorem shockDefs_hasDerivAt_rapidity (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0))
    {nb n : ℝ} (hnb : 0 < nb) (hn : 0 < n) :
    HasDerivAt (rapidity eos nb) (eos.cs n / n) n := by
  have hc : ContinuousOn (fun m => eos.cs m / m) (Ioi 0) :=
    (shockDefs_smooth_cs eos hsm).continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx)
  apply intervalIntegral.integral_hasDerivAt_right
  · apply ContinuousOn.intervalIntegrable
    apply hc.mono
    intro x hx
    exact lt_of_lt_of_le (lt_min hnb hn) hx.1
  · exact hc.stronglyMeasurableAtFilter isOpen_Ioi n hn
  · exact hc.continuousAt (Ioi_mem_nhds hn)

theorem smooth_rapidity (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0)) {nb : ℝ} (hnb : 0 < nb) :
    ContDiffOn ℝ ∞ (rapidity eos nb) (Ioi 0) := by
  have hi : ContDiffOn ℝ ∞ (fun m => eos.cs m / m) (Ioi 0) :=
    (shockDefs_smooth_cs eos hsm).div contDiffOn_id (fun _ hx => ne_of_gt hx)
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun x hx =>
    (shockDefs_hasDerivAt_rapidity eos hsm hnb hx).differentiableAt.differentiableWithinAt,
    hi.congr (fun x hx => (shockDefs_hasDerivAt_rapidity eos hsm hnb hx).deriv)⟩

theorem smooth_charSpeed (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0)) {nb : ℝ}
    (hnb : 0 < nb) : ContDiffOn ℝ ∞ (charSpeed eos nb) (Ioi 0) := by
  have ht : ContDiff ℝ ∞ Real.tanh := by
    have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]
    exact Real.contDiff_sinh.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne')
  have hv := ht.comp_contDiffOn (smooth_rapidity eos hsm hnb)
  have hc := shockDefs_smooth_cs eos hsm
  exact (hv.add hc).div (contDiffOn_const.add (hv.mul hc))
    (fun x hx => (shockDefs_denom_pos eos nb hx).ne')

end RelEuler
