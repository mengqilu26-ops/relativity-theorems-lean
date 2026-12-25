/- Auxiliary lemmas for EV.Fields: `AA` and `Kt` of a slice. -/
import EV.FieldsAux2

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Fld

variable {F R P : ℝ} {g : E3 → E3 → ℝ}

/-- the integrand in `AA` -/
def phi (g : E3 → E3 → ℝ) (s : ℝ) : ℝ := s * (rho g (s • e0) + prs g (s • e0)) / DD g (s • e0)

theorem AA_def (g : E3 → E3 → ℝ) (x : E3) : AA g x = exp (-(4 * π) * ∫ s in Ioi ‖x‖, phi g s) := rfl

theorem AA_pos (x : E3) : 0 < AA g x := exp_pos _

theorem phi_nonneg (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ phi g s :=
  div_nonneg (mul_nonneg hs (add_nonneg (h.rho_nonneg _) (h.prs_nonneg _))) (hD _).le

theorem phi_bound (h : Slice F R P g) {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ DD g x)
    {Θ : ℝ} (hΘ : ∀ x, rho g x ≤ Θ) (s : ℝ) : |phi g s| ≤ |s| * (2 * Θ / δ) := by
  have h1 := h.rho_nonneg (s • e0)
  have h2 := h.prs_nonneg (s • e0)
  have h3 := h.prs_le_rho (s • e0)
  have h4 := hΘ (s • e0)
  have h5 := hD (s • e0)
  rw [phi, abs_div, abs_mul, abs_of_nonneg (add_nonneg h1 h2), abs_of_pos (hδ.trans_le h5), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact div_le_div₀ (by linarith) (by linarith) hδ h5

theorem phi_cont (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) : Continuous (phi g) := by
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s = 0
  · subst hs
    obtain ⟨δ, hδ, hDδ⟩ := exists_le_DD h hD
    obtain ⟨Θ, hΘ0, hΘ⟩ := exists_rho_bound h
    have h0 : phi g 0 = 0 := by simp [phi]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun s => |s| * (2 * Θ / δ)) (fun s => phi_bound h hδ hDδ hΘ s) ?_
    have : Continuous fun s : ℝ => |s| * (2 * Θ / δ) := by fun_prop
    simpa using this.tendsto 0
  · have h1 : s • e0 ∈ ({0}ᶜ : Set E3) := by
      have : e0 ≠ 0 := by rw [← norm_ne_zero_iff, norm_e0]; exact one_ne_zero
      simp [hs, this]
    have h2 : ContinuousAt (prs g) (s • e0) := h.prs_contOn.continuousAt (isOpen_compl_singleton.mem_nhds h1)
    have h3 : ContinuousAt (fun s : ℝ => prs g (s • e0)) s :=
      ContinuousAt.comp (f := fun s : ℝ => s • e0) h2 (by fun_prop)
    have h4 := h.rho_cont
    have h5 := DD_cont h
    unfold phi
    refine ContinuousAt.div (continuousAt_id.mul (ContinuousAt.add ?_ h3)) ?_ (hD _).ne'
    · exact Continuous.continuousAt (by fun_prop)
    · exact Continuous.continuousAt (by fun_prop)

theorem phi_supp (h : Slice F R P g) {s : ℝ} (hs : R < s) : phi g s = 0 := by
  have h1 : R < ‖s • e0‖ := by rw [norm_smul_e0]; exact hs.trans_le (le_abs_self _)
  rw [phi, h.rho_supp _ h1, h.prs_supp _ h1]; simp

theorem phi_intOn (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (a : ℝ) : IntegrableOn (phi g) (Ioi a) := by
  have h1 : IntegrableOn (phi g) (Ioc a R) := (phi_cont h hD).integrableOn_Ioc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun s hs => phi_supp h ?_
  by_contra hc
  exact hs.2 ⟨hs.1, not_lt.1 hc⟩

theorem int_phi_zero (h : Slice F R P g) {S : ℝ} (hS : R ≤ S) : ∫ s in Ioi S, phi g s = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ hs => phi_supp h (hS.trans_lt hs)

theorem int_phi_eq (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) {S : ℝ} (hS : R ≤ S) (r : ℝ) :
    ∫ s in Ioi r, phi g s = ∫ s in r..S, phi g s := by
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' (phi_intOn h hD r) (phi_intOn h hD S), int_phi_zero h hS,
    sub_zero]

theorem AA_le_one (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (x : E3) : AA g x ≤ 1 := by
  rw [AA_def, exp_le_one_iff]
  have : 0 ≤ ∫ s in Ioi ‖x‖, phi g s :=
    setIntegral_nonneg measurableSet_Ioi fun s hs => phi_nonneg h hD ((norm_nonneg x).trans (le_of_lt hs))
  have hp := pi_pos
  nlinarith

theorem AA_eq_one (h : Slice F R P g) (x : E3) (hx : R ≤ ‖x‖) : AA g x = 1 := by
  rw [AA_def, int_phi_zero h hx]; simp

theorem AA_ge (h : Slice F R P g) (_hR : 0 ≤ R) (δ : ℝ) (hδ : 0 < δ) (hD : ∀ x, δ ≤ DD g x)
    (Θ : ℝ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) : exp (-(4 * π * Θ * R ^ 2 / δ)) ≤ AA g x := by
  have hΘ0 : 0 ≤ Θ := (h.rho_nonneg 0).trans (hΘ 0)
  have hD' : ∀ x, 0 < DD g x := fun x => hδ.trans_le (hD x)
  rcases le_total R ‖x‖ with hx | hx
  · rw [AA_eq_one h x hx, exp_le_one_iff]
    have : 0 ≤ 4 * π * Θ * R ^ 2 / δ := by positivity
    linarith
  · rw [AA_def, exp_le_exp, int_phi_eq h hD' le_rfl]
    have h1 : ∫ s in ‖x‖..R, phi g s ≤ ∫ s in ‖x‖..R, s * (2 * Θ / δ) := by
      refine intervalIntegral.integral_mono_on hx ((phi_cont h hD').intervalIntegrable _ _)
        ((by fun_prop : Continuous fun s : ℝ => s * (2 * Θ / δ)).intervalIntegrable _ _) fun s hs => ?_
      have h2 := phi_bound h hδ hD hΘ s
      rw [abs_of_nonneg ((norm_nonneg x).trans hs.1)] at h2
      exact (le_abs_self _).trans h2
    have h2 : ∫ s in ‖x‖..R, s * (2 * Θ / δ) = (R ^ 2 - ‖x‖ ^ 2) * Θ / δ := by
      rw [intervalIntegral.integral_mul_const, integral_id]; ring
    have h3 : (R ^ 2 - ‖x‖ ^ 2) * Θ / δ ≤ R ^ 2 * Θ / δ := by
      gcongr
      have := sq_nonneg ‖x‖
      linarith
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (h2.le.trans h3)) (by positivity : 0 ≤ 4 * π)
    have h5 : 4 * π * (R ^ 2 * Θ / δ) = 4 * π * Θ * R ^ 2 / δ := by ring
    linarith

theorem hasDerivAt_int_phi (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (r : ℝ) :
    HasDerivAt (fun r => ∫ s in Ioi r, phi g s) (-phi g r) r := by
  have hc := phi_cont h hD
  simp_rw [int_phi_eq h hD le_rfl]
  exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem hasFDerivAt_int_phi (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (x : E3) :
    HasFDerivAt (fun x : E3 => ∫ s in Ioi ‖x‖, phi g s) (-(phi g ‖x‖ / ‖x‖) • innerSL ℝ x) x := by
  have h1 := hasDerivAt_int_phi h hD ‖x‖
  by_cases hx : x = 0
  · subst hx
    have h0 : phi g 0 = 0 := by simp [phi]
    rw [norm_zero, h0, neg_zero, hasDerivAt_iff_isLittleO] at h1
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h2 : Tendsto (fun y : E3 => ‖y‖) (𝓝 0) (𝓝 0) := by simpa using (continuous_norm (E := E3)).tendsto 0
    have h3 := (h1.comp_tendsto h2)
    have h4 : ((fun x' : ℝ => x' - 0) ∘ fun y : E3 => ‖y‖) =O[𝓝 0] fun y : E3 => y := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
      simp
    refine Asymptotics.IsLittleO.congr' (h3.trans_isBigO h4) ?_ EventuallyEq.rfl
    · refine Eventually.of_forall fun y => ?_
      simp
  · refine (h1.comp_hasFDerivAt x (hasFDerivAt_norm' hx)).congr_fderiv ?_
    rw [smul_smul]
    congr 1
    ring

theorem hasFDerivAt_AA (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (x : E3) :
    HasFDerivAt (AA g)
      ((4 * π * AA g x / DD g x) • (rho g x • innerSL ℝ x + innerSL ℝ (PP g x))) x := by
  have h1 := ((hasFDerivAt_int_phi h hD x).const_mul (-(4 * π))).exp
  refine h1.congr_fderiv ?_
  rw [← AA_def, h.PP_eq x]
  by_cases hx : x = 0
  · subst hx; simp
  · have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hn : ‖x‖ = ‖‖x‖ • e0‖ := (norm_smul_e0' (norm_nonneg _)).symm
    have h2 := (hD x).ne'
    rw [phi, ← rho_congr h hn, ← prs_congr h hn, ← DD_congr h hn]
    ext y
    simp
    field_simp

theorem AA_cont (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) : Continuous (AA g) :=
  continuous_iff_continuousAt.2 fun x => (hasFDerivAt_AA h hD x).continuousAt

theorem AA_c1 (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) : ContDiff ℝ 1 (AA g) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨_, ?_, hasFDerivAt_AA h hD⟩
  have h1 := AA_cont h hD
  have h2 := DD_cont h
  have h3 := h.rho_cont
  have h4 := h.PP_cont
  have h5 : ∀ x, DD g x ≠ 0 := fun x => (hD x).ne'
  fun_prop (disch := assumption)

theorem Kt_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x) :
    ContDiff ℝ 1 (Kt g) := by
  have h1 := AA_c1 h hD
  have h2 := DD_c1 h hc
  have h3 := mm_c1 h hc
  have h4 := h.PP_c1 hc
  have h5 := h.JJ_c1 hc
  have h6 : ContDiff ℝ 1 en := contDiff_en
  have h7 : ∀ z : E3 × E3, en z.2 ≠ 0 := fun z => (en_pos _).ne'
  have e1 : ContDiff ℝ 1 fun z : E3 × E3 => AA g z.1 := h1.comp contDiff_fst
  have e2 : ContDiff ℝ 1 fun z : E3 × E3 => DD g z.1 := h2.comp contDiff_fst
  have e3 : ContDiff ℝ 1 fun z : E3 × E3 => mm g z.1 := h3.comp contDiff_fst
  have e4 : ContDiff ℝ 1 fun z : E3 × E3 => PP g z.1 := h4.comp contDiff_fst
  have e5 : ContDiff ℝ 1 fun z : E3 × E3 => JJ g z.1 := h5.comp contDiff_fst
  have e6 : ContDiff ℝ 1 fun z : E3 × E3 => en z.2 := h6.comp contDiff_snd
  have e7 : ContDiff ℝ 1 fun z : E3 × E3 => (4 * π) • PP g z.1 :=
    ContDiff.smul (f := fun _ => 4 * π) contDiff_const e4
  exact (((e1.mul e2).div e6 h7).smul contDiff_snd).prodMk
    (e1.smul (((contDiff_const.mul (e5.inner ℝ contDiff_snd)).smul contDiff_fst).sub
      (e6.smul ((e3.smul contDiff_fst).add e7))))

theorem AA_symm (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : AA g (A x) = AA g x := by
  rw [AA_def, AA_def, A.norm_map]

theorem DD_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : DD g (A x) = DD g x :=
  DD_congr h (A.norm_map x)

theorem Kt_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (z : E3 × E3) :
    Kt g (A z.1, A z.2) = (A (Kt g z).1, A (Kt g z).2) := by
  have he : en (A z.2) = en z.2 := by simp [en]
  simp only [Kt, AA_symm, DD_symm h, h.JJ_symm, h.PP_symm, h.mm_symm, he, A.inner_map_map]
  simp

theorem norm_Kt_fst_le (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (z : E3 × E3) :
    ‖(Kt g z).1‖ ≤ 1 := by
  have h1 := AA_pos (g := g) z.1
  have h2 := AA_le_one h hD z.1
  have h3 := hD z.1
  have h4 := DD_le_one h z.1
  have h5 := en_pos z.2
  have h6 := (norm_lt_en z.2).le
  have h7 : 0 ≤ AA g z.1 * DD g z.1 / en z.2 := by positivity
  simp only [Kt]
  rw [norm_smul, Real.norm_of_nonneg h7, div_mul_eq_mul_div, div_le_one h5]
  calc AA g z.1 * DD g z.1 * ‖z.2‖ ≤ 1 * en z.2 :=
        by
          refine mul_le_mul ?_ h6 (norm_nonneg _) zero_le_one
          calc AA g z.1 * DD g z.1 ≤ 1 * 1 := mul_le_mul h2 h4 h3.le zero_le_one
            _ = 1 := one_mul 1
    _ = en z.2 := one_mul _

theorem mul_norm_le_of_supp {φ : ℝ} {x : E3} (h : Slice F R P g) (hR : 0 ≤ R) {Θ : ℝ}
    (hΘ : ∀ x, rho g x ≤ Θ) (h0 : 0 ≤ φ) (h1 : φ ≤ rho g x) : ‖x‖ * φ ≤ Θ * R := by
  have hΘ0 : 0 ≤ Θ := (h.rho_nonneg 0).trans (hΘ 0)
  rcases le_or_gt ‖x‖ R with hx | hx
  · rw [mul_comm]
    exact mul_le_mul (h1.trans (hΘ x)) hx (norm_nonneg _) hΘ0
  · rw [h.rho_supp x hx] at h1
    rw [le_antisymm h1 h0, mul_zero]; positivity

theorem norm_Kt_snd_le (h : Slice F R P g) (hR : 0 ≤ R) (hD : ∀ x, 0 < DD g x)
    (Θ : ℝ) (hΘ : ∀ x, rho g x ≤ Θ) (z : E3 × E3) :
    ‖(Kt g z).2‖ ≤ (12 * π) * en z.2 * Θ * R := by
  obtain ⟨x, v⟩ := z
  have hp := pi_pos
  have hΘ0 : 0 ≤ Θ := (h.rho_nonneg 0).trans (hΘ 0)
  have h1 := (AA_pos (g := g) x).le
  have h2 := AA_le_one h hD x
  have h5 := (en_pos v).le
  have h6 := (norm_lt_en v).le
  have hTR : 0 ≤ Θ * R := by positivity
  have hJ : ‖(4 * π * ⟪JJ g x, v⟫) • x‖ ≤ 4 * π * en v * (Θ * R) := by
    have h7 : ‖x‖ * ‖JJ g x‖ ≤ Θ * R := mul_norm_le_of_supp h hR hΘ (norm_nonneg _) (h.norm_JJ_le x)
    have h8 : |⟪JJ g x, v⟫| ≤ ‖JJ g x‖ * ‖v‖ := abs_real_inner_le_norm _ _
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * π), Real.norm_eq_abs]
    calc 4 * π * |⟪JJ g x, v⟫| * ‖x‖ ≤ 4 * π * (‖JJ g x‖ * ‖v‖) * ‖x‖ := by gcongr
      _ = 4 * π * ‖v‖ * (‖x‖ * ‖JJ g x‖) := by ring
      _ ≤ _ := by gcongr
  have hM : ‖mm g x • x‖ ≤ 4 * π / 3 * (Θ * R) := by
    have := mm_le h hR Θ hΘ 1 (by norm_num) x
    rw [norm_smul, Real.norm_of_nonneg (mm_nonneg h x)]
    calc mm g x * ‖x‖ = ‖x‖ ^ 1 * mm g x := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have hP : ‖(4 * π) • PP g x‖ ≤ 4 * π * (Θ * R) := by
    have h7 : ‖x‖ * rho g x ≤ Θ * R := mul_norm_le_of_supp h hR hΘ (h.rho_nonneg x) le_rfl
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * π)]
    exact mul_le_mul_of_nonneg_left ((h.norm_PP_le x).trans h7) (by positivity)
  have hE : ‖en v • (mm g x • x + (4 * π) • PP g x)‖ ≤ en v * (4 * π / 3 * (Θ * R) + 4 * π * (Θ * R)) := by
    rw [norm_smul, Real.norm_of_nonneg h5]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hM hP)) h5
  simp only [Kt]
  rw [norm_smul, Real.norm_of_nonneg h1]
  calc AA g x * ‖(4 * π * ⟪JJ g x, v⟫) • x - en v • (mm g x • x + (4 * π) • PP g x)‖
      ≤ 1 * (4 * π * en v * (Θ * R) + en v * (4 * π / 3 * (Θ * R) + 4 * π * (Θ * R))) :=
        mul_le_mul h2 ((norm_sub_le _ _).trans (add_le_add hJ hE)) (norm_nonneg _) zero_le_one
    _ = (28 / 3) * (π * (en v * (Θ * R))) := by ring
    _ ≤ 12 * (π * (en v * (Θ * R))) := by gcongr; norm_num
    _ = _ := by ring

/-! ### `AA` through an integral over `[0,1]` -/

/-- `∫₀^{|x|} s(ρ+p)/D ds` written over `[0,1]` -/
def Gam (g : E3 → E3 → ℝ) (x : E3) : ℝ :=
  ∫ s in (0:ℝ)..1, (s * ‖x‖ ^ 2 * rho g (s • x) + ⟪PP g (s • x), x⟫) / DD g (s • x)

theorem Gam_eq (h : Slice F R P g) (x : E3) : Gam g x = ∫ s in (0:ℝ)..‖x‖, phi g s := by
  have h1 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (phi g) ‖x‖
  rw [zero_mul, one_mul] at h1
  rw [← h1, Gam, smul_eq_mul, ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  have hn : ‖(s * ‖x‖) • e0‖ = ‖s • x‖ := by
    rw [norm_smul_e0, abs_mul, abs_norm, norm_smul, Real.norm_eq_abs]
  rw [phi, rho_congr h hn, prs_congr h hn, DD_congr h hn, h.PP_eq (s • x), inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp
  ring

theorem AA_eq_Gam (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) {S : ℝ} (hS : R ≤ S) (hS0 : 0 ≤ S) (x : E3) :
    AA g x = exp (-(4 * π) * (Gam g (S • e0) - Gam g x)) := by
  have hc := phi_cont h hD
  rw [AA_def, int_phi_eq h hD hS, Gam_eq h, Gam_eq h, norm_smul_e0' hS0,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]

end Fld
end EV
