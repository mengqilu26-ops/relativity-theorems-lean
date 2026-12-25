/- Radial form of the characteristic field and of the Vlasov equation; static uniqueness of the metric. -/
import EV.EquivAux2

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

section slice
variable {F R P : ℝ} {g : E3 → E3 → ℝ}

theorem Slice.eqv_xJ_radial (h : Slice F R P g) (x : E3) : ⟪x, JJ g x⟫ = ‖x‖ * eqv_jr g ‖x‖ := by
  rw [radial_eq (fun x => ⟪x, JJ g x⟫) h.eqv_xJ_symm x, inner_smul_left, eqv_jr]; simp

theorem Slice.eqv_Kt_radial (h : Slice F R P g) {x : E3} (hx : x ≠ 0) (v : E3) :
    Kt g (x, v) = (AA g x * DD g x) • (((1 / en v) • v, 0) : E3 × E3)
      - (-(4 * π * AA g x * ⟪x, JJ g x⟫) * (⟪x, v⟫ / ‖x‖)
          + (AA g x * (mm g x + 4 * π * prs g x) * ‖x‖) * en v) • ((0, (1 / ‖x‖) • x) : E3 × E3) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ⟪JJ g x, v⟫ = ⟪x, JJ g x⟫ / ‖x‖ ^ 2 * ⟪x, v⟫ := by
    conv_lhs => rw [h.JJ_eq x]
    rw [inner_smul_left]; simp
  simp only [Kt, h1, h.PP_eq]
  generalize ⟪x, JJ g x⟫ = s
  ext1
  · simp only [Prod.fst_sub, Prod.smul_fst, smul_zero, sub_zero, smul_smul]
    congr 1; ring
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_zero, zero_sub, smul_smul, ← add_smul, ← sub_smul,
      ← neg_smul]
    congr 1
    field_simp
    ring

theorem Slice.eqv_fderiv_Kt_radial (h : Slice F R P g) {x : E3} (hx : x ≠ 0) (v : E3) :
    fderiv ℝ (unc g) (x, v) (Kt g (x, v))
      = AA g x * DD g x * fderiv ℝ (unc g) (x, v) ((1 / en v) • v, 0)
      - (-(4 * π * AA g x * ⟪x, JJ g x⟫) * (⟪x, v⟫ / ‖x‖)
          + (AA g x * (mm g x + 4 * π * prs g x) * ‖x‖) * en v)
        * fderiv ℝ (unc g) (x, v) (0, (1 / ‖x‖) • x) := by
  rw [h.eqv_Kt_radial hx, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- static uniqueness: the field equations and the boundary conditions determine `λ` and `μ` -/
theorem Slice.eqv_metric_unique (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) {l m : ℝ → ℝ}
    (lc : ContinuousOn l (Ici 0)) (mc : ContinuousOn m (Ici 0))
    (ld : ∀ r, 0 < r → DifferentiableAt ℝ l r) (md : ∀ r, 0 < r → DifferentiableAt ℝ m r)
    (l0 : l 0 = 0) (ll : Tendsto l atTop (𝓝 0)) (ml : Tendsto m atTop (𝓝 0))
    (h1 : ∀ r, 0 < r → exp (-2 * l r) * (2 * r * deriv l r - 1) + 1 = 8 * π * r ^ 2 * rho g (r • e0))
    (h2 : ∀ r, 0 < r → exp (-2 * l r) * (2 * r * deriv m r + 1) - 1 = 8 * π * r ^ 2 * prs g (r • e0)) :
    (∀ x, 0 < DD g x) ∧ ∀ r, 0 ≤ r → l r = lamOf g r ∧ m r = muOf g r := by
  have cD : Continuous (fun r : ℝ => DD g (r • e0)) :=
    continuous_iff_continuousAt.2 fun r => (h.eqv_DD_ray hc r).continuousAt
  have e1 : ∀ r, 0 ≤ r → exp (-2 * l r) = DD g (r • e0) := by
    intro r hr
    rcases hr.eq_or_lt with rfl | hr0
    · simp [l0, DD]
    have key : r * (DD g (r • e0) - exp (-2 * l r)) = 0 * (DD g ((0:ℝ) • e0) - exp (-2 * l 0)) := by
      refine eqv_const_of_deriv_zero (φ := fun r => r * (DD g (r • e0) - exp (-2 * l r)))
        (continuousOn_id.mul (cD.continuousOn.sub (Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul lc)))) (fun s hs => ?_) hr
      refine ((hasDerivAt_id s).mul ((h.eqv_DD_ray hc s).sub
        (((ld s hs).hasDerivAt.const_mul (-2)).exp))).congr_deriv ?_
      have h3 := h1 s hs
      have h4 : DD g (s • e0) = 1 - 2 * s ^ 2 * mm g (s • e0) := by rw [DD, eqv_norm_smul_e0 hs.le]
      simp only [id, Pi.sub_apply]
      rw [h4]
      linear_combination h3
    rw [zero_mul, mul_eq_zero] at key
    have := key.resolve_left hr0.ne'
    linarith
  have hD : ∀ x, 0 < DD g x := fun x => by
    rw [radial_eq (DD g) h.eqv_DD_symm x, ← e1 _ (norm_nonneg x)]; exact exp_pos _
  have e2 : ∀ r, 0 ≤ r → l r = lamOf g r := fun r hr => by
    rw [lamOf, ← e1 r hr, log_exp]; ring
  refine ⟨hD, fun r hr => ⟨e2 r hr, ?_⟩⟩
  have cA : Continuous (fun r : ℝ => AA g (r • e0)) :=
    continuous_iff_continuousAt.2 fun r => (h.eqv_AA_ray hD r).continuousAt
  have hA : ∀ r : ℝ, AA g (r • e0) ≠ 0 := fun r => (Slice.AA_pos _).ne'
  set ψ : ℝ → ℝ := fun r => l r + m r - log (AA g (r • e0)) with hψ
  have key : ∀ r, 0 ≤ r → ψ r = ψ 0 := fun r hr => by
    refine eqv_const_of_deriv_zero ((lc.add mc).sub (cA.log hA).continuousOn) (fun s hs => ?_) hr
    refine (((ld s hs).hasDerivAt.add (md s hs).hasDerivAt).sub
      ((h.eqv_AA_ray hD s).log (hA s))).congr_deriv ?_
    have h3 := h1 s hs
    have h4 := h2 s hs
    rw [e1 s hs.le] at h3 h4
    have h5 := (hD (s • e0)).ne'
    have h6 := hA s
    have h7 : 2 * s * (DD g (s • e0) * (deriv l s + deriv m s)
        - 4 * π * ((rho g (s • e0) + prs g (s • e0)) * s)) = 0 := by linear_combination h3 + h4
    have h8 := (mul_eq_zero.1 h7).resolve_left (by positivity)
    field_simp
    linear_combination h8
  have lim : Tendsto ψ atTop (𝓝 0) := by
    have : Tendsto (fun r => l r + m r) atTop (𝓝 0) := by simpa using ll.add ml
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop (max R 0)] with r hr
    have h0 : 0 ≤ r := (le_max_right _ _).trans hr
    rw [hψ]; simp only
    rw [h.AA_eq_one _ (by rw [eqv_norm_smul_e0 h0]; exact (le_max_left _ _).trans hr)]
    simp
  have lim2 : Tendsto ψ atTop (𝓝 (ψ 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with r hr using (key r hr).symm
  have h0 := key r hr
  rw [tendsto_nhds_unique lim2 lim, hψ] at h0
  simp only at h0
  rw [muOf, ← e2 r hr]; linarith

theorem Slice.eqv_deriv_lamOf (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x) (x : E3) :
    deriv (lamOf g) ‖x‖ = (4 * π * rho g x - mm g x) * ‖x‖ / DD g x := by
  rw [(h.eqv_lamOf_ray hc hD _).deriv, ← radial_eq _ h.rho_symm, ← radial_eq _ h.mm_symm,
    ← radial_eq _ h.eqv_DD_symm]

theorem Slice.eqv_deriv_muOf (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x) (x : E3) :
    deriv (muOf g) ‖x‖ = (4 * π * prs g x + mm g x) * ‖x‖ / DD g x := by
  rw [(h.eqv_muOf_ray hc hD _).deriv, ← radial_eq _ h.prs_symm, ← radial_eq _ h.mm_symm,
    ← radial_eq _ h.eqv_DD_symm]

theorem Slice.eqv_exp_mu_lam' (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (x : E3) :
    exp (muOf g ‖x‖ - lamOf g ‖x‖) = AA g x * DD g x := by
  rw [eqv_exp_mu_lam hD, ← radial_eq _ eqv_AA_symm, ← radial_eq _ h.eqv_DD_symm]

end slice

section fam
variable {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ}

theorem Fam.eqv_hasDerivAt_mm' (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => mm (f s) x) (eqv_mdot f t x) t :=
  (h.hasDerivAt_mm hI ht h0 x).differentiableAt.hasDerivAt

theorem Fam.eqv_mdot_radial (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    eqv_mdot f t (‖x‖ • e0) = eqv_mdot f t x := by
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [hI.eqv_mem_nhds ht h0] with s hs
  obtain ⟨-, F, R, P, -, -, -, hS⟩ := h.slice hI hs
  exact (radial_eq _ hS.mm_symm x).symm

theorem Fam.eqv_hasDerivAt_DD' (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => DD (f s) x) (-(2 * ‖x‖ ^ 2 * eqv_mdot f t x)) t :=
  ((h.eqv_hasDerivAt_mm' hI ht h0 x).const_mul (2 * ‖x‖ ^ 2)).const_sub 1

theorem Fam.eqv_hasDerivAt_lamOf (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => lamOf (f s) ‖x‖) (‖x‖ ^ 2 * eqv_mdot f t x / DD (f t) x) t := by
  obtain ⟨-, F, R, P, -, -, -, hS⟩ := h.slice hI ht
  refine (((h.eqv_hasDerivAt_DD' hI ht h0 (‖x‖ • e0)).log (hD t ht _).ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  rw [h.eqv_mdot_radial hI ht h0, eqv_norm_smul_e0 (norm_nonneg x), ← radial_eq _ hS.eqv_DD_symm]
  ring

/-- mass balance at all points from the vanishing of the eqv_flux -/
theorem Fam.eqv_mdot_eq (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t)
    (hf : ∀ r, 0 ≤ r → eqv_flux f t r = 0) (x : E3) :
    ‖x‖ ^ 2 * eqv_mdot f t x = -(4 * π * (AA (f t) x * DD (f t) x) * ⟪x, JJ (f t) x⟫) := by
  obtain ⟨-, F, R, P, -, -, -, hS⟩ := h.slice hI ht
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have := eqv_mdot_of_flux (norm_pos_iff.2 hx) (hf _ (norm_nonneg x))
  rwa [h.eqv_mdot_radial hI ht h0, ← radial_eq _ hS.eqv_DD_symm, ← radial_eq _ eqv_AA_symm, ← hS.eqv_xJ_radial] at this

/-- the left hand side of the Vlasov equation, for the reconstructed metric -/
theorem Fam.eqv_vlasov_lhs (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x v : E3) :
    derivWithin (fun s => f s x v) I t
      + exp (muOf (f t) ‖x‖ - lamOf (f t) ‖x‖) * fderiv ℝ (fun y => f t y v) x ((1 / √(1 + ‖v‖ ^ 2)) • v)
      - (derivWithin (fun s => lamOf (f s) ‖x‖) I t * (⟪x, v⟫ / ‖x‖)
          + exp (muOf (f t) ‖x‖ - lamOf (f t) ‖x‖) * deriv (muOf (f t)) ‖x‖ * √(1 + ‖v‖ ^ 2))
        * fderiv ℝ (fun w => f t x w) v ((1 / ‖x‖) • x)
    = deriv (fun s => f s x v) t
      + AA (f t) x * DD (f t) x * fderiv ℝ (unc (f t)) (x, v) ((1 / en v) • v, 0)
      - (‖x‖ ^ 2 * eqv_mdot f t x / DD (f t) x * (⟪x, v⟫ / ‖x‖)
          + (AA (f t) x * (mm (f t) x + 4 * π * prs (f t) x) * ‖x‖) * en v)
        * fderiv ℝ (unc (f t)) (x, v) (0, (1 / ‖x‖) • x) := by
  obtain ⟨hc, F, R, P, -, -, -, hS⟩ := h.slice hI ht
  have hn := hI.eqv_mem_nhds ht h0
  rw [derivWithin_of_mem_nhds hn, derivWithin_of_mem_nhds hn, (h.eqv_hasDerivAt_lamOf hI hD ht h0 x).deriv,
    hS.eqv_exp_mu_lam' (hD t ht), hS.eqv_deriv_muOf hc (hD t ht), eqv_fderiv_slice_fst hc, eqv_fderiv_slice_snd hc]
  have h1 := (hD t ht x).ne'
  rw [show √(1 + ‖v‖ ^ 2) = en v from rfl]
  have h2 : AA (f t) x * DD (f t) x * ((4 * π * prs (f t) x + mm (f t) x) * ‖x‖ / DD (f t) x)
      = AA (f t) x * (mm (f t) x + 4 * π * prs (f t) x) * ‖x‖ := by
    field_simp; ring
  rw [h2]

end fam

end EV
