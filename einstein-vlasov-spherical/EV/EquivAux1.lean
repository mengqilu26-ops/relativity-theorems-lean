/- Calculus along the ray `r ↦ r • e0`, and the velocity eqv_moment of the Vlasov equation. -/
import EV.Fields

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

theorem eqv_norm_e0 : ‖e0‖ = 1 := by simp [e0]
theorem eqv_inner_e0_e0 : ⟪e0, e0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, eqv_norm_e0]; norm_num
theorem eqv_norm_smul_e0 {r : ℝ} (hr : 0 ≤ r) : ‖r • e0‖ = r := by
  rw [norm_smul, eqv_norm_e0, mul_one, Real.norm_of_nonneg hr]
theorem eqv_smul_e0_ne {r : ℝ} (hr : 0 < r) : r • e0 ≠ 0 := by
  rw [← norm_pos_iff, eqv_norm_smul_e0 hr.le]; exact hr
theorem eqv_hasDerivAt_ray (r : ℝ) : HasDerivAt (fun r : ℝ => r • e0) e0 r := by
  simpa using (hasDerivAt_id r).smul_const e0

section slice
variable {F R P : ℝ} {g : E3 → E3 → ℝ}

theorem Slice.eqv_DD_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : DD g (A x) = DD g x := by
  simp only [DD, h.mm_symm, A.norm_map]
theorem eqv_AA_symm (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : AA g (A x) = AA g x := by
  simp only [AA, A.norm_map]
theorem Slice.eqv_xJ_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    ⟪A x, JJ g (A x)⟫ = ⟪x, JJ g x⟫ := by
  rw [h.JJ_symm, A.inner_map_map]

/-- radial momentum density on the ray -/
def eqv_jr (g : E3 → E3 → ℝ) (r : ℝ) : ℝ := ⟪e0, JJ g (r • e0)⟫

theorem Slice.eqv_JJ_ray (h : Slice F R P g) {r : ℝ} (hr : 0 < r) : JJ g (r • e0) = eqv_jr g r • e0 := by
  rw [h.JJ_eq, eqv_norm_smul_e0 hr.le, smul_smul, inner_smul_left]
  congr 1
  simp only [eqv_jr, conj_trivial]
  field_simp

theorem Slice.eqv_DD_ray (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (r : ℝ) :
    HasDerivAt (fun r => DD g (r • e0))
      ((2 * mm g (r • e0) - 8 * π * rho g (r • e0)) * r) r := by
  have := (h.hasFDerivAt_DD hc (r • e0)).comp_hasDerivAt r (eqv_hasDerivAt_ray r)
  refine this.congr_deriv ?_
  change (2 * mm g (r • e0) - 8 * π * rho g (r • e0)) * ⟪r • e0, e0⟫ = _
  rw [inner_smul_left, eqv_inner_e0_e0]; simp

theorem Slice.eqv_AA_ray (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (r : ℝ) :
    HasDerivAt (fun r => AA g (r • e0))
      (4 * π * AA g (r • e0) / DD g (r • e0) * ((rho g (r • e0) + prs g (r • e0)) * r)) r := by
  have := (h.hasFDerivAt_AA hD (r • e0)).comp_hasDerivAt r (eqv_hasDerivAt_ray r)
  refine this.congr_deriv ?_
  change 4 * π * AA g (r • e0) / DD g (r • e0) * (rho g (r • e0) * ⟪r • e0, e0⟫ + ⟪PP g (r • e0), e0⟫) = _
  rw [h.PP_eq]
  simp only [inner_smul_left, eqv_inner_e0_e0, conj_trivial]
  ring

theorem eqv_exp_lamOf (hD : ∀ x, 0 < DD g x) (r : ℝ) : exp (-2 * lamOf g r) = DD g (r • e0) := by
  rw [lamOf, show -2 * (-(1 / 2) * log (DD g (r • e0))) = log (DD g (r • e0)) by ring, exp_log (hD _)]

theorem eqv_exp_mu_lam (hD : ∀ x, 0 < DD g x) (r : ℝ) :
    exp (muOf g r - lamOf g r) = AA g (r • e0) * DD g (r • e0) := by
  have h1 : 0 < AA g (r • e0) := Slice.AA_pos _
  rw [muOf, lamOf, show log (AA g (r • e0)) - -(1 / 2) * log (DD g (r • e0)) - -(1 / 2) * log (DD g (r • e0))
    = log (AA g (r • e0)) + log (DD g (r • e0)) by ring, exp_add, exp_log (hD _), exp_log h1]

theorem Slice.eqv_lamOf_ray (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x) (r : ℝ) :
    HasDerivAt (lamOf g)
      ((4 * π * rho g (r • e0) - mm g (r • e0)) * r / DD g (r • e0)) r := by
  refine (((h.eqv_DD_ray hc r).log (hD _).ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
  ring

theorem Slice.eqv_muOf_ray (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x) (r : ℝ) :
    HasDerivAt (muOf g)
      ((4 * π * prs g (r • e0) + mm g (r • e0)) * r / DD g (r • e0)) r := by
  have h1 : AA g (r • e0) ≠ 0 := (Slice.AA_pos _).ne'
  refine (((h.eqv_AA_ray hD r).log h1).sub (h.eqv_lamOf_ray hc hD r)).congr_deriv ?_
  have h2 := (hD (r • e0)).ne'
  field_simp
  ring

/-! ### partial derivatives -/

theorem eqv_fderiv_slice_fst (hc : ContDiff ℝ 1 (unc g)) (x v y : E3) :
    fderiv ℝ (fun y => g y v) x y = fderiv ℝ (unc g) (x, v) (y, 0) := by
  have h1 : HasFDerivAt (fun y : E3 => (y, v)) ((ContinuousLinearMap.id ℝ E3).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have := ((hc.differentiable one_ne_zero (x, v)).hasFDerivAt.comp x h1).fderiv
  rw [show (fun y => g y v) = unc g ∘ fun y : E3 => (y, v) from rfl, this]
  simp

theorem eqv_fderiv_slice_snd (hc : ContDiff ℝ 1 (unc g)) (x v y : E3) :
    fderiv ℝ (fun w => g x w) v y = fderiv ℝ (unc g) (x, v) (0, y) := by
  have h1 : HasFDerivAt (fun y : E3 => (x, y)) ((0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3)) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have := ((hc.differentiable one_ne_zero (x, v)).hasFDerivAt.comp v h1).fderiv
  rw [show (fun w => g x w) = unc g ∘ fun y : E3 => (x, y) from rfl, this]
  simp

theorem Slice.eqv_fderiv_zero (h : Slice F R P g) {x v : E3} (hv : P < ‖v‖) :
    fderiv ℝ (unc g) (x, v) = 0 := by
  have : unc g =ᶠ[𝓝 (x, v)] fun _ => 0 := by
    have : ∀ᶠ z : E3 × E3 in 𝓝 (x, v), P < ‖z.2‖ :=
      (continuous_snd.norm.tendsto (x, v)).eventually (lt_mem_nhds hv)
    filter_upwards [this] with z hz
    by_contra hne
    exact absurd (h.supp z.1 z.2 hne).2 (not_le.2 hz)
  rw [this.fderiv_eq]; simp

theorem eqv_integrable_vint {G : Type*} [NormedAddCommGroup G] {H : E3 → G} (hH : Continuous H)
    (P : ℝ) (hP : ∀ v, P < ‖v‖ → H v = 0) : Integrable H := by
  refine hH.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) P) fun v hv => hP v ?_
  simpa using hv

theorem Slice.eqv_cont_dv (hc : ContDiff ℝ 1 (unc g)) (x : E3) :
    Continuous (fun v => fderiv ℝ (unc g) (x, v)) :=
  (hc.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right x)

theorem Slice.eqv_inner_fderiv_JJ (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x y u : E3) :
    ⟪u, fderiv ℝ (JJ g) x y⟫ = ∫ v, fderiv ℝ (unc g) (x, v) (y, 0) * ⟪u, v⟫ := by
  have hi : Integrable (fun v => fderiv ℝ (unc g) (x, v) (y, 0) • v) := by
    refine eqv_integrable_vint (((Slice.eqv_cont_dv hc x).clm_apply continuous_const).smul continuous_id) P ?_
    intro v hv; simp [h.eqv_fderiv_zero hv]
  rw [h.fderiv_JJ hc, ← integral_inner hi]
  simp only [inner_smul_right]

theorem Slice.eqv_fderiv_JJ_perp (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) {x y : E3} (hx : x ≠ 0)
    (hy : ⟪y, x⟫ = 0) : ⟪y, fderiv ℝ (JJ g) x y⟫ = ⟪x, JJ g x⟫ / ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  set β : E3 → ℝ := fun x => ⟪x, JJ g x⟫ / ‖x‖ ^ 2 with hβ
  have hJ : DifferentiableAt ℝ (JJ g) x := (h.JJ_c1 hc).differentiable one_ne_zero x
  have hd : DifferentiableAt ℝ β x := by
    have hn : DifferentiableAt ℝ (fun x : E3 => ‖x‖ ^ 2) x :=
      (contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x
    have hn0 : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
    simp only [hβ, div_eq_mul_inv]
    exact DifferentiableAt.mul (differentiableAt_id.inner ℝ hJ) (hn.fun_inv hn0)
  have h1 : JJ g = fun x => β x • x := funext h.JJ_eq
  have h2 := (hd.hasFDerivAt.smul (hasFDerivAt_id x)).fderiv
  have h3 : fderiv ℝ (JJ g) x y = β x • y + (fderiv ℝ β x y) • x := by
    rw [h1]; erw [h2]; simp
  rw [h3, inner_add_right, inner_smul_right, inner_smul_right, hy, real_inner_self_eq_norm_sq]
  ring

/-- `∫ v·∇ₓg dv = div J` on the ray -/
theorem Slice.eqv_div_JJ (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) {r : ℝ} (hr : 0 < r) :
    ∫ v, fderiv ℝ (unc g) (r • e0, v) (v, 0)
      = ⟪e0, fderiv ℝ (JJ g) (r • e0) e0⟫ + 2 * eqv_jr g r / r := by
  let b : Fin 3 → E3 := fun i => EuclideanSpace.single i 1
  have h1 : ∀ v, fderiv ℝ (unc g) (r • e0, v) (v, 0)
      = ∑ i, fderiv ℝ (unc g) (r • e0, v) (b i, 0) * ⟪b i, v⟫ := by
    intro v
    have hv : ((v, 0) : E3 × E3) = ∑ i, ⟪b i, v⟫ • ((b i, 0) : E3 × E3) := by
      have : v = ∑ i, ⟪b i, v⟫ • b i := by
        have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
        conv_lhs => rw [← this]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [b, EuclideanSpace.inner_single_left]
      ext1
      · simpa [Prod.fst_sum] using this
      · simp [Prod.snd_sum]
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [h1]
  rw [integral_finsetSum]
  · simp_rw [← h.eqv_inner_fderiv_JJ hc]
    have hb : ∀ i, i ≠ 0 → ⟪b i, fderiv ℝ (JJ g) (r • e0) (b i)⟫ = eqv_jr g r / r := by
      intro i hi
      have h2 : ⟪b i, r • e0⟫ = 0 := by
        rw [inner_smul_right]; simp [b, e0, hi, EuclideanSpace.inner_single_left]
      rw [h.eqv_fderiv_JJ_perp hc (eqv_smul_e0_ne hr) h2, eqv_norm_smul_e0 hr.le, inner_smul_left]
      have h3 : ‖b i‖ = 1 := by simp [b]
      rw [h3]
      simp only [eqv_jr, conj_trivial]
      field_simp
    rw [Fin.sum_univ_three, hb 1 (by decide), hb 2 (by decide)]
    change ⟪e0, fderiv ℝ (JJ g) (r • e0) e0⟫ + _ + _ = _
    ring
  · intro i _
    refine eqv_integrable_vint (((Slice.eqv_cont_dv hc _).clm_apply continuous_const).mul
      (continuous_const.inner continuous_id)) P ?_
    intro v hv; simp [h.eqv_fderiv_zero hv]

theorem Slice.eqv_jr_ray (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (r : ℝ) :
    HasDerivAt (eqv_jr g) (⟪e0, fderiv ℝ (JJ g) (r • e0) e0⟫) r := by
  have h1 := ((h.JJ_c1 hc).differentiable one_ne_zero (r • e0)).hasFDerivAt.comp_hasDerivAt r
    (eqv_hasDerivAt_ray r)
  exact ((innerSL ℝ e0).hasFDerivAt (x := JJ g (r • e0))).comp_hasDerivAt r h1

theorem Slice.eqv_rho_int (h : Slice F R P g) (x : E3) : Integrable (fun v => en v * g x v) := by
  refine eqv_integrable_vint (contDiff_en (n := 0) |>.continuous.mul
    (h.cont.comp (Continuous.prodMk_right x))) P fun v hv => ?_
  by_contra hne
  exact absurd (h.supp x v (right_ne_zero_of_mul hne)).2 (not_le.2 hv)

/-- the energy eqv_moment of the Vlasov equation -/
theorem Slice.eqv_moment (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) {r : ℝ} (hr : 0 < r) (a b c : ℝ) :
    ∫ v, en v * (-(a * fderiv ℝ (unc g) (r • e0, v) ((1 / en v) • v, 0))
        + (b * ⟪e0, v⟫ + c * en v) * fderiv ℝ (unc g) (r • e0, v) (0, e0))
      = -a * (⟪e0, fderiv ℝ (JJ g) (r • e0) e0⟫ + 2 * eqv_jr g r / r)
        - b * (rho g (r • e0) + prs g (r • e0)) - 2 * c * eqv_jr g r := by
  have cen : Continuous en := (contDiff_en (n := 0)).continuous
  have cg : Continuous (fun v => g (r • e0) v) := h.cont.comp (Continuous.prodMk_right _)
  have hg0 : ∀ v, P < ‖v‖ → g (r • e0) v = 0 := fun v hv => by
    by_contra hne
    exact absurd (h.supp _ v hne).2 (not_le.2 hv)
  set φ : E3 → ℝ := fun v => en v * (b * ⟪e0, v⟫ + c * en v) with hφ
  have hd : ∀ v, HasFDerivAt φ (en v • (b • innerSL ℝ e0 + c • ((1 / en v) • innerSL ℝ v))
      + (b * ⟪e0, v⟫ + c * en v) • ((1 / en v) • innerSL ℝ v)) v := fun v =>
    (hasFDerivAt_en v).mul ((((innerSL ℝ e0).hasFDerivAt).const_mul b).add ((hasFDerivAt_en v).const_mul c))
  have hφc : ContDiff ℝ 1 φ :=
    contDiff_en.mul ((contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).add
      (contDiff_const.mul contDiff_en))
  have hφ' : ∀ v, fderiv ℝ φ v e0 = b * (en v + ⟪e0, v⟫ ^ 2 / en v) + 2 * c * ⟪e0, v⟫ := by
    intro v
    rw [(hd v).fderiv]
    change en v * (b * ⟪e0, e0⟫ + c * ((1 / en v) * ⟪v, e0⟫))
      + (b * ⟪e0, v⟫ + c * en v) * ((1 / en v) * ⟪v, e0⟫) = _
    rw [eqv_inner_e0_e0, real_inner_comm e0 v]
    have := (en_pos v).ne'
    field_simp
    ring
  have h1 : ∀ v, en v * (-(a * fderiv ℝ (unc g) (r • e0, v) ((1 / en v) • v, 0))
        + (b * ⟪e0, v⟫ + c * en v) * fderiv ℝ (unc g) (r • e0, v) (0, e0))
      = -a * fderiv ℝ (unc g) (r • e0, v) (v, 0) + φ v * fderiv ℝ (unc g) (r • e0, v) (0, e0) := by
    intro v
    have h2 : (((1 / en v) • v, 0) : E3 × E3) = (1 / en v) • ((v, 0) : E3 × E3) := by simp
    rw [h2, map_smul, smul_eq_mul, hφ]
    have := (en_pos v).ne'
    field_simp
  have h2 : ∀ v, g (r • e0) v * fderiv ℝ φ v e0 = b * (en v * g (r • e0) v)
      + b * ((⟪r • e0, v⟫ / ‖r • e0‖) ^ 2 * g (r • e0) v / en v) + 2 * c * ⟪e0, g (r • e0) v • v⟫ := by
    intro v
    rw [hφ', eqv_norm_smul_e0 hr.le, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    rw [mul_div_cancel_left₀ _ hr.ne']
    ring
  have i1 : Integrable (fun v => en v * g (r • e0) v) := h.eqv_rho_int _
  have i2 : Integrable (fun v => (⟪r • e0, v⟫ / ‖r • e0‖) ^ 2 * g (r • e0) v / en v) := by
    refine eqv_integrable_vint ((((((continuous_const.inner continuous_id).div_const _).pow 2).mul cg)).div₀
      cen fun v => (en_pos v).ne') P fun v hv => ?_
    simp [hg0 v hv]
  have i3 : Integrable (fun v => g (r • e0) v • v) := by
    refine eqv_integrable_vint (cg.smul continuous_id) P fun v hv => ?_
    simp [hg0 v hv]
  simp_rw [h1]
  rw [integral_add, integral_const_mul, h.eqv_div_JJ hc hr, h.ibp hc _ φ hφc e0]
  · simp_rw [h2]
    have i12 := (i1.const_mul b).add (i2.const_mul b)
    simp only [Pi.add_def] at i12
    rw [integral_add i12 ((i3.const_inner e0).const_mul (2 * c)),
      integral_add (i1.const_mul b) (i2.const_mul b), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_inner i3]
    simp only [rho, prs, eqv_jr, JJ]
    ring
  · refine (eqv_integrable_vint ((Slice.eqv_cont_dv hc _).clm_apply (continuous_id.prodMk continuous_const)) P
      fun v hv => ?_).const_mul _
    simp [h.eqv_fderiv_zero hv]
  · refine eqv_integrable_vint (hφc.continuous.mul ((Slice.eqv_cont_dv hc _).clm_apply continuous_const)) P
      fun v hv => ?_
    simp [h.eqv_fderiv_zero hv]

end slice

end EV
