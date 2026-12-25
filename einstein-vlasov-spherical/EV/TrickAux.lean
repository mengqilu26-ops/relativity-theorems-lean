/- Pointwise identities for the good unknown: symmetry of the derivatives, trace identity, time derivative of the momentum density. -/
import EV.Fields

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace TrickAux

theorem integrable_v {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E3 → F} {P : ℝ}
    (hH : Continuous H) (hP : ∀ v, P < ‖v‖ → H v = 0) : Integrable H := by
  apply hH.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) P)
  intro v hv
  rw [mem_closedBall_zero_iff]
  by_contra hc
  exact hv (hP v (not_le.1 hc))

/-- derivative of an equivariant vector field -/
theorem equivariant_fderiv (J : E3 → E3) (h : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) x, J (A x) = A (J x))
    (hd : Differentiable ℝ J) (x : E3) (hx : x ≠ 0) :
    ∃ c : ℝ, ∀ y, fderiv ℝ J x y = (c * ⟪x, y⟫) • x + (⟪x, J x⟫ / ‖x‖ ^ 2) • y := by
  set b : E3 → ℝ := fun z => ⟪z, J z⟫ / ‖z‖ ^ 2 with hb
  have hbs : ∀ (A : E3 ≃ₗᵢ[ℝ] E3) z, b (A z) = b z := by
    intro A z
    simp only [hb, h, A.inner_map_map, A.norm_map]
  have hbd : ∀ z ≠ 0, DifferentiableAt ℝ b z := by
    intro z hz
    have h1 : ‖z‖ ^ 2 ≠ 0 := by simpa using hz
    have h2 : DifferentiableAt ℝ (fun z : E3 => ⟪z, J z⟫) z := differentiableAt_id.inner ℝ (hd z)
    have h3 : DifferentiableAt ℝ (fun z : E3 => ‖z‖ ^ 2) z := differentiableAt_id.norm_sq ℝ
    have h4 := h2.fun_mul (h3.fun_inv h1)
    simpa only [hb, div_eq_mul_inv] using h4
  have hJb : J = fun z => b z • z := funext fun z => equivariant_eq J h z
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hrx : ‖x‖ ≠ 0 := by simpa using hx
  have hφ : DifferentiableAt ℝ (fun r : ℝ => b (r • e0)) ‖x‖ := by
    have h1 : ‖x‖ • e0 ≠ 0 := by
      intro h2
      have := congrArg norm h2
      rw [norm_smul, he0] at this
      simp at this
      exact hx this
    exact (hbd _ h1).comp ‖x‖ (differentiableAt_id.smul_const e0)
  have hbr : b = fun z => (fun r : ℝ => b (r • e0)) ‖z‖ := funext fun z => radial_eq b hbs z
  have hnorm : HasFDerivAt (fun z : E3 => ‖z‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
    have h1 : HasFDerivAt (fun z : E3 => ‖z‖ ^ 2) (2 • (innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 := h1.sqrt (by simpa using hx)
    have h3 : (fun z : E3 => √(‖z‖ ^ 2)) = fun z => ‖z‖ := by
      funext z; exact Real.sqrt_sq (norm_nonneg z)
    rw [h3] at h2
    convert h2 using 1
    rw [Real.sqrt_sq (norm_nonneg x)]
    ext y
    simp
    field_simp
  have hb' : HasFDerivAt b (deriv (fun r : ℝ => b (r • e0)) ‖x‖ • ((1 / ‖x‖) • innerSL ℝ x)) x := by
    have := hφ.hasDerivAt.comp_hasFDerivAt x hnorm
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => congrFun hbr z)
  refine ⟨deriv (fun r : ℝ => b (r • e0)) ‖x‖ / ‖x‖, fun y => ?_⟩
  have hJ' := hb'.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  have hJ2 := hJ'.congr_of_eventuallyEq (f₁ := J) (Eventually.of_forall fun z => congrFun hJb z)
  rw [hJ2.fderiv]
  have hbx : b x = ⟪x, J x⟫ / ‖x‖ ^ 2 := rfl
  rw [← hbx]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, id]
  module

section slice
variable {F R P : ℝ} {g : E3 → E3 → ℝ}

theorem fderiv_supp (h : Slice F R P g) (x v : E3) (hv : P < ‖v‖) :
    fderiv ℝ (unc g) (x, v) = 0 := by
  have h1 : unc g =ᶠ[𝓝 (x, v)] fun _ => 0 := by
    have : {z : E3 × E3 | P < ‖z.2‖} ∈ 𝓝 (x, v) :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hv
    filter_upwards [this] with z hz
    by_contra hc
    exact absurd (h.supp z.1 z.2 hc).2 (not_le.2 hz)
  rw [h1.fderiv_eq]
  simp

theorem g_supp (h : Slice F R P g) (x v : E3) (hv : P < ‖v‖) : g x v = 0 := by
  by_contra hc
  exact absurd (h.supp x v hc).2 (not_le.2 hv)

theorem en_cont : Continuous en := (contDiff_en (n := 0)).continuous

theorem en_ne (v : E3) : en v ≠ 0 := (en_pos v).ne'

theorem g_cont (h : Slice F R P g) (x : E3) : Continuous (g x) :=
  h.cont.comp (Continuous.prodMk_right x)

/-- `N(x) = ∫ (D_x g·v/E) v dv` -/
def NN (g : E3 → E3 → ℝ) (x : E3) : E3 := ∫ v, (fderiv ℝ (unc g) (x, v) (v, 0) / en v) • v

/-- `∫ |v|² g/E dv` -/
def qq (g : E3 → E3 → ℝ) (x : E3) : ℝ := ∫ v, g x v * ‖v‖ ^ 2 / en v

theorem dg_cont (hc : ContDiff ℝ 1 (unc g)) (x : E3) (u : E3 → E3 × E3) (hu : Continuous u) :
    Continuous (fun v => fderiv ℝ (unc g) (x, v) (u v)) := by
  have h1 : Continuous (fun v : E3 => fderiv ℝ (unc g) (x, v)) :=
    (hc.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right x)
  exact h1.clm_apply hu

theorem fderiv_symm (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (A : E3 ≃ₗᵢ[ℝ] E3) (x v a b : E3) :
    fderiv ℝ (unc g) (A x, A v) (A a, A b) = fderiv ℝ (unc g) (x, v) (a, b) := by
  let L : E3 × E3 →L[ℝ] E3 × E3 :=
    (A.toContinuousLinearEquiv : E3 →L[ℝ] E3).prodMap (A.toContinuousLinearEquiv : E3 →L[ℝ] E3)
  have h1 : unc g ∘ L = unc g := by
    funext z
    exact h.symm A z.1 z.2
  have h2 : HasFDerivAt (unc g ∘ L) ((fderiv ℝ (unc g) (L (x, v))).comp L) (x, v) :=
    ((hc.differentiable one_ne_zero) (L (x, v))).hasFDerivAt.comp (x, v) L.hasFDerivAt
  rw [h1] at h2
  rw [h2.fderiv]
  rfl

theorem en_symm (A : E3 ≃ₗᵢ[ℝ] E3) (v : E3) : en (A v) = en v := by simp [en]

theorem NN_symm (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (A : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    NN g (A x) = A (NN g x) := by
  unfold NN
  have h1 := (A.measurePreserving).integral_comp A.toHomeomorph.measurableEmbedding
    (fun v => (fderiv ℝ (unc g) (A x, v) (v, 0) / en v) • v)
  rw [← h1]
  have h2 : ∀ v, (fderiv ℝ (unc g) (A x, A v) (A v, 0) / en (A v)) • A v
      = A ((fderiv ℝ (unc g) (x, v) (v, 0) / en v) • v) := by
    intro v
    rw [en_symm, map_smul]
    have := fderiv_symm h hc A x v v 0
    rw [map_zero] at this
    rw [this]
  simp_rw [h2]
  exact (A.toContinuousLinearEquiv : E3 →L[ℝ] E3).integral_comp_comm
    (φ := fun v => (fderiv ℝ (unc g) (x, v) (v, 0) / en v) • v) (integrable_v (P := P) (by
      exact ((dg_cont hc x _ (by fun_prop)).div en_cont en_ne).smul continuous_id) (by
      intro v hv; simp [fderiv_supp h x v hv]))

theorem qq_nonneg (h : Slice F R P g) (x : E3) : 0 ≤ qq g x :=
  integral_nonneg fun v => div_nonneg (mul_nonneg (h.nonneg x v) (sq_nonneg _)) (en_pos v).le

theorem en_g_int (h : Slice F R P g) (x : E3) : Integrable (fun v => en v * g x v) :=
  integrable_v (P := P) (en_cont.mul (g_cont h x)) fun v hv => by simp [g_supp h x v hv]

theorem sq_div_en_le (v : E3) : ‖v‖ ^ 2 / en v ≤ en v := by
  rw [div_le_iff₀ (en_pos v)]
  nlinarith [en_sq v]

theorem qq_le (h : Slice F R P g) (x : E3) : qq g x ≤ rho g x := by
  unfold qq rho
  apply integral_mono _ (en_g_int h x)
  · intro v
    have := mul_le_mul_of_nonneg_left (sq_div_en_le v) (h.nonneg x v)
    simp only
    calc g x v * ‖v‖ ^ 2 / en v = g x v * (‖v‖ ^ 2 / en v) := by ring
      _ ≤ g x v * en v := this
      _ = _ := by ring
  · exact integrable_v (P := P) (((g_cont h x).mul (by fun_prop)).div en_cont en_ne)
      fun v hv => by simp [g_supp h x v hv]

/-- trace identity -/
theorem trace_PP (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3)
    (b : OrthonormalBasis (Fin 3) ℝ E3) :
    ∑ i, ⟪b i, fderiv ℝ (PP g) x (b i)⟫ = ⟪x, NN g x⟫ + qq g x := by
  have hint1 : ∀ i, Integrable (fun v => ((fderiv ℝ (unc g) (x, v) (b i, 0) * ⟪x, v⟫
      + g x v * ⟪b i, v⟫) / en v) • v) := fun i =>
    integrable_v (P := P) (by
      have := dg_cont hc x (fun _ => (b i, 0)) continuous_const
      have := g_cont h x
      have h3 := en_cont
      exact (Continuous.div (by fun_prop) h3 en_ne).smul continuous_id)
      fun v hv => by simp [g_supp h x v hv, fderiv_supp h x v hv]
  have hint2 : Integrable (fun v => (fderiv ℝ (unc g) (x, v) (v, 0) / en v) • v) :=
    integrable_v (P := P) (((dg_cont hc x _ (by fun_prop)).div en_cont en_ne).smul continuous_id)
      (by intro v hv; simp [fderiv_supp h x v hv])
  have hint3 : Integrable (fun v => g x v * ‖v‖ ^ 2 / en v) :=
    integrable_v (P := P) (((g_cont h x).mul (by fun_prop)).div en_cont en_ne)
      fun v hv => by simp [g_supp h x v hv]
  have h1 : ∀ i, ⟪b i, fderiv ℝ (PP g) x (b i)⟫ = ∫ v, ⟪b i, ((fderiv ℝ (unc g) (x, v) (b i, 0) * ⟪x, v⟫
      + g x v * ⟪b i, v⟫) / en v) • v⟫ := by
    intro i
    rw [h.fderiv_PP hc, integral_inner (hint1 i)]
  simp_rw [h1]
  rw [← integral_finsetSum _ (fun i _ => (hint1 i).const_inner (b i))]
  unfold NN qq
  rw [← integral_inner hint2, ← integral_add (hint2.const_inner x) hint3]
  congr 1
  funext v
  have hv : (v, (0 : E3)) = ∑ i, ⟪b i, v⟫ • ((b i, 0) : E3 × E3) := by
    ext1
    · rw [Prod.fst_sum]
      simp only [Prod.smul_fst]
      have := b.sum_repr v
      simp only [b.repr_apply_apply] at this
      exact this.symm
    · rw [Prod.snd_sum]; simp
  have h2 : fderiv ℝ (unc g) (x, v) (v, 0) = ∑ i, ⟪b i, v⟫ * fderiv ℝ (unc g) (x, v) (b i, 0) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have h3 : ‖v‖ ^ 2 = ∑ i, ⟪b i, v⟫ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right v]
    simp
  simp only [real_inner_smul_right]
  rw [h2, h3]
  simp only [Fin.sum_univ_three]
  ring

theorem NN_eq (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3) (hx : x ≠ 0) (c : ℝ)
    (hP : ∀ y, fderiv ℝ (PP g) x y = (c * ⟪x, y⟫) • x + prs g x • y) :
    NN g x = c • x + ((3 * prs g x - qq g x) / ‖x‖ ^ 2) • x := by
  let b : OrthonormalBasis (Fin 3) ℝ E3 := EuclideanSpace.basisFun (Fin 3) ℝ
  have h1 := trace_PP h hc x b
  simp_rw [hP] at h1
  have h2 : ∑ i, ⟪b i, x⟫ ^ 2 = ‖x‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right x]; simp
  have h3 : ∀ i, ⟪b i, b i⟫ = 1 := by
    intro i; rw [real_inner_self_eq_norm_sq]; simp
  have h4 : ⟪x, NN g x⟫ = c * ‖x‖ ^ 2 + (3 * prs g x - qq g x) := by
    rw [← h2]
    have : ∀ i, ⟪x, b i⟫ = ⟪b i, x⟫ := fun i => real_inner_comm _ _
    simp only [inner_add_right, real_inner_smul_right, h3, this, Fin.sum_univ_three] at h1
    simp only [Fin.sum_univ_three]
    linarith
  have hr : ‖x‖ ^ 2 ≠ 0 := by simpa using hx
  rw [equivariant_eq (NN g) (NN_symm h hc) x, h4, ← add_smul]
  congr 1
  field_simp

/-- the key cancellation -/
theorem Delta_le (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x v y : E3) :
    ‖⟪fderiv ℝ (JJ g) x y, v⟫ • x - en v • fderiv ℝ (PP g) x y + (en v * ⟪x, y⟫) • NN g x
      - ⟪x, y⟫ • fderiv ℝ (JJ g) x v‖ ≤ 7 * en v * rho g x * ‖y‖ := by
  have hE := en_pos v
  have hρ := h.rho_nonneg x
  by_cases hx : x = 0
  · subst hx
    have h1 : fderiv ℝ (PP g) 0 y = ∫ v, ((g 0 v * ⟪y, v⟫) / en v) • v := by
      rw [h.fderiv_PP hc]; simp
    have h2 : ‖fderiv ℝ (PP g) 0 y‖ ≤ rho g 0 * ‖y‖ := by
      rw [h1]
      unfold rho
      rw [← integral_mul_const]
      apply norm_integral_le_of_norm_le ((en_g_int h 0).mul_const _)
      refine Eventually.of_forall fun v => ?_
      have hg := h.nonneg 0 v
      have hEv := en_pos v
      rw [norm_smul, norm_div, norm_mul, Real.norm_of_nonneg hg, Real.norm_of_nonneg hEv.le]
      have h3 : ‖⟪y, v⟫‖ ≤ ‖y‖ * ‖v‖ := norm_inner_le_norm y v
      calc g 0 v * ‖⟪y, v⟫‖ / en v * ‖v‖ ≤ g 0 v * (‖y‖ * ‖v‖) / en v * ‖v‖ := by gcongr
        _ = g 0 v * ‖y‖ * (‖v‖ ^ 2 / en v) := by ring
        _ ≤ g 0 v * ‖y‖ * en v := by gcongr; exact sq_div_en_le v
        _ = _ := by ring
    simp only [smul_zero, inner_zero_left, mul_zero, zero_smul, add_zero, zero_sub, sub_zero, norm_neg,
      norm_smul, Real.norm_of_nonneg hE.le]
    have h4 : 0 ≤ en v * (rho g 0 * ‖y‖) := by positivity
    calc en v * ‖fderiv ℝ (PP g) 0 y‖ ≤ en v * (rho g 0 * ‖y‖) := by gcongr
      _ ≤ 7 * en v * rho g 0 * ‖y‖ := by linarith
  · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨c1, h1⟩ := equivariant_fderiv (JJ g) h.JJ_symm ((h.JJ_c1 hc).differentiable one_ne_zero) x hx
    obtain ⟨c2, h2⟩ := equivariant_fderiv (PP g) h.PP_symm ((h.PP_c1 hc).differentiable one_ne_zero) x hx
    have h3 : ⟪x, PP g x⟫ / ‖x‖ ^ 2 = prs g x := by
      rw [h.PP_eq x, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [h3] at h2
    have h4 := NN_eq h hc x hx c2 h2
    set β := ⟪x, JJ g x⟫ / ‖x‖ ^ 2 with hβ
    have hβr : |β| * ‖x‖ ≤ rho g x := by
      have := h.norm_JJ_le x
      rw [h.JJ_eq x, ← hβ, norm_smul] at this
      exact this
    have key : ⟪fderiv ℝ (JJ g) x y, v⟫ • x - en v • fderiv ℝ (PP g) x y + (en v * ⟪x, y⟫) • NN g x
      - ⟪x, y⟫ • fderiv ℝ (JJ g) x v = (β * ⟪y, v⟫) • x - (β * ⟪x, y⟫) • v - (en v * prs g x) • y
        + (en v * ⟪x, y⟫ * ((3 * prs g x - qq g x) / ‖x‖ ^ 2)) • x := by
      rw [h1, h1, h2, h4, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      module
    rw [key]
    have hv := (norm_lt_en v).le
    have hxy : |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
    have hyv : |⟪y, v⟫| ≤ ‖y‖ * ‖v‖ := abs_real_inner_le_norm y v
    have hp := h.prs_nonneg x
    have hpr := h.prs_le_rho x
    have hq := qq_nonneg h x
    have hqr := qq_le h x
    have t1 : ‖(β * ⟪y, v⟫) • x‖ ≤ en v * rho g x * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |β| * |⟪y, v⟫| * ‖x‖ ≤ |β| * (‖y‖ * en v) * ‖x‖ := by gcongr; exact hyv.trans (by gcongr)
        _ = (|β| * ‖x‖) * (‖y‖ * en v) := by ring
        _ ≤ rho g x * (‖y‖ * en v) := by gcongr
        _ = _ := by ring
    have t2 : ‖(β * ⟪x, y⟫) • v‖ ≤ en v * rho g x * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      calc |β| * |⟪x, y⟫| * ‖v‖ ≤ |β| * (‖x‖ * ‖y‖) * en v := by gcongr
        _ = (|β| * ‖x‖) * (‖y‖ * en v) := by ring
        _ ≤ rho g x * (‖y‖ * en v) := by gcongr
        _ = _ := by ring
    have t3 : ‖(en v * prs g x) • y‖ ≤ en v * rho g x * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      gcongr
    have t4 : ‖(en v * ⟪x, y⟫ * ((3 * prs g x - qq g x) / ‖x‖ ^ 2)) • x‖ ≤ 3 * (en v * rho g x * ‖y‖) := by
      have hb : |3 * prs g x - qq g x| ≤ 3 * rho g x := abs_le.2 ⟨by linarith, by linarith⟩
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_pos hE, abs_of_nonneg (sq_nonneg ‖x‖)]
      calc en v * |⟪x, y⟫| * (|3 * prs g x - qq g x| / ‖x‖ ^ 2) * ‖x‖
          ≤ en v * (‖x‖ * ‖y‖) * (3 * rho g x / ‖x‖ ^ 2) * ‖x‖ := by gcongr
        _ = _ := by field_simp
    have h0 : 0 ≤ en v * rho g x * ‖y‖ := by positivity
    calc _ ≤ ‖(β * ⟪y, v⟫) • x‖ + ‖(β * ⟪x, y⟫) • v‖ + ‖(en v * prs g x) • y‖ + _ :=
          (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)
      _ ≤ 7 * en v * rho g x * ‖y‖ := by linarith

end slice
end TrickAux
end EV
