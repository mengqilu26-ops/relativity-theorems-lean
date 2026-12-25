/- Time derivative of the momentum density along the reduced Vlasov equation. -/
import EV.TrickAux

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace TrickAux

section slice
variable {F R P : ℝ} {g : E3 → E3 → ℝ}

/-- the derivative free part of `∂ₜJ` -/
def BB (g : E3 → E3 → ℝ) (x : E3) : E3 :=
  (4 * π * ⟪JJ g x, x⟫) • JJ g x - (mm g x + 4 * π * prs g x) • PP g x
    + (4 * π * ‖JJ g x‖ ^ 2) • x - ((mm g x + 4 * π * prs g x) * rho g x) • x

theorem Kt_snd_eq (h : Slice F R P g) (x v : E3) :
    (Kt g (x, v)).2 = (AA g x * (4 * π * ⟪JJ g x, v⟫ - en v * (mm g x + 4 * π * prs g x))) • x := by
  simp only [Kt]
  rw [h.PP_eq x]
  module

theorem ibp_JJ (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3) (β : ℝ) :
    ∫ v, ((4 * π * ⟪JJ g x, v⟫ - en v * β) * fderiv ℝ (unc g) (x, v) (0, x)) • v
      = - ((4 * π * ⟪JJ g x, x⟫) • JJ g x - β • PP g x
          + (4 * π * ‖JJ g x‖ ^ 2) • x - (β * rho g x) • x) := by
  have hg := g_cont h x
  have hen := en_cont
  have hI1 : Integrable (fun v => ((4 * π * ⟪JJ g x, v⟫ - en v * β)
      * fderiv ℝ (unc g) (x, v) (0, x)) • v) :=
    integrable_v (P := P) (by
      have := dg_cont hc x (fun _ => (0, x)) continuous_const
      fun_prop) (by intro v hv; simp [fderiv_supp h x v hv])
  have hJ : Integrable (fun v => g x v • v) :=
    integrable_v (P := P) (by fun_prop) (by intro v hv; simp [g_supp h x v hv])
  have hPc : Continuous (fun v => g x v * ⟪x, v⟫ / en v) := Continuous.div (by fun_prop) hen en_ne
  have hP : Integrable (fun v => (g x v * ⟪x, v⟫ / en v) • v) :=
    integrable_v (P := P) (by fun_prop) (by intro v hv; simp [g_supp h x v hv])
  apply ext_inner_left ℝ
  intro k
  rw [← integral_inner hI1]
  set φ : E3 → ℝ := fun v => (4 * π * ⟪JJ g x, v⟫ - en v * β) * ⟪k, v⟫ with hφ
  have hφd : ∀ v, HasFDerivAt φ ((4 * π * ⟪JJ g x, v⟫ - en v * β) • innerSL ℝ k
      + ⟪k, v⟫ • ((4 * π) • innerSL ℝ (JJ g x) - β • ((1 / en v) • innerSL ℝ v))) v := by
    intro v
    have h1 : HasFDerivAt (fun v : E3 => ⟪k, v⟫) (innerSL ℝ k) v := (innerSL ℝ k).hasFDerivAt
    have h2 : HasFDerivAt (fun v : E3 => ⟪JJ g x, v⟫) (innerSL ℝ (JJ g x)) v :=
      (innerSL ℝ (JJ g x)).hasFDerivAt
    exact ((h2.const_mul (4 * π)).sub ((hasFDerivAt_en v).mul_const β)).mul h1
  have hφc : ContDiff ℝ 1 φ := by
    have h1 : ContDiff ℝ 1 (fun v : E3 => ⟪k, v⟫) := (innerSL ℝ k).contDiff
    have h2 : ContDiff ℝ 1 (fun v : E3 => ⟪JJ g x, v⟫) := (innerSL ℝ (JJ g x)).contDiff
    exact ((contDiff_const.mul h2).sub (contDiff_en.mul contDiff_const)).mul h1
  have e1 : ∀ v, ⟪k, ((4 * π * ⟪JJ g x, v⟫ - en v * β) * fderiv ℝ (unc g) (x, v) (0, x)) • v⟫
      = φ v * fderiv ℝ (unc g) (x, v) (0, x) := by
    intro v; rw [real_inner_smul_right]; ring
  simp_rw [e1]
  rw [h.ibp hc x φ hφc x, inner_neg_right]
  congr 1
  have e2 : ∀ v, g x v * fderiv ℝ φ v x = (4 * π * ⟪JJ g x, x⟫) * ⟪k, g x v • v⟫
      - β * ⟪k, (g x v * ⟪x, v⟫ / en v) • v⟫ + (4 * π * ⟪k, x⟫) * ⟪JJ g x, g x v • v⟫
      - (β * ⟪k, x⟫) * (en v * g x v) := by
    intro v
    rw [(hφd v).fderiv]
    simp only [add_apply, smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_smul_right]
    rw [real_inner_comm x v]
    ring
  simp_rw [e2]
  have i1 := (hJ.const_inner k).const_mul (4 * π * ⟪JJ g x, x⟫)
  have i2 := (hP.const_inner k).const_mul β
  have i3 := (hJ.const_inner (JJ g x)).const_mul (4 * π * ⟪k, x⟫)
  have i4 := (en_g_int h x).const_mul (β * ⟪k, x⟫)
  have i12 : Integrable (fun v => (4 * π * ⟪JJ g x, x⟫) * ⟪k, g x v • v⟫
      - β * ⟪k, (g x v * ⟪x, v⟫ / en v) • v⟫) := i1.sub i2
  have i123 : Integrable (fun v => (4 * π * ⟪JJ g x, x⟫) * ⟪k, g x v • v⟫
      - β * ⟪k, (g x v * ⟪x, v⟫ / en v) • v⟫ + (4 * π * ⟪k, x⟫) * ⟪JJ g x, g x v • v⟫) := i12.add i3
  rw [integral_sub i123 i4, integral_add i12 i3, integral_sub i1 i2]
  simp_rw [integral_const_mul]
  rw [integral_inner hJ, integral_inner hP, integral_inner hJ]
  change _ * ⟪k, JJ g x⟫ - β * ⟪k, PP g x⟫ + _ * ⟪JJ g x, JJ g x⟫ - _ * rho g x = _
  rw [real_inner_self_eq_norm_sq]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
  ring

theorem vlasov_JJ (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3) :
    ∫ v, (-(fderiv ℝ (unc g) (x, v) (Kt g (x, v)))) • v
      = -((AA g x * DD g x) • NN g x) + AA g x • BB g x := by
  set β := mm g x + 4 * π * prs g x with hβ
  have hen := en_cont
  have hI1 : Integrable (fun v => ((4 * π * ⟪JJ g x, v⟫ - en v * β)
      * fderiv ℝ (unc g) (x, v) (0, x)) • v) :=
    integrable_v (P := P) (by
      have := dg_cont hc x (fun _ => (0, x)) continuous_const
      fun_prop) (by intro v hv; simp [fderiv_supp h x v hv])
  have hI2 : Integrable (fun v => (fderiv ℝ (unc g) (x, v) (v, 0) / en v) • v) :=
    integrable_v (P := P) (((dg_cont hc x _ (by fun_prop)).div en_cont en_ne).smul continuous_id)
      (by intro v hv; simp [fderiv_supp h x v hv])
  have e1 : ∀ v, (-(fderiv ℝ (unc g) (x, v) (Kt g (x, v)))) • v
      = (-(AA g x * DD g x)) • ((fderiv ℝ (unc g) (x, v) (v, 0) / en v) • v)
        - AA g x • (((4 * π * ⟪JJ g x, v⟫ - en v * β) * fderiv ℝ (unc g) (x, v) (0, x)) • v) := by
    intro v
    have h1 : Kt g (x, v) = (AA g x * DD g x / en v) • ((v, 0) : E3 × E3)
        + (AA g x * (4 * π * ⟪JJ g x, v⟫ - en v * β)) • ((0, x) : E3 × E3) := by
      ext1
      · simp [Kt]
      · rw [Kt_snd_eq h]; simp [hβ]
    rw [h1, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    module
  simp_rw [e1]
  have i2 : Integrable (fun v => (-(AA g x * DD g x)) • ((fderiv ℝ (unc g) (x, v) (v, 0) / en v) • v)) :=
    hI2.smul (-(AA g x * DD g x))
  have i1 : Integrable (fun v => AA g x • (((4 * π * ⟪JJ g x, v⟫ - en v * β)
      * fderiv ℝ (unc g) (x, v) (0, x)) • v)) := hI1.smul (AA g x)
  rw [integral_sub i2 i1, integral_smul, integral_smul, ibp_JJ h hc x β]
  unfold NN BB
  rw [← hβ]
  module

end slice

theorem hasDerivAt_JJ {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => JJ (f s) x)
      (-((AA (f t) x * DD (f t) x) • NN (f t) x) + AA (f t) x • BB (f t) x) t := by
  obtain ⟨hc, F, R, P, -, -, -, hs⟩ := h.toFam.slice hI ht
  have h1 := h.toFam.hasDerivAt_JJ hI ht h0 x
  convert h1 using 1
  rw [← vlasov_JJ hs hc x]
  congr 1
  funext v
  rw [(h.vlasov t ht h0 (x, v)).deriv]

/-- chain rule for a function that is `C¹` on `I × E3` -/
theorem hasDerivAt_along {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Set ℝ}
    (hI : TimeInt I) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (Q : ℝ → E3 → G)
    (hQ : ContDiffOn ℝ 1 (fun q : ℝ × E3 => Q q.1 q.2) (I ×ˢ univ)) (X : ℝ → E3) (X' : E3)
    (hX : HasDerivAt X X' t) (Qt : G) (hQt : HasDerivAt (fun s => Q s (X t)) Qt t)
    (Qx : E3 →L[ℝ] G) (hQx : HasFDerivAt (Q t) Qx (X t)) :
    HasDerivAt (fun s => Q s (X s)) (Qt + Qx X') t := by
  have hIn : I ×ˢ (univ : Set E3) ∈ 𝓝 (t, X t) := by
    apply prod_mem_nhds _ univ_mem
    obtain ⟨t', ht', htt⟩ := hI.right t ht
    exact mem_of_superset (Icc_mem_nhds h0 htt) (hI.icc t' ht')
  have hd : DifferentiableAt ℝ (fun q : ℝ × E3 => Q q.1 q.2) (t, X t) :=
    (hQ.contDiffAt hIn).differentiableAt one_ne_zero
  set L := fderiv ℝ (fun q : ℝ × E3 => Q q.1 q.2) (t, X t) with hL
  have h1 : HasDerivAt (fun s => Q s (X s)) (L (1, X')) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s, X s)) t hd.hasFDerivAt ((hasDerivAt_id t).prodMk hX)
  have h2 : HasDerivAt (fun s => Q s (X t)) (L (1, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s, X t)) t hd.hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (X t)))
  have h3 : HasFDerivAt (Q t) (L.comp (ContinuousLinearMap.inr ℝ ℝ E3)) (X t) :=
    HasFDerivAt.comp (g := fun q : ℝ × E3 => Q q.1 q.2) (f := fun y => (t, y)) (X t) hd.hasFDerivAt
      (hasFDerivAt_prodMk_right t (X t))
  rw [hQt.unique h2, hQx.unique h3]
  convert h1 using 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [← map_add]
  simp

end TrickAux
end EV
