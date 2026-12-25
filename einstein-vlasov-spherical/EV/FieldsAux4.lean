/- Auxiliary lemmas for EV.Fields: families of slices, joint continuity. -/
import EV.FieldsAux3

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Fld

/-- family of `C¹` functions, continuous together with the derivative -/
structure JC {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (u : ℝ → X → G) : Prop where
  diff : ∀ t x, DifferentiableAt ℝ (u t) x
  cont : Continuous fun q : ℝ × X => u q.1 q.2
  dcont : Continuous fun q : ℝ × X => fderiv ℝ (u q.1) q.2

section JC
variable {X Y G G₁ G₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]

theorem JC.mk' {u : ℝ → X → G} {u' : ℝ → X → X →L[ℝ] G} (hd : ∀ t x, HasFDerivAt (u t) (u' t x) x)
    (hc : Continuous fun q : ℝ × X => u q.1 q.2) (hc' : Continuous fun q : ℝ × X => u' q.1 q.2) : JC u :=
  ⟨fun t x => (hd t x).differentiableAt, hc, by simpa only [fun t x => (hd t x).fderiv] using hc'⟩

theorem JC.const {φ : X → G} (h : ContDiff ℝ 1 φ) : JC (fun _ : ℝ => φ) :=
  ⟨fun _ x => h.differentiable one_ne_zero x, h.continuous.comp continuous_snd,
    (h.continuous_fderiv one_ne_zero).comp continuous_snd⟩

theorem JC.bilin (B : G₁ →L[ℝ] G₂ →L[ℝ] G) {u : ℝ → X → G₁} {w : ℝ → X → G₂} (hu : JC u) (hw : JC w) :
    JC (fun t x => B (u t x) (w t x)) := by
  refine JC.mk' (fun t x => B.hasFDerivAt_of_bilinear (hu.diff t x).hasFDerivAt (hw.diff t x).hasFDerivAt) ?_ ?_
  · exact (B.continuous.comp hu.cont).clm_apply hw.cont
  · exact (((B.precompR X).continuous.comp hu.cont).clm_apply hw.dcont).add
      (((B.precompL X).continuous.comp hu.dcont).clm_apply hw.cont)

theorem JC.add {u w : ℝ → X → G} (hu : JC u) (hw : JC w) : JC (fun t x => u t x + w t x) :=
  JC.mk' (fun t x => (hu.diff t x).hasFDerivAt.add (hw.diff t x).hasFDerivAt) (hu.cont.add hw.cont)
    (hu.dcont.add hw.dcont)

theorem JC.sub {u w : ℝ → X → G} (hu : JC u) (hw : JC w) : JC (fun t x => u t x - w t x) :=
  JC.mk' (fun t x => (hu.diff t x).hasFDerivAt.sub (hw.diff t x).hasFDerivAt) (hu.cont.sub hw.cont)
    (hu.dcont.sub hw.dcont)

theorem JC.mul {u w : ℝ → X → ℝ} (hu : JC u) (hw : JC w) : JC (fun t x => u t x * w t x) :=
  JC.bilin (ContinuousLinearMap.mul ℝ ℝ) hu hw

theorem JC.smul {u : ℝ → X → ℝ} {w : ℝ → X → G} (hu : JC u) (hw : JC w) : JC (fun t x => u t x • w t x) :=
  JC.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hu hw

theorem JC.inner {u w : ℝ → X → E3} (hu : JC u) (hw : JC w) : JC (fun t x => ⟪u t x, w t x⟫) :=
  JC.bilin (innerSL ℝ) hu hw

theorem JC.prodMk {u : ℝ → X → G₁} {w : ℝ → X → G₂} (hu : JC u) (hw : JC w) :
    JC (fun t x => (u t x, w t x)) := by
  refine JC.mk' (fun t x => (hu.diff t x).hasFDerivAt.prodMk (hw.diff t x).hasFDerivAt)
    (hu.cont.prodMk hw.cont) ?_
  exact ((ContinuousLinearMap.prodₗᵢ ℝ (E := X) (F := G₁) (G := G₂) (𝕜 := ℝ)).continuous.comp
    (hu.dcont.prodMk hw.dcont) :)

theorem JC.comp {u : ℝ → X → G} (hu : JC u) {φ : Y → X} (hφ : ContDiff ℝ 1 φ) : JC (fun t y => u t (φ y)) := by
  refine JC.mk' (fun t y => (hu.diff t (φ y)).hasFDerivAt.comp y
    (hφ.differentiable one_ne_zero y).hasFDerivAt) ?_ ?_
  · exact hu.cont.comp (continuous_fst.prodMk (hφ.continuous.comp continuous_snd))
  · exact (hu.dcont.comp (continuous_fst.prodMk (hφ.continuous.comp continuous_snd))).clm_comp
      ((hφ.continuous_fderiv one_ne_zero).comp continuous_snd)

end JC

variable {F R P : ℝ} {f : ℝ → E3 → E3 → ℝ}

theorem fderiv_unc_zero {g : E3 → E3 → ℝ} (h : Slice F R P g) (x v : E3) (hv : P < ‖v‖) :
    fderiv ℝ (unc g) (x, v) = 0 := by
  have h1 : unc g =ᶠ[𝓝 (x, v)] fun _ => 0 := by
    have : IsOpen {z : E3 × E3 | P < ‖z.2‖} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [this.mem_nhds hv] with z hz
    by_contra hc
    exact absurd (h.supp z.1 z.2 hc).2 (not_le.2 hz)
  rw [h1.fderiv_eq]; simp

theorem slice_zero {g : E3 → E3 → ℝ} (h : Slice F R P g) (x v : E3) (hv : P < ‖v‖) : g x v = 0 := by
  by_contra hc
  exact absurd (h.supp x v hc).2 (not_le.2 hv)

theorem fam_cont (h : SliceFam F R P f) :
    Continuous fun q : (ℝ × E3) × E3 => f q.1.1 q.1.2 q.2 :=
  h.cont.comp (by fun_prop : Continuous fun q : (ℝ × E3) × E3 => (q.1.1, q.1.2, q.2))

theorem fam_dcont (h : SliceFam F R P f) (y : E3) :
    Continuous fun q : (ℝ × E3) × E3 => fderiv ℝ (unc (f q.1.1)) (q.1.2, q.2) (y, 0) :=
  (h.dcont.comp (by fun_prop : Continuous fun q : (ℝ × E3) × E3 => (q.1.1, q.1.2, q.2))).clm_apply
    continuous_const

theorem en_cont : Continuous en := (contDiff_en (n := 0)).continuous

theorem JC_rho (h : SliceFam F R P f) : JC (fun t => rho (f t)) := by
  have hf := fam_cont h
  have he := en_cont
  refine ⟨fun t x => ((h.slice t).rho_c1 (h.c1 t)).differentiable one_ne_zero x, ?_, ?_⟩
  · refine continuous_vint (fun (q : ℝ × E3) v => en v * f q.1 q.2 v)
      ((he.comp continuous_snd).mul hf) P fun q v hv => ?_
    rw [slice_zero (h.slice _) _ _ hv, mul_zero]
  · refine continuous_clm_apply.2 fun y => ?_
    simp_rw [fun t x => (h.slice t).fderiv_rho (h.c1 t) x y]
    have := fam_dcont h y
    refine continuous_vint (fun (q : ℝ × E3) v => en v * fderiv ℝ (unc (f q.1)) (q.2, v) (y, 0))
      (by fun_prop) P fun q v hv => ?_
    rw [fderiv_unc_zero (h.slice _) _ _ hv]; simp

theorem JC_JJ (h : SliceFam F R P f) : JC (fun t => JJ (f t)) := by
  have hf := fam_cont h
  refine ⟨fun t x => ((h.slice t).JJ_c1 (h.c1 t)).differentiable one_ne_zero x, ?_, ?_⟩
  · refine continuous_vint (fun (q : ℝ × E3) v => f q.1 q.2 v • v) (hf.smul continuous_snd) P fun q v hv => ?_
    rw [slice_zero (h.slice _) _ _ hv, zero_smul]
  · refine continuous_clm_apply.2 fun y => ?_
    simp_rw [fun t x => (h.slice t).fderiv_JJ (h.c1 t) x y]
    have := fam_dcont h y
    refine continuous_vint (fun (q : ℝ × E3) v => fderiv ℝ (unc (f q.1)) (q.2, v) (y, 0) • v)
      (by fun_prop) P fun q v hv => ?_
    rw [fderiv_unc_zero (h.slice _) _ _ hv]; simp

theorem JC_PP (h : SliceFam F R P f) : JC (fun t => PP (f t)) := by
  have hf := fam_cont h
  have he := en_cont
  have he0 : ∀ q : (ℝ × E3) × E3, en q.2 ≠ 0 := fun q => (en_pos q.2).ne'
  have he1 : Continuous fun q : (ℝ × E3) × E3 => en q.2 := he.comp continuous_snd
  have hi : Continuous fun q : (ℝ × E3) × E3 => ⟪q.1.2, q.2⟫ := by fun_prop
  refine ⟨fun t x => ((h.slice t).PP_c1 (h.c1 t)).differentiable one_ne_zero x, ?_, ?_⟩
  · refine continuous_vint (fun (q : ℝ × E3) v => (f q.1 q.2 v * ⟪q.2, v⟫ / en v) • v)
      (((hf.mul hi).div he1 he0).smul continuous_snd) P fun q v hv => ?_
    rw [slice_zero (h.slice _) _ _ hv]; simp
  · refine continuous_clm_apply.2 fun y => ?_
    simp_rw [fun t x => (h.slice t).fderiv_PP (h.c1 t) x y]
    have := fam_dcont h y
    have hi' : Continuous fun q : (ℝ × E3) × E3 => ⟪y, q.2⟫ := by fun_prop
    refine continuous_vint (fun (q : ℝ × E3) v => ((fderiv ℝ (unc (f q.1)) (q.2, v) (y, 0) * ⟪q.2, v⟫
      + f q.1 q.2 v * ⟪y, v⟫) / en v) • v)
      ((((this.mul hi).add (hf.mul hi')).div he1 he0).smul continuous_snd) P fun q v hv => ?_
    rw [fderiv_unc_zero (h.slice _) _ _ hv, slice_zero (h.slice _) _ _ hv]; simp

theorem JC_mm (h : SliceFam F R P f) : JC (fun t => mm (f t)) := by
  have h1 := (JC_rho h).cont
  have h2 := (JC_rho h).dcont
  refine JC.mk' (fun t x => hasFDerivAt_mm (h.slice t) (h.c1 t) x) ?_ ?_
  · refine continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun (q : ℝ × E3) (s:ℝ) => s ^ 2 * rho (f q.1) (s • q.2)) ?_ 0 1)
    have := h1.comp (by fun_prop : Continuous fun p : (ℝ × E3) × ℝ => (p.1.1, p.2 • p.1.2))
    exact (by fun_prop : Continuous fun p : (ℝ × E3) × ℝ => p.2 ^ 2).mul this
  · refine Continuous.const_smul (M := ℝ)
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        (f := fun (q : ℝ × E3) (s:ℝ) => s ^ 3 • fderiv ℝ (rho (f q.1)) (s • q.2)) ?_ 0 1) _
    have := h2.comp (by fun_prop : Continuous fun p : (ℝ × E3) × ℝ => (p.1.1, p.2 • p.1.2))
    exact (by fun_prop : Continuous fun p : (ℝ × E3) × ℝ => p.2 ^ 3).smul this

theorem JC_DD (h : SliceFam F R P f) : JC (fun t => DD (f t)) := by
  have h1 : JC (fun (_ : ℝ) (x : E3) => 2 * ‖x‖ ^ 2) := JC.const (contDiff_const.mul (contDiff_norm_sq ℝ))
  exact (JC.const (X := E3) (φ := fun _ => (1:ℝ)) contDiff_const).sub (h1.mul (JC_mm h))

theorem Gam_cont (h : SliceFam F R P f) (hD : ∀ t x, 0 < DD (f t) x) :
    Continuous fun q : ℝ × E3 => Gam (f q.1) q.2 := by
  have hm : Continuous fun p : (ℝ × E3) × ℝ => (p.1.1, p.2 • p.1.2) := by fun_prop
  have h1 := (JC_rho h).cont.comp hm
  have h2 := (JC_PP h).cont.comp hm
  have h3 := (JC_DD h).cont.comp hm
  simp only [Function.comp_def] at h1 h2 h3
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun (q : ℝ × E3) (s:ℝ) => (s * ‖q.2‖ ^ 2 * rho (f q.1) (s • q.2) + ⟪PP (f q.1) (s • q.2), q.2⟫)
      / DD (f q.1) (s • q.2)) ?_ 0 1
  show Continuous fun p : (ℝ × E3) × ℝ => (p.2 * ‖p.1.2‖ ^ 2 * rho (f p.1.1) (p.2 • p.1.2)
      + ⟪PP (f p.1.1) (p.2 • p.1.2), p.1.2⟫) / DD (f p.1.1) (p.2 • p.1.2)
  exact Continuous.div (by fun_prop) h3 (fun p => (hD _ _).ne')

theorem JC_AA (h : SliceFam F R P f) (hD : ∀ t x, 0 < DD (f t) x) : JC (fun t => AA (f t)) := by
  have hc : Continuous fun q : ℝ × E3 => AA (f q.1) q.2 := by
    obtain ⟨S, hS, hS0⟩ : ∃ S, R ≤ S ∧ 0 ≤ S := ⟨max R 0, le_max_left R 0, le_max_right R 0⟩
    simp_rw [fun t x => AA_eq_Gam (h.slice t) (hD t) hS hS0 x]
    have h1 := Gam_cont h hD
    have h2 := h1.comp (by fun_prop : Continuous fun q : ℝ × E3 => (q.1, S • e0))
    simp only [Function.comp_def] at h2
    exact Real.continuous_exp.comp (continuous_const.mul (h2.sub h1))
  refine JC.mk' (u' := fun t x => (4 * π * AA (f t) x / DD (f t) x) • (rho (f t) x • innerSL ℝ x
    + innerSL ℝ (PP (f t) x))) (fun t x => hasFDerivAt_AA (h.slice t) (hD t) x) hc ?_
  have h1 := (JC_rho h).cont
  have h2 := (JC_PP h).cont
  have h3 := (JC_DD h).cont
  have h4 : ∀ q : ℝ × E3, DD (f q.1) q.2 ≠ 0 := fun q => (hD _ _).ne'
  exact ((continuous_const.mul hc).div h3 h4).smul
    ((h1.smul ((innerSL ℝ).continuous.comp continuous_snd)).add ((innerSL ℝ).continuous.comp h2))

theorem JC_Kt (h : SliceFam F R P f) (hD : ∀ t x, 0 < DD (f t) x) : JC (fun t => Kt (f t)) := by
  have e1 := (JC_AA h hD).comp (contDiff_fst (𝕜 := ℝ) (E := E3) (F := E3) (n := 1))
  have e2 := (JC_DD h).comp (contDiff_fst (𝕜 := ℝ) (E := E3) (F := E3) (n := 1))
  have e3 := (JC_mm h).comp (contDiff_fst (𝕜 := ℝ) (E := E3) (F := E3) (n := 1))
  have e4 := (JC_PP h).comp (contDiff_fst (𝕜 := ℝ) (E := E3) (F := E3) (n := 1))
  have e5 := (JC_JJ h).comp (contDiff_fst (𝕜 := ℝ) (E := E3) (F := E3) (n := 1))
  have e6 : JC (fun (_ : ℝ) (z : E3 × E3) => en z.2) := JC.const (contDiff_en.comp contDiff_snd)
  have e7 : JC (fun (_ : ℝ) (z : E3 × E3) => (en z.2)⁻¹) :=
    JC.const ((contDiff_en.comp contDiff_snd).inv fun z => (en_pos _).ne')
  have e8 : JC (fun (_ : ℝ) (z : E3 × E3) => z.1) := JC.const contDiff_fst
  have e9 : JC (fun (_ : ℝ) (z : E3 × E3) => z.2) := JC.const contDiff_snd
  have e0 : JC (fun (_ : ℝ) (_ : E3 × E3) => 4 * π) := JC.const contDiff_const
  have := (((e1.mul e2).mul e7).smul e9).prodMk
    (e1.smul (((e0.mul (e5.inner e9)).smul e8).sub (e6.smul ((e3.smul e8).add (e0.smul e4)))))
  exact this

end Fld
end EV
