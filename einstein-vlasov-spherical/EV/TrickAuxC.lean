/- Derivative of the characteristic field along a curve; the vector identity and the estimates behind `trick`. -/
import EV.TrickAuxB

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace TrickAux

theorem hasDerivAt_en_comp {V : ℝ → E3} {u : E3} {t : ℝ} (hV : HasDerivAt V u t) :
    HasDerivAt (fun s => en (V s)) (⟪V t, u⟫ / en (V t)) t := by
  have h1 := (hasFDerivAt_en (V t)).comp_hasDerivAt t hV
  refine h1.congr_deriv ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem hasDerivAt_velD_comp {V : ℝ → E3} {u : E3} {t : ℝ} (hV : HasDerivAt V u t) :
    HasDerivAt (fun s => (1 / en (V s)) • V s) (velD (V t) u) t := by
  have h1 : DifferentiableAt ℝ (fun w : E3 => (1 / en w) • w) (V t) := by
    have h2 : DifferentiableAt ℝ en (V t) := (hasFDerivAt_en (V t)).differentiableAt
    exact ((differentiableAt_const (1:ℝ)).mul (h2.fun_inv (en_ne _)) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [div_eq_mul_inv])).smul differentiableAt_id
  exact h1.hasFDerivAt.comp_hasDerivAt t hV

section slice
variable {F R P : ℝ} {g : E3 → E3 → ℝ}

/-- `∇A·y` -/
def dA0 (g : E3 → E3 → ℝ) (x y : E3) : ℝ :=
  4 * π * AA g x / DD g x * (rho g x * ⟪x, y⟫ + ⟪PP g x, y⟫)
/-- `∇D·y` -/
def dD0 (g : E3 → E3 → ℝ) (x y : E3) : ℝ := (2 * mm g x - 8 * π * rho g x) * ⟪x, y⟫

/-- `(M+4πp)x` -/
def HH (g : E3 → E3 → ℝ) (x : E3) : E3 := mm g x • x + (4 * π) • PP g x
/-- `v'/A` -/
def GG (g : E3 → E3 → ℝ) (x v : E3) : E3 := (4 * π * ⟪JJ g x, v⟫) • x - en v • HH g x

/-- first component of `DKt(x,v)(y,u)` -/
def dK1 (g : E3 → E3 → ℝ) (x v y u : E3) : E3 :=
  (AA g x * DD g x) • velD v u + (AA g x * dD0 g x y + dA0 g x y * DD g x) • ((1 / en v) • v)
/-- second component of `DKt(x,v)(y,u)` -/
def dK2 (g : E3 → E3 → ℝ) (x v y u : E3) : E3 :=
  AA g x • (((4 * π * ⟪JJ g x, v⟫) • y + (4 * π * (⟪JJ g x, u⟫ + ⟪fderiv ℝ (JJ g) x y, v⟫)) • x)
    - (en v • ((mm g x • y + fderiv ℝ (mm g) x y • x) + (4 * π) • fderiv ℝ (PP g) x y)
      + (⟪v, u⟫ / en v) • HH g x)) + dA0 g x y • GG g x v

theorem hasDerivAt_Kt (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x)
    {X V : ℝ → E3} {y u : E3} {t : ℝ} (hX : HasDerivAt X y t) (hV : HasDerivAt V u t) :
    HasDerivAt (fun s => Kt g (X s, V s)) (dK1 g (X t) (V t) y u, dK2 g (X t) (V t) y u) t := by
  have hE := hasDerivAt_en_comp hV
  have hvel := hasDerivAt_velD_comp hV
  have hA : HasDerivAt (fun s => AA g (X s)) (dA0 g (X t) y) t := by
    exact (h.hasFDerivAt_AA hD (X t)).comp_hasDerivAt t hX
  have hDD : HasDerivAt (fun s => DD g (X s)) (dD0 g (X t) y) t := by
    exact (h.hasFDerivAt_DD hc (X t)).comp_hasDerivAt t hX
  have hJ : HasDerivAt (fun s => JJ g (X s)) (fderiv ℝ (JJ g) (X t) y) t :=
    ((h.JJ_c1 hc).differentiable one_ne_zero (X t)).hasFDerivAt.comp_hasDerivAt t hX
  have hPP : HasDerivAt (fun s => PP g (X s)) (fderiv ℝ (PP g) (X t) y) t :=
    ((h.PP_c1 hc).differentiable one_ne_zero (X t)).hasFDerivAt.comp_hasDerivAt t hX
  have hM : HasDerivAt (fun s => mm g (X s)) (fderiv ℝ (mm g) (X t) y) t :=
    ((h.mm_c1 hc).differentiable one_ne_zero (X t)).hasFDerivAt.comp_hasDerivAt t hX
  have h1 : HasDerivAt (fun s => (AA g (X s) * DD g (X s) / en (V s)) • V s)
      (dK1 g (X t) (V t) y u) t := by
    have := (hA.fun_mul hDD).fun_smul hvel
    convert this using 1
    · funext s; module
    · unfold dK1; module
  have h2 : HasDerivAt (fun s => AA g (X s) • ((4 * π * ⟪JJ g (X s), V s⟫) • X s
      - en (V s) • (mm g (X s) • X s + (4 * π) • PP g (X s)))) (dK2 g (X t) (V t) y u) t := by
    have h3 := ((hJ.inner ℝ hV).const_mul (4 * π)).fun_smul hX
    have h4 := hE.fun_smul ((hM.fun_smul hX).fun_add (hPP.fun_const_smul (4 * π)))
    exact hA.fun_smul (h3.fun_sub h4)
  exact h1.prodMk h2

theorem fderiv_Kt (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x)
    (x v y u : E3) : fderiv ℝ (Kt g) (x, v) (y, u) = (dK1 g x v y u, dK2 g x v y u) := by
  have hl : ∀ a b : E3, HasDerivAt (fun s : ℝ => a + s • b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const b).const_add a
  have h1 := hasDerivAt_Kt h hc hD (hl x y) (hl v u)
  have h2 : HasDerivAt (fun s : ℝ => (x + s • y, v + s • u)) (y, u) 0 := (hl x y).prodMk (hl v u)
  have h3 : HasFDerivAt (Kt g) (fderiv ℝ (Kt g) (x, v)) (x + (0:ℝ) • y, v + (0:ℝ) • u) := by
    simpa using ((h.Kt_c1 hc hD).differentiable one_ne_zero (x, v)).hasFDerivAt
  have h4 := h3.comp_hasDerivAt (0:ℝ) h2
  have h5 := h4.unique h1
  simpa using h5

end slice

/-- the vector identity: the derivative terms are collected in the first line -/
theorem identity (x y J H G DJv DPy N B : E3) (A D E M dA dM dE dD aJv aJu aDJ avu axy a1 a2 : ℝ)
    (hD : D ≠ 0) (hE : E ≠ 0) :
    (A • (((4 * π * aJv) • y + (4 * π * (aJu + aDJ)) • x)
      - (E • ((M • y + dM • x) + (4 * π) • DPy) + (avu / E) • H)) + dA • G)
     - ((4 * π * E / D * axy) • ((-((A * D) • N) + A • B) + (A * D / E) • DJv)
        + ((4 * π * dE * D - 4 * π * E * dD) / D ^ 2 * axy + 4 * π * E / D * (a2 + a1)) • J)
    = (4 * π * A) • (aDJ • x - E • DPy + (E * axy) • N - axy • DJv)
      + dA • G + (4 * π * A * aJu) • x - (A * avu / E) • H + (4 * π * A * aJv) • y
      - (A * E * dM) • x - (A * E * M) • y - (4 * π * axy * dE / D) • J
      + (4 * π * E * axy * dD / D ^ 2) • J - (4 * π * E / D * a1) • J - (4 * π * E / D * a2) • J
      - (4 * π * E / D * axy * A) • B := by
  match_scalars <;> field_simp <;> ring

theorem norm_sum12 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : E3) :
    ‖a1 + a2 + a3 - a4 + a5 - a6 - a7 - a8 + a9 - a10 - a11 - a12‖
      ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖ + ‖a5‖ + ‖a6‖ + ‖a7‖ + ‖a8‖ + ‖a9‖ + ‖a10‖ + ‖a11‖ + ‖a12‖ := by
  have p := fun a b : E3 => norm_add_le a b
  have m := fun a b : E3 => norm_sub_le a b
  linarith [m (a1 + a2 + a3 - a4 + a5 - a6 - a7 - a8 + a9 - a10 - a11) a12,
    m (a1 + a2 + a3 - a4 + a5 - a6 - a7 - a8 + a9 - a10) a11,
    m (a1 + a2 + a3 - a4 + a5 - a6 - a7 - a8 + a9) a10,
    p (a1 + a2 + a3 - a4 + a5 - a6 - a7 - a8) a9,
    m (a1 + a2 + a3 - a4 + a5 - a6 - a7) a8,
    m (a1 + a2 + a3 - a4 + a5 - a6) a7,
    m (a1 + a2 + a3 - a4 + a5) a6,
    p (a1 + a2 + a3 - a4) a5,
    m (a1 + a2 + a3) a4,
    p (a1 + a2) a3, p a1 a2]

end TrickAux
end EV
