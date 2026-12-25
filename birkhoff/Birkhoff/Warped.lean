import Birkhoff.Coord
/-! # The Ricci tensor of a warped product `h + ρ² dΩ²` -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

/-- The warped product metric `h + ρ² · 4 |dy|² / (1 + |y|²)²` in coordinates `(x, y)`, where `y` is
a stereographic coordinate on the sphere. -/
def warpedCoord (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ)
    (z : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ :=
  (h z.1).bilinearComp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
    + (ρ z.1 ^ 2 * (4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2)) •
      (planarForm 1 0 1).bilinearComp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

theorem warpedCoord_apply (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ)
    (z u v : (ℝ × ℝ) × (ℝ × ℝ)) : warpedCoord h ρ z u v =
      h z.1 u.1 v.1 + ρ z.1 ^ 2 * (4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2) *
        (u.2.1 * v.2.1 + u.2.2 * v.2.2) := by
  simp [warpedCoord, planarForm_apply]

/-- `h⁻¹(dρ, dρ)`. -/
def planarGradSq (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  fderiv ℝ ρ x ((h x).inverse (fderiv ℝ ρ x))

/-- The vacuum equations of `h + ρ² dΩ²` reduced to the plane, at the point `x`: for some `c`,
`∇_a ∇_b ρ = c h_ab` and `1 - h⁻¹(dρ, dρ) = 2 ρ c`. -/
def PlanarVacuum (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ c : ℝ, (∀ a b, hess h ρ x a b = c * h x a b) ∧ 1 - planarGradSq h ρ x = 2 * ρ x * c

/-! ## Auxiliary lemmas: Christoffel symbols and curvature of the warped product -/

namespace WarpedAux

section

variable {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}

theorem contDiffAt_smul_const {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {f : X → ℝ} {x : X}
    (hf : ContDiffAt ℝ n f x) (B : F) : ContDiffAt ℝ n (fun y ↦ f y • B) x :=
  hf.smul contDiffAt_const

theorem contDiffAt_warped {n : WithTop ℕ∞} {z : (ℝ × ℝ) × (ℝ × ℝ)} (hh : ContDiffAt ℝ n h z.1)
    (hρ : ContDiffAt ℝ n ρ z.1) : ContDiffAt ℝ n (warpedCoord h ρ) z := by
  have h1 : ContDiffAt ℝ n (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ h z.1) z := hh.comp z contDiffAt_fst
  have h2 : ContDiffAt ℝ n (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ ρ z.1) z := hρ.comp z contDiffAt_fst
  have h3 : ContDiffAt ℝ n
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ 4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2) z := by
    refine ContDiffAt.div contDiffAt_const ?_ (by positivity)
    fun_prop
  have h4 : ContDiffAt ℝ n (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (h z.1).bilinearComp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) z := by
    have : ContDiff ℝ n (fun B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ ↦
        B.bilinearComp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) := by
      have : (fun B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ ↦
        B.bilinearComp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) = fun B ↦
          ((ContinuousLinearMap.compL ℝ ((ℝ × ℝ) × (ℝ × ℝ)) (ℝ × ℝ) ℝ).flip
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))) ∘L B ∘L
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) := by
        funext B
        ext <;> simp
      rw [this]
      exact contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
    exact this.contDiffAt.comp z h1
  exact h4.add (contDiffAt_smul_const ((h2.pow 2).mul h3) _)

theorem hasDerivAt_line {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {x : X} (hf : DifferentiableAt ℝ f x)
    (u : X) : HasDerivAt (fun t : ℝ ↦ f (x + t • u)) (fderiv ℝ f x u) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • u) := by
    simpa using hf.hasFDerivAt
  exact h0.comp_hasDerivAt (0 : ℝ) hl

theorem hasDerivAt_line_apply {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y →L[ℝ] Z} {x : X} (hf : DifferentiableAt ℝ f x)
    (u : X) (v : Y) : HasDerivAt (fun t : ℝ ↦ f (x + t • u) v) (fderiv ℝ f x u v) 0 := by
  have := (hasDerivAt_line hf u).clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa using this

theorem hasDerivAt_line_apply₂ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → X →L[ℝ] X →L[ℝ] ℝ} {x : X} (hf : DifferentiableAt ℝ f x)
    (u v w : X) : HasDerivAt (fun t : ℝ ↦ f (x + t • u) v w) (fderiv ℝ f x u v w) 0 := by
  have := (hasDerivAt_line_apply hf u v).clm_apply (hasDerivAt_const (0 : ℝ) w)
  simpa using this

theorem fderiv_warped {z : (ℝ × ℝ) × (ℝ × ℝ)} (hh : ContDiffAt ℝ 1 h z.1)
    (hρ : ContDiffAt ℝ 1 ρ z.1) (u v w : (ℝ × ℝ) × (ℝ × ℝ)) :
    fderiv ℝ (warpedCoord h ρ) z u v w = fderiv ℝ h z.1 u.1 v.1 w.1 +
      (2 * ρ z.1 * fderiv ℝ ρ z.1 u.1 * (4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2) +
        ρ z.1 ^ 2 * (-16 * (z.2.1 * u.2.1 + z.2.2 * u.2.2) / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 3)) *
        (v.2.1 * w.2.1 + v.2.2 * w.2.2) := by
  have hG : DifferentiableAt ℝ (warpedCoord h ρ) z :=
    (contDiffAt_warped hh hρ).differentiableAt one_ne_zero
  have e1 := hasDerivAt_line_apply₂ hG u v w
  have e2 := hasDerivAt_line_apply₂ (hh.differentiableAt one_ne_zero) u.1 v.1 w.1
  have e3 := hasDerivAt_line (hρ.differentiableAt one_ne_zero) u.1
  have l1 : HasDerivAt (fun t : ℝ ↦ z.2.1 + t * u.2.1) u.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.1).const_add z.2.1
  have l2 : HasDerivAt (fun t : ℝ ↦ z.2.2 + t * u.2.2) u.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u.2.2).const_add z.2.2
  have hN : (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ≠ 0 := by positivity
  have e4 : HasDerivAt (fun t : ℝ ↦ (1 + (z.2.1 + t * u.2.1) ^ 2 + (z.2.2 + t * u.2.2) ^ 2) ^ 2)
      (4 * (1 + z.2.1 ^ 2 + z.2.2 ^ 2) * (z.2.1 * u.2.1 + z.2.2 * u.2.2)) 0 := by
    convert (((l1.pow 2).const_add 1).add (l2.pow 2)).pow 2 using 1
    simp
    ring
  have e5 := ((e3.pow 2).mul ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).div e4
    (by simpa using hN))).mul_const (v.2.1 * w.2.1 + v.2.2 * w.2.2)
  have e6 := e2.add e5
  have e7 : (fun t : ℝ ↦ warpedCoord h ρ (z + t • u) v w) = fun t ↦ h (z.1 + t • u.1) v.1 w.1 +
      ρ (z.1 + t • u.1) ^ 2 * (4 / (1 + (z.2.1 + t * u.2.1) ^ 2 + (z.2.2 + t * u.2.2) ^ 2) ^ 2) *
        (v.2.1 * w.2.1 + v.2.2 * w.2.2) := by
    funext t
    simp [warpedCoord_apply]
  rw [e7] at e1
  rw [e1.unique e6]
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  field_simp
  ring

theorem warped_nondeg {z : (ℝ × ℝ) × (ℝ × ℝ)} (hL : IsLorentzForm (h z.1)) (hρ : ρ z.1 ≠ 0) :
    (warpedCoord h ρ z).IsInvertible := by
  refine isInvertible_of_nondegenerate fun u hu ↦ ?_
  have h1 : u.1 = 0 := hL.nondegenerate fun w ↦ by
    simpa [warpedCoord_apply] using hu (w, 0)
  have h2 := hu (0, u.2)
  have hN : 0 < ρ z.1 ^ 2 * (4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2) := by positivity
  have h3 : u.2.1 * u.2.1 + u.2.2 * u.2.2 = 0 := by
    simpa [warpedCoord_apply, hρ, hN.ne', show 1 + z.2.1 ^ 2 + z.2.2 ^ 2 ≠ 0 by positivity] using h2
  have h4 : u.2.1 = 0 := by nlinarith [mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
  have h5 : u.2.2 = 0 := by nlinarith [mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
  exact Prod.ext h1 (Prod.ext h4 h5)

/-- the gradient of `ρ`. -/
def grad (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (h x).inverse (fderiv ℝ ρ x)

/-- the Christoffel symbols of the round metric in stereographic coordinates. -/
def sph (y i j : ℝ × ℝ) : ℝ × ℝ :=
  (-2 / (1 + y.1 ^ 2 + y.2 ^ 2)) • ((y.1 * i.1 + y.2 * i.2) • j + (y.1 * j.1 + y.2 * j.2) • i
    - (i.1 * j.1 + i.2 * j.2) • y)

theorem christoffel_warped {z : (ℝ × ℝ) × (ℝ × ℝ)} (hh : ContDiffAt ℝ 1 h z.1)
    (hρ : ContDiffAt ℝ 1 ρ z.1) (hL : IsLorentzForm (h z.1)) (hpos : ρ z.1 ≠ 0)
    (u v : (ℝ × ℝ) × (ℝ × ℝ)) :
    christoffel (warpedCoord h ρ) z u v =
      (christoffel h z.1 u.1 v.1 - (ρ z.1 * (4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2) *
          (u.2.1 * v.2.1 + u.2.2 * v.2.2)) • grad h ρ z.1,
        (fderiv ℝ ρ z.1 u.1 / ρ z.1) • v.2 + (fderiv ℝ ρ z.1 v.1 / ρ z.1) • u.2
          + sph z.2 u.2 v.2) := by
  refine christoffel_eq_of (warped_nondeg hL hpos) fun w ↦ ?_
  rw [koszul_apply]
  simp only [fderiv_warped hh hρ]
  rw [warpedCoord_apply]
  have h1 : h z.1 (christoffel h z.1 u.1 v.1) w.1 = _ := apply_christoffel hL.isInvertible _ _ _
  rw [koszul_apply] at h1
  have h2 : h z.1 (grad h ρ z.1) w.1 = fderiv ℝ ρ z.1 w.1 := by
    rw [grad, apply_inverse hL.isInvertible]
  have hN : 1 + z.2.1 ^ 2 + z.2.2 ^ 2 ≠ 0 := by positivity
  simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, h1,
    h2, sph, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  field_simp
  ring

theorem trace_two (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :
    LinearMap.trace ℝ (ℝ × ℝ) A = (A (1, 0)).1 + (A (0, 1)).2 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.Basis.finTwoProd ℝ)]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

theorem trace_four (A : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) × (ℝ × ℝ)) :
    LinearMap.trace ℝ ((ℝ × ℝ) × (ℝ × ℝ)) A =
      ((A ((1, 0), 0)).1.1 + (A ((0, 1), 0)).1.2) +
        ((A (0, (1, 0))).2.1 + (A (0, (0, 1))).2.2) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ
    ((Module.Basis.finTwoProd ℝ).prod (Module.Basis.finTwoProd ℝ))]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

theorem curvature_eq_of (hG : ContDiffAt ℝ ∞ G x) (hi : (G x).IsInvertible) {u v w A B : E}
    (hA : HasDerivAt (fun t : ℝ ↦ christoffel G (x + t • u) v w) A 0)
    (hB : HasDerivAt (fun t : ℝ ↦ christoffel G (x + t • v) w u) B 0) :
    curvature G x v w u = A - B + christoffel G x (christoffel G x v w) u
      - christoffel G x v (christoffel G x w u) := by
  rw [curvature_apply]
  have h1 := hasDerivAt_line
    ((contDiffAt_christoffel_apply hG hi v w).differentiableAt (by simp)) u
  have h2 := hasDerivAt_line_apply
    ((contDiffAt_christoffel hG hi w).differentiableAt (by simp)) v u
  rw [hA.unique h1, hB.unique h2]

theorem compat (hG : DifferentiableAt ℝ G x) (hi : (G x).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) (u v w : E) :
    fderiv ℝ G x u v w = G x (christoffel G x u v) w + G x (christoffel G x u w) v := by
  rw [apply_christoffel hi, apply_christoffel hi, koszul_apply, koszul_apply]
  have : ∀ u v w, fderiv ℝ G x u v w = fderiv ℝ G x u w v := by
    intro u v w
    have h1 := hasDerivAt_line_apply₂ hG u v w
    have h2 := hasDerivAt_line_apply₂ hG u w v
    have hl : Filter.Tendsto (fun t : ℝ ↦ x + t • u) (𝓝 0) (𝓝 x) := by
      have : ContinuousAt (fun t : ℝ ↦ x + t • u) 0 := by fun_prop
      simpa [ContinuousAt] using this
    exact h1.unique (h2.congr_of_eventuallyEq ((hl.eventually hs).mono fun t ht ↦ ht v w))
  linear_combination (1 / 2 : ℝ) * this u v w
end General

theorem contDiffAt_grad {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hi : (h x).IsInvertible) : ContDiffAt ℝ ∞ (grad h ρ) x :=
  (ContDiffAt.comp x hi.contDiffAt_map_inverse hh).clm_apply (hρ.fderiv_right (by simp))

theorem nabla_grad {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (e b : ℝ × ℝ) :
    h x (fderiv ℝ (grad h ρ) x e + christoffel h x e (grad h ρ x)) b = hess h ρ x e b := by
  have hi := hL.self_of_nhds.isInvertible
  have h1 := (hasDerivAt_line_apply (hh.differentiableAt (by simp)) e (grad h ρ x)).clm_apply
    (hasDerivAt_const (0 : ℝ) b)
  have h2 := ((hasDerivAt_line (hh.differentiableAt (by simp)) e).clm_apply
    (hasDerivAt_line ((contDiffAt_grad hh hρ hi).differentiableAt (by simp)) e)).clm_apply
    (hasDerivAt_const (0 : ℝ) b)
  have h3 := hasDerivAt_line_apply
    ((hρ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) e b
  have hl : Filter.Tendsto (fun t : ℝ ↦ x + t • e) (𝓝 0) (𝓝 x) := by
    have : ContinuousAt (fun t : ℝ ↦ x + t • e) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have h4 := h2.unique (h3.congr_of_eventuallyEq ((hl.eventually hL).mono fun t ht ↦ by
    simp only [grad]; rw [apply_inverse ht.isInvertible]))
  have h5 := compat (hh.differentiableAt (by simp)) hi (hL.mono fun y hy ↦ hy.symm) e
    (grad h ρ x) b
  have h6 : h x (grad h ρ x) (christoffel h x e b) = fderiv ℝ ρ x (christoffel h x e b) := by
    rw [grad, apply_inverse hi]
  have h7 := hL.self_of_nhds.symm (christoffel h x e b) (grad h ρ x)
  rw [hess]
  simp only [zero_smul, add_zero, map_zero, _root_.add_apply] at h4
  rw [map_add, _root_.add_apply]
  linarith

theorem christoffel_ev {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x) :
    ∀ᶠ z : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (x, 0), ∀ u v,
    christoffel (warpedCoord h ρ) z u v =
      (christoffel h z.1 u.1 v.1 - (ρ z.1 * (4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2) *
          (u.2.1 * v.2.1 + u.2.2 * v.2.2)) • grad h ρ z.1,
        (fderiv ℝ ρ z.1 u.1 / ρ z.1) • v.2 + (fderiv ℝ ρ z.1 v.1 / ρ z.1) • u.2
          + sph z.2 u.2 v.2) := by
  have e1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 h y := (hh.of_le (by simp)).eventually (by simp)
  have e2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 ρ y := (hρ.of_le (by simp)).eventually (by simp)
  have e3 : ∀ᶠ y in 𝓝 x, ρ y ≠ 0 := hρ.continuousAt.eventually_ne hpos.ne'
  have hf : Filter.Tendsto (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (𝓝 (x, 0)) (𝓝 x) :=
    continuousAt_fst
  filter_upwards [hf.eventually e1, hf.eventually e2, hf.eventually e3, hf.eventually hL]
    with z z1 z2 z3 z4 u v
  exact christoffel_warped z1 z2 z4 z3 u v

/-- transfer of a derivative along a line from the explicit formula. -/
theorem christoffel_line {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x)
    (u v w A : (ℝ × ℝ) × (ℝ × ℝ))
    (hA : HasDerivAt (fun t : ℝ ↦ ((christoffel h (x + t • u.1) v.1 w.1 -
          (ρ (x + t • u.1) * (4 / (1 + (t * u.2.1) ^ 2 + (t * u.2.2) ^ 2) ^ 2) *
          (v.2.1 * w.2.1 + v.2.2 * w.2.2)) • grad h ρ (x + t • u.1),
        (fderiv ℝ ρ (x + t • u.1) v.1 / ρ (x + t • u.1)) • w.2 +
          (fderiv ℝ ρ (x + t • u.1) w.1 / ρ (x + t • u.1)) • v.2
          + sph (t • u.2) v.2 w.2) : (ℝ × ℝ) × (ℝ × ℝ))) A 0) :
    HasDerivAt (fun t : ℝ ↦ christoffel (warpedCoord h ρ) ((x, 0) + t • u) v w) A 0 := by
  have hl : Filter.Tendsto (fun t : ℝ ↦ ((x, 0) + t • u : (ℝ × ℝ) × (ℝ × ℝ))) (𝓝 0)
      (𝓝 (x, 0)) := by
    have : ContinuousAt (fun t : ℝ ↦ ((x, 0) + t • u : (ℝ × ℝ) × (ℝ × ℝ))) 0 := by fun_prop
    simpa [ContinuousAt] using this
  refine hA.congr_of_eventuallyEq
    ((hl.eventually (christoffel_ev hh hρ hL hpos)).mono fun t ht ↦ ?_)
  simp only
  rw [ht v w]
  simp

theorem curv_plane_plane {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x) (a b e : ℝ × ℝ) :
    curvature (warpedCoord h ρ) (x, 0) (a, 0) (b, 0) (e, 0) = (curvature h x a b e, 0) := by
  have hi := hL.self_of_nhds.isInvertible
  have key : ∀ e a b : ℝ × ℝ, HasDerivAt
      (fun t : ℝ ↦ christoffel (warpedCoord h ρ) ((x, 0) + t • (e, 0)) (a, 0) (b, 0))
      (fderiv ℝ (fun y ↦ christoffel h y a b) x e, 0) 0 := by
    intro e a b
    refine christoffel_line hh hρ hL hpos _ _ _ _ ?_
    have h1 := hasDerivAt_line
      ((contDiffAt_christoffel_apply hh hi a b).differentiableAt (by simp)) e
    simpa [sph] using h1.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))
  have hf := (christoffel_ev hh hρ hL hpos).self_of_nhds
  have hi' := warped_nondeg (z := (x, 0)) (ρ := ρ) hL.self_of_nhds hpos.ne'
  rw [curvature_eq_of (contDiffAt_warped hh hρ) hi' (key e a b) (key a b e),
    curvature_eq_of hh hi
     (hasDerivAt_line ((contDiffAt_christoffel_apply hh hi a b).differentiableAt (by simp)) e)
     (hasDerivAt_line ((contDiffAt_christoffel_apply hh hi b e).differentiableAt (by simp)) a)]
  simp [hf, sph]

/-- derivative of `s(t k) = 4 / (1 + |t k|²)²` at `0`. -/
theorem hasDerivAt_s (k : ℝ × ℝ) : HasDerivAt
    (fun t : ℝ ↦ 4 / (1 + (t * k.1) ^ 2 + (t * k.2) ^ 2) ^ 2) 0 0 := by
  have l1 : HasDerivAt (fun t : ℝ ↦ t * k.1) k.1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k.1
  have l2 : HasDerivAt (fun t : ℝ ↦ t * k.2) k.2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k.2
  have := (hasDerivAt_const (0 : ℝ) (4 : ℝ)).div
    ((((l1.pow 2).const_add 1).add (l2.pow 2)).pow 2) (by simp)
  convert this using 1
  simp

@[simp] theorem sph_zero (i j : ℝ × ℝ) : sph 0 i j = 0 := by simp [sph]

theorem hasDerivAt_sph (k i j : ℝ × ℝ) : HasDerivAt (fun t : ℝ ↦ sph (t • k) i j)
    ((-2 : ℝ) • ((k.1 * i.1 + k.2 * i.2) • j + (k.1 * j.1 + k.2 * j.2) • i
      - (i.1 * j.1 + i.2 * j.2) • k)) 0 := by
  have l1 : HasDerivAt (fun t : ℝ ↦ t * k.1) k.1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k.1
  have l2 : HasDerivAt (fun t : ℝ ↦ t * k.2) k.2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const k.2
  have l3 : HasDerivAt (fun t : ℝ ↦ -2 / (1 + (t * k.1) ^ 2 + (t * k.2) ^ 2)) 0 0 := by
    have := (hasDerivAt_const (0 : ℝ) (-2 : ℝ)).div
      (((l1.pow 2).const_add 1).add (l2.pow 2)) (by simp)
    convert this using 1
    simp
  have l4 : HasDerivAt (fun t : ℝ ↦ t • ((k.1 * i.1 + k.2 * i.2) • j + (k.1 * j.1 + k.2 * j.2) • i
      - (i.1 * j.1 + i.2 * j.2) • k)) ((k.1 * i.1 + k.2 * i.2) • j + (k.1 * j.1 + k.2 * j.2) • i
      - (i.1 * j.1 + i.2 * j.2) • k) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ((k.1 * i.1 + k.2 * i.2) • j +
      (k.1 * j.1 + k.2 * j.2) • i - (i.1 * j.1 + i.2 * j.2) • k)
  have := l3.smul l4
  convert this using 1
  · funext t
    simp only [sph, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply']
    congr 1
    module
  · simp

theorem curv_plane_sphere {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x) (a b k : ℝ × ℝ) :
    curvature (warpedCoord h ρ) (x, 0) (a, 0) (b, 0) (0, k) =
      (0, (-(hess h ρ x a b / ρ x)) • k) := by
  have hi := hL.self_of_nhds.isInvertible
  have hf := (christoffel_ev hh hρ hL hpos).self_of_nhds
  have hi' := warped_nondeg (z := (x, 0)) (ρ := ρ) hL.self_of_nhds hpos.ne'
  have hA : HasDerivAt
      (fun t : ℝ ↦ christoffel (warpedCoord h ρ) ((x, 0) + t • (0, k)) (a, 0) (b, 0)) 0 0 := by
    refine christoffel_line hh hρ hL hpos _ _ _ _ ?_
    simpa [sph] using hasDerivAt_const (0 : ℝ) (christoffel h x a b, (0 : ℝ × ℝ))
  have hB : HasDerivAt
      (fun t : ℝ ↦ christoffel (warpedCoord h ρ) ((x, 0) + t • (a, 0)) (b, 0) (0, k))
      (0, (fderiv ℝ (fderiv ℝ ρ) x a b / ρ x - fderiv ℝ ρ x a * fderiv ℝ ρ x b / ρ x ^ 2) • k)
      0 := by
    refine christoffel_line hh hρ hL hpos _ _ _ _ ?_
    have h1 := hasDerivAt_line_apply
      ((hρ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) a b
    have h2 := hasDerivAt_line (hρ.differentiableAt (by simp)) a
    have h3 := (h1.div h2 (by simpa using hpos.ne')).smul_const k
    have h4 := (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)).prodMk h3
    convert h4 using 1
    · funext t
      simp [sph]
    · congr 2
      have := hpos.ne'
      simp only [zero_smul, add_zero]
      field_simp
  rw [curvature_eq_of (contDiffAt_warped hh hρ) hi' hA hB]
  have := hpos.ne'
  simp only [hf, hess]
  ext <;> simp [sph] <;> field_simp <;> ring

theorem curv_sphere_plane {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x) (i j e : ℝ × ℝ) :
    (curvature (warpedCoord h ρ) (x, 0) (0, i) (0, j) (e, 0)).1 =
      (-(4 * ρ x * (i.1 * j.1 + i.2 * j.2))) •
        (fderiv ℝ (grad h ρ) x e + christoffel h x e (grad h ρ x)) := by
  have hi := hL.self_of_nhds.isInvertible
  have hf := (christoffel_ev hh hρ hL hpos).self_of_nhds
  have hi' := warped_nondeg (z := (x, 0)) (ρ := ρ) hL.self_of_nhds hpos.ne'
  have hA : HasDerivAt
      (fun t : ℝ ↦ christoffel (warpedCoord h ρ) ((x, 0) + t • (e, 0)) (0, i) (0, j))
      ((-(4 * (i.1 * j.1 + i.2 * j.2))) •
        (ρ x • fderiv ℝ (grad h ρ) x e + fderiv ℝ ρ x e • grad h ρ x), 0) 0 := by
    refine christoffel_line hh hρ hL hpos _ _ _ _ ?_
    have h1 := hasDerivAt_line ((contDiffAt_grad hh hρ hi).differentiableAt (by simp)) e
    have h2 := hasDerivAt_line (hρ.differentiableAt (by simp)) e
    have h3 := (h2.smul h1).const_smul (-(4 * (i.1 * j.1 + i.2 * j.2)))
    have h4 := h3.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))
    convert h4 using 1
    · funext t
      simp only [sph, map_zero, Pi.smul_apply, Pi.smul_apply', Prod.mk.injEq]
      constructor
      · norm_num
        module
      · simp
    · simp
  have hsym : ∀ u v, christoffel h x u v = christoffel h x v u :=
    christoffel_symm (hh.differentiableAt (by simp)) (hL.mono fun y hy ↦ hy.symm)
  have hz : ∀ u, christoffel h x 0 u = 0 := fun u ↦ by rw [hsym, map_zero]
  have hB : HasDerivAt
      (fun t : ℝ ↦ christoffel (warpedCoord h ρ) ((x, 0) + t • (0, i)) (0, j) (e, 0)) 0 0 := by
    refine christoffel_line hh hρ hL hpos _ _ _ _ ?_
    simpa [sph, hz] using hasDerivAt_const (0 : ℝ) ((0 : ℝ × ℝ), (fderiv ℝ ρ x e / ρ x) • j)
  rw [curvature_eq_of (contDiffAt_warped hh hρ) hi' hA hB]
  have := hpos.ne'
  have hs : ∀ c : ℝ, christoffel h x (0 - c • grad h ρ x) e =
      -(c • christoffel h x e (grad h ρ x)) := fun c ↦ by
    rw [hsym, zero_sub, map_neg, map_smul]
  simp only [hf, map_zero, hz, hs, Prod.fst_add, Prod.fst_sub, sph_zero]
  ext <;> simp <;> field_simp <;> ring

theorem curv_sphere_sphere {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x) (i j k : ℝ × ℝ) :
    (curvature (warpedCoord h ρ) (x, 0) (0, i) (0, j) (0, k)).2 =
      (4 * (1 - planarGradSq h ρ x)) •
        ((i.1 * j.1 + i.2 * j.2) • k - (j.1 * k.1 + j.2 * k.2) • i) := by
  have hi := hL.self_of_nhds.isInvertible
  have hf := (christoffel_ev hh hρ hL hpos).self_of_nhds
  have hi' := warped_nondeg (z := (x, 0)) (ρ := ρ) hL.self_of_nhds hpos.ne'
  have key : ∀ k i j : ℝ × ℝ, HasDerivAt
      (fun t : ℝ ↦ christoffel (warpedCoord h ρ) ((x, 0) + t • (0, k)) (0, i) (0, j))
      (0, (-2 : ℝ) • ((k.1 * i.1 + k.2 * i.2) • j + (k.1 * j.1 + k.2 * j.2) • i
      - (i.1 * j.1 + i.2 * j.2) • k)) 0 := by
    intro k i j
    refine christoffel_line hh hρ hL hpos _ _ _ _ ?_
    have h1 := (((hasDerivAt_s k).const_mul (ρ x)).mul_const
      (i.1 * j.1 + i.2 * j.2)).smul_const (-grad h ρ x)
    have h4 := h1.prodMk (hasDerivAt_sph k i j)
    convert h4 using 1
    · funext t
      simp
    · simp
  rw [curvature_eq_of (contDiffAt_warped hh hρ) hi' (key k i j) (key i j k)]
  have := hpos.ne'
  simp only [hf]
  have hg : fderiv ℝ ρ x (grad h ρ x) = planarGradSq h ρ x := rfl
  simp only [sph, map_zero, map_smul, zero_sub, map_neg, hg, Prod.snd_add, Prod.snd_sub]
  ext <;> simp <;> field_simp <;> ring

end

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E}

theorem curvature_eq' (hG : ContDiffAt ℝ ∞ G x) (hi : (G x).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) (u v w : E) :
    curvature G x v w u = fderiv ℝ (fun y ↦ christoffel G y v w) x u -
      fderiv ℝ (fun y ↦ christoffel G y u w) x v + christoffel G x u (christoffel G x v w)
      - christoffel G x v (christoffel G x u w) := by
  have hd := fun u v w ↦ hasDerivAt_line
    ((contDiffAt_christoffel_apply hG hi v w).differentiableAt (by simp)) u
  have hsy := christoffel_symm (hG.differentiableAt (by simp)) hs
  have hG1 : ContDiffAt ℝ 1 G x := hG.of_le (by simp)
  have hev : (fun y ↦ christoffel G y w u) =ᶠ[𝓝 x] (fun y ↦ christoffel G y u w) := by
    filter_upwards [hG1.eventually (by simp), hs.eventually_nhds] with y hy hy'
    exact christoffel_symm (hy.differentiableAt (by simp)) hy' _ _
  rw [curvature_eq_of hG hi (hd u v w) (hd v w u), hev.fderiv_eq,
    hsy (christoffel G x v w) u, hsy w u]

/-- The curvature is antisymmetric in its first two arguments. -/
theorem curvature_antisymm (hG : ContDiffAt ℝ ∞ G x) (hi : (G x).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) (u v w : E) :
    curvature G x v w u = -curvature G x u w v := by
  rw [curvature_eq' hG hi hs, curvature_eq' hG hi hs]
  abel

/-- Second derivatives of the metric in terms of the connection. -/
theorem snd_deriv_metric (hG : ContDiffAt ℝ ∞ G x) (hi : ∀ᶠ y in 𝓝 x, (G y).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) (u v w z : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ G y w z)) x v u =
      (G x (christoffel G x v (christoffel G x u w)) z +
        G x (christoffel G x v z) (christoffel G x u w) +
        G x (fderiv ℝ (fun y ↦ christoffel G y u w) x v) z) +
      (G x (christoffel G x v (christoffel G x u z)) w +
        G x (christoffel G x v w) (christoffel G x u z) +
        G x (fderiv ℝ (fun y ↦ christoffel G y u z) x v) w) := by
  have hi0 := hi.self_of_nhds
  have hF : ContDiffAt ℝ ∞ (fun y ↦ G y w z) x :=
    (hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h1 := hasDerivAt_line_apply
    ((hF.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) v u
  have h2 : ∀ w z : E, HasDerivAt (fun t : ℝ ↦ G (x + t • v) (christoffel G (x + t • v) u w) z)
      (fderiv ℝ G x v (christoffel G x u w) z +
        G x (fderiv ℝ (fun y ↦ christoffel G y u w) x v) z) 0 := by
    intro w z
    have := ((hasDerivAt_line (hG.differentiableAt (by simp)) v).clm_apply
      (hasDerivAt_line ((contDiffAt_christoffel_apply hG hi0 u w).differentiableAt (by simp))
        v)).clm_apply (hasDerivAt_const (0 : ℝ) z)
    simpa using this
  have hG1 : ContDiffAt ℝ 1 G x := hG.of_le (by simp)
  have hev : ∀ᶠ y in 𝓝 x, fderiv ℝ (fun y ↦ G y w z) y u =
      G y (christoffel G y u w) z + G y (christoffel G y u z) w := by
    filter_upwards [hG1.eventually (by simp), hs.eventually_nhds, hi] with y hy hy' hy''
    have hd := hy.differentiableAt (by simp)
    rw [← compat hd hy'' hy' u w z]
    exact (hasDerivAt_line (f := fun y ↦ G y w z)
      ((hd.clm_apply (differentiableAt_const w)).clm_apply (differentiableAt_const z)) u).unique
      (hasDerivAt_line_apply₂ hd u w z)
  have hl : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    have : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    simpa [ContinuousAt] using this
  rw [h1.unique (((h2 w z).add (h2 z w)).congr_of_eventuallyEq (hl.eventually hev)),
    compat (hG.differentiableAt (by simp)) hi0 hs, compat (hG.differentiableAt (by simp)) hi0 hs]

/-- The curvature operator `R(u, v)` is skew-adjoint. -/
theorem curvature_skew (hG : ContDiffAt ℝ ∞ G x) (hi : ∀ᶠ y in 𝓝 x, (G y).IsInvertible)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) (u v w z : E) :
    G x (curvature G x v w u) z = -G x (curvature G x v z u) w := by
  have hF : ContDiffAt ℝ ∞ (fun y ↦ G y w z) x :=
    (hG.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have h0 := (hF.isSymmSndFDerivAt (by simp)).eq u v
  rw [snd_deriv_metric hG hi hs, snd_deriv_metric hG hi hs] at h0
  rw [curvature_eq' hG hi.self_of_nhds hs, curvature_eq' hG hi.self_of_nhds hs]
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply]
  have hsx := hs.self_of_nhds
  linarith [hsx (christoffel G x v z) (christoffel G x u w),
    hsx (christoffel G x v w) (christoffel G x u z)]
end General

theorem expand_two (v : ℝ × ℝ) : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by
  ext <;> simp

theorem curvature_two {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hh : ContDiffAt ℝ ∞ h x) (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (u v w : ℝ × ℝ) :
    curvature h x v w u = (u.1 * v.2 - u.2 * v.1) •
      (w.1 • curvature h x (0, 1) (1, 0) (1, 0) + w.2 • curvature h x (0, 1) (0, 1) (1, 0)) := by
  have hi : ∀ᶠ y in 𝓝 x, (h y).IsInvertible := hL.mono fun y hy ↦ hy.isInvertible
  have hs : ∀ᶠ y in 𝓝 x, ∀ u v, h y u v = h y v u := hL.mono fun y hy ↦ hy.symm
  have anti := curvature_antisymm hh hi.self_of_nhds hs
  have diag : ∀ e w, curvature h x e w e = 0 := fun e w ↦ self_eq_neg.mp (anti e e w)
  have step1 : curvature h x v w u =
      (u.1 * v.2 - u.2 * v.1) • curvature h x (0, 1) w (1, 0) := by
    have e1 : ∀ e : ℝ × ℝ, curvature h x v w e = -(v.1 • curvature h x e w (1, 0) +
        v.2 • curvature h x e w (0, 1)) := fun e ↦ by
      rw [anti, ← map_smul, ← map_smul, ← map_add, ← expand_two v]
    conv_lhs => rw [expand_two u, map_add, map_smul, map_smul, e1, e1, diag, diag,
      anti (0, 1) (1, 0) w]
    module
  rw [step1]
  congr 1
  refine (sub_eq_zero.mp (hL.self_of_nhds.nondegenerate fun z ↦ ?_))
  have sk := curvature_skew hh hi hs (1, 0) (0, 1)
  rw [map_sub, map_add, map_smul, map_smul]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply]
  rw [sk w z, sk (1, 0) z, sk (0, 1) z]
  conv_lhs => rw [expand_two w, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  simp
  ring

/-- In two dimensions the Ricci tensor is a multiple of the metric. -/
theorem ricci_two {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {x : ℝ × ℝ}
    (hh : ContDiffAt ℝ ∞ h x) (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) :
    ∃ K : ℝ, ∀ a b, ricci h x a b = K * h x a b := by
  have hi : ∀ᶠ y in 𝓝 x, (h y).IsInvertible := hL.mono fun y hy ↦ hy.isInvertible
  have hs : ∀ᶠ y in 𝓝 x, ∀ u v, h y u v = h y v u := hL.mono fun y hy ↦ hy.symm
  have sk := curvature_skew hh hi hs (1, 0) (0, 1)
  have hx := hL.self_of_nhds
  have hsy := hx.symm (0, 1) (1, 0)
  have hexp : ∀ a b : ℝ × ℝ, h x a b = a.1 * b.1 * h x (1, 0) (1, 0) +
      (a.1 * b.2 + a.2 * b.1) * h x (1, 0) (0, 1) + a.2 * b.2 * h x (0, 1) (0, 1) := by
    intro a b
    conv_lhs => rw [expand_two a, expand_two b]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hsy]
    ring
  have hric : ∀ a b, ricci h x a b =
      a.2 * (b.1 * (curvature h x (0, 1) (1, 0) (1, 0)).1 +
        b.2 * (curvature h x (0, 1) (0, 1) (1, 0)).1) -
      a.1 * (b.1 * (curvature h x (0, 1) (1, 0) (1, 0)).2 +
        b.2 * (curvature h x (0, 1) (0, 1) (1, 0)).2) := by
    intro a b
    rw [ricci, trace_two]
    simp only [ContinuousLinearMap.coe_coe]
    rw [curvature_two hh hL (1, 0) a b, curvature_two hh hL (0, 1) a b]
    simp
    ring
  have s1 := sk (1, 0) (1, 0)
  have s2 := sk (0, 1) (0, 1)
  have s3 := sk (1, 0) (0, 1)
  rw [hexp] at s1 s2 s3
  rw [hexp (curvature h x (0, 1) (0, 1) (1, 0))] at s3
  generalize curvature h x (0, 1) (1, 0) (1, 0) = A at *
  generalize curvature h x (0, 1) (0, 1) (1, 0) = B at *
  have hD : h x (1, 0) (1, 0) * h x (0, 1) (0, 1) - h x (1, 0) (0, 1) ^ 2 ≠ 0 := by
    intro hD
    have n1 : ((h x (0, 1) (0, 1), -h x (1, 0) (0, 1)) : ℝ × ℝ) = 0 := hx.nondegenerate fun w ↦ by
      rw [hexp]; simp only; linear_combination w.1 * hD
    have n2 : ((-h x (1, 0) (0, 1), h x (1, 0) (1, 0)) : ℝ × ℝ) = 0 := hx.nondegenerate fun w ↦ by
      rw [hexp]; simp only; linear_combination w.2 * hD
    simp only [Prod.mk_eq_zero, neg_eq_zero] at n1 n2
    have : ((1, 0) : ℝ × ℝ) = 0 := hx.nondegenerate fun w ↦ by
      rw [hexp, n1.1, n1.2, n2.2]; ring
    simp at this
  generalize h x (1, 0) (1, 0) = E at *
  generalize h x (1, 0) (0, 1) = F at *
  generalize h x (0, 1) (0, 1) = G at *
  obtain ⟨p, q⟩ := A
  obtain ⟨r, s⟩ := B
  simp only at *
  have t1 : p * E + q * F = 0 := by linear_combination s1 / 2
  have t2 : r * F + s * G = 0 := by linear_combination s2 / 2
  have t3 : p * F + q * G + r * E + s * F = 0 := by linear_combination s3
  have t4 : p + s = 0 := by
    apply mul_right_cancel₀ hD
    linear_combination G * t1 + E * t2 - F * t3
  refine ⟨(r * E - p * F) / (E * G - F ^ 2), fun a b ↦ ?_⟩
  rw [hric, hexp]
  rw [div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination a.2 * b.1 * (E * G * t4 - E * t2) + a.2 * b.2 * (F * G * t4 - F * t2) -
    a.1 * b.1 * (E * t3 - E * F * t4 - F * t1) - a.1 * b.2 * (E * t2 - F ^ 2 * t4)

end WarpedAux

/-! ## The main statements -/

/-- Ricci tensor of the warped product at `y = 0`, directions tangent to the plane:
`Ric(a, b) = K h(a, b) - (2 / ρ) ∇_a ∇_b ρ` for some number `K` (the Gauss curvature of `h`). -/
theorem ricci_warpedCoord_plane {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x) :
    ∃ K : ℝ, ∀ a b : ℝ × ℝ, ricci (warpedCoord h ρ) (x, 0) (a, 0) (b, 0) =
      K * h x a b - 2 / ρ x * hess h ρ x a b := by
  obtain ⟨K, hK⟩ := WarpedAux.ricci_two hh hL
  refine ⟨K, fun a b ↦ ?_⟩
  rw [← hK, ricci, ricci, WarpedAux.trace_four, WarpedAux.trace_two]
  simp only [ContinuousLinearMap.coe_coe]
  rw [WarpedAux.curv_plane_plane hh hρ hL hpos, WarpedAux.curv_plane_plane hh hρ hL hpos,
    WarpedAux.curv_plane_sphere hh hρ hL hpos, WarpedAux.curv_plane_sphere hh hρ hL hpos]
  simp
  ring

/-- Ricci tensor of the warped product at `y = 0`, directions tangent to the sphere:
`Ric(a, b) = (1 - h⁻¹(dρ, dρ) - ρ □ρ) σ(a, b)`, where `□ρ = c₁ + c₂` is the trace of the Hessian; if
`∇∇ρ = c h` then `□ρ = 2 c`. -/
theorem ricci_warpedCoord_sphere {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x) {c : ℝ}
    (hc : ∀ a b, hess h ρ x a b = c * h x a b) (a b : ℝ × ℝ) :
    ricci (warpedCoord h ρ) (x, 0) (0, a) (0, b) =
      (1 - planarGradSq h ρ x - 2 * ρ x * c) * (4 * (a.1 * b.1 + a.2 * b.2)) := by
  have hg : ∀ e, fderiv ℝ (WarpedAux.grad h ρ) x e +
      christoffel h x e (WarpedAux.grad h ρ x) = c • e := fun e ↦ by
    refine sub_eq_zero.mp (hL.self_of_nhds.nondegenerate fun w ↦ ?_)
    rw [map_sub, _root_.sub_apply, WarpedAux.nabla_grad hh hρ hL, hc]
    simp
  rw [ricci, WarpedAux.trace_four]
  simp only [ContinuousLinearMap.coe_coe]
  rw [WarpedAux.curv_sphere_plane hh hρ hL hpos, WarpedAux.curv_sphere_plane hh hρ hL hpos,
    WarpedAux.curv_sphere_sphere hh hρ hL hpos, WarpedAux.curv_sphere_sphere hh hρ hL hpos, hg, hg]
  simp
  ring

theorem planarVacuum_of_ricci {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hρ : ContDiffAt ℝ ∞ ρ x)
    (hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (h y)) (hpos : 0 < ρ x)
    (hric : ∀ u v, ricci (warpedCoord h ρ) (x, 0) u v = 0) : PlanarVacuum h ρ x := by
  obtain ⟨K, hK⟩ := ricci_warpedCoord_plane hh hρ hL hpos
  have hc : ∀ a b, hess h ρ x a b = ρ x * K / 2 * h x a b := fun a b ↦ by
    have := hK a b
    rw [hric] at this
    field_simp at this
    linear_combination this / 2
  refine ⟨ρ x * K / 2, hc, ?_⟩
  have := ricci_warpedCoord_sphere hh hρ hL hpos hc (1, 0) (1, 0)
  rw [hric] at this
  linear_combination -this / 4

end Birkhoff
