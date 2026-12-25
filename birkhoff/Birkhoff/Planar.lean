import Birkhoff.Warped
/-! # The reduced vacuum equations on the plane: constancy of the mass and a null coordinate -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

/-- Smooth data `(h, ρ)` near `x₀` solving the reduced vacuum equations. -/
structure PlanarSolution (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ)
    (x₀ : ℝ × ℝ) : Prop where
  smooth_h : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ h x
  smooth_ρ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ ρ x
  lorentz : ∀ᶠ x in 𝓝 x₀, IsLorentzForm (h x)
  pos : ∀ᶠ x in 𝓝 x₀, 0 < ρ x
  vacuum : ∀ᶠ x in 𝓝 x₀, PlanarVacuum h ρ x

/-- The Hawking mass `(ρ/2) (1 - h⁻¹(dρ, dρ))` of `h + ρ² dΩ²`. -/
def planarMass (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  ρ x / 2 * (1 - planarGradSq h ρ x)

variable {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ} {x₀ : ℝ × ℝ}

namespace PlanarAux

/-- Product rule for `y ↦ G y (u y) (v y)`. -/
theorem hasFDerivAt_bilin {G : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {u v : ℝ × ℝ → ℝ × ℝ}
    {x : ℝ × ℝ} (hG : DifferentiableAt ℝ G x) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) (a : ℝ × ℝ) :
    fderiv ℝ (fun y ↦ G y (u y) (v y)) x a =
      fderiv ℝ G x a (u x) (v x) + G x (fderiv ℝ u x a) (v x) + G x (u x) (fderiv ℝ v x a) := by
  have h1 := (hG.hasFDerivAt.clm_apply hu.hasFDerivAt).clm_apply hv.hasFDerivAt
  rw [h1.fderiv]
  simp
  ring

/-- Product rule for `y ↦ φ y (v y)`. -/
theorem hasFDerivAt_lin {φ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {v : ℝ × ℝ → ℝ × ℝ}
    {x : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) (a : ℝ × ℝ) :
    fderiv ℝ (fun y ↦ φ y (v y)) x a = fderiv ℝ φ x a (v x) + φ x (fderiv ℝ v x a) := by
  have h1 := hφ.hasFDerivAt.clm_apply hv.hasFDerivAt
  rw [h1.fderiv]
  simp
  ring

theorem contDiffAt_inverse {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hi : (h x).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y ↦ (h y).inverse) x :=
  ContDiffAt.comp x (hi.contDiffAt_map_inverse) hh

theorem contDiffAt_grad {x : ℝ × ℝ} (hh : ContDiffAt ℝ ∞ h x) (hi : (h x).IsInvertible)
    (hρ : ContDiffAt ℝ ∞ ρ x) : ContDiffAt ℝ ∞ (fun y ↦ (h y).inverse (fderiv ℝ ρ y)) x :=
  (contDiffAt_inverse hh hi).clm_apply (hρ.fderiv_right (m := ∞) (by simp))

/-- `d (h⁻¹(dρ, dρ)) = 2 ∇∇ρ(·, grad ρ)`. -/
theorem fderiv_gradSq (hh : ContDiffAt ℝ ∞ h x₀) (hρ : ContDiffAt ℝ ∞ ρ x₀)
    (hL : ∀ᶠ y in 𝓝 x₀, IsLorentzForm (h y)) (a : ℝ × ℝ) :
    fderiv ℝ (planarGradSq h ρ) x₀ a =
      2 * hess h ρ x₀ a ((h x₀).inverse (fderiv ℝ ρ x₀)) := by
  have hi := hL.self_of_nhds.isInvertible
  have hs := hL.self_of_nhds.symm
  have dN := (contDiffAt_grad hh hi hρ).differentiableAt (by simp)
  have dh := hh.differentiableAt (n := ∞) (by simp)
  have dρ := (hρ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  set N : ℝ × ℝ → ℝ × ℝ := fun y ↦ (h y).inverse (fderiv ℝ ρ y) with hN
  have hNN : ∀ᶠ y in 𝓝 x₀, h y (N y) = fderiv ℝ ρ y := by
    filter_upwards [hL] with y hy
    exact apply_inverse hy.isInvertible _
  have e1 : planarGradSq h ρ =ᶠ[𝓝 x₀] fun y ↦ h y (N y) (N y) := by
    filter_upwards [hNN] with y hy
    rw [hy]; rfl
  have e2 : planarGradSq h ρ = fun y ↦ fderiv ℝ ρ y (N y) := rfl
  have f1 := hasFDerivAt_bilin dh dN dN a
  rw [← e1.fderiv_eq] at f1
  have f2 := hasFDerivAt_lin dρ dN a
  rw [← e2] at f2
  have hN0 := hNN.self_of_nhds
  have k := apply_christoffel hi a (N x₀) (N x₀)
  rw [koszul_apply, hs, hN0] at k
  rw [hs (fderiv ℝ N x₀ a), hN0] at f1
  simp only [hess]
  change _ = 2 * (fderiv ℝ (fderiv ℝ ρ) x₀ a (N x₀) - fderiv ℝ ρ x₀ (christoffel h x₀ a (N x₀)))
  rw [k]
  linarith

end PlanarAux

theorem PlanarSolution.eventually (H : PlanarSolution h ρ x₀) :
    ∀ᶠ x in 𝓝 x₀, PlanarSolution h ρ x := by
  filter_upwards [H.smooth_h.eventually_nhds, H.smooth_ρ.eventually_nhds, H.lorentz.eventually_nhds,
    H.pos.eventually_nhds, H.vacuum.eventually_nhds] with x h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- `∇_a ∇_b ρ = (m / ρ²) h_ab`. -/
theorem PlanarSolution.hess_eq (H : PlanarSolution h ρ x₀) (a b : ℝ × ℝ) :
    hess h ρ x₀ a b = planarMass h ρ x₀ / ρ x₀ ^ 2 * h x₀ a b := by
  obtain ⟨c, h1, h2⟩ := H.vacuum.self_of_nhds
  have hp := H.pos.self_of_nhds
  rw [h1, planarMass, h2]
  field_simp

/-- The derivative of the Hawking mass vanishes. -/
theorem PlanarAux.fderiv_mass (H : PlanarSolution h ρ x₀) :
    HasFDerivAt (planarMass h ρ) (0 : ℝ × ℝ →L[ℝ] ℝ) x₀ := by
  obtain ⟨c, h1, h2⟩ := H.vacuum.self_of_nhds
  have hp := H.pos.self_of_nhds
  have hh := H.smooth_h.self_of_nhds
  have hρ := H.smooth_ρ.self_of_nhds
  have hi := H.lorentz.self_of_nhds.isInvertible
  have dρ : DifferentiableAt ℝ ρ x₀ := hρ.differentiableAt (by simp)
  have dP : DifferentiableAt ℝ (planarGradSq h ρ) x₀ :=
    ((hρ.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_grad hh hi hρ)).differentiableAt (by simp)
  have key := (dρ.hasFDerivAt.const_mul (1 / 2)).mul (dP.hasFDerivAt.const_sub 1)
  have e0 : planarMass h ρ = (fun x ↦ 1 / 2 * ρ x) * fun x ↦ (1 - planarGradSq h ρ x) := by
    funext x; simp only [planarMass, Pi.mul_apply]; ring
  rw [e0]
  refine key.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun a ↦ ?_
  have e := fderiv_gradSq hh hρ H.lorentz a
  rw [h1, H.lorentz.self_of_nhds.symm, apply_inverse hi] at e
  simp only [add_apply, smul_apply,
    neg_apply, zero_apply, smul_eq_mul, e, h2]
  simp
  ring

/-- The Hawking mass is locally constant. -/
theorem PlanarSolution.mass_const (H : PlanarSolution h ρ x₀) :
    ∀ᶠ x in 𝓝 x₀, planarMass h ρ x = planarMass h ρ x₀ := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 H.eventually
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  refine Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₀ r).isPreconnected (𝕜 := ℝ)
    ?_ ?_ hx (Metric.mem_ball_self hr)
  · intro y hy
    exact (PlanarAux.fderiv_mass (hb y hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    exact (PlanarAux.fderiv_mass (hb y hy)).fderiv

/-- `dρ` cannot vanish on an open set. -/
theorem PlanarSolution.not_eventually_fderiv_eq_zero (H : PlanarSolution h ρ x₀) :
    ¬ ∀ᶠ x in 𝓝 x₀, fderiv ℝ ρ x = 0 := by
  intro h0
  obtain ⟨c, h1, h2⟩ := H.vacuum.self_of_nhds
  obtain ⟨v, hv, -⟩ := H.lorentz.self_of_nhds.exists_timelike
  have e0 : fderiv ℝ ρ =ᶠ[𝓝 x₀] fun _ ↦ 0 := h0
  have e1 := h1 v v
  have e2 : fderiv ℝ ρ x₀ = 0 := h0.self_of_nhds
  simp only [hess, e0.fderiv_eq, e2, fderiv_fun_const] at e1
  simp only [planarGradSq, e2] at h2
  have e3 : c = 0 := by
    have : c * h x₀ v v = 0 := by rw [← e1]; simp
    exact (mul_eq_zero.1 this).resolve_right hv.ne
  rw [e3] at h2
  simp at h2

namespace PlanarAux

theorem clm_apply_eq (φ : ℝ × ℝ →L[ℝ] ℝ) (u : ℝ × ℝ) : φ u = φ (1, 0) * u.1 + φ (0, 1) * u.2 := by
  have : u = u.1 • ((1, 0) : ℝ × ℝ) + u.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  conv_lhs => rw [this, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

/-- A covector on the plane vanishing at two independent vectors is zero. -/
theorem eq_zero_of_two {φ ν : ℝ × ℝ →L[ℝ] ℝ} {u v : ℝ × ℝ} (hu : u ≠ 0) (h1 : ν u = 0)
    (h2 : ν v ≠ 0) (h3 : φ u = 0) (h4 : φ v = 0) : φ = 0 := by
  rw [clm_apply_eq] at h1 h2 h3 h4
  set p := φ (1, 0)
  set q := φ (0, 1)
  set μ := ν (1, 0)
  set τ := ν (0, 1)
  have k : p * τ - q * μ = 0 := by
    have k1 : (p * τ - q * μ) * u.1 = 0 := by linear_combination τ * h3 - q * h1
    have k2 : (p * τ - q * μ) * u.2 = 0 := by linear_combination p * h1 - μ * h3
    by_contra hk
    exact hu (Prod.ext ((mul_eq_zero.1 k1).resolve_left hk) ((mul_eq_zero.1 k2).resolve_left hk))
  have hp : p = 0 := by
    have : p * (μ * v.1 + τ * v.2) = 0 := by linear_combination μ * h4 + v.2 * k
    exact (mul_eq_zero.1 this).resolve_right h2
  have hq : q = 0 := by
    have : q * (μ * v.1 + τ * v.2) = 0 := by linear_combination τ * h4 - v.1 * k
    exact (mul_eq_zero.1 this).resolve_right h2
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [clm_apply_eq φ w]
  change p * w.1 + q * w.2 = 0
  rw [hp, hq]; ring

/-- If `L` is null and `φ L = 1`, then `B = -|φ|² ω² + 2 ω φ` with `ω = B(L, ·)`. -/
theorem form_eq_of_null {B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hB : IsLorentzForm B)
    {φ : ℝ × ℝ →L[ℝ] ℝ} {L : ℝ × ℝ} (h0 : B L L = 0) (h1 : φ L = 1) (a b : ℝ × ℝ) :
    B a b = -(φ (B.inverse φ)) * (B L a * B L b) + (B L a * φ b + φ a * B L b) := by
  have hN := apply_inverse hB.isInvertible φ
  set N := B.inverse φ
  have hL : L ≠ 0 := by rintro rfl; simp at h1
  have hLN : B L N = 1 := by rw [hB.symm, hN, h1]
  have key : B a - ((-(φ N) * B L a) • B L + (B L a • φ + φ a • B L)) = 0 := by
    refine eq_zero_of_two (ν := B L) (u := L) (v := N) hL h0 (by rw [hLN]; exact one_ne_zero) ?_ ?_
    · simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul, h0, h1, hB.symm a L]
      ring
    · simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul, hLN, hB.symm a N, hN]
      ring
  have := congrArg (fun ψ : ℝ × ℝ →L[ℝ] ℝ ↦ ψ b) key
  simp only [sub_apply, add_apply,
        smul_apply, smul_eq_mul, zero_apply] at this
  linarith

/-- In the plane, a bilinear form is symmetric as soon as `F(L, ·) = F(·, L)` for some `L ≠ 0`. -/
theorem symm_of_one {F : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {L : ℝ × ℝ} (hL : L ≠ 0)
    (h : ∀ b, F L b = F b L) (a b : ℝ × ℝ) : F a b = F b a := by
  have e : ∀ a b : ℝ × ℝ, F a b = F (1, 0) (1, 0) * a.1 * b.1 + F (1, 0) (0, 1) * a.1 * b.2 +
      F (0, 1) (1, 0) * a.2 * b.1 + F (0, 1) (0, 1) * a.2 * b.2 := by
    intro a b
    have : a = a.1 • ((1, 0) : ℝ × ℝ) + a.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [clm_apply_eq (F (1, 0)) b, clm_apply_eq (F (0, 1)) b]; ring
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  rw [e L, e _ L] at h1 h2
  simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2
  have k : F (1, 0) (0, 1) = F (0, 1) (1, 0) := by
    by_contra hk
    have hk' := sub_ne_zero.2 hk
    refine hL (Prod.ext ?_ ?_)
    · refine (mul_eq_zero.1 (?_ : (F (1, 0) (0, 1) - F (0, 1) (1, 0)) * L.1 = 0)).resolve_left hk'
      linarith
    · refine (mul_eq_zero.1 (?_ : (F (1, 0) (0, 1) - F (0, 1) (1, 0)) * L.2 = 0)).resolve_left hk'
      linarith
  rw [e a b, e b a, k]; ring

/-- **Closedness** of `ω = h(L, ·)` for the null field `L` with `dρ(L) = 1`: `L` is geodesic. -/
theorem closed_of_null {L : ℝ × ℝ → ℝ × ℝ} {c : ℝ} (hh : ContDiffAt ℝ ∞ h x₀)
    (hρ : ContDiffAt ℝ ∞ ρ x₀) (hL : ∀ᶠ y in 𝓝 x₀, IsLorentzForm (h y))
    (dL : DifferentiableAt ℝ L x₀) (h0 : ∀ᶠ y in 𝓝 x₀, h y (L y) (L y) = 0)
    (h1 : ∀ᶠ y in 𝓝 x₀, fderiv ℝ ρ y (L y) = 1) (hc : ∀ a b, hess h ρ x₀ a b = c * h x₀ a b)
    (a b : ℝ × ℝ) :
    fderiv ℝ (fun y ↦ h y (L y)) x₀ a b = fderiv ℝ (fun y ↦ h y (L y)) x₀ b a := by
  have hi := hL.self_of_nhds.isInvertible
  have hs := hL.self_of_nhds.symm
  have dh := hh.differentiableAt (n := ∞) (by simp)
  have dρ := (hρ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have L0 : L x₀ ≠ 0 := by
    intro e; have := h1.self_of_nhds; rw [e] at this; simp at this
  have e0 : (fun y ↦ h y (L y) (L y)) =ᶠ[𝓝 x₀] fun _ ↦ 0 := h0
  have e1 : (fun y ↦ fderiv ℝ ρ y (L y)) =ᶠ[𝓝 x₀] fun _ ↦ 1 := h1
  -- derivatives of the two normalisations
  have d0 : ∀ b, fderiv ℝ h x₀ b (L x₀) (L x₀) + 2 * h x₀ (L x₀) (fderiv ℝ L x₀ b) = 0 := by
    intro b
    have := hasFDerivAt_bilin dh dL dL b
    rw [e0.fderiv_eq, fderiv_fun_const, hs (fderiv ℝ L x₀ b)] at this
    simp only [Pi.zero_apply, zero_apply] at this
    linarith
  have d1 : fderiv ℝ (fderiv ℝ ρ) x₀ (L x₀) (L x₀) + fderiv ℝ ρ x₀ (fderiv ℝ L x₀ (L x₀)) = 0 := by
    have := hasFDerivAt_lin dρ dL (L x₀)
    rw [e1.fderiv_eq, fderiv_fun_const] at this
    simpa using this.symm
  -- the acceleration of `L` vanishes
  set A : ℝ × ℝ := fderiv ℝ L x₀ (L x₀) + christoffel h x₀ (L x₀) (L x₀) with hA
  have k : ∀ w, h x₀ (christoffel h x₀ (L x₀) (L x₀)) w =
      fderiv ℝ h x₀ (L x₀) (L x₀) w - 1 / 2 * fderiv ℝ h x₀ w (L x₀) (L x₀) := by
    intro w; rw [apply_christoffel hi, koszul_apply]; ring
  have a1 : h x₀ (L x₀) A = 0 := by
    rw [hA, map_add, hs (L x₀) (christoffel h x₀ (L x₀) (L x₀)), k]
    linarith [d0 (L x₀)]
  have a2 : fderiv ℝ ρ x₀ A = 0 := by
    have := hc (L x₀) (L x₀)
    rw [h0.self_of_nhds, hess] at this
    rw [hA, map_add]; linarith
  have A0 : A = 0 := by
    refine hL.self_of_nhds.nondegenerate fun w ↦ ?_
    rw [form_eq_of_null hL.self_of_nhds h0.self_of_nhds h1.self_of_nhds A w, a1, a2]; ring
  have dω : ∀ a b, fderiv ℝ (fun y ↦ h y (L y)) x₀ a b =
      fderiv ℝ h x₀ a (L x₀) b + h x₀ (fderiv ℝ L x₀ a) b := by
    intro a b
    rw [(dh.hasFDerivAt.clm_apply dL.hasFDerivAt).fderiv]
    simp
    ring
  refine symm_of_one L0 (fun b ↦ ?_) a b
  rw [dω, dω, hs (fderiv ℝ L x₀ b)]
  have : h x₀ A b = 0 := by rw [A0]; simp
  rw [hA, map_add, add_apply, k] at this
  linarith [d0 b]

/-- Near a point where `φ ≠ 0` there is a smooth null field `L` with `φ(L) = 1`. -/
theorem exists_null_field {φ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} (hh : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ h x)
    (hφ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ φ x) (hL : ∀ᶠ y in 𝓝 x₀, IsLorentzForm (h y))
    (hd : φ x₀ ≠ 0) :
    ∃ L : ℝ × ℝ → ℝ × ℝ, ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ L x ∧ h x (L x) (L x) = 0 ∧
      φ x (L x) = 1 := by
  obtain ⟨T, hT, -⟩ := hL.self_of_nhds.exists_timelike
  let W : ℝ × ℝ → ℝ × ℝ := fun x ↦ (h x T (0, 1), -(h x T (1, 0)))
  let D : ℝ × ℝ → ℝ := fun x ↦ √(h x (W x) (W x) / -(h x T T))
  let ℓ : ℝ → ℝ × ℝ → ℝ × ℝ := fun σ x ↦ D x • T + σ • W x
  have hWT : ∀ x, h x T (W x) = 0 := by
    intro x; rw [clm_apply_eq (h x T)]; simp only [W]; ring
  have hW0 : ∀ x, h x T T < 0 → W x ≠ 0 := by
    intro x hx e
    have e1 : h x T (0, 1) = 0 := congrArg Prod.fst e
    have e2 : -(h x T (1, 0)) = 0 := congrArg Prod.snd e
    rw [clm_apply_eq (h x T), e1, neg_eq_zero.1 e2] at hx
    simp at hx
  have hq : ∀ x, IsLorentzForm (h x) → h x T T < 0 → 0 < h x (W x) (W x) / -(h x T T) :=
    fun x h1 h2 ↦ div_pos (h1.pos_of_orthogonal h2 (hWT x) (hW0 x h2)) (neg_pos.2 h2)
  have smW : ∀ x, ContDiffAt ℝ ∞ h x → ContDiffAt ℝ ∞ W x := by
    intro x hx
    have hx' : ContDiffAt ℝ ∞ (fun y ↦ h y T) x := hx.clm_apply contDiffAt_const
    exact (hx'.clm_apply contDiffAt_const).prodMk (hx'.clm_apply contDiffAt_const).neg
  have smℓ : ∀ σ x, ContDiffAt ℝ ∞ h x → IsLorentzForm (h x) → h x T T < 0 →
      ContDiffAt ℝ ∞ (ℓ σ) x := by
    intro σ x hx h1 h2
    have hx' : ContDiffAt ℝ ∞ (fun y ↦ h y T T) x :=
      (hx.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    have hD : ContDiffAt ℝ ∞ D x := by
      refine ContDiffAt.sqrt (ContDiffAt.div ((hx.clm_apply (smW x hx)).clm_apply (smW x hx))
        hx'.neg (by linarith)) (hq x h1 h2).ne'
    exact (hD.smul contDiffAt_const).add ((smW x hx).const_smul σ)
  have hT' : ∀ᶠ x in 𝓝 x₀, h x T T < 0 :=
    ((hh.self_of_nhds.clm_apply (contDiffAt_const (c := T))).clm_apply
      (contDiffAt_const (c := T))).continuousAt.eventually_lt continuousAt_const hT
  have null : ∀ σ x, σ * σ = 1 → IsLorentzForm (h x) → h x T T < 0 →
      h x (ℓ σ x) (ℓ σ x) = 0 := by
    intro σ x hσ h1 h2
    have hD : D x * D x = h x (W x) (W x) / -(h x T T) := Real.mul_self_sqrt (hq x h1 h2).le
    have hD' : D x * D x * h x T T + h x (W x) (W x) = 0 := by
      rw [hD]; field_simp [h2.ne]; ring
    simp only [ℓ, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hWT, h1.symm (W x) T]
    linear_combination hD' + h x (W x) (W x) * hσ
  have hDpos : 0 < D x₀ := Real.sqrt_pos.2 (hq x₀ hL.self_of_nhds hT)
  obtain ⟨σ, hσ, hne⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ φ x₀ (ℓ σ x₀) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have k1 := hcon 1 (by norm_num)
    have k2 := hcon (-1) (by norm_num)
    simp only [ℓ, map_add, map_smul, smul_eq_mul] at k1 k2
    refine hd (eq_zero_of_two (ν := h x₀ T) (u := W x₀) (v := T) (hW0 x₀ hT) (hWT x₀) hT.ne ?_ ?_)
    · linarith
    · have : D x₀ * φ x₀ T = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hDpos.ne'
  have hne' : ∀ᶠ x in 𝓝 x₀, φ x (ℓ σ x) ≠ 0 :=
    (hφ.self_of_nhds.clm_apply
      (smℓ σ x₀ hh.self_of_nhds hL.self_of_nhds hT)).continuousAt.eventually_ne hne
  refine ⟨fun x ↦ (φ x (ℓ σ x))⁻¹ • ℓ σ x, ?_⟩
  filter_upwards [hh, hφ, hL, hT', hne'] with x h1 h2 h3 h4 h5
  have sm := smℓ σ x h1 h3 h4
  refine ⟨((h2.clm_apply sm).inv h5).smul sm, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul, null σ x hσ h3 h4, mul_zero]
  · simp only [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ h5

end PlanarAux

/-- **Eddington-Finkelstein form.** Near a point where `dρ ≠ 0` there is a smooth function `v` with
`h = -(1 - 2m/ρ) dv² + 2 dv dρ`. -/
theorem PlanarSolution.exists_null_coordinate (H : PlanarSolution h ρ x₀)
    (hd : fderiv ℝ ρ x₀ ≠ 0) :
    ∃ v : ℝ × ℝ → ℝ, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ v x) ∧ ∀ᶠ x in 𝓝 x₀, ∀ a b : ℝ × ℝ,
      h x a b = -(1 - 2 * planarMass h ρ x₀ / ρ x) * (fderiv ℝ v x a * fderiv ℝ v x b)
        + (fderiv ℝ v x a * fderiv ℝ ρ x b + fderiv ℝ ρ x a * fderiv ℝ v x b) := by
  have hφ : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ (fderiv ℝ ρ) x :=
    H.smooth_ρ.mono fun x hx ↦ hx.fderiv_right (m := ∞) (by simp)
  obtain ⟨L, hL⟩ := PlanarAux.exists_null_field H.smooth_h hφ H.lorentz hd
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((H.eventually.and hL.eventually_nhds).and H.mass_const)
  have smω : ∀ x ∈ Metric.ball x₀ r, ContDiffAt ℝ ∞ (fun y ↦ h y (L y)) x := fun x hx ↦
    (hb x hx).1.1.smooth_h.self_of_nhds.clm_apply (hb x hx).1.2.self_of_nhds.1
  have dω : DifferentiableOn ℝ (fun y ↦ h y (L y)) (Metric.ball x₀ r) :=
    fun x hx ↦ ((smω x hx).differentiableAt (by simp)).differentiableWithinAt
  obtain ⟨v, hv⟩ := (convex_ball x₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball dω (by
      intro x hx a b
      obtain ⟨⟨Hx, hLx⟩, -⟩ := hb x hx
      obtain ⟨c, hc, -⟩ := Hx.vacuum.self_of_nhds
      exact PlanarAux.closed_of_null Hx.smooth_h.self_of_nhds Hx.smooth_ρ.self_of_nhds Hx.lorentz
        (hLx.self_of_nhds.1.differentiableAt (by simp)) (hLx.mono fun _ h ↦ h.2.1)
        (hLx.mono fun _ h ↦ h.2.2) hc a b)
  have hv' : ∀ x ∈ Metric.ball x₀ r, fderiv ℝ v x = h x (L x) := fun x hx ↦ (hv x hx).fderiv
  have smv : ContDiffOn ℝ ∞ v (Metric.ball x₀ r) := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt, ?_⟩
    exact ContDiffOn.congr (fun x hx ↦ (smω x hx).contDiffWithinAt) hv'
  have hball := Metric.ball_mem_nhds x₀ hr
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [hball] with x hx
    exact smv.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  · filter_upwards [hball] with x hx a b
    obtain ⟨⟨Hx, hLx⟩, hm⟩ := hb x hx
    have hp := Hx.pos.self_of_nhds
    have hf : 1 - 2 * planarMass h ρ x₀ / ρ x = fderiv ℝ ρ x ((h x).inverse (fderiv ℝ ρ x)) := by
      rw [← hm, planarMass]
      change _ = planarGradSq h ρ x
      field_simp
      ring
    rw [hv' x hx, hf]
    exact PlanarAux.form_eq_of_null Hx.lorentz.self_of_nhds hLx.self_of_nhds.2.1
      hLx.self_of_nhds.2.2 a b

end Birkhoff
