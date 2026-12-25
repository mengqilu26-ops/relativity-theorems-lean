import Birkhoff.Main
/-! # Check of the coordinate formulas on the Schwarzschild metric

For every real `m` and every `r > 0`, `r ≠ 2m`, the coordinate formulas give the textbook values on `-(1-2m/r) dt² + (1-2m/r)⁻¹ dr² + r² dΩ²`: the plane part is Lorentzian,
`∇∇r = (m/r²) h`, `h⁻¹(dr,dr) = 1 - 2m/r`, the two-dimensional formula `planarMass` for the
Hawking mass gives `m`, and the coordinate Ricci tensor, computed at the origin of a stereographic chart on
the sphere, vanishes in the plane-plane and sphere-sphere directions (the mixed directions are not covered
here, and `LorentzMetric.hawkingMass` itself is not evaluated).
Nothing in the proof of Birkhoff's theorem depends on this file. -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

namespace SchwarzschildCheck

variable {m : ℝ}

/-- The plane part of the Schwarzschild metric is Lorentzian. -/
theorem schw_lorentz (x : ℝ × ℝ) (hf : 1 - 2*m/x.2 ≠ 0) : IsLorentzForm (schwarzschildPlane m x) := by
  set f := 1 - 2*m/x.2 with hfd
  have hk : schwarzschildPlane m x = planarForm (-f) 0 f⁻¹ := rfl
  rw [hk]
  refine ⟨fun v w => by simp only [planarForm_apply]; ring, ?_⟩
  rcases lt_or_gt_of_ne hf with h | h
  · refine ⟨(0,1), by rw [planarForm_apply]; simpa using h, ?_⟩
    rintro ⟨a, b⟩ hh h0
    rw [planarForm_apply] at hh ⊢
    have : b = 0 := by simpa [hf] using hh
    subst this
    have ha : a ≠ 0 := by rintro rfl; exact h0 rfl
    have : 0 < a*a := mul_self_pos.2 ha
    simp; nlinarith
  · refine ⟨(1,0), by rw [planarForm_apply]; simpa using h, ?_⟩
    rintro ⟨a, b⟩ hh h0
    rw [planarForm_apply] at hh ⊢
    have : a = 0 := by simpa [hf] using hh
    subst this
    have ha : b ≠ 0 := by rintro rfl; exact h0 rfl
    have : 0 < f⁻¹ * (b*b) := mul_pos (inv_pos.2 h) (mul_self_pos.2 ha)
    simpa using this

/-- The points with `r ≠ 0` and `r ≠ 2m`. -/
def Dom (m : ℝ) (x : ℝ × ℝ) : Prop := x.2 ≠ 0 ∧ x.2 - 2*m ≠ 0

theorem Dom.f {x : ℝ × ℝ} (h : Dom m x) : 1 - 2*m/x.2 ≠ 0 := by
  have := h.1; have := h.2
  rw [show 1 - 2*m/x.2 = (x.2 - 2*m)/x.2 by field_simp]
  exact div_ne_zero h.2 h.1

theorem Dom.ev {x : ℝ × ℝ} (h : Dom m x) : ∀ᶠ y in 𝓝 x, Dom m y :=
  (continuousAt_snd.eventually_ne h.1).and ((continuousAt_snd.sub continuousAt_const).eventually_ne h.2)

theorem smooth {x : ℝ × ℝ} (h : Dom m x) : ContDiffAt ℝ ∞ (schwarzschildPlane m) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => 1 - 2*m/x.2) x :=
    contDiffAt_const.sub (contDiffAt_const.div contDiffAt_snd h.1)
  unfold schwarzschildPlane planarForm
  exact ((WarpedAux.contDiffAt_smul_const h1.neg _).add contDiffAt_const).add
    (WarpedAux.contDiffAt_smul_const (h1.inv h.f) _)

theorem dG {x : ℝ × ℝ} (h : Dom m x) (u v w : ℝ × ℝ) :
    fderiv ℝ (schwarzschildPlane m) x u v w =
      u.2 * (-(2*m/x.2^2) * (v.1*w.1) - 2*m/(x.2-2*m)^2 * (v.2*w.2)) := by
  have h1 := WarpedAux.hasDerivAt_line_apply₂ ((smooth h).differentiableAt (by simp)) u v w
  refine h1.unique ?_
  have h0 : HasDerivAt (fun t : ℝ => x.2 + t * u.2) u.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const u.2).const_add x.2
  have hf : HasDerivAt (fun t : ℝ => 1 - 2*m/(x.2 + t * u.2)) (2*m*u.2/x.2^2) 0 := by
    have := ((hasDerivAt_const (0:ℝ) (2*m)).div h0 (by simpa using h.1)).const_sub 1
    convert this using 1; simp; ring
  have := (hf.neg.mul_const (v.1*w.1)).add ((hf.inv (by simpa using h.f)).mul_const (v.2*w.2))
  convert this using 1
  · funext t; simp [schwarzschildPlane, planarForm_apply]
  · have := h.1; have := h.2
    have e : 1 - 2*m/x.2 = (x.2 - 2*m)/x.2 := by field_simp
    simp only [zero_mul, add_zero, e]
    field_simp
    ring

theorem Gam {x : ℝ × ℝ} (h : Dom m x) (u v : ℝ × ℝ) :
    christoffel (schwarzschildPlane m) x u v =
      (m/(x.2*(x.2-2*m)) * (u.1*v.2+u.2*v.1),
        m*(x.2-2*m)/x.2^3 * (u.1*v.1) - m/(x.2*(x.2-2*m)) * (u.2*v.2)) := by
  refine christoffel_eq_of (schw_lorentz x h.f).isInvertible fun w => ?_
  rw [koszul_apply, dG h, dG h, dG h]
  simp only [schwarzschildPlane, planarForm_apply]
  have := h.1; have := h.2
  have e : 1 - 2*m/x.2 = (x.2 - 2*m)/x.2 := by field_simp
  rw [e]
  field_simp
  ring

/-- `∇∇r = (m/r²) h`. -/
theorem hess_schw {x : ℝ × ℝ} (h : Dom m x) (a b : ℝ × ℝ) :
    hess (schwarzschildPlane m) Prod.snd x a b = m / x.2^2 * schwarzschildPlane m x a b := by
  have h1 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext y; exact fderiv_snd
  have := h.1; have := h.2
  have e : 1 - 2*m/x.2 = (x.2 - 2*m)/x.2 := by field_simp
  rw [hess, h1, Gam h]
  simp only [schwarzschildPlane, planarForm_apply, e, fderiv_fun_const]
  simp
  field_simp
  ring

/-- `|dr|² = 1 - 2m/r` -/
theorem grad_schw {x : ℝ × ℝ} (h : Dom m x) :
    planarGradSq (schwarzschildPlane m) Prod.snd x = 1 - 2*m/x.2 := by
  have h2 : (schwarzschildPlane m x).inverse (ContinuousLinearMap.snd ℝ ℝ ℝ) = (0, 1-2*m/x.2) := by
    have : ContinuousLinearMap.snd ℝ ℝ ℝ = schwarzschildPlane m x (0, 1-2*m/x.2) := by
      ext <;> simp [schwarzschildPlane, planarForm_apply, h.f]
    rw [this, inverse_apply (schw_lorentz x h.f).isInvertible]
  rw [planarGradSq, fderiv_snd, h2]; rfl

/-- Hawking mass of Schwarzschild is `m` -/
theorem mass_schw {x : ℝ × ℝ} (h : Dom m x) : planarMass (schwarzschildPlane m) Prod.snd x = m := by
  have := h.1
  rw [planarMass, grad_schw h]; field_simp; ring

theorem ricci_plane {x : ℝ × ℝ} (h : Dom m x) (a b : ℝ × ℝ) :
    ricci (schwarzschildPlane m) x a b = 2*m/x.2^3 * schwarzschildPlane m x a b := by
  have hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (schwarzschildPlane m y) := h.ev.mono fun y hy => schw_lorentz y hy.f
  obtain ⟨K, hK⟩ := WarpedAux.ricci_two (smooth h) hL
  suffices K = 2*m/x.2^3 by rw [hK, this]
  have h11 := hK (1,0) (1,0)
  rw [ricci, WarpedAux.trace_two] at h11
  simp only [ContinuousLinearMap.coe_coe] at h11
  have hi := (schw_lorentz x h.f).isInvertible
  -- R(e1,e1)e1 = 0
  have r1 : curvature (schwarzschildPlane m) x (1,0) (1,0) (1,0) = 0 := by
    have hs : ∀ᶠ y in 𝓝 x, ∀ u v, schwarzschildPlane m y u v = schwarzschildPlane m y v u := hL.mono fun y hy => hy.symm
    exact self_eq_neg.mp (WarpedAux.curvature_antisymm (smooth h) hi hs (1,0) (1,0) (1,0))
  -- R(e2,e1)e1
  have hev : ∀ᶠ t : ℝ in 𝓝 0, Dom m (x + t • ((0,1):ℝ×ℝ)) := by
    have : Filter.Tendsto (fun t : ℝ => x + t • ((0,1):ℝ×ℝ)) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • ((0,1):ℝ×ℝ)) := by fun_prop
      simpa using hc.tendsto 0
    exact this.eventually h.ev
  have hA : HasDerivAt (fun t : ℝ => christoffel (schwarzschildPlane m) (x + t • ((0,1):ℝ×ℝ)) (1,0) (1,0))
      ((0, m/x.2^3 - 3*m*(x.2-2*m)/x.2^4) : ℝ×ℝ) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => x.2 + t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add x.2
    have h1 : HasDerivAt (fun t : ℝ => ((0, m*((x.2+t)-2*m)/(x.2+t)^3) : ℝ × ℝ)) ((0, m/x.2^3 - 3*m*(x.2-2*m)/x.2^4) : ℝ×ℝ) 0 := by
      refine (hasDerivAt_const _ _).prodMk ?_
      have := ((h0.sub_const (2*m)).const_mul m).div (h0.pow 3) (by simpa using h.1)
      convert this using 1
      have := h.1
      simp; field_simp
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    rw [Gam ht]; simp
  have hB : HasDerivAt (fun t : ℝ => christoffel (schwarzschildPlane m) (x + t • ((1,0):ℝ×ℝ)) (1,0) (0,1))
      (0 : ℝ×ℝ) 0 := by
    have : (fun t : ℝ => christoffel (schwarzschildPlane m) (x + t • ((1,0):ℝ×ℝ)) (1,0) (0,1)) =
        fun _ => christoffel (schwarzschildPlane m) x (1,0) (0,1) := by
      funext t
      have : Dom m (x + t • ((1,0):ℝ×ℝ)) := by simpa [Dom] using h
      rw [Gam this, Gam h]; simp
    rw [this]; exact hasDerivAt_const _ _
  rw [r1, WarpedAux.curvature_eq_of (smooth h) hi hA hB] at h11
  rw [Gam h, Gam h, Gam h, Gam h] at h11
  have := h.1; have := h.2
  have e : 1 - 2*m/x.2 = (x.2 - 2*m)/x.2 := by field_simp
  simp [schwarzschildPlane, planarForm_apply, e] at h11
  have h5 : x.2 - m*2 ≠ 0 := by rw [mul_comm]; exact h.2
  field_simp at h11
  have h3 : (x.2-2*m) * (K * x.2^3 - 2*m) = 0 := by linear_combination h11
  rw [eq_div_iff (by positivity)]
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 h.2
  · linarith

/-- The 4D coordinate Ricci tensor (Lean definition) of the Schwarzschild metric vanishes
in plane and in sphere directions, any real `m`, any `r > 0`, `r ≠ 2m`. -/
theorem ricci4_plane {x : ℝ × ℝ} (h : Dom m x) (hr : 0 < x.2) (a b : ℝ × ℝ) :
    ricci (warpedCoord (schwarzschildPlane m) Prod.snd) (x, 0) (a, 0) (b, 0) = 0 := by
  have hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (schwarzschildPlane m y) := h.ev.mono fun y hy => schw_lorentz y hy.f
  have hh := smooth h
  have hρ : ContDiffAt ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ) x := contDiffAt_snd
  have key : ricci (warpedCoord (schwarzschildPlane m) Prod.snd) (x, 0) (a, 0) (b, 0) =
      ricci (schwarzschildPlane m) x a b - 2 / x.2 * hess (schwarzschildPlane m) Prod.snd x a b := by
    rw [ricci, ricci, WarpedAux.trace_four, WarpedAux.trace_two]
    simp only [ContinuousLinearMap.coe_coe]
    rw [WarpedAux.curv_plane_plane hh hρ hL hr, WarpedAux.curv_plane_plane hh hρ hL hr,
      WarpedAux.curv_plane_sphere hh hρ hL hr, WarpedAux.curv_plane_sphere hh hρ hL hr]
    simp
    ring
  rw [key, ricci_plane h, hess_schw h]
  have := h.1
  field_simp
  ring

theorem ricci4_sphere {x : ℝ × ℝ} (h : Dom m x) (hr : 0 < x.2) (a b : ℝ × ℝ) :
    ricci (warpedCoord (schwarzschildPlane m) Prod.snd) (x, 0) (0, a) (0, b) = 0 := by
  have hL : ∀ᶠ y in 𝓝 x, IsLorentzForm (schwarzschildPlane m y) := h.ev.mono fun y hy => schw_lorentz y hy.f
  rw [ricci_warpedCoord_sphere (smooth h) contDiffAt_snd hL hr (hess_schw h), grad_schw h]
  have := h.1
  field_simp
  ring

end SchwarzschildCheck

end Birkhoff
