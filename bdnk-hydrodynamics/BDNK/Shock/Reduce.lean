import BDNK.Shock.Bridge
import BDNK.Shock.Algebra

/-! # From the stress tensor to the reduced planar system -/

open Filter Topology
noncomputable section
namespace BDNK.Shock
open BDNK

/-- A function that converges at `-∞` together with its derivative has derivative limit `0`. -/
private lemma deriv_limit_zero {f : ℝ → ℝ} {L l : ℝ} (hf : Differentiable ℝ f)
    (hL : Tendsto f atBot (𝓝 L)) (hl : Tendsto (deriv f) atBot (𝓝 l)) : l = 0 := by
  have hc : ∀ x : ℝ, ∃ c ∈ Set.Ioo (x - 1) x, deriv f c = f x - f (x - 1) := by
    intro x
    obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope f (show x - 1 < x by linarith)
      hf.continuous.continuousOn hf.differentiableOn
    exact ⟨c, hc, by rw [h]; ring⟩
  choose c hc h using hc
  have hcb : Tendsto c atBot atBot :=
    tendsto_atBot_mono (fun x => (hc x).2.le) tendsto_id
  have h1 : Tendsto (fun x => deriv f (c x)) atBot (𝓝 l) := hl.comp hcb
  have hs : Tendsto (fun x : ℝ => x - 1) atBot atBot :=
    tendsto_atBot_add_const_right _ (-1) tendsto_id
  have h2 : Tendsto (fun x => f x - f (x - 1)) atBot (𝓝 (L - L)) := hL.sub (hL.comp hs)
  simp_rw [h] at h1
  rw [sub_self] at h2
  exact tendsto_nhds_unique h1 h2

private lemma det_poly (e w : ℝ) :
    w * S5 e w * P1 e w - (1 + w) * S3 e w * P0 e w
      = 3 * (e * (4 - e)) * ((e + 8) * w - (1 - e)) := by
  unfold S5 P1 S3 P0; ring

/-- The two flux equations solved for the derivatives `L = ε'/(4ε)`, `d = v'`. -/
private lemma solve_flux {e N v S L d r1 r2 : ℝ} (he : 0 < e) (he1 : e < 1) (hS : 0 < S)
    (hS2 : S ^ 2 = 1 + v ^ 2)
    (h1 : N * (4 * v * S5 e (v ^ 2) / (e * (4 - e)) * L
      + 4 * P0 e (v ^ 2) / (3 * (e * (4 - e))) * d) = r1)
    (h2 : N * (4 * S * S3 e (v ^ 2) / (e * (4 - e)) * L
      + 4 * v * P1 e (v ^ 2) / (3 * (e * (4 - e)) * S) * d) = r2) :
    12 * N * ((e + 8) * v ^ 2 - (1 - e)) * L = v * P1 e (v ^ 2) * r1 - P0 e (v ^ 2) * S * r2 ∧
    4 * N * ((e + 8) * v ^ 2 - (1 - e)) * d
      = v * S * S5 e (v ^ 2) * r2 - (1 + v ^ 2) * S3 e (v ^ 2) * r1 := by
  have h4 : 4 - e ≠ 0 := by linarith
  have hn : e * (4 - e) ≠ 0 := mul_ne_zero he.ne' h4
  have hD := det_poly e (v ^ 2)
  have e1 : N * (4 * v * S5 e (v ^ 2) * L + 4 / 3 * P0 e (v ^ 2) * d) = e * (4 - e) * r1 := by
    rw [← h1]; field_simp
  have e2 : N * (4 * S ^ 2 * S3 e (v ^ 2) * L + 4 / 3 * v * P1 e (v ^ 2) * d)
      = e * (4 - e) * (S * r2) := by
    rw [← h2]; field_simp
  rw [hS2] at e2
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination (v * P1 e (v ^ 2)) * e1 - P0 e (v ^ 2) * e2 - 4 * N * L * hD
  · apply mul_left_cancel₀ hn
    linear_combination (v * S5 e (v ^ 2)) * e2 - (1 + v ^ 2) * S3 e (v ^ 2) * e1
      - 4 / 3 * N * d * hD

private lemma hh_sq_eq {v : ℝ} (hv : 0 ≤ v) : hh (v ^ 2) = v * √(1 + v ^ 2) := by
  unfold hh
  rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv]

private lemma Phi_eq {e q a v S : ℝ} (hS2 : S ^ 2 = 1 + v ^ 2) (hh' : hh (v ^ 2) = v * S) :
    v * (v * P1 e (v ^ 2) * (1 - a * (4 * v ^ 2 + 1) / 3)
      - P0 e (v ^ 2) * S * (q - 4 / 3 * a * v * S)) = Phi e q a (v ^ 2) := by
  unfold Phi
  rw [hh']
  unfold P0 P1
  linear_combination (4 / 3 * a * v ^ 2 * ((e + 2) * (e + 8) * v ^ 2 + (1 - e) * (4 - e))) * hS2

private lemma Gam_eq {e q a v S : ℝ} (hS2 : S ^ 2 = 1 + v ^ 2) (hh' : hh (v ^ 2) = v * S) :
    v * S * S5 e (v ^ 2) * (q - 4 / 3 * a * v * S)
      - (1 + v ^ 2) * S3 e (v ^ 2) * (1 - a * (4 * v ^ 2 + 1) / 3) = Gam e q a (v ^ 2) := by
  unfold Gam
  rw [hh']
  unfold S5 S3
  linear_combination (-(4 / 3 * a * v ^ 2 * (2 * (e + 8) * v ^ 2 + 5 * e + 4))) * hS2

private lemma shock_flux {e η₀ εm vm εp vp : ℝ} (he : 0 < e) (he1 : e < 1)
    (hs : IsShock (sharpFluid e η₀) εm vm εp vp) :
    εm * (4 * vm ^ 2 + 1) / 3 = εp * (4 * vp ^ 2 + 1) / 3 ∧
    4 / 3 * εm * vm * √(1 + vm ^ 2) = 4 / 3 * εp * vp * √(1 + vp ^ 2) := by
  have dc {c t : ℝ} : DifferentiableAt ℝ (fun _ : ℝ => c) t := differentiableAt_const _
  have h1 := hs.flux11
  have h2 := hs.flux01
  rw [planar_stress_one_one he he1 0 hs.εm_pos dc dc,
    planar_stress_one_one he he1 0 hs.εp_pos dc dc] at h1
  rw [planar_stress_zero_one he he1 0 hs.εm_pos dc dc,
    planar_stress_zero_one he he1 0 hs.εp_pos dc dc] at h2
  simp only [deriv_const, zero_div, mul_zero, add_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem IsShock.reduce {e η₀ εm vm εp vp : ℝ} (he : 0 < e) (he1 : e < 1)
    (hs : IsShock (sharpFluid e η₀) εm vm εp vp) (hv : 1 / 2 < vm ^ 2) :
    vp ^ 2 < 1 / 2 ∧ qOf (vp ^ 2) = qOf (vm ^ 2) := by
  obtain ⟨h1, h2⟩ := shock_flux he he1 hs
  have hp := hs.vp_pos
  have hm : 0 < vm := hp.trans hs.vp_lt
  have hεp := hs.εp_pos
  have hq : qOf (vp ^ 2) = qOf (vm ^ 2) := by
    unfold qOf
    rw [hh_sq_eq hp.le, hh_sq_eq hm.le, div_eq_div_iff (by positivity) (by positivity)]
    apply mul_left_cancel₀ hs.εm_pos.ne'
    apply mul_left_cancel₀ hεp.ne'
    linear_combination (12 * εp * vp * √(1 + vp ^ 2)) * h1
      - (3 * εp * (4 * vp ^ 2 + 1)) * h2
  refine ⟨?_, hq⟩
  by_contra hcon
  have hlt : vp ^ 2 < vm ^ 2 := by nlinarith [hs.vp_lt]
  exact absurd hq (qOf_strictAntiOn (Set.mem_Ici.2 (not_lt.1 hcon)) (Set.mem_Ici.2 hv.le) hlt).ne'

/-- The flux equations of a profile. -/
private lemma profile_eqs {e η₀ εm vm εp vp : ℝ} {ε v : ℝ → ℝ} (he : 0 < e) (he1 : e < 1)
    (hp : IsProfile (sharpFluid e η₀) εm vm εp vp ε v) : ∃ k1 k2 : ℝ, ∀ x,
    12 * (η₀ * ε x ^ (3 / 4 : ℝ)) * ((e + 8) * v x ^ 2 - (1 - e)) * (deriv ε x / (4 * ε x))
      = v x * P1 e (v x ^ 2) * (k1 - ε x * (4 * v x ^ 2 + 1) / 3)
        - P0 e (v x ^ 2) * √(1 + v x ^ 2) * (k2 - 4 / 3 * ε x * v x * √(1 + v x ^ 2)) ∧
    4 * (η₀ * ε x ^ (3 / 4 : ℝ)) * ((e + 8) * v x ^ 2 - (1 - e)) * deriv v x
      = v x * √(1 + v x ^ 2) * S5 e (v x ^ 2) * (k2 - 4 / 3 * ε x * v x * √(1 + v x ^ 2))
        - (1 + v x ^ 2) * S3 e (v x ^ 2) * (k1 - ε x * (4 * v x ^ 2 + 1) / 3) := by
  obtain ⟨k1, h1⟩ := hp.flux11
  obtain ⟨k2, h2⟩ := hp.flux01
  refine ⟨k1, k2, fun x => ?_⟩
  have dε : DifferentiableAt ℝ ε x := (hp.ε_C1.differentiable one_ne_zero) x
  have dv : DifferentiableAt ℝ v x := (hp.v_C1.differentiable one_ne_zero) x
  have e1 := h1 (fun _ => x)
  have e2 := h2 (fun _ => x)
  rw [planar_stress_one_one he he1 _ (hp.ε_pos x) dε dv] at e1
  rw [planar_stress_zero_one he he1 _ (hp.ε_pos x) dε dv] at e2
  exact solve_flux he he1 (Real.sqrt_pos.2 (by positivity)) (Real.sq_sqrt (by positivity))
    (by linarith) (by linarith)

private lemma ws_iff {e w : ℝ} (he : 0 < e) :
    (e + 8) * w - (1 - e) = (e + 8) * (w - ws e) := by
  have : (8 + e) ≠ 0 := by positivity
  unfold ws; field_simp; ring

/-- The flux constants are the ideal fluxes of the upstream state. -/
private lemma flux_const {e η₀ εm vm k1 k2 : ℝ} {ε v : ℝ → ℝ} (he : 0 < e) (he1 : e < 1)
    (hη : 0 < η₀) (hεm : 0 < εm) (hv : 1 / 2 < vm ^ 2)
    (dε : Differentiable ℝ ε) (dv : Differentiable ℝ v) (hpos : ∀ x, 0 < ε x)
    (hε : Tendsto ε atBot (𝓝 εm)) (hvb : Tendsto v atBot (𝓝 vm))
    (h : ∀ x,
    12 * (η₀ * ε x ^ (3 / 4 : ℝ)) * ((e + 8) * v x ^ 2 - (1 - e)) * (deriv ε x / (4 * ε x))
      = v x * P1 e (v x ^ 2) * (k1 - ε x * (4 * v x ^ 2 + 1) / 3)
        - P0 e (v x ^ 2) * √(1 + v x ^ 2) * (k2 - 4 / 3 * ε x * v x * √(1 + v x ^ 2)) ∧
    4 * (η₀ * ε x ^ (3 / 4 : ℝ)) * ((e + 8) * v x ^ 2 - (1 - e)) * deriv v x
      = v x * √(1 + v x ^ 2) * S5 e (v x ^ 2) * (k2 - 4 / 3 * ε x * v x * √(1 + v x ^ 2))
        - (1 + v x ^ 2) * S3 e (v x ^ 2) * (k1 - ε x * (4 * v x ^ 2 + 1) / 3)) :
    k1 = εm * (4 * vm ^ 2 + 1) / 3 ∧ k2 = 4 / 3 * εm * vm * √(1 + vm ^ 2) := by
  have hD : 0 < (e + 8) * vm ^ 2 - (1 - e) := by nlinarith
  have hpw : Tendsto (fun x => η₀ * ε x ^ (3 / 4 : ℝ)) atBot (𝓝 (η₀ * εm ^ (3 / 4 : ℝ))) :=
    (hε.rpow_const (Or.inl hεm.ne')).const_mul _
  have hN : 0 < η₀ * εm ^ (3 / 4 : ℝ) := mul_pos hη (Real.rpow_pos_of_pos hεm _)
  have hv2 : Tendsto (fun x => v x ^ 2) atBot (𝓝 (vm ^ 2)) := hvb.pow 2
  have hDt : Tendsto (fun x => (e + 8) * v x ^ 2 - (1 - e)) atBot
      (𝓝 ((e + 8) * vm ^ 2 - (1 - e))) := (hv2.const_mul _).sub_const _
  have hS : Tendsto (fun x => √(1 + v x ^ 2)) atBot (𝓝 √(1 + vm ^ 2)) :=
    (hv2.const_add 1).sqrt
  have hr1 : Tendsto (fun x => k1 - ε x * (4 * v x ^ 2 + 1) / 3) atBot
      (𝓝 (k1 - εm * (4 * vm ^ 2 + 1) / 3)) :=
    ((hε.mul ((hv2.const_mul 4).add_const 1)).div_const 3).const_sub k1
  have hr2 : Tendsto (fun x => k2 - 4 / 3 * ε x * v x * √(1 + v x ^ 2)) atBot
      (𝓝 (k2 - 4 / 3 * εm * vm * √(1 + vm ^ 2))) :=
    (((hε.const_mul (4 / 3)).mul hvb).mul hS).const_sub k2
  have hc {F : ℝ → ℝ} (hF : Continuous F) :
      Tendsto (fun x => F (v x ^ 2)) atBot (𝓝 (F (vm ^ 2))) := (hF.tendsto _).comp hv2
  have cP0 : Continuous (P0 e) := by unfold P0; fun_prop
  have cP1 : Continuous (P1 e) := by unfold P1; fun_prop
  have cS3 : Continuous (S3 e) := by unfold S3; fun_prop
  have cS5 : Continuous (S5 e) := by unfold S5; fun_prop
  have hA := ((hvb.mul (hc cP1)).mul hr1).sub (((hc cP0).mul hS).mul hr2)
  have hB := (((hvb.mul hS).mul (hc cS5)).mul hr2).sub
    (((hv2.const_add 1).mul (hc cS3)).mul hr1)
  have hDev : ∀ᶠ x in atBot, 0 < (e + 8) * v x ^ 2 - (1 - e) := hDt.eventually (lt_mem_nhds hD)
  have hdv := hB.div ((hpw.const_mul 4).mul hDt) (by positivity)
  have hdε := (hA.div ((hpw.const_mul 12).mul hDt) (by positivity)).mul (hε.const_mul 4)
  have hdv' : Tendsto (deriv v) atBot _ := hdv.congr' <| by
    filter_upwards [hDev] with x hx
    have hNx : 0 < η₀ * ε x ^ (3 / 4 : ℝ) := mul_pos hη (Real.rpow_pos_of_pos (hpos x) _)
    simp only [Pi.div_apply]
    rw [← (h x).2, mul_div_cancel_left₀ _ (by positivity)]
  have hdε' : Tendsto (deriv ε) atBot _ := hdε.congr' <| by
    filter_upwards [hDev] with x hx
    have hNx : 0 < η₀ * ε x ^ (3 / 4 : ℝ) := mul_pos hη (Real.rpow_pos_of_pos (hpos x) _)
    have := hpos x
    simp only [Pi.div_apply]
    rw [← (h x).1, mul_div_cancel_left₀ _ (by positivity)]
    field_simp
  have z1 := deriv_limit_zero dε hε hdε'
  have z2 := deriv_limit_zero dv hvb hdv'
  have hden4 : 4 * (η₀ * εm ^ (3 / 4 : ℝ)) * ((e + 8) * vm ^ 2 - (1 - e)) ≠ 0 := by positivity
  have hden12 : 12 * (η₀ * εm ^ (3 / 4 : ℝ)) * ((e + 8) * vm ^ 2 - (1 - e)) ≠ 0 := by positivity
  have y1 := (div_eq_zero_iff.1 ((mul_eq_zero.1 z1).resolve_right (by positivity))).resolve_right
    hden12
  have y2 := (div_eq_zero_iff.1 z2).resolve_right hden4
  have hS2 : √(1 + vm ^ 2) ^ 2 = 1 + vm ^ 2 := Real.sq_sqrt (by positivity)
  have hSp : 0 < √(1 + vm ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hdet := det_poly e (vm ^ 2)
  have hn : 0 < e * (4 - e) := mul_pos he (by linarith)
  have hfac : 3 * (e * (4 - e)) * ((e + 8) * vm ^ 2 - (1 - e)) ≠ 0 := by positivity
  have r1 : k1 - εm * (4 * vm ^ 2 + 1) / 3 = 0 := by
    apply (mul_eq_zero.1 _).resolve_left hfac
    linear_combination (vm * S5 e (vm ^ 2)) * y1 + P0 e (vm ^ 2) * y2
      - (k1 - εm * (4 * vm ^ 2 + 1) / 3) * hdet
  have r2 : k2 - 4 / 3 * εm * vm * √(1 + vm ^ 2) = 0 := by
    apply (mul_eq_zero.1 _).resolve_left (mul_ne_zero hfac hSp.ne')
    linear_combination ((1 + vm ^ 2) * S3 e (vm ^ 2)) * y1 + vm * P1 e (vm ^ 2) * y2
      - √(1 + vm ^ 2) * (k2 - 4 / 3 * εm * vm * √(1 + vm ^ 2)) * hdet
  exact ⟨by linarith, by linarith⟩

/-- As long as `v²` has stayed above `ws e`, the velocity is positive. -/
private lemma v_pos_of {v : ℝ → ℝ} {vm s x : ℝ} (hvm : 0 < vm) (hs : 0 < s) (hc : Continuous v)
    (hb : Tendsto v atBot (𝓝 vm)) (h : ∀ y ≤ x, s ≤ v y ^ 2) : 0 < v x := by
  by_contra hx
  obtain ⟨y, hy, hyx⟩ := ((hb.eventually (lt_mem_nhds hvm)).and (eventually_le_atBot x)).exists
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hyx hc.continuousOn ⟨not_lt.1 hx, hy.le⟩
  have := h z hz.2
  rw [hz0] at this
  norm_num at this
  linarith

theorem IsProfile.reduce {e η₀ εm vm εp vp : ℝ} {ε v : ℝ → ℝ} (he : 0 < e) (he1 : e < 1)
    (hη : 0 < η₀) (hs : IsShock (sharpFluid e η₀) εm vm εp vp) (hv : 1 / 2 < vm ^ 2)
    (hp : IsProfile (sharpFluid e η₀) εm vm εp vp ε v) :
    Prof e (vm ^ 2) (vp ^ 2) (fun x => ε x / (εm * (4 * vm ^ 2 + 1) / 3)) (fun x => v x ^ 2) := by
  have dε : Differentiable ℝ ε := hp.ε_C1.differentiable one_ne_zero
  have dv : Differentiable ℝ v := hp.v_C1.differentiable one_ne_zero
  have hεm := hs.εm_pos
  have hεp := hs.εp_pos
  have hvm : 0 < vm := hs.vp_pos.trans hs.vp_lt
  obtain ⟨k1, k2, h⟩ := profile_eqs he he1 hp
  obtain ⟨hk1, hk2⟩ := flux_const he he1 hη hεm hv dε dv hp.ε_pos hp.ε_bot hp.v_bot h
  have hws : 0 < ws e := ws_pos he he1
  have hK : 0 < εm * (4 * vm ^ 2 + 1) / 3 := by positivity
  have hq : k2 = εm * (4 * vm ^ 2 + 1) / 3 * qOf (vm ^ 2) := by
    rw [hk2]; unfold qOf; rw [hh_sq_eq hvm.le]; field_simp
  have hKp := (shock_flux he he1 hs).1
  rw [← hk1] at hK hq hKp ⊢
  -- the solved equations in the reduced variables
  have key : ∀ x, 0 < v x →
      12 * (η₀ * ε x ^ (3 / 4 : ℝ) / k1) * ((e + 8) * (v x ^ 2 - ws e)) * v x
          * (deriv ε x / (4 * ε x)) = Phi e (qOf (vm ^ 2)) (ε x / k1) (v x ^ 2) ∧
      4 * (η₀ * ε x ^ (3 / 4 : ℝ) / k1) * ((e + 8) * (v x ^ 2 - ws e)) * deriv v x
        = Gam e (qOf (vm ^ 2)) (ε x / k1) (v x ^ 2) := by
    intro x hx
    obtain ⟨g1, g2⟩ := h x
    have hS2 : √(1 + v x ^ 2) ^ 2 = 1 + v x ^ 2 := Real.sq_sqrt (by positivity)
    rw [← Phi_eq hS2 (hh_sq_eq hx.le), ← Gam_eq hS2 (hh_sq_eq hx.le), ← ws_iff he]
    rw [hq] at g1 g2
    constructor
    · apply mul_left_cancel₀ hK.ne'
      calc _ = v x * (12 * (η₀ * ε x ^ (3 / 4 : ℝ)) * ((e + 8) * v x ^ 2 - (1 - e))
              * (deriv ε x / (4 * ε x))) := by field_simp
        _ = _ := by rw [g1]; field_simp
    · apply mul_left_cancel₀ hK.ne'
      calc _ = 4 * (η₀ * ε x ^ (3 / 4 : ℝ)) * ((e + 8) * v x ^ 2 - (1 - e)) * deriv v x := by
            field_simp
        _ = _ := by rw [g2]; field_simp
  refine ⟨fun x => div_pos (hp.ε_pos x) hK, dε.div_const _, dv.pow 2, ?_, ?_, ?_, hp.v_bot.pow 2,
    ?_, hp.v_top.pow 2⟩
  · intro x hy hx
    have hvx : 0 < v x := v_pos_of hvm hws dv.continuous hp.v_bot hy
    obtain ⟨g1, g2⟩ := key x hvx
    have hεx := hp.ε_pos x
    have hN : 0 < η₀ * ε x ^ (3 / 4 : ℝ) := mul_pos hη (Real.rpow_pos_of_pos hεx _)
    have hM : 0 < η₀ * ε x ^ (3 / 4 : ℝ) / k1 := div_pos hN hK
    have hD : 0 < (e + 8) * (v x ^ 2 - ws e) :=
      mul_pos (by linarith) (sub_pos.2 hx)
    refine ⟨1 / (6 * v x * ((e + 8) * (v x ^ 2 - ws e)) * (η₀ * ε x ^ (3 / 4 : ℝ) / k1)),
      by positivity, ?_, ?_⟩
    · rw [deriv_div_const]
      rw [← g1]
      generalize η₀ * ε x ^ (3 / 4 : ℝ) / k1 = M at *
      generalize (e + 8) * (v x ^ 2 - ws e) = D at *
      field_simp
      ring
    · rw [deriv_fun_pow (dv x)]
      rw [← g2]
      generalize η₀ * ε x ^ (3 / 4 : ℝ) / k1 = M at *
      generalize (e + 8) * (v x ^ 2 - ws e) = D at *
      field_simp
      ring
  · intro x hy hx
    have hvx : 0 < v x := v_pos_of hvm hws dv.continuous hp.v_bot hy
    rw [← (key x hvx).2, hx]; ring
  · have : restA (vm ^ 2) = εm / k1 := by rw [hk1]; unfold restA; field_simp
    rw [this]; exact hp.ε_bot.div_const _
  · have : restA (vp ^ 2) = εp / k1 := by rw [hKp]; unfold restA; field_simp
    rw [this]; exact hp.ε_top.div_const _

end BDNK.Shock
