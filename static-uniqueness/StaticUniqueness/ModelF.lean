import StaticUniqueness.ModelE

/-!
# Asymptotics of the Schwarzschild metric and lapse in isotropic coordinates
-/

open Set Filter Bundle MeasureTheory Asymptotics
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem model_decay_inv {f : E3 → ℝ} (h : DecayD 0 f) {c : ℝ} (hc : 0 < c)
    (hb : ∀ᶠ x in decayL, c ≤ f x) : DecayD 0 (fun x => (f x)⁻¹) := by
  have hsm : ∀ᶠ x in decayL, ContDiffAt ℝ ∞ (fun x => (f x)⁻¹) x := by
    filter_upwards [h.smooth, hb] with x hx hx' using hx.inv (hc.trans_le hx').ne'
  have h0 : (fun x => (f x)⁻¹) =O[decayL] fun x => ‖x‖ ^ (0 : ℤ) := by
    refine IsBigO.of_bound c⁻¹ ?_
    filter_upwards [hb] with x hx
    have hx' := hc.trans_le hx
    rw [zpow_zero, norm_one, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hx'.le)]
    exact inv_anti₀ hc hx
  have e1 : ∀ i, ∀ᶠ x in decayL,
      pd univ i (fun x => (f x)⁻¹) x = -1 * ((f x)⁻¹ * (f x)⁻¹ * pd univ i f x) := fun i => by
    filter_upwards [h.smooth, hb] with x hx hx'
    have hne := (hc.trans_le hx').ne'
    rw [flat_pd_comp (g := fun t => t⁻¹) (decay_differentiableAt hx) (hasDerivAt_inv hne) i, sq,
      mul_inv]
    ring
  have h1 : ∀ i, pd univ i (fun x => (f x)⁻¹) =O[decayL] fun x => ‖x‖ ^ (0 - 1 : ℤ) := fun i => by
    refine IsBigO.congr' (((decay_pow_mul (decay_pow_mul h0 h0) (h.one i)).const_mul_left (-1)))
      ((e1 i).mono fun x hx => hx.symm) (Eventually.of_forall fun x => ?_)
    norm_num
  refine ⟨hsm, h0, h1, fun i j => ?_⟩
  have e2 : ∀ᶠ x in decayL, pd univ i (pd univ j (fun x => (f x)⁻¹)) x
      = -1 * ((pd univ i (fun x => (f x)⁻¹) x * (f x)⁻¹
          + (f x)⁻¹ * pd univ i (fun x => (f x)⁻¹) x) * pd univ j f x
        + (f x)⁻¹ * (f x)⁻¹ * pd univ i (pd univ j f) x) := by
    filter_upwards [decay_eventually_nhds (e1 j), h.smooth, hsm] with x hx hf hg
    have hg' := decay_differentiableAt hg
    have hf' := decay_differentiableAt (decay_pd_contDiffAt hf j)
    rw [decay_pd_congr hx, model_pd_const_mul (f := fun x => (f x)⁻¹ * (f x)⁻¹ * pd univ j f x) (-1)
      ((hg'.mul hg').mul hf'),
      decay_pd_mul (f := fun x => (f x)⁻¹ * (f x)⁻¹) (hg'.mul hg') hf', decay_pd_mul hg' hg']
  refine IsBigO.congr' ?_ (e2.mono fun x hx => hx.symm) EventuallyEq.rfl
  refine IsBigO.const_mul_left (IsBigO.add ?_ ?_) (-1)
  · exact decay_pow_mul (a := -1) (b := -1)
      ((decay_pow_mul (a := -1) (b := 0) (h1 i) h0).add (decay_pow_mul (a := 0) (b := -1) h0 (h1 i)))
      (h.one j)
  · exact decay_pow_mul (a := 0) (b := -2) (decay_pow_mul (a := 0) (b := 0) h0 h0) (h.two i j)

theorem model_decay_w (a : ℝ) : DecayD (-1) (fun x => a / ‖x‖) :=
  (DecayD.inv_norm.const_mul a).congr (Eventually.of_forall fun x => by rw [div_eq_mul_inv])

theorem model_decay_one_add {a : ℝ} (ha : 0 < a) : DecayD 0 (fun x => (1 + a / ‖x‖)⁻¹) := by
  refine model_decay_inv ((DecayD.const 1).add ((model_decay_w a).mono (by norm_num)))
    one_pos (Eventually.of_forall fun x => ?_)
  have : 0 ≤ a / ‖x‖ := by positivity
  linarith

/-- `V = 1 - 2a/|x| + O₂(|x|⁻²)` -/
theorem model_decay_F {a : ℝ} (ha : 0 < a) :
    DecayD (-2) (fun x => modelF a x - (1 - 2 * a / ‖x‖)) := by
  have h := ((((model_decay_w a).mul (model_decay_w a)).mul (model_decay_one_add ha))).const_mul 2
  refine (h.mono (by norm_num)).congr ?_
  refine Eventually.of_forall fun x => ?_
  have h0 : 0 ≤ a / ‖x‖ := by positivity
  have h1 : 1 + a / ‖x‖ ≠ 0 := by positivity
  rw [modelF, mul_div_assoc]
  generalize a / ‖x‖ = w at h0 h1 ⊢
  field_simp
  ring

theorem model_decay_G (a : ℝ) (i j : Fin 3) :
    DecayD (-1) (fun x => modelG a x i j - 1 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have h1 : DecayD (-1) (fun x => (1 + a / ‖x‖) - 1) :=
    (model_decay_w a).congr (Eventually.of_forall fun x => by ring)
  refine ((DecayD.pow_four h1).const_mul ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).congr
    (Eventually.of_forall fun x => ?_)
  simp only [modelG, confM, Matrix.smul_apply, smul_eq_mul]
  ring

end StaticUniqueness
