import KerrModeStability.Defs
import KerrModeStability.Core

open Set Filter Topology MeasureTheory

noncomputable section

namespace KerrModeStability

/-! ### Geometry of the horizons -/

lemma radial_geom {M a : ℝ} (ha : |a| < M) :
    0 < M ∧ a ^ 2 < M ^ 2 ∧ rMinus M a < rPlus M a ∧ 0 ≤ rMinus M a ∧
      rPlus M a + rMinus M a = 2 * M ∧ rPlus M a * rMinus M a = a ^ 2 := by
  have hM : 0 < M := lt_of_le_of_lt (abs_nonneg a) ha
  have h2 : a ^ 2 < M ^ 2 := sq_lt_sq' (by linarith [neg_abs_le a]) (lt_of_abs_lt ha)
  have hs : 0 < √(M ^ 2 - a ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hsq : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt (by linarith)
  have hle : √(M ^ 2 - a ^ 2) ≤ M := by
    rw [Real.sqrt_le_left hM.le]; nlinarith [sq_nonneg a]
  refine ⟨hM, h2, ?_, ?_, ?_, ?_⟩
  · unfold rMinus rPlus; linarith
  · unfold rMinus; linarith
  · unfold rMinus rPlus; ring
  · unfold rMinus rPlus; nlinarith

lemma radial_Delta_eq {M a : ℝ} (ha : |a| < M) (r : ℝ) :
    Delta M a r = (r - rPlus M a) * (r - rMinus M a) := by
  obtain ⟨-, -, -, -, h1, h2⟩ := radial_geom ha
  unfold Delta
  linear_combination r * h1 - h2

lemma radial_Delta_pos {M a : ℝ} (ha : |a| < M) {r : ℝ} (hr : rPlus M a < r) :
    0 < Delta M a r := by
  obtain ⟨-, -, h, -⟩ := radial_geom ha
  rw [radial_Delta_eq ha]
  exact mul_pos (by linarith) (by linarith)

lemma radial_hasDerivAt_Delta (M a r : ℝ) :
    HasDerivAt (fun x : ℝ => ((Delta M a x : ℝ) : ℂ)) (2 * ((r : ℂ) - M)) r := by
  have h : HasDerivAt (fun x : ℝ => Delta M a x) (2 * (r - M)) r := by
    unfold Delta
    have h := (((hasDerivAt_id r).pow 2).sub ((hasDerivAt_id r).const_mul (2 * M))).add_const
      (a ^ 2)
    refine h.congr_deriv ?_
    simp; ring
  refine h.ofReal_comp.congr_deriv ?_
  push_cast; ring

lemma radial_hasDerivAt_Kr (a : ℝ) (ω : ℂ) (m : ℤ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => Kr a ω m x) (2 * ω * r) r := by
  unfold Kr
  have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
    simpa using (hasDerivAt_id r).ofReal_comp
  have h := (((h0.pow 2).add_const ((a : ℂ) ^ 2)).mul_const ω).sub_const ((a : ℂ) * (m : ℂ))
  refine h.congr_deriv ?_
  simp; ring

/-! ### The phase -/

/-- The real correction `χ` with `K/Δ = k rs' + χ'`. -/
def radialChi (M a : ℝ) (m : ℤ) (r : ℝ) : ℝ :=
  a * m / (rPlus M a ^ 2 + a ^ 2) * (r + 2 * M * Real.log (r - rMinus M a))

/-- The full phase `Φ = k rs + χ`. -/
def radialPhi (M a : ℝ) (ω : ℂ) (m : ℤ) (rs : ℝ → ℝ) (r : ℝ) : ℂ :=
  kH M a ω m * (rs r : ℂ) + (radialChi M a m r : ℂ)

lemma radial_hasDerivAt_chi {M a : ℝ} (m : ℤ) {r : ℝ} (hr : rMinus M a < r) :
    HasDerivAt (radialChi M a m)
      (a * m / (rPlus M a ^ 2 + a ^ 2) * (1 + 2 * M / (r - rMinus M a))) r := by
  have h1 : HasDerivAt (fun x : ℝ => x - rMinus M a) 1 r := (hasDerivAt_id r).sub_const _
  have h2 := h1.log (sub_ne_zero.2 hr.ne')
  have h := ((hasDerivAt_id r).add (h2.const_mul (2 * M))).const_mul
    (a * m / (rPlus M a ^ 2 + a ^ 2))
  refine h.congr_deriv ?_
  ring


lemma radial_hasDerivAt_phi {M a : ℝ} (ha : |a| < M) (ω : ℂ) (m : ℤ) {rs : ℝ → ℝ}
    (hrs : IsTortoise M a rs) {r : ℝ} (hr : rPlus M a < r) :
    HasDerivAt (radialPhi M a ω m rs) (Kr a ω m r / ((Delta M a r : ℝ) : ℂ)) r := by
  obtain ⟨hM, h2, h3, h4, h5, h6⟩ := radial_geom ha
  have hr' : rMinus M a < r := h3.trans hr
  have h := ((hrs r hr).ofReal_comp.const_mul (kH M a ω m)).add
    (radial_hasDerivAt_chi (M := M) (a := a) m hr').ofReal_comp
  refine h.congr_deriv ?_
  have hp : rPlus M a ^ 2 + a ^ 2 ≠ 0 := by nlinarith [sq_nonneg a, sq_nonneg (rPlus M a)]
  have key : a * m / (rPlus M a ^ 2 + a ^ 2) * (1 + 2 * M / (r - rMinus M a))
      = a * m / (rPlus M a ^ 2 + a ^ 2) * (r ^ 2 - rPlus M a ^ 2) / Delta M a r := by
    rw [radial_Delta_eq ha]
    have e1 : r - rMinus M a ≠ 0 := sub_ne_zero.2 hr'.ne'
    have e2 : r - rPlus M a ≠ 0 := sub_ne_zero.2 hr.ne'
    rw [← h5]
    field_simp
    ring
  rw [key]
  have hD : ((Delta M a r : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (radial_Delta_pos ha hr).ne'
  have hp' : ((rPlus M a : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp
  unfold kH OmegaH Kr
  push_cast
  field_simp
  ring

/-! ### The transformed equation -/

lemma radial_hasDerivAt_ofReal (r : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by
  simpa using (hasDerivAt_id r).ofReal_comp

lemma radial_hasDerivAt_exp {Φ : ℝ → ℂ} {Φ' : ℂ} {r : ℝ} (h : HasDerivAt Φ Φ' r) (c : ℂ) :
    HasDerivAt (fun x => Complex.exp (c * Φ x)) (Complex.exp (c * Φ r) * (c * Φ')) r :=
  (h.const_mul c).cexp

lemma radial_hasDerivAt_R {M a : ℝ} {s : ℤ} {Φ f : ℝ → ℂ} {K f1 : ℂ} {r : ℝ}
    (hD : ((Delta M a r : ℝ) : ℂ) ≠ 0)
    (hΦ : HasDerivAt Φ (K / ((Delta M a r : ℝ) : ℂ)) r) (hf : HasDerivAt f f1 r) :
    HasDerivAt (fun x : ℝ => ((Delta M a x : ℝ) : ℂ) ^ (-s) *
        Complex.exp (-Complex.I * Φ x) * f x)
      (((Delta M a r : ℝ) : ℂ) ^ (-s) * Complex.exp (-Complex.I * Φ r) *
        (f1 - (s * (2 * ((r : ℂ) - M)) + Complex.I * K) / ((Delta M a r : ℝ) : ℂ) * f r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => ((Delta M a x : ℝ) : ℂ) ^ (-s))
      ((((-s : ℤ) : ℂ) * ((Delta M a r : ℝ) : ℂ) ^ (-s - 1)) * (2 * ((r : ℂ) - M))) r := by
    have h0 := hasDerivAt_zpow (-s) ((Delta M a r : ℝ) : ℂ) (Or.inl hD)
    exact h0.comp r (radial_hasDerivAt_Delta M a r)
  have h := (h1.mul (radial_hasDerivAt_exp hΦ (-Complex.I))).mul hf
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [zpow_sub_one₀ hD]
  push_cast
  field_simp
  ring

/-- The algebra behind the transformed equation. -/
lemma radial_ode_algebra {D K E r M s ω lam f0 f1 f2 : ℂ} (hD : D ≠ 0) (hE : E ≠ 0)
    (h : E * (D * f2 + 2 * (r - M) * f1 - (s * 2 + Complex.I * (2 * ω * r)) * f0
          - (s * (2 * (r - M)) + Complex.I * K) * f1
          - Complex.I * K / D * (D * f1 - (s * (2 * (r - M)) + Complex.I * K) * f0)) +
        ((K ^ 2 - 2 * Complex.I * s * (r - M) * K) / D + 4 * Complex.I * s * ω * r - lam) *
          (E * f0) = 0) :
    D * f2 + ((1 - s) * (2 * (r - M)) - 2 * Complex.I * K) * f1 +
      (2 * Complex.I * (2 * s - 1) * ω * r - lam - 2 * s) * f0 = 0 := by
  have h2 : E * (D * f2 + ((1 - s) * (2 * (r - M)) - 2 * Complex.I * K) * f1 +
      (2 * Complex.I * (2 * s - 1) * ω * r - lam - 2 * s) * f0) = 0 := by
    rw [← h]
    field_simp
    linear_combination (-(K ^ 2) * f0) * Complex.I_sq
  exact (mul_eq_zero.1 h2).resolve_left hE

lemma radial_transformed_ode {M a : ℝ} (ha : |a| < M) {s m : ℤ} {ω lam : ℂ}
    {R Φ f f1 : ℝ → ℂ} {f2 : ℂ} (hode : RadialTeukolsky M a s ω m lam R)
    (hΦ : ∀ r, rPlus M a < r → HasDerivAt Φ (Kr a ω m r / ((Delta M a r : ℝ) : ℂ)) r)
    (hRf : ∀ r, rPlus M a < r →
      R r = ((Delta M a r : ℝ) : ℂ) ^ (-s) * Complex.exp (-Complex.I * Φ r) * f r)
    (hf : ∀ r, rPlus M a < r → HasDerivAt f (f1 r) r)
    {r : ℝ} (hr : rPlus M a < r) (hf1 : HasDerivAt f1 f2 r) :
    ((Delta M a r : ℝ) : ℂ) * f2 +
      ((1 - (s : ℂ)) * (2 * ((r : ℂ) - M)) - 2 * Complex.I * Kr a ω m r) * f1 r +
      (2 * Complex.I * (2 * (s : ℂ) - 1) * ω * r - lam - 2 * s) * f r = 0 := by
  have hD : ∀ x, rPlus M a < x → ((Delta M a x : ℝ) : ℂ) ≠ 0 := fun x hx => by
    exact_mod_cast (radial_Delta_pos ha hx).ne'
  -- first derivative
  have hR1 : ∀ x, rPlus M a < x → ((Delta M a x : ℝ) : ℂ) ^ (s + 1) * deriv R x =
      Complex.exp (-Complex.I * Φ x) * (((Delta M a x : ℝ) : ℂ) * f1 x -
        (s * (2 * ((x : ℂ) - M)) + Complex.I * Kr a ω m x) * f x) := by
    intro x hx
    have h := radial_hasDerivAt_R (s := s) (hD x hx) (hΦ x hx) (hf x hx)
    have he : R =ᶠ[𝓝 x] (fun x : ℝ => ((Delta M a x : ℝ) : ℂ) ^ (-s) *
        Complex.exp (-Complex.I * Φ x) * f x) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hRf y hy
    rw [(h.congr_of_eventuallyEq he).deriv]
    have hDx := hD x hx
    rw [zpow_add_one₀ hDx, zpow_neg]
    have := zpow_ne_zero s hDx
    field_simp
  have he2 : (fun x : ℝ => ((Delta M a x : ℝ) : ℂ) ^ (s + 1) * deriv R x) =ᶠ[𝓝 r]
      (fun x => Complex.exp (-Complex.I * Φ x) * (((Delta M a x : ℝ) : ℂ) * f1 x -
        (s * (2 * ((x : ℂ) - M)) + Complex.I * Kr a ω m x) * f x)) := by
    filter_upwards [Ioi_mem_nhds hr] with y hy using hR1 y hy
  have hlin : HasDerivAt (fun x : ℝ => (s : ℂ) * (2 * ((x : ℂ) - M)) + Complex.I * Kr a ω m x)
      (s * 2 + Complex.I * (2 * ω * r)) r := by
    have h1 := (((radial_hasDerivAt_ofReal r).sub_const (M : ℂ)).const_mul (2 : ℂ)).const_mul
      (s : ℂ)
    refine (h1.add ((radial_hasDerivAt_Kr a ω m r).const_mul Complex.I)).congr_deriv ?_
    ring
  have h3 := (radial_hasDerivAt_exp (hΦ r hr) (-Complex.I)).mul
    (((radial_hasDerivAt_Delta M a r).mul hf1).sub (hlin.mul (hf r hr)))
  have h4 := hode r hr
  rw [(h3.congr_of_eventuallyEq he2).deriv, hRf r hr] at h4
  have hDr := hD r hr
  have hz : ((Delta M a r : ℝ) : ℂ) ^ (-s) ≠ 0 := zpow_ne_zero _ hDr
  refine radial_ode_algebra (E := ((Delta M a r : ℝ) : ℂ) ^ (-s) *
    Complex.exp (-Complex.I * Φ r)) hDr (mul_ne_zero hz (Complex.exp_ne_zero _)) ?_
  rw [← h4]
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

/-! ### The weight -/

lemma radial_kH_im (M a : ℝ) (ω : ℂ) (m : ℤ) : (kH M a ω m).im = ω.im := by
  simp [kH]

lemma radial_phi_im (M a : ℝ) (ω : ℂ) (m : ℤ) (rs : ℝ → ℝ) (r : ℝ) :
    (radialPhi M a ω m rs r).im = ω.im * rs r := by
  simp [radialPhi, radial_kH_im]

lemma radial_norm_weight (M a : ℝ) (ω : ℂ) (m : ℤ) (rs : ℝ → ℝ) (r : ℝ) :
    ‖Complex.exp (-(2 * Complex.I) * radialPhi M a ω m rs r)‖ =
      Real.exp (2 * ω.im * rs r) := by
  rw [Complex.norm_exp]
  congr 1
  have := radial_phi_im M a ω m rs r
  simp [Complex.mul_re, this]
  ring

lemma radial_rs_sub_id_mono {M a : ℝ} (ha : |a| < M) {rs : ℝ → ℝ} (hrs : IsTortoise M a rs) :
    MonotoneOn (fun r => rs r - r) (Ioi (rPlus M a)) := by
  obtain ⟨hM, h2, h3, h4, h5, h6⟩ := radial_geom ha
  have hd : ∀ r ∈ Ioi (rPlus M a), HasDerivAt (fun r => rs r - r)
      ((r ^ 2 + a ^ 2) / Delta M a r - 1) r := fun r hr => (hrs r hr).sub (hasDerivAt_id r)
  refine monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt) ?_
  intro r hr
  have hr' : rPlus M a < r := interior_subset hr
  rw [(hd r hr').deriv, sub_nonneg, le_div_iff₀ (radial_Delta_pos ha hr')]
  unfold Delta
  nlinarith [mul_pos hM (by linarith : 0 < r)]

lemma radial_Kr_eq {M a : ℝ} (ha : |a| < M) (ω : ℂ) (m : ℤ) (z : ℝ) :
    Kr a ω m (z + rMinus M a) =
      KK (rMinus M a) ω (2 * (M : ℂ) * (rMinus M a : ℂ) * ω - (a : ℂ) * (m : ℂ)) z := by
  obtain ⟨-, -, -, -, h5, h6⟩ := radial_geom ha
  have h5' : (rPlus M a : ℂ) + rMinus M a = 2 * M := by exact_mod_cast h5
  have h6' : (rPlus M a : ℂ) * rMinus M a = (a : ℂ) ^ 2 := by exact_mod_cast h6
  unfold Kr KK
  push_cast
  linear_combination (rMinus M a : ℂ) * ω * h5' - ω * h6'

lemma radial_Delta_shift {M a : ℝ} (ha : |a| < M) (z : ℝ) :
    ((Delta M a (z + rMinus M a) : ℝ) : ℂ) =
      (z : ℂ) * ((z : ℂ) - ((rPlus M a - rMinus M a : ℝ) : ℂ)) := by
  rw [radial_Delta_eq ha]
  push_cast
  ring

lemma radial_isWeight {M a : ℝ} (ha : |a| < M) {m : ℤ} {ω : ℂ} (hω : 0 ≤ ω.im) {rs : ℝ → ℝ}
    (hrs : IsTortoise M a rs) :
    IsWeight (rPlus M a - rMinus M a) (rMinus M a) ω
      (2 * (M : ℂ) * (rMinus M a : ℂ) * ω - (a : ℂ) * (m : ℂ))
      (fun z => Complex.exp (-(2 * Complex.I) * radialPhi M a ω m rs (z + rMinus M a))) := by
  have hmono := radial_rs_sub_id_mono ha hrs
  refine ⟨?_, fun z _ => Complex.exp_ne_zero _, ?_, ?_⟩
  · intro z hz
    have hr : rPlus M a < z + rMinus M a := by linarith
    have h := (radial_hasDerivAt_exp (radial_hasDerivAt_phi ha ω m hrs hr)
      (-(2 * Complex.I))).comp_add_const z (rMinus M a)
    refine h.congr_deriv ?_
    rw [radial_Kr_eq ha, radial_Delta_shift ha]
    ring
  · refine ⟨Real.exp (2 * ω.im * rs (rPlus M a + 1)), fun z hz => ?_⟩
    rw [radial_norm_weight, Real.exp_le_exp]
    have h := hmono (a := z + rMinus M a) (b := rPlus M a + 1)
      (by simp only [mem_Ioi]; linarith [hz.1]) (by simp) (by linarith [hz.2])
    have h' : rs (z + rMinus M a) ≤ rs (rPlus M a + 1) := by
      simp only at h; linarith [hz.2]
    exact mul_le_mul_of_nonneg_left h' (by linarith)
  · refine ⟨Real.exp (2 * ω.im * (rMinus M a + rs (rPlus M a + 1) - (rPlus M a + 1))),
      Real.exp_pos _, fun z hz => ?_⟩
    rw [radial_norm_weight, ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    have h := hmono (a := rPlus M a + 1) (b := z + rMinus M a) (by simp)
      (by simp only [mem_Ioi]; linarith) (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    simp only at h; linarith

/-! ### Boundedness at infinity -/

lemma radial_Delta_div_tendsto (M a : ℝ) :
    Tendsto (fun r : ℝ => Delta M a r / r ^ 2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h : Tendsto (fun r : ℝ => 1 - 2 * M * r⁻¹ + a ^ 2 * (r⁻¹) ^ 2) atTop
      (𝓝 (1 - 2 * M * 0 + a ^ 2 * 0 ^ 2)) :=
    (tendsto_const_nhds.sub (h1.const_mul _)).add ((h1.pow 2).const_mul _)
  simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  unfold Delta
  field_simp

lemma radial_prefactor_tendsto (M a : ℝ) (s : ℤ) :
    Tendsto (fun r : ℝ => (Delta M a r) ^ s * r ^ (-(1 + 2 * s))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 := ((radial_Delta_div_tendsto M a).zpow₀ s (Or.inl one_ne_zero)).mul h1
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [div_zpow, neg_add, zpow_add₀ hr.ne', zpow_neg_one, zpow_neg, zpow_mul, div_eq_mul_inv]
  norm_cast
  ring

lemma radial_isBigO {M a : ℝ} (ha : |a| < M) {s m : ℤ} {ω : ℂ} {R f : ℝ → ℂ} {rs : ℝ → ℝ}
    (hout : OutgoingAtInfinity s ω rs R)
    (hf : ∀ r, rPlus M a < r → f r =
      ((Delta M a r : ℝ) : ℂ) ^ s * Complex.exp (Complex.I * radialPhi M a ω m rs r) * R r) :
    (fun r : ℝ => Complex.exp (-(2 * Complex.I) * radialPhi M a ω m rs r) * f r)
      =O[atTop] (fun _ : ℝ => (1 : ℝ)) := by
  obtain ⟨c, hc⟩ := hout
  have h1 := hc.isBigO_one ℝ
  have h2 : (fun r : ℝ => (((Delta M a r) ^ s * r ^ (-(1 + 2 * s)) : ℝ) : ℂ)) =O[atTop]
      (fun _ : ℝ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_norm_left ?_
    simp only [Complex.norm_real]
    exact ((radial_prefactor_tendsto M a s).isBigO_one ℝ).norm_left
  have h3 := h2.mul h1
  simp only [one_mul] at h3
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans h3
  filter_upwards [eventually_gt_atTop (rPlus M a), eventually_gt_atTop 0] with r hr hr0
  have hD := radial_Delta_pos ha hr
  have e1 : ‖Complex.exp (Complex.I * radialPhi M a ω m rs r)‖ = Real.exp (-(ω.im * rs r)) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re, radial_phi_im]
  have e2 : ‖Complex.exp (-(Complex.I * ω * (rs r : ℂ)))‖ = Real.exp (ω.im * rs r) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [hf r hr, one_mul]
  simp only [norm_mul, norm_zpow, radial_norm_weight, e1, e2, Complex.norm_real]
  rw [show 2 * ω.im * rs r = ω.im * rs r + ω.im * rs r by ring, Real.exp_add, Real.exp_neg,
    zpow_neg]
  have h4 : ‖r‖ ^ (1 + 2 * s) ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.2 hr0.ne')
  have h5 := (Real.exp_pos (ω.im * rs r)).ne'
  apply le_of_eq
  field_simp

/-! ### Assembly -/

lemma radial_contDiffOn_chi {M a : ℝ} (ha : |a| < M) (m : ℤ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialChi M a m) (Ici (rPlus M a)) := by
  obtain ⟨-, -, h3, -⟩ := radial_geom ha
  unfold radialChi
  refine contDiffOn_const.mul (contDiffOn_id.add (contDiffOn_const.mul ?_))
  refine ContDiffOn.log (contDiffOn_id.sub contDiffOn_const) fun r hr => ?_
  exact (sub_pos.2 (lt_of_lt_of_le h3 hr)).ne'

/-- The iterated derivatives of a function smooth on `[d, ∞)`. -/
lemma radial_iter {d : ℝ} {f : ℝ → ℂ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ici d)) :
    (∀ n, ContinuousOn (iteratedDerivWithin n f (Ici d)) (Ici d)) ∧
    ∀ n, ∀ z, d < z → HasDerivAt (iteratedDerivWithin n f (Ici d))
      (iteratedDerivWithin (n + 1) f (Ici d) z) z := by
  have hu : UniqueDiffOn ℝ (Ici d) := uniqueDiffOn_Ici d
  refine ⟨fun n => hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hu,
    fun n z hz => ?_⟩
  have h := (hf.differentiableOn_iteratedDerivWithin (m := n)
    (by exact_mod_cast ENat.natCast_lt_top n) hu) z hz.le
  have h2 := h.hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hz)
  rwa [iteratedDerivWithin_succ]

/-- Reduction of the radial Teukolsky equation with the physical boundary conditions to a
solution `F 0` of the polynomial-coefficient equation which is smooth up to the horizon.
Valid for `0 ≤ Im ω`. -/
theorem exists_sol_of_radialMode' {M a : ℝ} (ha : |a| < M) {s m : ℤ} {ω lam : ℂ} {R : ℝ → ℂ}
    (hω : 0 ≤ ω.im) (hR : IsRadialMode M a s ω m lam R) :
    ∃ (F : ℕ → ℝ → ℂ) (v : ℝ → ℂ),
      IsSol (rPlus M a - rMinus M a) (rMinus M a) ω
        (2 * (M : ℂ) * (rMinus M a : ℂ) * ω - (a : ℂ) * (m : ℂ)) (lam + s) s F ∧
      IsWeight (rPlus M a - rMinus M a) (rMinus M a) ω
        (2 * (M : ℂ) * (rMinus M a : ℂ) * ω - (a : ℂ) * (m : ℂ)) v ∧
      PolyBdd v (F 0) ∧
      ∀ r, rPlus M a < r → F 0 (r - rMinus M a) = 0 → R r = 0 := by
  obtain ⟨rs, hrs, ⟨g, hg, hgR⟩, hout⟩ := hR.boundary
  obtain ⟨hM, h2, h3, h4, h5, h6⟩ := radial_geom ha
  set rp := rPlus M a with hrp
  set rm := rMinus M a with hrm
  set Φ := radialPhi M a ω m rs with hΦdef
  -- the smooth function `f = Δ^s e^{iΦ} R`
  let f : ℝ → ℂ := fun r => g r * Complex.exp (Complex.I * (radialChi M a m r : ℂ))
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ici rp) := by
    refine hg.mul (ContDiffOn.cexp (contDiffOn_const.mul ?_))
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (radial_contDiffOn_chi ha m)
  have hfR : ∀ r, rp < r →
      f r = ((Delta M a r : ℝ) : ℂ) ^ s * Complex.exp (Complex.I * Φ r) * R r := by
    intro r hr
    have e : Complex.exp (Complex.I * Φ r) = Complex.exp (Complex.I * kH M a ω m * (rs r : ℂ)) *
        Complex.exp (Complex.I * (radialChi M a m r : ℂ)) := by
      rw [← Complex.exp_add, hΦdef, radialPhi]; congr 1; ring
    simp only [f]
    rw [← hgR r hr, e]; ring
  have hD : ∀ x, rp < x → ((Delta M a x : ℝ) : ℂ) ≠ 0 := fun x hx => by
    exact_mod_cast (radial_Delta_pos ha hx).ne'
  have hRf : ∀ r, rp < r →
      R r = ((Delta M a r : ℝ) : ℂ) ^ (-s) * Complex.exp (-Complex.I * Φ r) * f r := by
    intro r hr
    have h0 : ((Delta M a r : ℝ) : ℂ) ^ s ≠ 0 := zpow_ne_zero _ (hD r hr)
    rw [hfR r hr, zpow_neg, neg_mul, Complex.exp_neg]
    have h1 := Complex.exp_ne_zero (Complex.I * Φ r)
    field_simp
  -- shift the variable
  let f' : ℝ → ℂ := fun z => f (z + rm)
  have hf' : ContDiffOn ℝ (⊤ : ℕ∞) f' (Ici (rp - rm)) := by
    refine hf.comp (contDiffOn_id.add contDiffOn_const) fun z hz => ?_
    simp only [mem_Ici] at hz ⊢; linarith
  obtain ⟨hcont, hder⟩ := radial_iter hf'
  have hder0 : ∀ n, ∀ r, rp < r →
      HasDerivAt (fun x => iteratedDerivWithin n f' (Ici (rp - rm)) (x - rm))
        (iteratedDerivWithin (n + 1) f' (Ici (rp - rm)) (r - rm)) r := fun n r hr =>
    (hder n (r - rm) (by linarith)).comp_sub_const r rm
  have hzero : ∀ x, iteratedDerivWithin 0 f' (Ici (rp - rm)) (x - rm) = f x := fun x => by
    simp [f']
  have hw := radial_isWeight ha (m := m) hω hrs
  refine ⟨fun n => iteratedDerivWithin n f' (Ici (rp - rm)),
    fun z => Complex.exp (-(2 * Complex.I) * Φ (z + rm)), ⟨hcont, hder, ?_⟩, hw, ?_, ?_⟩
  · intro z hz
    have hr : rp < z + rm := by linarith
    have hd0 : ∀ r, rp < r → HasDerivAt f
        (iteratedDerivWithin 1 f' (Ici (rp - rm)) (r - rm)) r := fun r hr =>
      (hder0 0 r hr).congr_of_eventuallyEq (Eventually.of_forall fun x => (hzero x).symm)
    have h := radial_transformed_ode ha hR.ode (fun r hr => radial_hasDerivAt_phi ha ω m hrs hr)
      hRf hd0 hr (hder0 1 (z + rm) hr)
    rw [radial_Kr_eq ha, radial_Delta_shift ha] at h
    have h0 : f (z + rm) = iteratedDerivWithin 0 f' (Ici (rp - rm)) z := by simp [f']
    rw [h0, add_sub_cancel_right] at h
    have h5' : (rPlus M a : ℂ) + rMinus M a = 2 * M := by exact_mod_cast h5
    unfold Pz Qz
    push_cast at h ⊢
    linear_combination h - (1 - (s : ℂ)) * iteratedDerivWithin 1 f' (Ici (rp - rm)) z * h5'
  · refine ⟨0, ?_⟩
    have hb := (radial_isBigO ha hout hfR).comp_tendsto (tendsto_atTop_add_const_right _ rm
      tendsto_id)
    refine hb.congr (fun z => ?_) (fun z => ?_)
    · simp [f', hΦdef]
    · simp
  · intro r hr h
    simp only [hzero] at h
    rw [hRf r hr, h, mul_zero]

theorem exists_sol_of_radialMode {M a : ℝ} (ha : |a| < M) {s m : ℤ} {ω lam : ℂ} {R : ℝ → ℂ}
    (hω : 0 < ω.im) (hR : IsRadialMode M a s ω m lam R) :
    ∃ (F : ℕ → ℝ → ℂ) (v : ℝ → ℂ),
      IsSol (rPlus M a - rMinus M a) (rMinus M a) ω
        (2 * (M : ℂ) * (rMinus M a : ℂ) * ω - (a : ℂ) * (m : ℂ)) (lam + s) s F ∧
      IsWeight (rPlus M a - rMinus M a) (rMinus M a) ω
        (2 * (M : ℂ) * (rMinus M a : ℂ) * ω - (a : ℂ) * (m : ℂ)) v ∧
      PolyBdd v (F 0) ∧
      ∀ r, rPlus M a < r → F 0 (r - rMinus M a) = 0 → R r = 0 :=
  exists_sol_of_radialMode' ha hω.le hR

end KerrModeStability
