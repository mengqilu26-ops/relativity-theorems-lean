import KerrCauchyHorizon.Main

/-!
# Sharpness of the hypotheses: perturbations whose transversal derivative blows up

`perturbed_kerr_extends_across_cauchyHorizon` is conditional on `AprioriDecay`. This file shows
that the hypothesis is satisfied by metrics other than Kerr, and that it does not secretly force
more regularity than the conclusion states.

`exists_perturbation_with_blowup`: for every `ε > 0` there is a smooth Lorentzian metric `g` on
`{r₋ < r < r₀, u < u_f}` that satisfies `AprioriDecay` with constant `ε`, while along *every*
outgoing principal null ray the derivative `∂_r (g - g_Kerr)₁₁` tends to infinity in absolute value
at the Cauchy horizon `r = r₋`. Here `∂_r` is the derivative in the coordinates that are regular at
the horizon, so this is the blue-shift effect. By the conditional theorem such a `g` still extends
continuously (for small `ε`).

The metric is `g = g_Kerr + c (1 + v²)^(-m) dx¹ ⊗ dx¹`, where `v = 2 r_* - u` is the advanced time.
It decays polynomially in `v`, but `dv/dr = 2 (r² + a²)/Δ` is exponentially large in `v`.

The metric `g` is not claimed to solve the vacuum Einstein equations.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

open TopologicalSpace (Opens)

set_option synthInstance.maxHeartbeats 400000

/-! ## Generic facts, stated for abstract normed spaces and applied to `Form` -/

section Normed

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

private theorem sharp_contDiffOn_add_smul {G : X → E} {f : X → ℝ} {s : Set X} {T : E}
    (hG : ContDiffOn ℝ ∞ G s) (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x ↦ G x + f x • T) s := hG.add (hf.smul contDiffOn_const)

omit [NormedSpace ℝ E] in
private theorem sharp_add_sub (x y : E) : x + y - x = y := add_sub_cancel_left x y

private theorem sharp_hasDerivAt_smul {f : ℝ → ℝ} {f' v : ℝ} {T : E} {h : ℝ → E}
    (hf : HasDerivAt f f' v) (hh : h =ᶠ[𝓝 v] fun v ↦ f v • T) : HasDerivAt h (f' • T) v :=
  (hf.smul_const T).congr_of_eventuallyEq hh

private theorem sharp_continuous_smul {f : ℝ → ℝ} {T : E} (hf : Continuous f) :
    Continuous fun v ↦ f v • T := hf.smul continuous_const

omit [NormedSpace ℝ E] in
private theorem sharp_norm_nonneg (T : E) : 0 ≤ ‖T‖ := norm_nonneg T

private theorem sharp_norm_smul (c : ℝ) (T : E) : ‖c • T‖ = |c| * ‖T‖ := by
  rw [norm_smul, Real.norm_eq_abs]

end Normed

/-! ## The profile `φ(v) = (1 + v²)^(-m)` -/

/-- The profile `(1 + v²)^(-m)`. -/
def bump (m : ℕ) (v : ℝ) : ℝ := ((1 + v ^ 2) ^ m)⁻¹

/-- The derivative of `bump`. -/
def bumpDeriv (m : ℕ) (v : ℝ) : ℝ := -(2 * m * v) / (1 + v ^ 2) ^ (m + 1)

private theorem one_add_sq_pos (v : ℝ) : 0 < 1 + v ^ 2 := by positivity

theorem contDiff_bump (m : ℕ) : ContDiff ℝ ∞ (bump m) :=
  ((contDiff_const.add (contDiff_id.pow 2)).pow m).inv fun v ↦ (pow_pos (one_add_sq_pos v) m).ne'

theorem bump_nonneg (m : ℕ) (v : ℝ) : 0 ≤ bump m v := by
  have := one_add_sq_pos v
  unfold bump; positivity

theorem bump_le_one (m : ℕ) (v : ℝ) : bump m v ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg v]))

theorem hasDerivAt_bump {m : ℕ} (hm : 0 < m) (v : ℝ) : HasDerivAt (bump m) (bumpDeriv m v) v := by
  have hp := one_add_sq_pos v
  have h1 : HasDerivAt (fun v : ℝ ↦ (1 + v ^ 2) ^ m) (m * (1 + v ^ 2) ^ (m - 1) * (2 * v)) v := by
    refine (((((hasDerivAt_id v).pow 2).const_add 1).pow m).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    · simp
    · simp
  refine (h1.inv (pow_pos hp m).ne').congr_deriv ?_
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  unfold bumpDeriv
  simp only [Nat.add_sub_cancel]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem continuous_bumpDeriv (m : ℕ) : Continuous (bumpDeriv m) :=
  (by fun_prop : Continuous fun v : ℝ ↦ -(2 * m * v)).div (by fun_prop)
    fun v ↦ (pow_pos (one_add_sq_pos v) _).ne'

/-- The weighted pointwise bound: for `1 + 2δ ≤ 2m` the weighted square of `φ'` is integrable. -/
theorem weight_mul_bumpDeriv_sq_le {δ : ℝ} {m : ℕ} (hm : 1 + 2 * δ ≤ 2 * m) (v : ℝ) :
    (1 + |v|) ^ (1 + 2 * δ) * bumpDeriv m v ^ 2 ≤ 4 * (m : ℝ) ^ 2 * 2 ^ m * (1 + v ^ 2)⁻¹ := by
  have hp := one_add_sq_pos v
  have habs := abs_nonneg v
  have h1 : (1 + |v|) ^ (1 + 2 * δ) ≤ 2 ^ m * (1 + v ^ 2) ^ m := by
    calc (1 + |v|) ^ (1 + 2 * δ) ≤ (1 + |v|) ^ (((2 * m : ℕ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; exact hm)
      _ = ((1 + |v|) ^ 2) ^ m := by rw [Real.rpow_natCast, pow_mul]
      _ ≤ (2 * (1 + v ^ 2)) ^ m := by
          gcongr
          nlinarith [sq_nonneg (1 - |v|), sq_abs v]
      _ = 2 ^ m * (1 + v ^ 2) ^ m := mul_pow _ _ _
  have h2 : bumpDeriv m v ^ 2 ≤ 4 * (m : ℝ) ^ 2 / (1 + v ^ 2) ^ (2 * m + 1) := by
    unfold bumpDeriv
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (-(2 * m * v)) ^ 2 * (1 + v ^ 2) ^ (2 * m + 1)
        = 4 * m ^ 2 * (1 + v ^ 2) ^ (2 * m + 1) * v ^ 2 := by ring
    rw [this]
    have h' : 4 * (m : ℝ) ^ 2 * ((1 + v ^ 2) ^ (m + 1)) ^ 2
        = 4 * m ^ 2 * (1 + v ^ 2) ^ (2 * m + 1) * (1 + v ^ 2) := by ring
    rw [h']
    gcongr
    linarith
  calc (1 + |v|) ^ (1 + 2 * δ) * bumpDeriv m v ^ 2
      ≤ (2 ^ m * (1 + v ^ 2) ^ m) * (4 * (m : ℝ) ^ 2 / (1 + v ^ 2) ^ (2 * m + 1)) := by gcongr
    _ = 4 * (m : ℝ) ^ 2 * 2 ^ m * ((1 + v ^ 2) ^ (m + 1))⁻¹ := by
        field_simp
        ring
    _ ≤ 4 * (m : ℝ) ^ 2 * 2 ^ m * (1 + v ^ 2)⁻¹ := by
        gcongr
        exact le_self_pow₀ (by nlinarith [sq_nonneg v]) (by omega)

theorem integral_weight_bumpDeriv_sq_le {δ : ℝ} {m : ℕ} (hm : 1 + 2 * δ ≤ 2 * m) {v₁ v₂ : ℝ}
    (hv : v₁ ≤ v₂) (K : ℝ) :
    ∫ v in v₁..v₂, (1 + |v|) ^ (1 + 2 * δ) * (K * |bumpDeriv m v|) ^ 2
      ≤ K ^ 2 * (4 * (m : ℝ) ^ 2 * 2 ^ m * Real.pi) := by
  have hw : Continuous fun v : ℝ ↦ (1 + |v|) ^ (1 + 2 * δ) :=
    (continuous_const.add continuous_abs).rpow_const fun v ↦
      Or.inl (by linarith [abs_nonneg v] : 0 < 1 + |v|).ne'
  have hi : Continuous fun v : ℝ ↦ (1 + v ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun v : ℝ ↦ 1 + v ^ 2).inv₀ fun v ↦ (one_add_sq_pos v).ne'
  calc ∫ v in v₁..v₂, (1 + |v|) ^ (1 + 2 * δ) * (K * |bumpDeriv m v|) ^ 2
      ≤ ∫ v in v₁..v₂, K ^ 2 * (4 * (m : ℝ) ^ 2 * 2 ^ m) * (1 + v ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hv
          ((hw.mul ((continuous_const.mul (continuous_bumpDeriv m).abs).pow 2)).intervalIntegrable
            _ _) ((continuous_const.mul hi).intervalIntegrable _ _) fun v _ ↦ ?_
        have := mul_le_mul_of_nonneg_left (weight_mul_bumpDeriv_sq_le hm v) (sq_nonneg K)
        rw [mul_pow, sq_abs]
        linarith
    _ = K ^ 2 * (4 * (m : ℝ) ^ 2 * 2 ^ m) * (Real.arctan v₂ - Real.arctan v₁) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_one_add_sq]
    _ ≤ K ^ 2 * (4 * (m : ℝ) ^ 2 * 2 ^ m) * Real.pi := by
        have h : Real.arctan v₂ - Real.arctan v₁ ≤ Real.pi := by
          linarith [Real.arctan_lt_pi_div_two v₂, Real.neg_pi_div_two_lt_arctan v₁]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = K ^ 2 * (4 * (m : ℝ) ^ 2 * 2 ^ m * Real.pi) := mul_assoc _ _ _

/-! ## Blow-up of `dφ(v(r))/dr` at the Cauchy horizon -/

/-- Exponentials beat the powers of `1 + v²`. -/
private theorem tendsto_exp_mul_pow {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun v : ℝ ↦ Real.exp (-(c * v)) * (1 + v ^ 2) ^ k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun v : ℝ ↦ 2 ^ k * (v ^ (2 * k) * Real.exp (-(c * v)))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp
      (tendsto_id.const_mul_atTop hc)
    have h2 := h1.const_mul (2 ^ k * (c ^ (2 * k))⁻¹)
    rw [mul_zero] at h2
    refine h2.congr fun v ↦ ?_
    simp only [Function.comp, id, mul_pow]
    have : c ^ (2 * k) ≠ 0 := by positivity
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun v ↦ by positivity) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with v hv
  have : (1 + v ^ 2) ^ k ≤ 2 ^ k * v ^ (2 * k) := by
    rw [pow_mul, ← mul_pow]
    gcongr
    nlinarith
  calc Real.exp (-(c * v)) * (1 + v ^ 2) ^ k ≤ Real.exp (-(c * v)) * (2 ^ k * v ^ (2 * k)) := by
        gcongr
    _ = _ := by ring

variable {M a : ℝ}

/-- Near `r₋` one has `r - r₋ = e^{-c v}` up to a bounded factor, for `v = 2 r_* - u`. -/
private theorem exists_exp_bound (ha : 0 < |a|) (haM : |a| < M) (u : ℝ) :
    ∃ c > 0, ∃ β : ℝ → ℝ, ContinuousAt β (rMinus M a) ∧ ∀ r > rMinus M a,
      r - rMinus M a = Real.exp (-(c * (2 * tortoise M a r - u))) * β r := by
  have hm := rMinus_pos ha haM
  have hd := sub_pos.2 (rMinus_lt_rPlus haM)
  have hM : 0 < M := ha.trans haM
  set D := rPlus M a - rMinus M a with hD
  have hα : 0 < 4 * M * rMinus M a / D := by positivity
  refine ⟨(4 * M * rMinus M a / D)⁻¹, by positivity, fun r ↦
    Real.exp ((4 * M * rMinus M a / D)⁻¹ *
      (2 * r + 4 * M / D * (rPlus M a * Real.log (r - rPlus M a)) - u)), ?_, fun r hr ↦ ?_⟩
  · have hne : rMinus M a - rPlus M a ≠ 0 := by
      have : rMinus M a - rPlus M a < 0 := by linarith
      exact this.ne
    refine (continuousAt_const.mul (((continuousAt_const.mul continuousAt_id).add
      (continuousAt_const.mul (continuousAt_const.mul
        ((continuousAt_id.sub continuousAt_const).log hne)))).sub continuousAt_const)).rexp
  · have hr' : 0 < r - rMinus M a := sub_pos.2 hr
    rw [← Real.exp_add]
    conv_lhs => rw [← Real.exp_log hr']
    congr 1
    unfold tortoise timeShift
    rw [← hD]
    field_simp
    ring

/-- `φ'(v) dv/dr` blows up at the Cauchy horizon. -/
theorem tendsto_bumpDeriv_mul_atTop (ha : 0 < |a|) (haM : |a| < M) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    Tendsto (fun r ↦ |bumpDeriv m (2 * tortoise M a r - u) *
      (2 * ((r ^ 2 + a ^ 2) / Delta M a r))|) (𝓝[>] (rMinus M a)) atTop := by
  have hlt := rMinus_lt_rPlus haM
  have ha2 : 0 < a ^ 2 := by have := abs_pos.1 ha; positivity
  have hv : Tendsto (fun r ↦ 2 * tortoise M a r - u) (𝓝[>] (rMinus M a)) atTop :=
    tendsto_atTop_add_const_right _ (-u) ((tendsto_tortoise_rMinus ha haM).const_mul_atTop two_pos)
  obtain ⟨c, hc, β, hβ, hr⟩ := exists_exp_bound ha haM u
  -- the denominator tends to zero
  have hZ : Tendsto (fun r ↦ |Delta M a r| * (1 + (2 * tortoise M a r - u) ^ 2) ^ (m + 1))
      (𝓝[>] (rMinus M a)) (𝓝 0) := by
    have h1 := (tendsto_exp_mul_pow hc (m + 1)).comp hv
    have h2 : Tendsto (fun r ↦ |(r - rPlus M a) * β r|) (𝓝[>] (rMinus M a))
        (𝓝 |(rMinus M a - rPlus M a) * β (rMinus M a)|) :=
      (((continuousAt_id.sub continuousAt_const).mul hβ).abs).tendsto.mono_left nhdsWithin_le_nhds
    have h3 := h1.mul h2
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have e : Delta M a r =
        Real.exp (-(c * (2 * tortoise M a r - u))) * ((r - rPlus M a) * β r) := by
      rw [Delta_eq haM]
      conv_lhs => rw [hr r hr']
      ring
    simp only [Function.comp]
    rw [e, abs_mul (Real.exp _), abs_of_pos (Real.exp_pos _)]
    ring
  have hZ' : Tendsto (fun r ↦ (|Delta M a r| * (1 + (2 * tortoise M a r - u) ^ 2) ^ (m + 1))⁻¹)
      (𝓝[>] (rMinus M a)) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hZ, ?_⟩)
    filter_upwards [Ioo_mem_nhdsGT hlt] with r hr'
    have := abs_pos.2 (Delta_neg haM hr').ne
    exact mul_pos this (pow_pos (one_add_sq_pos _) _)
  refine tendsto_atTop_mono' _ ?_ (hZ'.const_mul_atTop (show 0 < 4 * m * a ^ 2 by positivity))
  filter_upwards [Ioo_mem_nhdsGT hlt, hv.eventually_ge_atTop 1] with r hr' hv1
  have hΔ := abs_pos.2 (Delta_neg haM hr').ne
  have hp := pow_pos (one_add_sq_pos (2 * tortoise M a r - u)) (m + 1)
  unfold bumpDeriv
  set v := 2 * tortoise M a r - u
  have hv0 : 0 < v := by linarith
  have e : |-(2 * m * v) / (1 + v ^ 2) ^ (m + 1) * (2 * ((r ^ 2 + a ^ 2) / Delta M a r))|
      = 2 * m * v / (1 + v ^ 2) ^ (m + 1) * (2 * ((r ^ 2 + a ^ 2) / |Delta M a r|)) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (show 0 < 2 * (m : ℝ) * v by positivity),
      abs_of_pos hp, abs_mul 2, abs_two, abs_div, abs_of_pos (show 0 < r ^ 2 + a ^ 2 by positivity)]
  rw [e]
  have key : 4 * m * a ^ 2 ≤ 4 * m * (v * (r ^ 2 + a ^ 2)) := by
    gcongr
    nlinarith [sq_nonneg r, mul_nonneg (sub_nonneg.2 hv1) (add_nonneg (sq_nonneg r) ha2.le)]
  calc 4 * m * a ^ 2 * (|Delta M a r| * (1 + v ^ 2) ^ (m + 1))⁻¹
      ≤ 4 * m * (v * (r ^ 2 + a ^ 2)) * (|Delta M a r| * (1 + v ^ 2) ^ (m + 1))⁻¹ := by gcongr
    _ = _ := by field_simp; ring

/-! ## The perturbed metric -/

/-- The advanced time `v = 2 r_* - u` on outgoing Kerr–Schild space. -/
def outgoingV (M a : ℝ) (p : E4) : ℝ := 2 * tortoise M a (kerrR a p) - retardedU a p

private theorem contDiffOn_tortoise_interior :
    ContDiffOn ℝ ∞ (tortoise M a) (Ioo (rMinus M a) (rPlus M a)) := by
  have h1 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ Real.log (r - rPlus M a))
      (Ioo (rMinus M a) (rPlus M a)) :=
    (contDiffOn_id.sub contDiffOn_const).log fun r hr ↦ (sub_neg.2 hr.2).ne
  have h2 : ContDiffOn ℝ ∞ (fun r : ℝ ↦ Real.log (r - rMinus M a))
      (Ioo (rMinus M a) (rPlus M a)) :=
    (contDiffOn_id.sub contDiffOn_const).log fun r hr ↦ (sub_pos.2 hr.1).ne'
  exact contDiffOn_id.add (contDiffOn_const.mul
    ((contDiffOn_const.mul h1).sub (contDiffOn_const.mul h2)))

theorem contDiffOn_outgoingV (ha : 0 < |a|) (haM : |a| < M) :
    ContDiffOn ℝ ∞ (outgoingV M a) (interior M a) := by
  have hR := (contDiffOn_kerrR a).mono (interior_subset_kerrDomain ha haM)
  have h0 : ContDiffOn ℝ ∞ (fun p : E4 ↦ p 0) (interior M a) := by fun_prop
  exact (contDiffOn_const.mul (contDiffOn_tortoise_interior.comp hR fun p hp ↦ hp)).sub (hR.sub h0)

private theorem sharp_ray_kerrR {u r : ℝ} (hr : 0 < r) (n : S2) : kerrR a (ray a u r n) = r :=
  kerrR_ksPt (by norm_num) hr (sphere_sq n)

private theorem sharp_ray_u {u r : ℝ} (hr : 0 < r) (n : S2) : retardedU a (ray a u r n) = u := by
  rw [retardedU, sharp_ray_kerrR hr n]
  simp [ray, ksPt]

theorem outgoingV_ray {u r : ℝ} (hr : 0 < r) (n : S2) :
    outgoingV M a (ray a u r n) = 2 * tortoise M a r - u := by
  rw [outgoingV, sharp_ray_kerrR hr, sharp_ray_u hr]

private theorem sharp_ray_mem (ha : 0 < |a|) (haM : |a| < M) {r₀ uf u r : ℝ}
    (hr : r ∈ Ioo (rMinus M a) r₀) (hu : u < uf) (n : S2) :
    ray a u r n ∈ devRegion M a r₀ uf := by
  have h0 := (rMinus_pos ha haM).trans hr.1
  refine ⟨?_, ?_, ?_⟩
  · rw [sharp_ray_kerrR h0]; exact hr.1
  · rw [sharp_ray_kerrR h0]; exact hr.2
  · rw [sharp_ray_u h0]; exact hu

/-- The perturbation tensor `dx¹ ⊗ dx¹`. -/
def pertT : Form := tens (dx 1) (dx 1)

theorem pertT_apply (v w : E4) : pertT v w = v 1 * w 1 := by simp [pertT, tens, dx]

/-- The components of the perturbed metric `g_Kerr + c (1 + v²)^(-m) dx¹ ⊗ dx¹`. -/
def pertG (M a c : ℝ) (m : ℕ) (p : E4) : Form :=
  kerrG (-1) M a p + (c * bump m (outgoingV M a p)) • pertT

theorem pertG_sub (M a c : ℝ) (m : ℕ) (p : E4) :
    pertG M a c m p - kerrG (-1) M a p = (c * bump m (outgoingV M a p)) • pertT :=
  sharp_add_sub (E := Form) _ _

theorem norm_pertG_sub_le {c : ℝ} (hc : 0 ≤ c) (m : ℕ) (p : E4) :
    ‖pertG M a c m p - kerrG (-1) M a p‖ ≤ c * ‖pertT‖ := by
  rw [pertG_sub, sharp_norm_smul (E := Form), abs_of_nonneg (mul_nonneg hc (bump_nonneg _ _))]
  gcongr
  exact mul_le_of_le_one_right hc (bump_le_one _ _)

/-- **The a priori decay hypothesis allows blue-shift blow-up.** Fix `0 < |a| < M`, a decay exponent
`δ > 0`, the region `{r₋ < r < r₀, u < u_f}` and any `ε > 0`. There is a smooth Lorentzian metric
`g` on the region that satisfies `AprioriDecay` with constant `ε`, and whose difference from Kerr
has a component with `|∂_r (g - g_Kerr)₁₁| → ∞` at the Cauchy horizon `r = r₋` along every outgoing
principal null ray. So the hypothesis of `perturbed_kerr_extends_across_cauchyHorizon` holds for
metrics other than Kerr, and it does not control derivatives transversal to the horizon. -/
theorem exists_perturbation_with_blowup {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) {δ : ℝ}
    (hδ : 0 < δ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (uf : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : LorentzMetric ∞ (devRegionO M a r₀ uf),
      AprioriDecay M a δ r₀ uf ε (fun p ↦ g.toField p - kerrG (-1) M a p) ∧
      ∀ u < uf, ∀ n : S2, Tendsto (fun r ↦ |deriv (fun ρ ↦ g.toField (ray a u ρ n) (dir 1) (dir 1)
        - kerrG (-1) M a (ray a u ρ n) (dir 1) (dir 1)) r|) (𝓝[>] (rMinus M a)) atTop := by
  obtain ⟨ε₁, hε₁, hstab⟩ := exists_lorentz_radius ha haM
  have hM : 0 ≤ M := ha.le.trans haM.le
  have hm0 := rMinus_pos ha haM
  -- the decay exponent
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (1 + 2 * δ)
  obtain ⟨m, hmpos, hmδ⟩ : ∃ m : ℕ, 0 < m ∧ 1 + 2 * δ ≤ 2 * m := by
    refine ⟨m₀ + 1, by omega, ?_⟩
    push_cast
    have : (0 : ℝ) ≤ m₀ := by positivity
    linarith
  -- the size of the perturbation
  set A : ℝ := 4 * m ^ 2 * 2 ^ m * Real.pi with hA
  have hA0 : 0 < A := by have := Real.pi_pos; positivity
  obtain ⟨c, hc, hcε₁, hcε, hcA⟩ : ∃ c > 0, c * ‖pertT‖ ≤ ε₁ ∧ c * ‖pertT‖ ≤ ε ∧
      (c * ‖pertT‖) ^ 2 * A ≤ ε ^ 2 := by
    have hT : 0 ≤ ‖pertT‖ := sharp_norm_nonneg (E := Form) _
    have hs : 0 < √A := Real.sqrt_pos.2 hA0
    set μ := min ε₁ (min ε (ε / √A)) with hμ
    have hμ0 : 0 < μ := lt_min hε₁ (lt_min hε (by positivity))
    have hle : μ / (‖pertT‖ + 1) * ‖pertT‖ ≤ μ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    refine ⟨μ / (‖pertT‖ + 1), by positivity, hle.trans (min_le_left _ _),
      hle.trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    have h3 : μ / (‖pertT‖ + 1) * ‖pertT‖ ≤ ε / √A :=
      hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc (μ / (‖pertT‖ + 1) * ‖pertT‖) ^ 2 * A ≤ (ε / √A) ^ 2 * A := by gcongr
      _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt hA0.le]; field_simp
  -- the region
  have hext := devRegion_subset_extRegion ha haM r₀ uf
  have hdom := hext.trans (extRegion_subset_kerrDomain ha haM r₀ uf)
  have hint : devRegion M a r₀ uf ⊆ interior M a := fun p hp ↦ ⟨hp.1, hp.2.1.trans hr₀.2⟩
  -- the metric
  have hL : ∀ p ∈ devRegionO M a r₀ uf, IsLorentzForm (pertG M a c m p) := fun p hp ↦ by
    refine hstab p (hext hp).1 _ (fun v w ↦ ?_) ((norm_pertG_sub_le hc.le m p).trans hcε₁)
    simp only [pertG, add_apply, smul_apply, pertT_apply]
    rw [(isLorentzForm_kerrG (by norm_num) hM (hdom hp)).1 v w, mul_comm (v 1)]
  have hG : ContDiffOn ℝ ∞ (pertG M a c m) (devRegionO M a r₀ uf) :=
    sharp_contDiffOn_add_smul (E := Form) ((contDiffOn_kerrG (-1) M a).mono hdom)
      (contDiffOn_const.mul ((contDiff_bump m).comp_contDiffOn
        ((contDiffOn_outgoingV ha haM).mono hint)))
  let g : LorentzMetric ∞ (devRegionO M a r₀ uf) := LorentzMetric.ofField _ _ hL hG
  have hg : ∀ p ∈ devRegion M a r₀ uf, g.toField p = pertG M a c m p := fun p hp ↦
    LorentzMetric.ofField_toField _ _ hL hG hp
  refine ⟨g, ⟨?_, fun u hu n ↦ ?_⟩, fun u hu n ↦ ?_⟩
  · -- smallness on a slice
    refine ⟨(rMinus M a + r₀) / 2, ⟨by linarith [hr₀.1], by linarith [hr₀.1]⟩, fun u hu n ↦ ?_⟩
    have hmem := sharp_ray_mem ha haM (r := (rMinus M a + r₀) / 2) (r₀ := r₀)
      ⟨by linarith [hr₀.1], by linarith [hr₀.1]⟩ hu n
    simp only [hg _ hmem]
    exact (norm_pertG_sub_le hc.le m _).trans hcε
  · -- decay in `v`
    refine ⟨fun v ↦ (c * bumpDeriv m v) • pertT, ?_, fun v hv ↦ ?_, fun v₁ v₂ _ h12 ↦ ?_⟩
    · exact (sharp_continuous_smul (E := Form)
        (continuous_const.mul (continuous_bumpDeriv m))).continuousOn
    · refine sharp_hasDerivAt_smul (E := Form) ((hasDerivAt_bump hmpos v).const_mul c) ?_
      filter_upwards [Ioi_mem_nhds hv] with w hw
      have hw' : 2 * tortoise M a r₀ - u < w := hw
      have hrad := radiusOf_mem ha haM (u + w)
      have hlt : radiusOf M a (u + w) < r₀ := by
        rw [← (strictAntiOn_tortoise ha haM).lt_iff_gt hr₀ hrad]
        linarith [tortoise_radiusOf ha haM (u + w)]
      have hmem := sharp_ray_mem ha haM ⟨hrad.1, hlt⟩ hu n
      simp only [rayV]
      rw [hg _ hmem, pertG_sub, outgoingV_ray (hm0.trans hrad.1), tortoise_radiusOf ha haM,
        add_sub_cancel_left]
    · have e : ∀ v, ‖(c * bumpDeriv m v) • pertT‖ = (c * ‖pertT‖) * |bumpDeriv m v| := fun v ↦ by
        rw [sharp_norm_smul (E := Form), abs_mul, abs_of_pos hc]; ring
      simp only [e]
      exact (integral_weight_bumpDeriv_sq_le hmδ h12 _).trans hcA
  · -- blow-up
    refine ((tendsto_bumpDeriv_mul_atTop ha haM hmpos u).const_mul_atTop hc).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀.1] with r hr
    have hΔ := (Delta_neg haM ⟨hr.1, hr.2.trans hr₀.2⟩).ne
    have h1 : HasDerivAt (fun ρ ↦ c * bump m (2 * tortoise M a ρ - u))
        (c * (bumpDeriv m (2 * tortoise M a r - u) *
          (2 * ((r ^ 2 + a ^ 2) / Delta M a r)))) r :=
      ((hasDerivAt_bump hmpos _).comp r
        (((hasDerivAt_tortoise haM hΔ).const_mul 2).sub_const u)).const_mul c
    have h2 : (fun ρ ↦ g.toField (ray a u ρ n) (dir 1) (dir 1)
        - kerrG (-1) M a (ray a u ρ n) (dir 1) (dir 1))
        =ᶠ[𝓝 r] fun ρ ↦ c * bump m (2 * tortoise M a ρ - u) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with ρ hρ
      rw [hg _ (sharp_ray_mem ha haM hρ hu n)]
      simp only [pertG, add_apply, smul_apply, pertT_apply]
      rw [outgoingV_ray (hm0.trans hρ.1)]
      simp [dir]
    rw [(h1.congr_of_eventuallyEq h2).deriv, abs_mul c, abs_of_pos hc]

end KerrCH
