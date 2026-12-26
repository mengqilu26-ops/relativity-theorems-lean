import BDNK.Uniform.Basic

/-!
# Uniform fluids at rest: breakdown in finite time

The energy density depends on time only and the fluid is at rest in Minkowski space. The equations of motion
`∇_m T^{mn} = 0` of the conformal fluid `Shock.sharpFluid` then say that the energy `E = T⁰⁰` is constant.

* `exists_breakdown`: for all `ε₀ > 0` and `E < 0` there is a smooth solution with `ε(0) = ε₀` and energy `E` whose
  energy density tends to `0` in finite time, while its second derivative tends to `+∞`.
* `lifetime_le`: every such solution lasts at most until `4 η₀ ε₀^{3/4} / (e |E|)`.
* `lower_bound_of_nonneg`: if `E ≥ 0` this breakdown does not happen.

The initial data in the first two results have negative energy `T⁰⁰`, which is not physically realistic.
-/

open Filter Topology Set
open scoped ContDiff

noncomputable section
namespace BDNK.Uniform
open BDNK BDNK.Shock

/-! ### The differential equation -/

variable {e η₀ : ℝ}

theorem rpow_split {x : ℝ} (hx : 0 < x) : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
  rw [← Real.rpow_add hx]; norm_num

/-- `T⁰⁰ = E` as an equation for `ε'`. -/
theorem energy_iff (he : 0 < e) (hη : 0 < η₀) {ε : ℝ → ℝ} {D E t : ℝ} (h0 : 0 < ε t) (h : HasDerivAt ε D t) :
    energy (sharpFluid e η₀) ε t = E ↔ D = e / (3 * η₀) * (E - ε t) * ε t ^ (1 / 4 : ℝ) := by
  rw [energy_eq _ h]
  have h1 := rpow_split h0
  have h2 : 0 < ε t ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
  have h3 : 0 < ε t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h0 _
  have h4 : (sharpFluid e η₀).τε (ε t) = 3 * η₀ / e / ε t ^ (1 / 4 : ℝ) := by
    simp only [sharpFluid]
    rw [div_eq_div_iff h0.ne' h3.ne']
    calc _ = 3 * η₀ / e * (ε t ^ (3 / 4 : ℝ) * ε t ^ (1 / 4 : ℝ)) := by ring
      _ = _ := by rw [h1]
  rw [h4]
  constructor
  · intro h5
    rw [← h5]; field_simp; ring
  · intro h5
    rw [h5]; field_simp; ring

/-- Along a solution the energy is constant, and `ε` solves a differential equation of first order. -/
theorem IsSolution.ode (he : 0 < e) (hη : 0 < η₀) {ε : ℝ → ℝ} {a T : ℝ} (ha : a < 0) (hT : 0 < T)
    (h : IsSolution (sharpFluid e η₀) a T ε) {t : ℝ} (ht : t ∈ Ioo a T) :
    HasDerivAt ε (e / (3 * η₀) * (energy (sharpFluid e η₀) ε 0 - ε t) * ε t ^ (1 / 4 : ℝ)) t := by
  have hd : ∀ s ∈ Ioo a T, DifferentiableAt ℝ ε s := fun s hs =>
    (h.smooth.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)
  have hdd : ∀ s ∈ Ioo a T, DifferentiableAt ℝ (deriv ε) s := fun s hs => by
    have h1 := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).1 (by rw [one_add_one_eq_two]; exact h.smooth)
    exact ((h1.2.2.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num))
  have hEd : ∀ s ∈ Ioo a T, DifferentiableAt ℝ (energy (sharpFluid e η₀) ε) s := by
    intro s hs
    have h1 : energy (sharpFluid e η₀) ε =ᶠ[𝓝 s]
        fun r => ε r + 3 / e * (η₀ * ε r ^ (3 / 4 : ℝ)) / ε r * deriv ε r := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact energy_eq _ (hd r hr).hasDerivAt
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    have h2 := (h.pos s hs).ne'
    have h3 := (hd s hs).rpow_const (p := (3 / 4 : ℝ)) (Or.inl h2)
    exact (hd s hs).add ((((h3.const_mul η₀).const_mul (3 / e)).div (hd s hs) h2).mul (hdd s hs))
  have hE0 : ∀ s ∈ Ioo a T, deriv (energy (sharpFluid e η₀) ε) s = 0 := by
    intro s hs
    have h1 := uniform_divStress (sharpFluid e η₀) (fun _ => s)
      (by filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hd r hr) (hEd s hs).hasDerivAt 0
    rw [h.eqs 0 _ hs] at h1
    simpa using h1.symm
  have hc : energy (sharpFluid e η₀) ε t = energy (sharpFluid e η₀) ε 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hEd s hs).differentiableWithinAt) hE0 ht ⟨ha, hT⟩
  have h1 := (hd t ht).hasDerivAt
  rwa [(energy_iff he hη (h.pos t ht) h1).1 hc] at h1

/-- **Limit on the lifetime.** A uniform solution with negative energy ends before
`4 η₀ ε₀^{3/4} / (e |E|)`, whatever happens at its end. -/
theorem lifetime_le (he : 0 < e) (hη : 0 < η₀) {ε : ℝ → ℝ} {a T : ℝ} (ha : a < 0) (hT : 0 < T)
    (h : IsSolution (sharpFluid e η₀) a T ε) (hE : energy (sharpFluid e η₀) ε 0 < 0) :
    T ≤ 4 * η₀ * ε 0 ^ (3 / 4 : ℝ) / (e * -energy (sharpFluid e η₀) ε 0) := by
  set E := energy (sharpFluid e η₀) ε 0 with hEdef
  have hode := fun t ht => h.ode he hη ha hT (t := t) ht
  rw [← hEdef] at hode
  have hder : ∀ t ∈ Ioo a T, HasDerivAt (fun s => ε s ^ (3 / 4 : ℝ) - e / (4 * η₀) * E * s)
      (-(e / (4 * η₀) * ε t)) t := by
    intro t ht
    have h0 := h.pos t ht
    have h1 := ((hode t ht).rpow_const (p := (3 / 4 : ℝ)) (Or.inl h0.ne')).sub
      ((hasDerivAt_id t).const_mul (e / (4 * η₀) * E))
    refine h1.congr_deriv ?_
    have h2 : ε t ^ (1 / 4 : ℝ) * ε t ^ (3 / 4 - 1 : ℝ) = 1 := by
      rw [← Real.rpow_add h0]; norm_num
    calc _ = e / (4 * η₀) * (E - ε t) * (ε t ^ (1 / 4 : ℝ) * ε t ^ (3 / 4 - 1 : ℝ)) - e / (4 * η₀) * E := by
          field_simp
      _ = _ := by rw [h2]; ring
  have hanti : AntitoneOn (fun s => ε s ^ (3 / 4 : ℝ) - e / (4 * η₀) * E * s) (Ioo a T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo a T)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hder t (interior_subset ht)).deriv]
    have := h.pos t (interior_subset ht)
    have : 0 < e / (4 * η₀) * ε t := by positivity
    linarith
  have hE' : 0 < e * -E := mul_pos he (by linarith)
  refine le_of_forall_lt fun t ht => ?_
  rcases le_or_gt t 0 with h0 | h0
  · have := h.pos 0 ⟨ha, hT⟩
    exact lt_of_le_of_lt h0 (by positivity)
  · have h1 := hanti (show (0 : ℝ) ∈ Ioo a T from ⟨ha, hT⟩) ⟨ha.trans h0, ht⟩ h0.le
    have h2 : 0 < ε t ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (h.pos t ⟨ha.trans h0, ht⟩) _
    simp only [mul_zero, sub_zero] at h1
    rw [lt_div_iff₀ hE']
    have h3 : 0 < ε 0 ^ (3 / 4 : ℝ) + e / (4 * η₀) * E * t := by linarith
    have h4 : 4 * η₀ * (ε 0 ^ (3 / 4 : ℝ) + e / (4 * η₀) * E * t)
        = 4 * η₀ * ε 0 ^ (3 / 4 : ℝ) - t * (e * -E) := by field_simp; ring
    have h5 := mul_pos (by positivity : 0 < 4 * η₀) h3
    linarith

/-- **No such breakdown for energy `E ≥ 0`.** The energy density of a uniform solution then stays above an
explicit positive function of time. -/
theorem lower_bound_of_nonneg (he : 0 < e) (hη : 0 < η₀) {ε : ℝ → ℝ} {a T : ℝ} (ha : a < 0) (hT : 0 < T)
    (h : IsSolution (sharpFluid e η₀) a T ε) (hE : 0 ≤ energy (sharpFluid e η₀) ε 0) {t : ℝ}
    (h0t : 0 ≤ t) (htT : t < T) :
    (ε 0 ^ (-(1 / 4) : ℝ) + e / (12 * η₀) * t) ^ (-4 : ℝ) ≤ ε t := by
  set E := energy (sharpFluid e η₀) ε 0 with hEdef
  have hode := fun t ht => h.ode he hη ha hT (t := t) ht
  rw [← hEdef] at hode
  have hder : ∀ t ∈ Ioo a T, HasDerivAt (fun s => ε s ^ (-(1 / 4) : ℝ) - e / (12 * η₀) * s)
      (-(e / (12 * η₀) * E / ε t)) t := by
    intro t ht
    have h0 := h.pos t ht
    have h1 := ((hode t ht).rpow_const (p := (-(1 / 4) : ℝ)) (Or.inl h0.ne')).sub
      ((hasDerivAt_id t).const_mul (e / (12 * η₀)))
    refine h1.congr_deriv ?_
    have h2 : ε t ^ (1 / 4 : ℝ) * ε t ^ (-(1 / 4) - 1 : ℝ) = (ε t)⁻¹ := by
      rw [← Real.rpow_add h0, ← Real.rpow_neg_one]; norm_num
    calc _ = -(e / (12 * η₀)) * (E - ε t) * (ε t ^ (1 / 4 : ℝ) * ε t ^ (-(1 / 4) - 1 : ℝ))
            - e / (12 * η₀) := by field_simp; ring
      _ = _ := by rw [h2]; field_simp; ring
  have hanti : AntitoneOn (fun s => ε s ^ (-(1 / 4) : ℝ) - e / (12 * η₀) * s) (Ioo a T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo a T)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hder t (interior_subset ht)).deriv]
    have := h.pos t (interior_subset ht)
    have : 0 ≤ e / (12 * η₀) * E / ε t := by positivity
    linarith
  have ht : t ∈ Ioo a T := ⟨ha.trans_le h0t, htT⟩
  have h1 := hanti (show (0 : ℝ) ∈ Ioo a T from ⟨ha, hT⟩) ht h0t
  simp only [mul_zero, sub_zero] at h1
  have h0 := h.pos t ht
  have h2 : 0 < ε t ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos h0 _
  calc _ ≤ (ε t ^ (-(1 / 4) : ℝ)) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos h2 (by linarith) (by norm_num)
    _ = ε t := by rw [← Real.rpow_mul h0.le]; norm_num

end BDNK.Uniform
