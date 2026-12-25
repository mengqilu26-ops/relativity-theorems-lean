/- The radial mass eqv_flux `ṁ + 4πr² e^{μ-λ} j` and its vanishing. -/
import EV.EquivAux1

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-! ### time intervals, one-sided derivatives -/

theorem TimeInt.eqv_mem_nhds {I : Set ℝ} (hI : TimeInt I) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) : I ∈ 𝓝 t := by
  obtain ⟨t', ht', hlt⟩ := hI.right t ht
  exact mem_of_superset (Icc_mem_nhds h0 hlt) (hI.icc t' ht')

theorem TimeInt.eqv_uniqueDiffOn {I : Set ℝ} (hI : TimeInt I) : UniqueDiffOn ℝ I := by
  refine uniqueDiffOn_convex (convex_iff_ordConnected.2 ⟨fun x hx y hy z hz => ?_⟩) ?_
  · exact hI.icc y hy ⟨(hI.nonneg x hx).trans hz.1, hz.2⟩
  · obtain ⟨t', ht', hlt⟩ := hI.right 0 hI.zero_mem
    refine ⟨t' / 2, mem_interior_iff_mem_nhds.2 (mem_of_superset (Icc_mem_nhds (a := 0) (b := t') ?_ ?_)
      (hI.icc t' ht'))⟩ <;> linarith

section general
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- time derivatives within `I` are continuous up to the boundary -/
theorem eqv_continuousOn_derivWithin_time {I : Set ℝ} (hI : TimeInt I) {S : Set E} {u : ℝ × E → G}
    (hu : ContDiffOn ℝ 1 u (I ×ˢ S)) {y : E} (hy : y ∈ S) :
    ContinuousOn (derivWithin (fun s => u (s, y)) I) I := by
  have : ContDiffOn ℝ 1 (fun s => u (s, y)) I :=
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, hy⟩
  exact this.continuousOn_derivWithin hI.eqv_uniqueDiffOn le_rfl

theorem eqv_differentiableAt_time {I : Set ℝ} (hI : TimeInt I) {u : ℝ × E → G} {S : Set E}
    (hu : ContDiffOn ℝ 1 u (I ×ˢ S)) {y : E} (hy : y ∈ S) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) :
    DifferentiableAt ℝ (fun s => u (s, y)) t := by
  have : ContDiffOn ℝ 1 (fun s => u (s, y)) I :=
    hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => ⟨hs, hy⟩
  exact (this.contDiffAt (hI.eqv_mem_nhds ht h0)).differentiableAt one_ne_zero

/-- interior time derivatives are continuous in the space variable -/
theorem eqv_continuous_deriv_time {I : Set ℝ} (hI : TimeInt I) {u : ℝ × E → G}
    (hu : ContDiffOn ℝ 1 u (I ×ˢ univ)) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) :
    Continuous (fun y => deriv (fun s => u (s, y)) t) := by
  have hn : ∀ y, I ×ˢ (univ : Set E) ∈ 𝓝 (t, y) := fun y =>
    prod_mem_nhds (hI.eqv_mem_nhds ht h0) univ_mem
  have h1 : (fun y => deriv (fun s => u (s, y)) t) = fun y => fderiv ℝ u (t, y) (1, 0) := by
    funext y
    have h2 : HasDerivAt (fun s : ℝ => (s, y)) ((1, 0) : ℝ × E) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (((hu.contDiffAt (hn y)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t h2).deriv
  rw [h1, continuous_iff_continuousAt]
  intro y
  have h3 : ContinuousAt (fderiv ℝ u) (t, y) :=
    ((hu.contDiffAt (hn y)).fderiv_right (m := 0) le_rfl).continuousAt
  exact (h3.comp (f := fun y => (t, y)) (Continuous.prodMk_right t).continuousAt).clm_apply
    continuousAt_const

end general

theorem eqv_const_of_deriv_zero {φ : ℝ → ℝ} (hc : ContinuousOn φ (Ici 0))
    (hd : ∀ r, 0 < r → HasDerivAt φ 0 r) {r : ℝ} (hr : 0 ≤ r) : φ r = φ 0 := by
  rcases hr.eq_or_lt with rfl | hr
  · rfl
  obtain ⟨c, -, h⟩ := exists_hasDerivAt_eq_slope φ (fun _ => 0) hr
    (hc.mono Icc_subset_Ici_self) fun x hx => hd x hx.1
  rw [eq_comm, div_eq_zero_iff] at h
  rcases h with h | h <;> linarith

/-! ### the eqv_flux -/

/-- `∂ₜ(m/r³)` -/
def eqv_mdot (f : ℝ → E3 → E3 → ℝ) (t : ℝ) (x : E3) : ℝ := deriv (fun τ => mm (f τ) x) t
/-- `∂ₜρ` -/
def eqv_rdot (f : ℝ → E3 → E3 → ℝ) (t : ℝ) (x : E3) : ℝ := deriv (fun τ => rho (f τ) x) t

/-- `ṁ + 4πr² e^{μ-λ} j` -/
def eqv_flux (f : ℝ → E3 → E3 → ℝ) (t r : ℝ) : ℝ :=
  r ^ 3 * eqv_mdot f t (r • e0) + 4 * π * (r ^ 2 * (AA (f t) (r • e0) * DD (f t) (r • e0)) * eqv_jr (f t) r)

section fam
variable {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ}

theorem Fam.eqv_cube_mdot (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (r : ℝ) :
    r ^ 3 * eqv_mdot f t (r • e0) = 4 * π * ∫ s in (0:ℝ)..r, s ^ 2 * eqv_rdot f t (s • e0) := by
  have h1 := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := fun s => s ^ 2 * eqv_rdot f t (s • e0)) r
  rw [zero_mul, one_mul] at h1
  rw [eqv_mdot, (h.hasDerivAt_mm hI ht h0 _).deriv, ← h1]
  simp only [mul_pow, mul_smul,
    show ∀ x, deriv (fun τ => rho (f τ) x) t = eqv_rdot f t x from fun _ => rfl]
  have h2 : ∀ s : ℝ, s ^ 2 * r ^ 2 * eqv_rdot f t (s • r • e0) = r ^ 2 * (s ^ 2 * eqv_rdot f t (s • r • e0)) :=
    fun s => by ring
  simp_rw [h2]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem Fam.eqv_hasDerivAt_cube_mdot (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (r : ℝ) :
    HasDerivAt (fun r => r ^ 3 * eqv_mdot f t (r • e0)) (4 * π * (r ^ 2 * eqv_rdot f t (r • e0))) r := by
  have hc : Continuous (fun s : ℝ => s ^ 2 * eqv_rdot f t (s • e0)) :=
    (continuous_id.pow 2).mul ((eqv_continuous_deriv_time hI (h.rho_c1 hI) ht h0).comp
      (continuous_id.smul continuous_const))
  simp_rw [h.eqv_cube_mdot hI ht h0]
  exact (hc.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul _

theorem Fam.eqv_continuous_flux (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) : Continuous (eqv_flux f t) := by
  obtain ⟨hc, F, R, P, -, -, -, hS⟩ := h.slice hI ht
  have h1 : Continuous (fun r => r ^ 3 * eqv_mdot f t (r • e0)) :=
    continuous_iff_continuousAt.2 fun r => (h.eqv_hasDerivAt_cube_mdot hI ht h0 r).continuousAt
  have h2 : Continuous (fun r : ℝ => AA (f t) (r • e0)) :=
    continuous_iff_continuousAt.2 fun r => (hS.eqv_AA_ray (hD t ht) r).continuousAt
  have h3 : Continuous (fun r : ℝ => DD (f t) (r • e0)) :=
    continuous_iff_continuousAt.2 fun r => (hS.eqv_DD_ray hc r).continuousAt
  have h4 : Continuous (eqv_jr (f t)) :=
    continuous_iff_continuousAt.2 fun r => (hS.eqv_jr_ray hc r).continuousAt
  exact h1.add (continuous_const.mul (((continuous_id.pow 2).mul (h2.mul h3)).mul h4))

theorem eqv_flux_zero (f : ℝ → E3 → E3 → ℝ) (t : ℝ) : eqv_flux f t 0 = 0 := by simp [eqv_flux]

theorem eqv_flux_algebra (A D M ρ p j j' b r q pi : ℝ) (hr : r ≠ 0) (hD : D ≠ 0)
    (hq : q = -(A * D) * (j' + 2 * j / r) - b * (ρ + p) - 2 * (A * (M + 4 * pi * p) * r) * j) :
    4 * pi * (r ^ 2 * q) + 4 * pi * ((2 * r * (A * D) + r ^ 2 * (4 * pi * A / D * ((ρ + p) * r) * D
      + A * ((2 * M - 8 * pi * ρ) * r))) * j + r ^ 2 * (A * D) * j')
      = -(4 * pi * r ^ 2 * (ρ + p) * (b + 4 * pi * A * (r * j))) := by
  subst hq; field_simp; ring

theorem Fam.eqv_hasDerivAt_flux (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) {r : ℝ} (hr : 0 < r) (b : ℝ)
    (hv : ∀ v, deriv (fun s => f s (r • e0) v) t
      = -(AA (f t) (r • e0) * DD (f t) (r • e0) *
          fderiv ℝ (unc (f t)) (r • e0, v) ((1 / en v) • v, 0))
        + (b * ⟪e0, v⟫ + (AA (f t) (r • e0) * (mm (f t) (r • e0) + 4 * π * prs (f t) (r • e0)) * r) * en v)
          * fderiv ℝ (unc (f t)) (r • e0, v) (0, e0)) :
    HasDerivAt (eqv_flux f t) (-(4 * π * r ^ 2 * (rho (f t) (r • e0) + prs (f t) (r • e0))
      * (b + 4 * π * AA (f t) (r • e0) * (r * eqv_jr (f t) r)))) r := by
  obtain ⟨hc, F, R, P, -, -, -, hS⟩ := h.slice hI ht
  have h1 := hS.eqv_moment hc hr (AA (f t) (r • e0) * DD (f t) (r • e0)) b
    (AA (f t) (r • e0) * (mm (f t) (r • e0) + 4 * π * prs (f t) (r • e0)) * r)
  simp_rw [← hv] at h1
  rw [← (h.hasDerivAt_rho hI ht h0 _).deriv] at h1
  have h2 := (((hasDerivAt_pow 2 r).mul ((hS.eqv_AA_ray (hD t ht) r).mul (hS.eqv_DD_ray hc r))).mul
    (hS.eqv_jr_ray hc r)).const_mul (4 * π)
  refine ((h.eqv_hasDerivAt_cube_mdot hI ht h0 r).add h2).congr_deriv ?_
  rw [← eqv_flux_algebra _ _ _ _ _ _ _ _ _ _ _ hr.ne' (hD t ht _).ne' h1]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.mul_apply]
  rfl

/-- the shift coefficient of the reduced system makes the eqv_flux vanish -/
theorem Fam.eqv_flux_eq_zero_of_red (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t)
    (hv : ∀ r, 0 < r → ∀ v, deriv (fun s => f s (r • e0) v) t
      = -(AA (f t) (r • e0) * DD (f t) (r • e0) *
          fderiv ℝ (unc (f t)) (r • e0, v) ((1 / en v) • v, 0))
        + (-(4 * π * AA (f t) (r • e0) * (r * eqv_jr (f t) r)) * ⟪e0, v⟫
          + (AA (f t) (r • e0) * (mm (f t) (r • e0) + 4 * π * prs (f t) (r • e0)) * r) * en v)
          * fderiv ℝ (unc (f t)) (r • e0, v) (0, e0)) {r : ℝ} (hr : 0 ≤ r) : eqv_flux f t r = 0 := by
  rw [← eqv_flux_zero f t]
  refine eqv_const_of_deriv_zero (h.eqv_continuous_flux hI hD ht h0).continuousOn (fun s hs => ?_) hr
  refine (h.eqv_hasDerivAt_flux hI hD ht h0 hs _ (hv s hs)).congr_deriv ?_
  ring

/-- so does the coefficient `λ̇ = r² ∂ₜ(m/r³)/D` of the original system -/
theorem Fam.eqv_flux_eq_zero_of_sol (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x)
    {t : ℝ} (ht : t ∈ I) (h0 : 0 < t)
    (hv : ∀ r, 0 < r → ∀ v, deriv (fun s => f s (r • e0) v) t
      = -(AA (f t) (r • e0) * DD (f t) (r • e0) *
          fderiv ℝ (unc (f t)) (r • e0, v) ((1 / en v) • v, 0))
        + (r ^ 2 * eqv_mdot f t (r • e0) / DD (f t) (r • e0) * ⟪e0, v⟫
          + (AA (f t) (r • e0) * (mm (f t) (r • e0) + 4 * π * prs (f t) (r • e0)) * r) * en v)
          * fderiv ℝ (unc (f t)) (r • e0, v) (0, e0)) {r : ℝ} (hr : 0 ≤ r) : eqv_flux f t r = 0 := by
  obtain ⟨hc, F, R, P, -, -, -, hS⟩ := h.slice hI ht
  have hA : Continuous (fun r : ℝ => AA (f t) (r • e0)) :=
    continuous_iff_continuousAt.2 fun r => (hS.eqv_AA_ray (hD t ht) r).continuousAt
  have key : eqv_flux f t r * AA (f t) (r • e0) = eqv_flux f t 0 * AA (f t) ((0:ℝ) • e0) := by
    refine eqv_const_of_deriv_zero (φ := fun r => eqv_flux f t r * AA (f t) (r • e0))
      ((h.eqv_continuous_flux hI hD ht h0).mul hA).continuousOn (fun s hs => ?_) hr
    refine ((h.eqv_hasDerivAt_flux hI hD ht h0 hs _ (hv s hs)).mul (hS.eqv_AA_ray (hD t ht) s)).congr_deriv ?_
    have h1 := (hD t ht (s • e0)).ne'
    have h2 := hs.ne'
    simp only [eqv_flux]
    field_simp
    ring
  rw [eqv_flux_zero, zero_mul, mul_eq_zero] at key
  exact key.resolve_right (Slice.AA_pos _).ne'

/-- consequence for `∂ₜ(m/r³)` -/
theorem eqv_mdot_of_flux {t r : ℝ} (hr : 0 < r) (hf : eqv_flux f t r = 0) :
    r ^ 2 * eqv_mdot f t (r • e0) = -(4 * π * (AA (f t) (r • e0) * DD (f t) (r • e0)) * (r * eqv_jr (f t) r)) := by
  have h1 : r * (r ^ 2 * eqv_mdot f t (r • e0)
      + (4 * π * (AA (f t) (r • e0) * DD (f t) (r • e0)) * (r * eqv_jr (f t) r))) = 0 := by
    rw [← hf, eqv_flux]; ring
  have := (mul_eq_zero.1 h1).resolve_left hr.ne'
  linarith

end fam

end EV
