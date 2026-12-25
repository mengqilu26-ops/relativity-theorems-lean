import EinsteinVlasov.Basic

/-! # Algebra of a metric close to Minkowski: momenta, energies and the geodesic acceleration -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

variable {g : Spacetime → Bil Spacetime} {z z' v v' w : Spacetime}

/-! Auxiliary lemmas live in the namespace `Kin`. -/

namespace Kin
end Kin
open Kin

/-! ### Elementary estimates -/

theorem Kin.abs_bil_le (B : Bil Spacetime) (u v : Spacetime) : |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact B.le_opNorm₂ u v

theorem Kin.abs_trilin_le (B : Spacetime →L[ℝ] Bil Spacetime) (w u v : Spacetime) :
    |B w u v| ≤ ‖B‖ * ‖w‖ * ‖u‖ * ‖v‖ := by
  refine (abs_bil_le (B w) u v).trans ?_
  have := B.le_opNorm w
  gcongr

theorem Kin.norm_st_eq (v : Spacetime) : ‖v‖ = max |v.1| ‖v.2‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs]

theorem Kin.norm_dt : ‖dt‖ = 1 := by
  simp [dt, Prod.norm_def]

theorem Kin.norm_st_sq_le (v : Spacetime) : ‖v‖ ^ 2 ≤ v.1 ^ 2 + ‖v.2‖ ^ 2 := by
  rw [norm_st_eq]
  rcases max_cases |v.1| ‖v.2‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · rw [sq_abs]; nlinarith [sq_nonneg ‖v.2‖]
  · nlinarith [sq_nonneg v.1]

theorem Kin.metric_apply (u v : Spacetime) :
    g z u v = -(u.1 * v.1) + ⟪u.2, v.2⟫ + (g z - eta) u v := by
  rw [← eta_apply]; simp

theorem Kin.abs_metric_sub_le (u v : Spacetime) :
    |g z u v - (-(u.1 * v.1) + ⟪u.2, v.2⟫)| ≤ ‖g z - eta‖ * ‖u‖ * ‖v‖ := by
  rw [metric_apply u v, add_sub_cancel_left]
  exact abs_bil_le _ _ _

theorem Kin.abs_metric_self_sub_le (v : Spacetime) :
    |g z v v - (-v.1 ^ 2 + ‖v.2‖ ^ 2)| ≤ ‖g z - eta‖ * ‖v‖ ^ 2 := by
  have := abs_metric_sub_le (g := g) (z := z) v v
  rw [real_inner_self_eq_norm_sq] at this
  calc _ = |g z v v - (-(v.1 * v.1) + ‖v.2‖ ^ 2)| := by ring_nf
    _ ≤ _ := this
    _ = _ := by ring

/-- Reflection in time, used to test the metric. -/
def Kin.tref (v : Spacetime) : Spacetime := (-v.1, v.2)

theorem Kin.norm_tref (v : Spacetime) : ‖tref v‖ = ‖v‖ := by
  simp [tref, Prod.norm_def]

theorem Kin.metric_tref_ge (hz : ‖g z - eta‖ ≤ 1 / 100) (v : Spacetime) :
    99 / 100 * ‖v‖ ^ 2 ≤ g z v (tref v) := by
  have h1 := abs_metric_sub_le (g := g) (z := z) v (tref v)
  rw [norm_tref] at h1
  have h2 : -(v.1 * (tref v).1) + ⟪v.2, (tref v).2⟫ = v.1 ^ 2 + ‖v.2‖ ^ 2 := by
    simp only [tref, real_inner_self_eq_norm_sq]; ring
  rw [h2] at h1
  have h3 := norm_st_sq_le v
  have h4 := (abs_le.1 h1).1
  nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖v‖)]

theorem Kin.norm_le_of_metric (hz : ‖g z - eta‖ ≤ 1 / 100) (a : Spacetime) {C : ℝ} (hC : 0 ≤ C)
    (h : g z a (tref a) ≤ C * ‖a‖) : ‖a‖ ≤ 100 / 99 * C := by
  have h1 := metric_tref_ge hz a
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have : 99 / 100 * ‖a‖ ≤ C := by
      by_contra hc
      push Not at hc
      nlinarith
    linarith

theorem Kin.comp_zero' (v : Spacetime) : comp v 0 = v.1 := rfl

theorem Kin.comp_succ' (v : Spacetime) (i : Fin 3) : comp v i.succ = v.2 i := rfl

theorem Kin.stBasis_succ (i : Fin 3) : stBasis i.succ = (0, spaceBasis i) := rfl

theorem Kin.st_sum_eq (c : Fin 4 → ℝ) :
    ∑ μ, c μ • stBasis μ = (c 0, WithLp.toLp 2 fun i : Fin 3 => c i.succ) := by
  rw [Fin.sum_univ_succ]
  simp only [stBasis_succ, show stBasis 0 = (1, 0) from rfl]
  ext i
  · simp [Prod.fst_sum]
  · fin_cases i <;> simp [spaceBasis, Fin.sum_univ_three]

theorem Kin.comp_sum (v : Spacetime) : ∑ μ, comp v μ • stBasis μ = v := by
  rw [st_sum_eq]
  rfl

theorem Kin.norm_stBasis (μ : Fin 4) : ‖stBasis μ‖ = 1 := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [stBasis, Prod.norm_def]
  · simp [stBasis, spaceBasis, Prod.norm_def]

theorem Kin.comp_st_sum (c : Fin 4 → ℝ) (μ : Fin 4) : comp (∑ ν, c ν • stBasis ν) μ = c μ := by
  rw [st_sum_eq]
  refine Fin.cases ?_ (fun i => ?_) μ
  · rfl
  · rfl

theorem Kin.stBasis_zero : stBasis 0 = dt := rfl

/-! ### Statements -/

theorem MetricDecay.norm_sub_eta_le {ε δ : ℝ} (h : MetricDecay g ε δ) (hε : 0 ≤ ε) (hδ : δ ≤ 1)
    (hz : 0 ≤ z.1) : ‖g z - eta‖ ≤ ε := by
  obtain ⟨t, x⟩ := z
  simp only at hz
  refine (h.h_le t x hz).trans ?_
  have h1 : (1 + t) ^ δ ≤ 1 + t := by
    calc (1 + t) ^ δ ≤ (1 + t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ
      _ = 1 + t := Real.rpow_one _
  have h2 := norm_nonneg x
  rw [div_le_iff₀ (by positivity)]
  gcongr
  linarith

theorem isUnit_det_gDown (hz : ‖g z - eta‖ ≤ 1 / 100) :
    IsUnit (Coord.gDown stBasis g z).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hc
  set a : Spacetime := ∑ μ, c μ • stBasis μ with ha
  have h1 : ∀ w, g z a w = 0 := by
    intro w
    rw [← comp_sum w, map_sum]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [map_smul, ha, map_sum, sum_apply]
    have := congrFun hc0 ν
    simp only [Matrix.vecMul, dotProduct, Coord.gDown, Matrix.of_apply, Pi.zero_apply] at this
    simp only [map_smul, smul_apply, smul_eq_mul, this, mul_zero]
  have h2 : ‖a‖ ≤ 100 / 99 * 0 := norm_le_of_metric hz a le_rfl (by rw [h1]; simp)
  have h3 : a = 0 := norm_le_zero_iff.1 (by simpa using h2)
  funext μ
  rw [← comp_st_sum c μ, ← ha, h3]
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [comp]

theorem Kin.norm_eta_le : ∀ u v : Spacetime, |eta u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  intro u v
  rw [eta_apply]
  have h1 : |u.1| ≤ ‖u‖ := by rw [norm_st_eq]; exact le_max_left _ _
  have h2 : |v.1| ≤ ‖v‖ := by rw [norm_st_eq]; exact le_max_left _ _
  have h3 : ‖u.2‖ ≤ ‖u‖ := by rw [norm_st_eq]; exact le_max_right _ _
  have h4 : ‖v.2‖ ≤ ‖v‖ := by rw [norm_st_eq]; exact le_max_right _ _
  have h5 := abs_real_inner_le_norm u.2 v.2
  have h6 : |u.1 * v.1| ≤ ‖u‖ * ‖v‖ := by rw [abs_mul]; gcongr
  have h7 : ‖u.2‖ * ‖v.2‖ ≤ ‖u‖ * ‖v‖ := by gcongr
  calc |-(u.1 * v.1) + ⟪u.2, v.2⟫| ≤ |-(u.1 * v.1)| + |⟪u.2, v.2⟫| := abs_add_le _ _
    _ ≤ _ := by rw [abs_neg]; linarith

theorem Kin.abs_eta_stBasis_le (μ ν : Fin 4) : |eta (stBasis μ) (stBasis ν)| ≤ 1 := by
  rw [eta_apply]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · simp [stBasis]
  · simp [stBasis]
  · simp [stBasis]
  · simp only [stBasis_succ, spaceBasis]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]

theorem abs_det_gDown_le (hz : ‖g z - eta‖ ≤ 1 / 100) :
    |(Coord.gDown stBasis g z).det| ≤ 100 := by
  have h1 : ∀ μ ν, |Coord.gDown stBasis g z μ ν| ≤ 101 / 100 := by
    intro μ ν
    have h2 := abs_bil_le (g z - eta) (stBasis μ) (stBasis ν)
    rw [norm_stBasis, norm_stBasis] at h2
    have h3 : Coord.gDown stBasis g z μ ν
        = eta (stBasis μ) (stBasis ν) + (g z - eta) (stBasis μ) (stBasis ν) := by
      simp [Coord.gDown]
    rw [h3]
    refine (abs_add_le _ _).trans ?_
    linarith [abs_eta_stBasis_le μ ν]
  have h := Matrix.det_le (A := Coord.gDown stBasis g z) (abv := AbsoluteValue.abs)
    (x := 101 / 100) h1
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin] at h
  refine h.trans ?_
  norm_num [Nat.factorial]

theorem isLorentzAt_of_near (hsymm : ∀ u v, g z u v = g z v u) (hz : ‖g z - eta‖ ≤ 1 / 100) :
    IsLorentzAt g z := by
  have htt : g z dt dt ≤ -99 / 100 := by
    have h := abs_metric_self_sub_le (g := g) (z := z) dt
    rw [norm_dt] at h
    simp only [dt, norm_zero] at h
    have := (abs_le.1 h).2
    simp only [dt]
    linarith
  refine ⟨hsymm, by linarith, ?_, ?_⟩
  · intro v hv h0
    have h1 := abs_metric_sub_le (g := g) (z := z) dt v
    rw [h0, norm_dt] at h1
    simp only [dt, inner_zero_left] at h1
    have h1' : |v.1| ≤ ‖g z - eta‖ * ‖v‖ := by
      calc |v.1| = |0 - (-(1 * v.1) + 0)| := by ring_nf
        _ ≤ _ := h1
        _ = _ := by ring
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h2 : |v.1| ≤ 1 / 100 * ‖v‖ := h1'.trans (by gcongr)
    have h3 : ‖v‖ = ‖v.2‖ := by
      rw [norm_st_eq] at h2 ⊢
      rcases max_cases |v.1| ‖v.2‖ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at h2
        have : |v.1| = 0 := by linarith [abs_nonneg v.1]
        exfalso
        rw [norm_st_eq, h] at hvp
        linarith
      · exact h
    have h4 := (abs_le.1 (abs_metric_self_sub_le (g := g) (z := z) v)).1
    have h5 : v.1 ^ 2 ≤ (1 / 100 * ‖v‖) ^ 2 := by rw [← sq_abs]; gcongr
    rw [← h3] at h4
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖v‖), sq_pos_of_pos hvp]
  · intro x hx
    have h4 := (abs_le.1 (abs_metric_self_sub_le (g := g) (z := z) (0, x))).1
    have h3 : ‖((0, x) : Spacetime)‖ = ‖x‖ := by simp [Prod.norm_def]
    rw [h3] at h4
    simp only at h4
    have hvp : 0 < ‖x‖ := norm_pos_iff.2 hx
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖x‖), sq_pos_of_pos hvp]

theorem Kin.comp_smul' (c : ℝ) (v : Spacetime) (μ : Fin 4) : comp (c • v) μ = c * comp v μ := by
  refine Fin.cases ?_ (fun i => ?_) μ <;> simp [comp]

theorem Kin.pd_gDown (hd : DifferentiableAt ℝ g z) (α β ν : Fin 4) :
    Coord.pd stBasis α (fun y => Coord.gDown stBasis g y β ν) z
      = fderiv ℝ g z (stBasis α) (stBasis β) (stBasis ν) := by
  simp only [Coord.pd, Coord.gDown, Matrix.of_apply]
  have h1 : HasFDerivAt (fun y => g y (stBasis β)) ((fderiv ℝ g z).flip (stBasis β)) z := by
    have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (stBasis β) z)
    simpa using this
  have h2 := h1.clm_apply (hasFDerivAt_const (stBasis ν) z)
  rw [h2.fderiv]
  simp

theorem Kin.gUp_mul_gDown (hz : ‖g z - eta‖ ≤ 1 / 100) (hsymm : ∀ u v, g z u v = g z v u)
    (ν ρ : Fin 4) :
    ∑ μ, Coord.gUp stBasis g z μ ν * g z (stBasis μ) (stBasis ρ) = if ν = ρ then 1 else 0 := by
  have h1 : (Coord.gDown stBasis g z).transpose = Coord.gDown stBasis g z := by
    ext μ κ
    simp only [Matrix.transpose_apply, Coord.gDown, Matrix.of_apply]
    exact hsymm _ _
  have h2 : (Coord.gUp stBasis g z).transpose * Coord.gDown stBasis g z = 1 := by
    rw [Coord.gUp, Matrix.transpose_nonsing_inv, h1]
    exact Matrix.nonsing_inv_mul _ (isUnit_det_gDown hz)
  have h3 := congrFun (congrFun h2 ν) ρ
  rw [Matrix.mul_apply, Matrix.one_apply] at h3
  simpa [Coord.gDown] using h3

/-- The lowered acceleration (without the metric inverse). -/
def Kin.accelDown (g : Spacetime → Bil Spacetime) (z v w : Spacetime) : ℝ :=
  (1 / 2) * fderiv ℝ g z w v v - fderiv ℝ g z v v w

theorem Kin.trilin_expand (B : Spacetime →L[ℝ] Bil Spacetime) (v u w : Spacetime) :
    ∑ α, ∑ β, comp v α * comp u β * B (stBasis α) (stBasis β) w = B v u w := by
  conv_rhs => rw [← comp_sum v, ← comp_sum u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem Kin.trilin_expand' (B : Spacetime →L[ℝ] Bil Spacetime) (v u w : Spacetime) :
    ∑ α, ∑ β, comp v α * comp u β * B w (stBasis α) (stBasis β) = B w v u := by
  conv_rhs => rw [← comp_sum v, ← comp_sum u]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem Kin.christoffel_contract (hd : DifferentiableAt ℝ g z) (v : Spacetime) (μ : Fin 4) :
    -∑ α, ∑ β, Coord.christoffel stBasis g μ α β z * comp v α * comp v β
      = ∑ ν, Coord.gUp stBasis g z μ ν * accelDown g z v (stBasis ν) := by
  simp only [Coord.christoffel, pd_gDown hd]
  have h1 : ∀ ν, accelDown g z v (stBasis ν) = -(1 / 2) * ∑ α, ∑ β, comp v α * comp v β *
      (fderiv ℝ g z (stBasis α) (stBasis β) (stBasis ν)
        + fderiv ℝ g z (stBasis β) (stBasis α) (stBasis ν)
        - fderiv ℝ g z (stBasis ν) (stBasis α) (stBasis β)) := by
    intro ν
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [trilin_expand, trilin_expand']
    rw [Finset.sum_comm (f := fun α β => comp v α * comp v β *
      fderiv ℝ g z (stBasis β) (stBasis α) (stBasis ν))]
    have : ∑ β, ∑ α, comp v α * comp v β * fderiv ℝ g z (stBasis β) (stBasis α) (stBasis ν)
        = fderiv ℝ g z v v (stBasis ν) := by
      rw [← trilin_expand]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [this, accelDown]
    ring
  simp only [h1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => by ring

theorem Kin.metric_accel (hsymm : ∀ u v, g z u v = g z v u) (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hd : DifferentiableAt ℝ g z) (v : Spacetime) (ρ : Fin 4) :
    g z (accel g z v) (stBasis ρ) = accelDown g z v (stBasis ρ) := by
  simp only [accel, christoffel_contract hd, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ ν, ∑ μ, Coord.gUp stBasis g z μ ν * accelDown g z v (stBasis ν)
      * g z (stBasis μ) (stBasis ρ) = accelDown g z v (stBasis ν) * if ν = ρ then 1 else 0 := by
    intro ν
    rw [← gUp_mul_gDown hz hsymm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  simp [this]

/-- The defining (Koszul) property of the geodesic acceleration:
`g(accel v, w) = ½ (∂_w g)(v,v) - (∂_v g)(v,w)`. -/
theorem accel_spec (hsymm : ∀ u v, g z u v = g z v u) (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hd : DifferentiableAt ℝ g z) (v w : Spacetime) :
    g z (accel g z v) w = (1 / 2) * fderiv ℝ g z w v v - fderiv ℝ g z v v w := by
  have h1 := metric_accel hsymm hz hd v
  conv_lhs => rw [← comp_sum w]
  conv_rhs => rw [← comp_sum w]
  simp only [map_sum, map_smul, h1, accelDown, sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun μ _ => by ring

theorem accel_smul (c : ℝ) (z v : Spacetime) : accel g z (c • v) = c ^ 2 • accel g z v := by
  simp only [accel, Finset.smul_sum, smul_smul, comp_smul']
  refine Finset.sum_congr rfl fun μ _ => ?_
  congr 1
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

theorem Kin.abs_accelDown_le (g : Spacetime → Bil Spacetime) (z v w : Spacetime) :
    |accelDown g z v w| ≤ 3 / 2 * ‖fderiv ℝ g z‖ * ‖v‖ ^ 2 * ‖w‖ := by
  have h1 := abs_trilin_le (fderiv ℝ g z) w v v
  have h2 := abs_trilin_le (fderiv ℝ g z) v v w
  unfold accelDown
  rw [abs_le] at *
  constructor <;> nlinarith

theorem norm_accel_le (hsymm : ∀ u v, g z u v = g z v u) (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hd : DifferentiableAt ℝ g z) (v : Spacetime) :
    ‖accel g z v‖ ≤ 8 * ‖fderiv ℝ g z‖ * ‖v‖ ^ 2 := by
  have h1 : ‖accel g z v‖ ≤ 100 / 99 * (3 / 2 * ‖fderiv ℝ g z‖ * ‖v‖ ^ 2) := by
    refine norm_le_of_metric hz _ (by positivity) ?_
    rw [accel_spec hsymm hz hd]
    have := (abs_le.1 (abs_accelDown_le g z v (tref (accel g z v)))).2
    rwa [norm_tref] at this
  have : 0 ≤ ‖fderiv ℝ g z‖ * ‖v‖ ^ 2 := by positivity
  linarith

theorem Kin.abs_trilin_sub_le (B B' : Spacetime →L[ℝ] Bil Spacetime) (a b c a' b' c' : Spacetime) :
    |B a b c - B' a' b' c'| ≤ ‖B - B'‖ * ‖a‖ * ‖b‖ * ‖c‖ + ‖B'‖ * ‖a - a'‖ * ‖b‖ * ‖c‖
      + ‖B'‖ * ‖a'‖ * ‖b - b'‖ * ‖c‖ + ‖B'‖ * ‖a'‖ * ‖b'‖ * ‖c - c'‖ := by
  have h : B a b c - B' a' b' c' = (B - B') a b c + B' (a - a') b c + B' a' (b - b') c
      + B' a' b' (c - c') := by
    simp only [map_sub, sub_apply]; ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> exact abs_trilin_le _ _ _ _

theorem norm_accel_sub_le (hsymm : ∀ u v, g z u v = g z v u) (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hd : DifferentiableAt ℝ g z) (hsymm' : ∀ u v, g z' u v = g z' v u)
    (hz' : ‖g z' - eta‖ ≤ 1 / 100) (hd' : DifferentiableAt ℝ g z') (v v' : Spacetime) :
    ‖accel g z v - accel g z' v'‖ ≤
      8 * (‖fderiv ℝ g z - fderiv ℝ g z'‖ * ‖v‖ ^ 2
        + ‖fderiv ℝ g z'‖ * (‖v‖ + ‖v'‖) * ‖v - v'‖
        + 8 * ‖g z - g z'‖ * ‖fderiv ℝ g z'‖ * ‖v'‖ ^ 2) := by
  set D := fderiv ℝ g z with hD
  set D' := fderiv ℝ g z' with hD'
  set d := accel g z v - accel g z' v' with hdd
  have ha' := norm_accel_le hsymm' hz' hd' v'
  rw [← hD'] at ha'
  set X := ‖D - D'‖ * ‖v‖ ^ 2 + ‖D'‖ * (‖v‖ + ‖v'‖) * ‖v - v'‖ with hX
  set Y := 8 * ‖g z - g z'‖ * ‖D'‖ * ‖v'‖ ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have h1 : ‖d‖ ≤ 100 / 99 * (3 / 2 * X + Y) := by
    refine norm_le_of_metric hz _ (by positivity) ?_
    have hw := norm_tref d
    set w := tref d
    have e1 : g z d w = (1 / 2) * (D w v v - D' w v' v') - (D v v w - D' v' v' w)
        - (g z - g z') (accel g z' v') w := by
      rw [hdd, map_sub, sub_apply, accel_spec hsymm hz hd, sub_apply,
        sub_apply, accel_spec hsymm' hz' hd']
      ring
    have b1 := (abs_le.1 (abs_trilin_sub_le D D' w v v w v' v')).2
    have b2 := (abs_le.1 (abs_trilin_sub_le D D' v v w v' v' w)).1
    have b3 := (abs_le.1 (abs_bil_le (g z - g z') (accel g z' v') w)).1
    have b4 : ‖g z - g z'‖ * ‖accel g z' v'‖ * ‖w‖
        ≤ ‖g z - g z'‖ * (8 * ‖D'‖ * ‖v'‖ ^ 2) * ‖w‖ := by gcongr
    rw [sub_self, norm_zero] at b1 b2
    rw [e1, ← hw]
    rw [hX, hY]
    linarith
  linarith

theorem Kin.contDiffAt_gDown {n : ℕ∞} (hg : ContDiffAt ℝ n g z) (μ ν : Fin 4) :
    ContDiffAt ℝ n (fun y => Coord.gDown stBasis g y μ ν) z := by
  simp only [Coord.gDown, Matrix.of_apply]
  exact (hg.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem Kin.contDiffAt_det {n : ℕ∞} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Spacetime → Matrix ι ι ℝ} (hA : ∀ i j, ContDiffAt ℝ n (fun y => A y i j) z) :
    ContDiffAt ℝ n (fun y => (A y).det) z := by
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ => ContDiffAt.const_smul _ ?_
  exact contDiffAt_prod fun i _ => hA _ _

theorem Kin.contDiffAt_gUp {n : ℕ∞} (hz : ‖g z - eta‖ ≤ 1 / 100) (hg : ContDiffAt ℝ n g z)
    (μ ν : Fin 4) : ContDiffAt ℝ n (fun y => Coord.gUp stBasis g y μ ν) z := by
  simp only [Coord.gUp, Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul,
    Matrix.adjugate_apply]
  refine ContDiffAt.mul ?_ ?_
  · exact (contDiffAt_det (contDiffAt_gDown hg)).inv (isUnit_det_gDown hz).ne_zero
  · refine contDiffAt_det fun i j => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffAt_const
    · exact contDiffAt_gDown hg _ _

theorem Kin.contDiffAt_christoffel (hz : ‖g z - eta‖ ≤ 1 / 100) (hg : ContDiffAt ℝ 2 g z)
    (μ α β : Fin 4) : ContDiffAt ℝ 1 (Coord.christoffel stBasis g μ α β) z := by
  have hpd : ∀ α β ν, ContDiffAt ℝ 1
      (Coord.pd stBasis α (fun y => Coord.gDown stBasis g y β ν)) z := by
    intro α β ν
    unfold Coord.pd
    exact ((contDiffAt_gDown (n := 2) hg β ν).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const
  unfold Coord.christoffel
  refine contDiffAt_const.mul (ContDiffAt.sum fun ν _ => ?_)
  exact (contDiffAt_gUp (n := 1) hz (hg.of_le (by norm_num)) μ ν).mul
    (((hpd _ _ _).add (hpd _ _ _)).sub (hpd _ _ _))

theorem Kin.contDiff_comp (μ : Fin 4) {n : ℕ∞} : ContDiff ℝ n (fun v : Spacetime => comp v μ) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact contDiff_fst
  · change ContDiff ℝ n (fun v : Spacetime => v.2 i)
    fun_prop

theorem contDiffAt_accel (hz : ‖g z - eta‖ ≤ 1 / 100) (hg : ContDiffAt ℝ 2 g z) (v : Spacetime) :
    ContDiffAt ℝ 1 (fun y : Spacetime × Spacetime => accel g y.1 y.2) (z, v) := by
  unfold accel
  refine ContDiffAt.sum fun μ _ => ContDiffAt.fun_smul ?_ contDiffAt_const
  refine (ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ => ?_).neg
  have h1 : ContDiffAt ℝ 1
      (fun y : Spacetime × Spacetime => Coord.christoffel stBasis g μ α β y.1) (z, v) :=
    ContDiffAt.comp (g := Coord.christoffel stBasis g μ α β) (z, v)
      (contDiffAt_christoffel hz hg μ α β) contDiffAt_fst
  have h2 : ∀ κ, ContDiffAt ℝ 1 (fun y : Spacetime × Spacetime => comp y.2 κ) (z, v) :=
    fun κ => ContDiffAt.comp (g := fun v : Spacetime => comp v κ) (z, v) (contDiff_comp κ (n := 1)).contDiffAt contDiffAt_snd
  exact (h1.mul (h2 α)).mul (h2 β)

theorem Kin.norm_eq_of_nonneg (v : Spacetime) (h0 : 0 ≤ v.1) : ‖v‖ = max v.1 ‖v.2‖ := by
  rw [norm_st_eq, abs_of_nonneg h0]

/-- Causal vectors have speed at most `1 + 2 |h|`. -/
theorem norm_snd_le_of_causal (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v ≤ 0) (h0 : 0 ≤ v.1) :
    ‖v.2‖ ≤ (1 + 2 * ‖g z - eta‖) * v.1 := by
  have h1 := (abs_le.1 (abs_metric_self_sub_le (g := g) (z := z) v)).1
  have hh := norm_nonneg (g z - eta)
  set h := ‖g z - eta‖ with hdef
  rcases le_total ‖v.2‖ v.1 with h2 | h2
  · nlinarith [mul_nonneg hh h0]
  · rw [norm_eq_of_nonneg v h0, max_eq_right h2] at h1
    have h3 : ‖v.2‖ ^ 2 * (1 - h) ≤ v.1 ^ 2 := by nlinarith
    have h4 : 1 ≤ (1 + 2 * h) ^ 2 * (1 - h) := by nlinarith [mul_nonneg hh hh]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 : 0 < 1 - h := by linarith
    have h6 : ‖v.2‖ ^ 2 * (1 - h) ≤ ((1 + 2 * h) * v.1) ^ 2 * (1 - h) := by
      nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg v.1)]
    exact le_of_mul_le_mul_right h6 h5

theorem Kin.norm_le_of_causal' (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v ≤ 0) (h0 : 0 ≤ v.1) :
    ‖v‖ ≤ 51 / 50 * v.1 := by
  have h1 := norm_snd_le_of_causal hz hv h0
  rw [norm_eq_of_nonneg v h0]
  refine max_le (by linarith) (h1.trans ?_)
  nlinarith

theorem norm_le_of_causal (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v ≤ 0) (h0 : 0 ≤ v.1) :
    ‖v‖ ≤ 2 * v.1 := by
  linarith [norm_le_of_causal' hz hv h0]

theorem Kin.abs_metric_dt_add_le (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v ≤ 0) (h0 : 0 ≤ v.1) :
    |g z v dt + v.1| ≤ 1 / 50 * v.1 := by
  have h1 := abs_metric_sub_le (g := g) (z := z) v dt
  rw [norm_dt] at h1
  have h2 : -(v.1 * dt.1) + ⟪v.2, dt.2⟫ = -v.1 := by simp [dt]
  rw [h2, sub_neg_eq_add] at h1
  have h3 := norm_le_of_causal hz hv h0
  refine h1.trans ?_
  have := norm_nonneg v
  nlinarith [norm_nonneg (g z - eta)]

theorem le_neg_dt_of_causal (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v ≤ 0) (h0 : 0 ≤ v.1) :
    v.1 / 2 ≤ -(g z v dt) := by
  linarith [(abs_le.1 (abs_metric_dt_add_le hz hv h0)).2]

theorem neg_dt_le_of_causal (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v ≤ 0) (h0 : 0 ≤ v.1) :
    -(g z v dt) ≤ 2 * v.1 := by
  linarith [(abs_le.1 (abs_metric_dt_add_le hz hv h0)).1]

theorem Kin.causal_of_shell {m : ℝ} (hv : g z v v = -m ^ 2) : g z v v ≤ 0 := by
  rw [hv]; nlinarith [sq_nonneg m]

/-- A massive momentum has energy at least `m / 2`. -/
theorem mass_le_of_shell {m : ℝ} (hm : 0 ≤ m) (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hv : g z v v = -m ^ 2) (h0 : 0 ≤ v.1) : m ≤ 2 * v.1 := by
  have h1 := norm_le_of_causal hz (causal_of_shell hv) h0
  have h2 := (abs_le.1 (abs_metric_self_sub_le (g := g) (z := z) v)).1
  rw [hv] at h2
  have h3 : ‖g z - eta‖ * ‖v‖ ^ 2 ≤ 1 / 100 * (2 * v.1) ^ 2 := by gcongr
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg ‖v.2‖, sq_nonneg v.1]

theorem energy_le_of_shell {m : ℝ} (hm : 0 ≤ m) (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hv : g z v v = -m ^ 2) (h0 : 0 ≤ v.1) : v.1 ≤ 2 * (m + ‖v.2‖) := by
  have h2 := (abs_le.1 (abs_metric_self_sub_le (g := g) (z := z) v)).2
  have h1 := norm_le_of_causal hz (causal_of_shell hv) h0
  rw [hv] at h2
  have h3 : ‖g z - eta‖ * ‖v‖ ^ 2 ≤ 1 / 100 * (2 * v.1) ^ 2 := by gcongr
  have h4 := norm_nonneg v.2
  have h5 := (abs_le.1 (abs_metric_self_sub_le (g := g) (z := z) v)).1
  rw [hv] at h5
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg ‖v.2‖, sq_nonneg v.1, mul_nonneg hm h4]

theorem Kin.st_decomp (v : Spacetime) : v = v.1 • dt + (0, v.2) := by
  ext i <;> simp [dt]

theorem Kin.metric_expand (hsymm : ∀ u v, g z u v = g z v u) (E : ℝ) (p : Space) :
    g z (E, p) (E, p) = g z dt dt * E ^ 2 + 2 * g z dt (0, p) * E + g z (0, p) (0, p) := by
  have h : ((E, p) : Spacetime) = E • dt + (0, p) := st_decomp (E, p)
  rw [h]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hsymm (0, p) dt]
  ring

theorem Kin.metric_dt_dt_le (hz : ‖g z - eta‖ ≤ 1 / 100) : g z dt dt ≤ -99 / 100 := by
  have h := abs_metric_self_sub_le (g := g) (z := z) dt
  rw [norm_dt] at h
  have h1 := (abs_le.1 h).2
  have h2 : -dt.1 ^ 2 + ‖dt.2‖ ^ 2 = -1 := by simp [dt]
  rw [h2] at h1
  linarith

theorem Kin.metric_space_ge (hz : ‖g z - eta‖ ≤ 1 / 100) (x : Space) :
    99 / 100 * ‖x‖ ^ 2 ≤ g z (0, x) (0, x) := by
  have h4 := (abs_le.1 (abs_metric_self_sub_le (g := g) (z := z) (0, x))).1
  have h3 : ‖((0, x) : Spacetime)‖ = ‖x‖ := by simp [Prod.norm_def]
  rw [h3] at h4
  simp only at h4
  nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg ‖x‖)]

/-- The mass term in the shell equation is positive away from the vertex. -/
theorem Kin.shell_const_pos {m : ℝ} (hz : ‖g z - eta‖ ≤ 1 / 100) (p : Space)
    (hp : 0 < m ∨ p ≠ 0) : 0 < g z (0, p) (0, p) + m ^ 2 := by
  have h1 := metric_space_ge hz p
  rcases hp with hp | hp
  · have := sq_pos_of_pos hp
    nlinarith [sq_nonneg ‖p‖]
  · have := sq_pos_of_pos (norm_pos_iff.2 hp)
    nlinarith [sq_nonneg m]

theorem Kin.disc_pos {m : ℝ} (hz : ‖g z - eta‖ ≤ 1 / 100) (p : Space) (hp : 0 < m ∨ p ≠ 0) :
    (g z dt (0, p)) ^ 2 < (g z dt (0, p)) ^ 2 - g z dt dt * (g z (0, p) (0, p) + m ^ 2) := by
  have h1 := metric_dt_dt_le hz
  have h2 := shell_const_pos hz p hp
  nlinarith

/-- `mom m g z p` is on the mass shell and future directed. -/
theorem mom_spec {m : ℝ} (hm : 0 ≤ m) (hsymm : ∀ u v, g z u v = g z v u)
    (hz : ‖g z - eta‖ ≤ 1 / 100) (p : Space) (hp : 0 < m ∨ p ≠ 0) :
    g z (mom m g z p) (mom m g z p) = -m ^ 2 ∧ 0 < (mom m g z p).1 := by
  have h1 := metric_dt_dt_le hz
  have h2 := disc_pos hz p hp
  rw [mom, metric_expand hsymm]
  unfold energy
  set a := g z dt dt
  set b := g z dt (0, p)
  set q := g z (0, p) (0, p)
  have hs := Real.sq_sqrt ((sq_nonneg b).trans h2.le)
  have hlt : |b| < √(b ^ 2 - a * (q + m ^ 2)) := Real.lt_sqrt_of_sq_lt (by rwa [sq_abs])
  set s := √(b ^ 2 - a * (q + m ^ 2))
  have ha : a ≠ 0 := by linarith
  constructor
  · field_simp
    linear_combination hs
  · have := (abs_lt.1 hlt).1
    exact div_pos (by linarith) (by linarith)

/-- The future mass shell is the graph of `energy`. -/
theorem eq_mom_of_shell {m : ℝ} (hsymm : ∀ u v, g z u v = g z v u)
    (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v = -m ^ 2) (h0 : 0 < v.1) :
    v = mom m g z v.2 := by
  have h1 := metric_dt_dt_le hz
  have h2 := le_neg_dt_of_causal hz (causal_of_shell hv) h0.le
  have h3 : g z v dt = v.1 * g z dt dt + g z dt (0, v.2) := by
    rw [hsymm v dt]
    conv_lhs => rw [st_decomp v]
    simp
  have h4 := metric_expand (g := g) (z := z) hsymm v.1 v.2
  rw [Prod.mk.eta, hv] at h4
  refine Prod.ext ?_ rfl
  simp only [mom]
  unfold energy
  rw [h3] at h2
  set a := g z dt dt
  set b := g z dt (0, v.2)
  set q := g z (0, v.2) (0, v.2)
  have h5 : b ^ 2 - a * (q + m ^ 2) = (-(v.1 * a + b)) ^ 2 := by
    linear_combination a * h4
  rw [h5, Real.sqrt_sq (by linarith)]
  have ha : a ≠ 0 := by linarith
  field_simp
  ring

theorem snd_ne_zero_of_shell {m : ℝ} (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : g z v v = -m ^ 2)
    (h0 : 0 < v.1) : 0 < |m| ∨ v.2 ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hm : m = 0 := abs_nonpos_iff.1 h1
  have h3 : v = v.1 • dt := by
    conv_lhs => rw [st_decomp v, h2]
    ext i <;> simp
  rw [h3, hm] at hv
  simp only [map_smul, smul_apply, smul_eq_mul] at hv
  have := metric_dt_dt_le hz
  nlinarith [mul_pos h0 h0]

/-- Evaluation of a differentiable metric on differentiable vectors. -/
theorem Kin.contDiffAt_metric_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {B : E → Bil Spacetime} {u w : E → Spacetime} {x : E}
    (hB : ContDiffAt ℝ n B x) (hu : ContDiffAt ℝ n u x) (hw : ContDiffAt ℝ n w x) :
    ContDiffAt ℝ n (fun y => B y (u y) (w y)) x :=
  (hB.clm_apply hu).clm_apply hw

theorem contDiffAt_energy {m : ℝ} (hm : 0 ≤ m) (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (p : Space) (hp : 0 < m ∨ p ≠ 0) :
    ContDiffAt ℝ 2 (fun y : Spacetime × Space => energy m g y.1 y.2) (z, p) := by
  have h1 := metric_dt_dt_le hz
  have h2 := disc_pos hz p hp
  have hG : ContDiffAt ℝ 2 (fun y : Spacetime × Space => g y.1) (z, p) :=
    ContDiffAt.comp (z, p) hg contDiffAt_fst
  have hd : ContDiffAt ℝ 2 (fun _ : Spacetime × Space => dt) (z, p) := contDiffAt_const
  have hq : ContDiffAt ℝ 2 (fun y : Spacetime × Space => ((0, y.2) : Spacetime)) (z, p) :=
    contDiffAt_const.prodMk contDiffAt_snd
  have ha : ContDiffAt ℝ 2 (fun y : Spacetime × Space => g y.1 dt dt) (z, p) :=
    (hG.clm_apply hd).clm_apply hd
  have hb : ContDiffAt ℝ 2 (fun y : Spacetime × Space => g y.1 dt (0, y.2)) (z, p) :=
    (hG.clm_apply hd).clm_apply hq
  have hc : ContDiffAt ℝ 2 (fun y : Spacetime × Space => g y.1 (0, y.2) (0, y.2)) (z, p) :=
    (hG.clm_apply hq).clm_apply hq
  unfold energy
  refine ContDiffAt.div (hb.add (ContDiffAt.sqrt ?_ ?_)) ha.neg ?_
  · exact (hb.pow 2).sub (ha.mul (hc.add contDiffAt_const))
  · exact ((sq_nonneg _).trans_lt h2).ne'
  · simp only [ne_eq, neg_eq_zero]
    linarith

end EinsteinVlasov
