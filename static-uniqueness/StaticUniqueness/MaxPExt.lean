import StaticUniqueness.MaxPHarm

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- The exterior barrier `1/r + K/r²`. -/
def maxpP (K : ℝ) (x : E3) : ℝ := ‖x‖⁻¹ + K * ‖x‖⁻¹ ^ 2

theorem maxp_P_contDiffAt (K : ℝ) {x : E3} (hx : x ≠ 0) : ContDiffAt ℝ 2 (maxpP K) x := by
  have h1 : ContDiffAt ℝ 2 (fun x : E3 => ‖x‖⁻¹) x :=
    (contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)
  exact h1.add (contDiffAt_const.mul (h1.pow 2))

theorem maxp_t_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => (√s)⁻¹) (-(1 / 2) * (√s)⁻¹ ^ 3) s := by
  have h := (Real.hasDerivAt_sqrt hs.ne').inv (Real.sqrt_pos.mpr hs).ne'
  convert h using 1
  have := (Real.sqrt_pos.mpr hs).ne'
  field_simp

theorem maxp_phi_deriv (K : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => (√s)⁻¹ + K * (√s)⁻¹ ^ 2)
      (-(1 / 2) * (√s)⁻¹ ^ 3 - K * (√s)⁻¹ ^ 4) s := by
  have h := (maxp_t_deriv hs).add (((maxp_t_deriv hs).pow 2).const_mul K)
  convert h using 1
  simp
  ring

theorem maxp_phi_deriv2 (K : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => -(1 / 2) * (√s)⁻¹ ^ 3 - K * (√s)⁻¹ ^ 4)
      (3 / 4 * (√s)⁻¹ ^ 5 + 2 * K * (√s)⁻¹ ^ 6) s := by
  have h := (((maxp_t_deriv hs).pow 3).const_mul (-(1 / 2))).sub
    (((maxp_t_deriv hs).pow 4).const_mul K)
  convert h using 1
  simp
  ring

theorem maxp_P_eq (K : ℝ) :
    maxpP K = fun z => (fun s => (√s)⁻¹ + K * (√s)⁻¹ ^ 2) (‖z - (0 : E3)‖ ^ 2) := by
  funext z
  simp [maxpP, Real.sqrt_sq (norm_nonneg z)]

theorem maxp_P_pd (K : ℝ) {x : E3} (hx : x ≠ 0) (k : Fin 3) :
    pd univ k (maxpP K) x = 2 * x k * (-(1 / 2) * ‖x‖⁻¹ ^ 3 - K * ‖x‖⁻¹ ^ 4) := by
  have hs : 0 < ‖x - (0 : E3)‖ ^ 2 := by
    rw [sub_zero]; exact pow_pos (norm_pos_iff.mpr hx) 2
  rw [maxp_P_eq, maxp_radial_pd (maxp_phi_deriv K hs) k]
  simp [Real.sqrt_sq (norm_nonneg x)]

theorem maxp_P_pd2 (K : ℝ) {x : E3} (hx : x ≠ 0) (i j : Fin 3) :
    pd univ i (pd univ j (maxpP K)) x
      = 4 * (x i * x j) * (3 / 4 * ‖x‖⁻¹ ^ 5 + 2 * K * ‖x‖⁻¹ ^ 6)
        + 2 * (if i = j then 1 else 0) * (-(1 / 2) * ‖x‖⁻¹ ^ 3 - K * ‖x‖⁻¹ ^ 4) := by
  have hs : ∀ z : E3, z ≠ 0 → 0 < ‖z - (0 : E3)‖ ^ 2 := fun z hz => by
    rw [sub_zero]; exact pow_pos (norm_pos_iff.mpr hz) 2
  have hev : ∀ᶠ z in 𝓝 x, HasDerivAt (fun s => (√s)⁻¹ + K * (√s)⁻¹ ^ 2)
      ((fun s => -(1 / 2) * (√s)⁻¹ ^ 3 - K * (√s)⁻¹ ^ 4) (‖z - (0 : E3)‖ ^ 2))
      (‖z - (0 : E3)‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz using maxp_phi_deriv K (hs z hz)
  rw [maxp_P_eq, maxp_radial_pd2 hev (maxp_phi_deriv2 K (hs x hx)) i j]
  simp only [sub_zero, PiLp.zero_apply, Real.sqrt_sq (norm_nonneg x)]

theorem maxp_P_trace (K : ℝ) {x : E3} (hx : x ≠ 0) :
    ∑ i, pd univ i (pd univ i (maxpP K)) x = 2 * K * ‖x‖⁻¹ ^ 4 := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h2 : ‖x‖ ^ 2 * ‖x‖⁻¹ ^ 2 = 1 := by
    have := norm_ne_zero_iff.mpr hx
    field_simp
  simp only [maxp_P_pd2 K hx, Fin.sum_univ_three, ite_true]
  generalize ‖x‖⁻¹ = t at *
  generalize ‖x‖ = r at *
  have h3 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * t ^ 2 = 1 := by rw [h1, h2]
  linear_combination (3 * t ^ 3 + 8 * K * t ^ 4) * h3

theorem maxp_coord_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

theorem maxp_coord_t {x : E3} (hx : x ≠ 0) (i : Fin 3) : |x i| * ‖x‖⁻¹ ≤ 1 := by
  have h := norm_pos_iff.mpr hx
  rw [← div_eq_mul_inv, div_le_one h]
  exact maxp_coord_le x i

theorem maxp_P_pd_le {K : ℝ} (hK : 0 ≤ K) {x : E3} (hx : x ≠ 0) (k : Fin 3) :
    |pd univ k (maxpP K) x| ≤ ‖x‖⁻¹ ^ 2 + 2 * K * ‖x‖⁻¹ ^ 3 := by
  have h1 := maxp_coord_t hx k
  have ht : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
  rw [maxp_P_pd K hx]
  generalize ‖x‖⁻¹ = t at *
  have e : 2 * x k * (-(1 / 2) * t ^ 3 - K * t ^ 4)
      = -((x k * t) * (t ^ 2 + 2 * K * t ^ 3)) := by ring
  have hn : 0 ≤ t ^ 2 + 2 * K * t ^ 3 := by positivity
  rw [e, abs_neg, abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn h1

theorem maxp_P_pd2_le {K : ℝ} (hK : 0 ≤ K) {x : E3} (hx : x ≠ 0) (i j : Fin 3) :
    |pd univ i (pd univ j (maxpP K)) x| ≤ 4 * ‖x‖⁻¹ ^ 3 + 10 * K * ‖x‖⁻¹ ^ 4 := by
  have h1 := maxp_coord_t hx i
  have h2 := maxp_coord_t hx j
  have ht : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg x)
  rw [maxp_P_pd2 K hx]
  generalize ‖x‖⁻¹ = t at *
  have e : 4 * (x i * x j) * (3 / 4 * t ^ 5 + 2 * K * t ^ 6)
      + 2 * (if i = j then 1 else 0) * (-(1 / 2) * t ^ 3 - K * t ^ 4)
      = ((x i * t) * (x j * t)) * (3 * t ^ 3 + 8 * K * t ^ 4)
        - (if i = j then 1 else 0) * (t ^ 3 + 2 * K * t ^ 4) := by ring
  have hn : 0 ≤ 3 * t ^ 3 + 8 * K * t ^ 4 := by positivity
  have hn' : 0 ≤ t ^ 3 + 2 * K * t ^ 4 := by positivity
  have h3 : |(x i * t) * (x j * t)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht]
    simpa using mul_le_mul h1 h2 (by positivity) zero_le_one
  have h4 : |(if i = j then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul _ (t ^ 3 + 2 * K * t ^ 4), abs_of_nonneg hn, abs_of_nonneg hn']
  have h5 := mul_le_of_le_one_left hn h3
  have h6 := mul_le_of_le_one_left hn' h4
  linarith

/-- Perturbation of the identity. -/
theorem maxp_inv_close {G : Matrix (Fin 3) (Fin 3) ℝ} (hdet : G.det ≠ 0) {ε : ℝ} (h0 : 0 ≤ ε)
    (h6 : 6 * ε ≤ 1) (hG : ∀ i j, |G i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ ε)
    (i j : Fin 3) : |G⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 18 * ε := by
  set F := G⁻¹ - 1 with hF
  set D := G - 1 with hD
  have hinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hdet)
  have hFD : F = -D - F * D := by
    have : F * D = G⁻¹ * G - G⁻¹ - G + 1 := by rw [hF, hD]; noncomm_ring
    rw [this, hinv, hF, hD]; abel
  have hDε : ∀ i j, |D i j| ≤ ε := hG
  have hS0 : ∀ i, 0 ≤ ∑ k, |F i k| := fun i => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∀ i j, |F i j| ≤ ε + (∑ k, |F i k|) * ε := fun i j => by
    have e : F i j = -D i j - ∑ k, F i k * D k j := by
      conv_lhs => rw [hFD]
      rw [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply]
    rw [e]
    refine (abs_sub _ _).trans (add_le_add (by rw [abs_neg]; exact hDε i j) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hDε k j) (abs_nonneg _)
  -- row sums
  have h2 : ∑ k, |F i k| ≤ 6 * ε := by
    have h3 : ∑ k, |F i k| ≤ 3 * (ε + (∑ k, |F i k|) * ε) := by
      calc ∑ k, |F i k| ≤ ∑ _k : Fin 3, (ε + (∑ k, |F i k|) * ε) :=
            Finset.sum_le_sum fun k _ => h1 i k
        _ = _ := by simp; ring
    have h4 : (∑ k, |F i k|) * (6 * ε) ≤ (∑ k, |F i k|) * 1 :=
      mul_le_mul_of_nonneg_left h6 (hS0 i)
    linarith
  have h5 : |F i j| ≤ ∑ k, |F i k| :=
    Finset.single_le_sum (f := fun k => |F i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h7 : |F i j| ≤ 18 * ε := by linarith
  exact h7

theorem maxp_alg (H P : Matrix (Fin 3) (Fin 3) ℝ) (β p : Fin 3 → ℝ) {e₁ e₂ e₃ e₄ : ℝ}
    (hH : ∀ i j, |H i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ e₁) (hP : ∀ i j, |P i j| ≤ e₂)
    (hβ : ∀ k, |β k| ≤ e₃) (hp : ∀ k, |p k| ≤ e₄) :
    ∑ i, P i i - 9 * (e₁ * e₂) - 3 * (e₃ * e₄) ≤ ∑ i, ∑ j, H i j * P i j + ∑ k, β k * p k := by
  have h1 : ∑ i, ∑ j, H i j * P i j
      = ∑ i, P i i + ∑ i, ∑ j, (H i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * P i j := by
    simp [Fin.sum_univ_three, Matrix.one_apply]
    ring
  have h2 : ∀ i j, -(e₁ * e₂) ≤ (H i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * P i j :=
    fun i j => by
      refine (abs_le.mp ?_).1
      rw [abs_mul]
      exact mul_le_mul (hH i j) (hP i j) (abs_nonneg _) ((abs_nonneg _).trans (hH i j))
  have h3 : ∀ k, -(e₃ * e₄) ≤ β k * p k := fun k => by
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    exact mul_le_mul (hβ k) (hp k) (abs_nonneg _) ((abs_nonneg _).trans (hβ k))
  have h4 : ∑ _i : Fin 3, ∑ _j : Fin 3, -(e₁ * e₂)
      ≤ ∑ i, ∑ j, (H i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) * P i j :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j
  have h5 : ∑ _i : Fin 3, -(e₃ * e₄) ≤ ∑ k, β k * p k := Finset.sum_le_sum fun k _ => h3 k
  simp at h4 h5
  rw [h1]
  linarith

end StaticUniqueness
