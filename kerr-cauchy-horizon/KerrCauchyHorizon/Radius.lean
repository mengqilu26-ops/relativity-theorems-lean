import KerrCauchyHorizon.Defs

/-! # The Kerr radius, angular position and Kerr–Schild coordinates -/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

/-! ## Horizon radii -/

private theorem sq_sub_pos {M a : ℝ} (haM : |a| < M) : 0 < M ^ 2 - a ^ 2 := by
  have h1 : 0 ≤ |a| := abs_nonneg a
  have h2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  rw [h2]; nlinarith

private theorem sq_sqrt_sub {M a : ℝ} (haM : |a| < M) : √(M ^ 2 - a ^ 2) ^ 2 = M ^ 2 - a ^ 2 :=
  Real.sq_sqrt (sq_sub_pos haM).le

theorem rMinus_pos {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) : 0 < rMinus M a := by
  have h1 := sq_sqrt_sub haM
  have h2 := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  have h3 : 0 < a ^ 2 := by rw [← sq_abs]; positivity
  unfold rMinus
  by_contra h
  have : M ≤ √(M ^ 2 - a ^ 2) := by linarith
  nlinarith

theorem rMinus_lt_rPlus {M a : ℝ} (haM : |a| < M) : rMinus M a < rPlus M a := by
  have h2 := Real.sqrt_pos.2 (sq_sub_pos haM)
  unfold rMinus rPlus
  linarith

theorem Delta_eq {M a : ℝ} (haM : |a| < M) (r : ℝ) :
    Delta M a r = (r - rPlus M a) * (r - rMinus M a) := by
  have h1 := sq_sqrt_sub haM
  unfold Delta rMinus rPlus
  linear_combination h1

theorem Delta_neg {M a r : ℝ} (haM : |a| < M) (hr : r ∈ Ioo (rMinus M a) (rPlus M a)) :
    Delta M a r < 0 := by
  rw [Delta_eq haM]
  exact mul_neg_of_neg_of_pos (by linarith [hr.2]) (by linarith [hr.1])

/-! ## The radius function -/

theorem kerrR_nonneg (a : ℝ) (p : E4) : 0 ≤ kerrR a p := Real.sqrt_nonneg _

private theorem kerrR_arg_nonneg (q c : ℝ) (hc : 0 ≤ c) : 0 ≤ (q + √(q ^ 2 + c)) / 2 := by
  have h : -q ≤ √(q ^ 2 + c) := by
    refine le_trans (neg_le_abs q) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

private theorem kerrR_sq (a : ℝ) (p : E4) :
    kerrR a p ^ 2 = (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2
      + √((p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * p 3 ^ 2)) / 2 :=
  Real.sq_sqrt (kerrR_arg_nonneg _ _ (by positivity))

theorem kerrR_quartic (a : ℝ) (p : E4) :
    kerrR a p ^ 4 - (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) * kerrR a p ^ 2 - a ^ 2 * p 3 ^ 2 = 0 := by
  have h1 := kerrR_sq a p
  have h2 : √((p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * p 3 ^ 2) ^ 2
      = (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * p 3 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have h4 : kerrR a p ^ 4 = (kerrR a p ^ 2) ^ 2 := by ring
  rw [h4, h1]
  linear_combination h2 / 4

theorem kerrR_eq_of_quartic {a r : ℝ} {p : E4} (hr : 0 < r)
    (h : r ^ 4 - (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) * r ^ 2 - a ^ 2 * p 3 ^ 2 = 0) :
    kerrR a p = r := by
  set q := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2 with hq
  have hr2 : 0 < r ^ 2 := by positivity
  have h1 : q ^ 2 + 4 * a ^ 2 * p 3 ^ 2 = (2 * r ^ 2 - q) ^ 2 := by linear_combination (-4) * h
  have h2 : 0 ≤ 2 * r ^ 2 - q := by
    have h3 : r ^ 2 * (r ^ 2 - q) = a ^ 2 * p 3 ^ 2 := by linear_combination h
    have h4 : 0 ≤ r ^ 2 - q := by
      by_contra hcon
      have : r ^ 2 * (r ^ 2 - q) < 0 := mul_neg_of_pos_of_neg hr2 (by linarith)
      have : 0 ≤ a ^ 2 * p 3 ^ 2 := by positivity
      linarith
    linarith
  unfold kerrR
  rw [← hq, h1, Real.sqrt_sq h2]
  rw [show (q + (2 * r ^ 2 - q)) / 2 = r ^ 2 by ring, Real.sqrt_sq hr.le]

theorem continuous_kerrR (a : ℝ) : Continuous (kerrR a) := by
  unfold kerrR
  fun_prop

theorem isOpen_kerrDomain (a : ℝ) : IsOpen (kerrDomain a) := by
  exact isOpen_lt continuous_const (continuous_kerrR a)

theorem isOpen_interior (M a : ℝ) : IsOpen (interior M a) := by
  exact (isOpen_lt continuous_const (continuous_kerrR a)).inter
    (isOpen_lt (continuous_kerrR a) continuous_const)

private theorem continuous_retardedU (a : ℝ) : Continuous (retardedU a) := by
  unfold retardedU
  exact (continuous_kerrR a).sub (by fun_prop)

theorem isOpen_devRegion (M a r₀ uf : ℝ) : IsOpen (devRegion M a r₀ uf) := by
  exact (isOpen_lt continuous_const (continuous_kerrR a)).inter
    ((isOpen_lt (continuous_kerrR a) continuous_const).inter
      (isOpen_lt (continuous_retardedU a) continuous_const))

theorem isOpen_extRegion (M a r₀ uf : ℝ) : IsOpen (extRegion M a r₀ uf) := by
  exact (isOpen_lt continuous_const (continuous_kerrR a)).inter
    ((isOpen_lt (continuous_kerrR a) continuous_const).inter
      (isOpen_lt (continuous_retardedU a) continuous_const))

theorem interior_subset_kerrDomain {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    interior M a ⊆ kerrDomain a := by
  exact fun p hp ↦ (rMinus_pos ha haM).trans hp.1

theorem extRegion_subset_kerrDomain {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) (r₀ uf : ℝ) :
    extRegion M a r₀ uf ⊆ kerrDomain a := by
  exact fun p hp ↦ (half_pos (rMinus_pos ha haM)).trans hp.1

theorem devRegion_subset_extRegion {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) (r₀ uf : ℝ) :
    devRegion M a r₀ uf ⊆ extRegion M a r₀ uf := by
  exact fun p hp ↦ ⟨(half_lt_self (rMinus_pos ha haM)).trans hp.1, hp.2⟩

/-! ## The coordinates `(t, r, n)` -/

theorem kerrN_norm {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    kerrN σ a p 0 ^ 2 + kerrN σ a p 1 ^ 2 + kerrN σ a p 2 ^ 2 = 1 := by
  have hq := kerrR_quartic a p
  have h1 : kerrR a p ≠ 0 := hr.ne'
  have h2 : kerrR a p ^ 2 + a ^ 2 ≠ 0 := by positivity
  simp only [kerrN, PiLp.toLp_apply, Matrix.cons_val]
  field_simp
  linear_combination (a ^ 2 * kerrR a p ^ 2 * (p 1 ^ 2 + p 2 ^ 2)) * hσ
    - (kerrR a p ^ 2 + a ^ 2) * hq

theorem kerrN_two (σ a : ℝ) (p : E4) : kerrN σ a p 2 = p 3 / kerrR a p := by simp [kerrN]

theorem ksPt_kerrN {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    ksPt σ a (p 0) (kerrR a p) (kerrN σ a p) = p := by
  have h1 : kerrR a p ≠ 0 := hr.ne'
  have h2 : kerrR a p ^ 2 + a ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp only [ksPt, kerrN, PiLp.toLp_apply, Matrix.cons_val, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]
  · field_simp
    linear_combination (a ^ 2 * p 1) * hσ
  · field_simp
    linear_combination (a ^ 2 * p 2) * hσ
  · field_simp

theorem kerrR_ksPt {σ a t r : ℝ} {n : E3} (hσ : σ ^ 2 = 1) (hr : 0 < r)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : kerrR a (ksPt σ a t r n) = r := by
  refine kerrR_eq_of_quartic hr ?_
  simp only [ksPt, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination (-(r ^ 4 + a ^ 2 * r ^ 2)) * hn
    - (r ^ 2 * a ^ 2 * (n 0 ^ 2 + n 1 ^ 2)) * hσ

theorem kerrN_ksPt {σ a t r : ℝ} {n : E3} (hσ : σ ^ 2 = 1) (hr : 0 < r)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) : kerrN σ a (ksPt σ a t r n) = n := by
  have h2 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold kerrN
  rw [kerrR_ksPt hσ hr hn]
  ext i
  fin_cases i <;> simp only [ksPt, PiLp.toLp_apply, Matrix.cons_val, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]
  · field_simp
    linear_combination (a ^ 2 * n 0) * hσ
  · field_simp
    linear_combination (a ^ 2 * n 1) * hσ
  · field_simp

theorem sphere_sq (n : S2) : (n : E3) 0 ^ 2 + (n : E3) 1 ^ 2 + (n : E3) 2 ^ 2 = 1 := by
  have h : ‖(n : E3)‖ = 1 := by simp
  have h2 := EuclideanSpace.real_norm_sq_eq (n : E3)
  rw [h, Fin.sum_univ_three] at h2
  linarith

theorem mem_sphere_of_sq {n : E3} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    n ∈ Metric.sphere (0 : E3) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hn, Real.sqrt_one]

theorem continuous_ksPt (σ a : ℝ) : Continuous fun x : ℝ × ℝ × E3 ↦ ksPt σ a x.1 x.2.1 x.2.2 := by
  unfold ksPt
  fun_prop

/-! ## Derivatives -/

theorem kerrS_mul (σ : ℝ) {a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    kerrS a p * (kerrR a p ^ 2 + a ^ 2 * kerrN σ a p 2 ^ 2) = 1 := by
  rw [kerrN_two]
  unfold kerrS
  exact inv_mul_cancel₀ (by positivity)

theorem kerrS_pos {a : ℝ} {p : E4} (hr : 0 < kerrR a p) : 0 < kerrS a p := by
  unfold kerrS
  positivity

private theorem kerrR_radicands_pos {a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    0 < (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * p 3 ^ 2 ∧
    0 < (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2
      + √((p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * p 3 ^ 2)) / 2 := by
  have h1 := kerrR_sq a p
  have h2 : 0 < kerrR a p ^ 2 := by positivity
  rw [h1] at h2
  refine ⟨?_, h2⟩
  have h3 : 0 ≤ (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * p 3 ^ 2 := by positivity
  refine lt_of_le_of_ne h3 fun h0 ↦ ?_
  rw [← h0, Real.sqrt_zero] at h2
  have h4 : 0 ≤ 4 * a ^ 2 * p 3 ^ 2 := by positivity
  have h5 : 0 < (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 := by
    have : 0 < p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2 := by linarith
    positivity
  linarith

theorem contDiffOn_kerrR (a : ℝ) : ContDiffOn ℝ ∞ (kerrR a) (kerrDomain a) := by
  unfold kerrR
  refine ContDiffOn.sqrt ?_ fun p hp ↦ (kerrR_radicands_pos hp).2.ne'
  refine ContDiffOn.div_const (ContDiffOn.add (by fun_prop) ?_) 2
  exact ContDiffOn.sqrt (by fun_prop) fun p hp ↦ (kerrR_radicands_pos hp).1.ne'

theorem contDiffOn_kerrN (σ a : ℝ) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p ↦ kerrN σ a p i) (kerrDomain a) := by
  have hR := contDiffOn_kerrR a
  have h1 : ∀ p ∈ kerrDomain a, kerrR a p ≠ 0 := fun p hp ↦ ne_of_gt hp
  have h2 : ∀ p ∈ kerrDomain a, kerrR a p ^ 2 + a ^ 2 ≠ 0 := fun p hp ↦ by
    have : 0 < kerrR a p := hp
    positivity
  fin_cases i <;> simp only [kerrN, PiLp.toLp_apply, Matrix.cons_val, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) h2
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) h2
  · exact ContDiffOn.div (by fun_prop) hR h1

theorem contDiffOn_kerrS (a : ℝ) : ContDiffOn ℝ ∞ (kerrS a) (kerrDomain a) := by
  have hR := contDiffOn_kerrR a
  have h1 : ∀ p ∈ kerrDomain a, kerrR a p ≠ 0 := fun p hp ↦ ne_of_gt hp
  unfold kerrS
  refine ContDiffOn.inv ?_ fun p hp ↦ ?_
  · exact (hR.pow 2).add (contDiffOn_const.mul ((ContDiffOn.div (by fun_prop) hR h1).pow 2))
  · have : 0 < kerrR a p := hp
    positivity

theorem contDiffOn_kerrG (σ M a : ℝ) : ContDiffOn ℝ ∞ (kerrG σ M a) (kerrDomain a) := by
  have hL : ContDiffOn ℝ ∞ (kerrL σ a) (kerrDomain a) := by
    unfold kerrL
    exact ((contDiffOn_const.add ((contDiffOn_kerrN σ a 0).smul contDiffOn_const)).add
      ((contDiffOn_kerrN σ a 1).smul contDiffOn_const)).add
      ((contDiffOn_kerrN σ a 2).smul contDiffOn_const)
  have hH : ContDiffOn ℝ ∞ (kerrH M a) (kerrDomain a) :=
    (contDiffOn_const.mul (contDiffOn_kerrR a)).mul (contDiffOn_kerrS a)
  have : IsBoundedSMul ℝ Form := ContinuousLinearMap.toNormedSpace.toIsBoundedSMul
  have hT : ContDiffOn ℝ ∞ (fun p ↦ tens (kerrL σ a p) (kerrL σ a p)) (kerrDomain a) :=
    hL.smulRight hL
  exact contDiffOn_const.add (hH.smul hT)

private theorem hasDerivAt_coord (p v : E4) (j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ (p + t • v) j) (v j) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ p j + t * v j) (1 * v j) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (p j)
  simpa using h

private theorem hasDerivAt_line {f : E4 → ℝ} {p : E4} (hf : DifferentiableAt ℝ f p) (v : E4) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • v)) (fderiv ℝ f p v) 0 :=
  hf.hasFDerivAt.hasLineDerivAt v

private theorem kerrR_differentiableAt {a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    DifferentiableAt ℝ (kerrR a) p :=
  ((contDiffOn_kerrR a).contDiffAt ((isOpen_kerrDomain a).mem_nhds hr)).differentiableAt (by simp)

private theorem kerrN_differentiableAt (σ : ℝ) {a : ℝ} {p : E4} (hr : 0 < kerrR a p) (j : Fin 3) :
    DifferentiableAt ℝ (fun q ↦ kerrN σ a q j) p :=
  ((contDiffOn_kerrN σ a j).contDiffAt
    ((isOpen_kerrDomain a).mem_nhds hr)).differentiableAt (by simp)

/-- The Cartesian coordinates in terms of `r` and `n`. -/
private theorem coords_eq {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    p 1 = kerrR a p * kerrN σ a p 0 - σ * a * kerrN σ a p 1 ∧
    p 2 = kerrR a p * kerrN σ a p 1 + σ * a * kerrN σ a p 0 ∧
    p 3 = kerrR a p * kerrN σ a p 2 := by
  have h := ksPt_kerrN hσ hr
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h]
    simp [ksPt]
  · conv_lhs => rw [← h]
    simp [ksPt]
  · conv_lhs => rw [← h]
    simp [ksPt]

/-- The directional derivatives of `r`. -/
private theorem fderiv_kerrR {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (v : E4) :
    fderiv ℝ (kerrR a) p v =
      kerrR a p * kerrS a p * (kerrR a p * kerrN σ a p 0 - σ * a * kerrN σ a p 1) * v 1 +
      kerrR a p * kerrS a p * (kerrR a p * kerrN σ a p 1 + σ * a * kerrN σ a p 0) * v 2 +
      kerrN σ a p 2 * (kerrR a p ^ 2 + a ^ 2) * kerrS a p * v 3 := by
  have hR := hasDerivAt_line (kerrR_differentiableAt hr) v
  have h1 := hasDerivAt_coord p v 1
  have h2 := hasDerivAt_coord p v 2
  have h3 := hasDerivAt_coord p v 3
  have hF := ((hR.pow 4).sub (((((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).sub_const (a ^ 2)).mul
    (hR.pow 2))).sub ((h3.pow 2).const_mul (a ^ 2))
  have hF0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const _ _
  have key := hF.unique (hF0.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ kerrR_quartic a (p + t • v)))
  obtain ⟨e1, e2, e3⟩ := coords_eq hσ hr
  have hN := kerrN_norm hσ hr
  have hS := kerrS_mul σ hr
  simp only [zero_smul, add_zero, Pi.pow_apply, Pi.add_apply] at key
  rw [e1, e2, e3] at key
  generalize fderiv ℝ (kerrR a) p v = R' at *
  generalize kerrR a p = r at *
  generalize kerrS a p = S at *
  generalize kerrN σ a p 0 = n₀ at *
  generalize kerrN σ a p 1 = n₁ at *
  generalize kerrN σ a p 2 = n₂ at *
  have hr0 : (2 * r) ≠ 0 := by positivity
  apply mul_left_cancel₀ hr0
  push_cast at key
  linear_combination S * key + (2 * R' * S * r * (a ^ 2 * σ ^ 2 + r ^ 2)) * hN - (2 * R' * r) * hS
    - (2 * R' * S * a ^ 2 * r * (n₂ ^ 2 - 1)) * hσ

/-- The gradient of `r`. -/
theorem pd_kerrR {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (i : Fin 4) :
    pd i (kerrR a) p =
      ![0, kerrR a p * kerrS a p * (kerrR a p * kerrN σ a p 0 - σ * a * kerrN σ a p 1),
        kerrR a p * kerrS a p * (kerrR a p * kerrN σ a p 1 + σ * a * kerrN σ a p 0),
        kerrN σ a p 2 * (kerrR a p ^ 2 + a ^ 2) * kerrS a p] i := by
  unfold pd
  rw [fderiv_kerrR hσ hr]
  fin_cases i <;> simp [dir]

private theorem eventually_kerrR_pos {a : ℝ} {p : E4} (hr : 0 < kerrR a p) (v : E4) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < kerrR a (p + t • v) := by
  have hc : Continuous fun t : ℝ ↦ kerrR a (p + t • v) :=
    (continuous_kerrR a).comp (by fun_prop)
  exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hr))

/-- The directional derivatives of `n₀`. -/
private theorem fderiv_kerrN_zero {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p)
    (v : E4) :
    fderiv ℝ (fun q ↦ kerrN σ a q 0) p v =
      kerrR a p * kerrS a p * (1 - kerrN σ a p 0 * kerrN σ a p 0) * v 1 +
      (-(kerrR a p * kerrS a p * kerrN σ a p 1 * kerrN σ a p 0)
        + σ * a * kerrN σ a p 2 * kerrS a p * kerrN σ a p 2) * v 2 +
      (-(kerrR a p * kerrS a p * kerrN σ a p 2 * kerrN σ a p 0)
        - σ * a * kerrN σ a p 2 * kerrS a p * kerrN σ a p 1) * v 3 := by
  have hR := hasDerivAt_line (kerrR_differentiableAt hr) v
  have hn := hasDerivAt_line (kerrN_differentiableAt σ hr 0) v
  have h1 := hasDerivAt_coord p v 1
  have h2 := hasDerivAt_coord p v 2
  have hF := hn.mul ((hR.pow 2).add_const (a ^ 2))
  have hG := (hR.mul h1).add (h2.const_mul (σ * a))
  have key := hF.unique (hG.congr_of_eventuallyEq
    ((eventually_kerrR_pos hr v).mono fun t ht ↦ by
      have hd : kerrR a (p + t • v) ^ 2 + a ^ 2 ≠ 0 := by positivity
      simp only [kerrN, PiLp.toLp_apply, Matrix.cons_val, Pi.mul_apply, Pi.add_apply,
        Pi.pow_apply]
      field_simp))
  obtain ⟨e1, e2, e3⟩ := coords_eq hσ hr
  have hN := kerrN_norm hσ hr
  have hS := kerrS_mul σ hr
  have hd : kerrR a p ^ 2 + a ^ 2 ≠ 0 := by positivity
  simp only [zero_smul, add_zero, Pi.pow_apply] at key
  rw [e1, fderiv_kerrR hσ hr] at key
  generalize fderiv ℝ (fun q ↦ kerrN σ a q 0) p v = N' at *
  generalize kerrR a p = r at *
  generalize kerrS a p = S at *
  generalize kerrN σ a p 0 = n₀ at *
  generalize kerrN σ a p 1 = n₁ at *
  generalize kerrN σ a p 2 = n₂ at *
  apply mul_right_cancel₀ hd
  push_cast at key
  linear_combination key + (S * a * r * (a * v 1 - r * σ * v 2)) * hN
    - (a * σ * v 2 + r * v 1) * hS + (S * a ^ 2 * n₁ * r * (n₁ * v 1 - n₀ * v 2)) * hσ

/-- The directional derivatives of `n₁`. -/
private theorem fderiv_kerrN_one {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p)
    (v : E4) :
    fderiv ℝ (fun q ↦ kerrN σ a q 1) p v =
      (-(kerrR a p * kerrS a p * kerrN σ a p 0 * kerrN σ a p 1)
        - σ * a * kerrN σ a p 2 * kerrS a p * kerrN σ a p 2) * v 1 +
      kerrR a p * kerrS a p * (1 - kerrN σ a p 1 * kerrN σ a p 1) * v 2 +
      (-(kerrR a p * kerrS a p * kerrN σ a p 2 * kerrN σ a p 1)
        + σ * a * kerrN σ a p 2 * kerrS a p * kerrN σ a p 0) * v 3 := by
  have hR := hasDerivAt_line (kerrR_differentiableAt hr) v
  have hn := hasDerivAt_line (kerrN_differentiableAt σ hr 1) v
  have h1 := hasDerivAt_coord p v 1
  have h2 := hasDerivAt_coord p v 2
  have hF := hn.mul ((hR.pow 2).add_const (a ^ 2))
  have hG := (hR.mul h2).sub (h1.const_mul (σ * a))
  have key := hF.unique (hG.congr_of_eventuallyEq
    ((eventually_kerrR_pos hr v).mono fun t ht ↦ by
      have hd : kerrR a (p + t • v) ^ 2 + a ^ 2 ≠ 0 := by positivity
      simp only [kerrN, PiLp.toLp_apply, Matrix.cons_val, Pi.mul_apply, Pi.sub_apply,
        Pi.pow_apply]
      field_simp))
  obtain ⟨e1, e2, e3⟩ := coords_eq hσ hr
  have hN := kerrN_norm hσ hr
  have hS := kerrS_mul σ hr
  have hd : kerrR a p ^ 2 + a ^ 2 ≠ 0 := by positivity
  simp only [zero_smul, add_zero, Pi.pow_apply] at key
  rw [e2, fderiv_kerrR hσ hr] at key
  generalize fderiv ℝ (fun q ↦ kerrN σ a q 1) p v = N' at *
  generalize kerrR a p = r at *
  generalize kerrS a p = S at *
  generalize kerrN σ a p 0 = n₀ at *
  generalize kerrN σ a p 1 = n₁ at *
  generalize kerrN σ a p 2 = n₂ at *
  apply mul_right_cancel₀ hd
  push_cast at key
  linear_combination key + (S * a * r * σ * (a * σ * v 2 + r * v 1)) * hN
    + (a * σ * v 1 - r * v 2) * hS
    - (S * a ^ 2 * r * (n₀ * n₁ * v 1 + n₁ ^ 2 * v 2 + n₂ ^ 2 * v 2 - v 2)) * hσ

/-- The directional derivatives of `n₂`. -/
private theorem fderiv_kerrN_two {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p)
    (v : E4) :
    fderiv ℝ (fun q ↦ kerrN σ a q 2) p v =
      (-(kerrR a p * kerrS a p * kerrN σ a p 0 * kerrN σ a p 2)
        + σ * a * kerrN σ a p 2 * kerrS a p * kerrN σ a p 1) * v 1 +
      (-(kerrR a p * kerrS a p * kerrN σ a p 1 * kerrN σ a p 2)
        - σ * a * kerrN σ a p 2 * kerrS a p * kerrN σ a p 0) * v 2 +
      kerrR a p * kerrS a p * (1 - kerrN σ a p 2 * kerrN σ a p 2) * v 3 := by
  have hR := hasDerivAt_line (kerrR_differentiableAt hr) v
  have hn := hasDerivAt_line (kerrN_differentiableAt σ hr 2) v
  have h3 := hasDerivAt_coord p v 3
  have hF := hn.mul hR
  have key := hF.unique (h3.congr_of_eventuallyEq
    ((eventually_kerrR_pos hr v).mono fun t ht ↦ by
      have hd : kerrR a (p + t • v) ≠ 0 := ht.ne'
      simp only [kerrN, PiLp.toLp_apply, Matrix.cons_val, Pi.mul_apply]
      field_simp))
  have hN := kerrN_norm hσ hr
  have hS := kerrS_mul σ hr
  simp only [zero_smul, add_zero] at key
  rw [fderiv_kerrR hσ hr] at key
  generalize fderiv ℝ (fun q ↦ kerrN σ a q 2) p v = N' at *
  have hd : kerrR a p ≠ 0 := hr.ne'
  generalize kerrR a p = r at *
  generalize kerrS a p = S at *
  generalize kerrN σ a p 0 = n₀ at *
  generalize kerrN σ a p 1 = n₁ at *
  generalize kerrN σ a p 2 = n₂ at *
  apply mul_right_cancel₀ hd
  linear_combination key - v 3 * hS

/-- The derivatives of `n`: `∂ᵢ nⱼ = r S (δᵢⱼ - nᵢ nⱼ) - σ a n₂ S εᵢⱼₖ nₖ` (spatial `i`), and
`∂ₜ n = 0`. The rows of the matrix below are `i = t, x, y, z`, the columns `j = 0, 1, 2`. -/
theorem pd_kerrN {σ a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) (i : Fin 4) (j : Fin 3) :
    pd i (fun q ↦ kerrN σ a q j) p =
      (let r := kerrR a p; let S := kerrS a p
       let n₀ := kerrN σ a p 0; let n₁ := kerrN σ a p 1; let n₂ := kerrN σ a p 2
       let b := σ * a * n₂ * S
       !![0, 0, 0;
          r * S * (1 - n₀ * n₀), -(r * S * n₀ * n₁) - b * n₂, -(r * S * n₀ * n₂) + b * n₁;
          -(r * S * n₁ * n₀) + b * n₂, r * S * (1 - n₁ * n₁), -(r * S * n₁ * n₂) - b * n₀;
          -(r * S * n₂ * n₀) - b * n₁, -(r * S * n₂ * n₁) + b * n₀, r * S * (1 - n₂ * n₂)] i j) := by
  unfold pd
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [fderiv_kerrN_zero hσ hr]
    fin_cases i <;> simp [dir]
  · rw [fderiv_kerrN_one hσ hr]
    fin_cases i <;> simp [dir]
  · rw [fderiv_kerrN_two hσ hr]
    fin_cases i <;> simp [dir]

/-! ## Connectedness of the regions -/

private theorem one_lt_rank_E3 : 1 < Module.rank ℝ E3 :=
  Module.lt_rank_of_lt_finrank (by simp)

/-- A region of Kerr–Schild space described by a connected set of values of `(t, r)`, `r > 0`,
is connected. -/
private theorem isConnected_of_param {a : ℝ} {A : Set (ℝ × ℝ)} (hA : IsConnected A)
    (hpos : ∀ x ∈ A, 0 < x.2) {U : Set E4} (hU : ∀ p, p ∈ U ↔ (p 0, kerrR a p) ∈ A) :
    IsConnected U := by
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hS : IsConnected (Metric.sphere (0 : E3) 1) :=
    isConnected_sphere one_lt_rank_E3 0 zero_le_one
  have hc : Continuous fun x : (ℝ × ℝ) × E3 ↦ ksPt (-1) a x.1.1 x.1.2 x.2 :=
    (continuous_ksPt (-1) a).comp (by fun_prop : Continuous fun x : (ℝ × ℝ) × E3 ↦
      ((x.1.1, x.1.2, x.2) : ℝ × ℝ × E3))
  have himg := (hA.prod hS).image _ hc.continuousOn
  convert himg using 1
  ext p
  rw [hU]
  constructor
  · intro hp
    have hr : 0 < kerrR a p := hpos _ hp
    exact ⟨((p 0, kerrR a p), kerrN (-1) a p), ⟨hp, mem_sphere_of_sq (kerrN_norm hσ hr)⟩,
      ksPt_kerrN hσ hr⟩
  · rintro ⟨⟨⟨t, r⟩, n⟩, ⟨hA', hn⟩, rfl⟩
    have h0 : ksPt (-1) a t r n 0 = t := by simp [ksPt]
    simp only
    rw [h0, kerrR_ksPt hσ (hpos _ hA') (sphere_sq ⟨n, hn⟩)]
    exact hA'

private theorem isConnected_strip {b c uf : ℝ} (hbc : b < c) :
    IsConnected {x : ℝ × ℝ | b < x.2 ∧ x.2 < c ∧ x.2 - x.1 < uf} := by
  have hconv : Convex ℝ {x : ℝ × ℝ | b < x.2 ∧ x.2 < c ∧ x.2 - x.1 < uf} :=
    (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear b).inter
      ((convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear c).inter
        (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ).isLinear uf))
  refine hconv.isConnected ⟨((b + c) / 2 - uf + 1, (b + c) / 2), ?_, ?_, ?_⟩ <;>
    simp only <;> linarith

theorem isConnected_kerrDomain (a : ℝ) : IsConnected (kerrDomain a) := by
  refine isConnected_of_param (a := a) (A := univ ×ˢ Ioi (0 : ℝ))
    (isConnected_univ.prod isConnected_Ioi) (fun x hx ↦ hx.2) fun p ↦ ?_
  simp [kerrDomain]

theorem isConnected_interior {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    IsConnected (interior M a) := by
  refine isConnected_of_param (a := a) (A := univ ×ˢ Ioo (rMinus M a) (rPlus M a))
    (isConnected_univ.prod (isConnected_Ioo (rMinus_lt_rPlus haM)))
    (fun x hx ↦ (rMinus_pos ha haM).trans hx.2.1) fun p ↦ ?_
  simp [interior]

theorem isConnected_devRegion {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (uf : ℝ) : IsConnected (devRegion M a r₀ uf) := by
  exact isConnected_of_param (a := a) (isConnected_strip (uf := uf) hr₀.1)
    (fun x hx ↦ (rMinus_pos ha haM).trans hx.1) fun p ↦ Iff.rfl

theorem isConnected_extRegion {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (uf : ℝ) : IsConnected (extRegion M a r₀ uf) := by
  exact isConnected_of_param (a := a)
    (isConnected_strip (uf := uf) ((half_lt_self (rMinus_pos ha haM)).trans hr₀.1))
    (fun x hx ↦ (half_pos (rMinus_pos ha haM)).trans hx.1) fun p ↦ Iff.rfl

end KerrCH
