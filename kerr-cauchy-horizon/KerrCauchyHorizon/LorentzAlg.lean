import KerrCauchyHorizon.Radius

/-! # Linear algebra of Lorentzian forms; the Kerr metric is Lorentzian, stably so -/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

/-- A symmetric form that has a timelike vector `T` and is positive definite on `{dt = 0}` is
positive definite on the orthogonal complement of `T`. -/
private theorem lorentzAlg_pos_of_perp {B : Form} (hs : ∀ v w, B v w = B w v) {T : E4}
    (hT : B T T < 0) (hpos : ∀ w : E4, w 0 = 0 → w ≠ 0 → 0 < B w w) {v : E4}
    (hv : B T v = 0) (hv0 : v ≠ 0) : 0 < B v v := by
  have hT0 : T 0 ≠ 0 := by
    intro h
    have hTne : T ≠ 0 := by
      rintro rfl
      simp at hT
    exact absurd (hpos T h hTne) (not_lt.mpr hT.le)
  have hvT : B v T = 0 := by rw [hs, hv]
  set w : E4 := v 0 • T - T 0 • v with hw
  have hw0 : w 0 = 0 := by simp [hw]; ring
  have hTw : B T w = v 0 * B T T := by simp [hw, hv]
  have hwne : w ≠ 0 := by
    intro h
    rw [h, map_zero] at hTw
    have hv00 : v 0 = 0 := by
      rcases mul_eq_zero.mp hTw.symm with h | h
      · exact h
      · exact absurd h hT.ne
    have : T 0 • v = 0 := by
      have := hw ▸ h
      simpa [hv00] using this
    rcases smul_eq_zero.mp this with h | h
    · exact hT0 h
    · exact hv0 h
  have h1 := hpos w hw0 hwne
  have h2 : B w w = v 0 ^ 2 * B T T + T 0 ^ 2 * B v v := by
    simp [hw, hv, hvT]; ring
  rw [h2] at h1
  have h3 : v 0 ^ 2 * B T T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hT.le
  have h4 : 0 < T 0 ^ 2 * B v v := by linarith
  exact (mul_pos_iff_of_pos_left (by positivity)).mp h4

/-- A symmetric form that has a timelike vector and is positive definite on `{dt = 0}` is
Lorentzian. -/
theorem IsLorentzForm.of_timelike_of_posDef {B : Form} (hs : ∀ v w, B v w = B w v) {T : E4}
    (hT : B T T < 0) (hpos : ∀ w : E4, w 0 = 0 → w ≠ 0 → 0 < B w w) : IsLorentzForm B := by
  refine ⟨hs, ?_⟩
  -- the orthogonal complement of `T`
  let f : E4 →ₗ[ℝ] ℝ := (B T).toLinearMap
  let W : Submodule ℝ E4 := LinearMap.ker f
  have hf : f ≠ 0 := by
    intro h
    have : f T = 0 := by rw [h]; rfl
    exact hT.ne this
  have hW : Module.finrank ℝ W = 3 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : Module.finrank ℝ (LinearMap.range f) = 1 := by
      rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hf)]
      simp
    have h3 : Module.finrank ℝ E4 = 4 := by simp
    change Module.finrank ℝ (LinearMap.ker f) = 3
    omega
  have hWpos : ∀ v : W, v ≠ 0 → 0 < B v v := fun v hv ↦
    lorentzAlg_pos_of_perp hs hT hpos v.2 (by simpa using hv)
  -- the restricted form
  let b : LinearMap.BilinForm ℝ W :=
    LinearMap.mk₂ ℝ (fun v w : W ↦ B v w) (by simp) (by simp) (by simp) (by simp)
  have hb : ∀ v w : W, b v w = B v w := fun _ _ ↦ rfl
  have hbs : LinearMap.IsSymm b := ⟨fun v w ↦ hs v w⟩
  obtain ⟨u, hu⟩ := LinearMap.BilinForm.exists_orthogonal_basis hbs
  let u' : Module.Basis (Fin 3) ℝ W := u.reindex (finCongr hW)
  have hu' : ∀ i j, i ≠ j → B (u' i) (u' j) = 0 := by
    intro i j hij
    have := hu (i := (finCongr hW).symm i) (j := (finCongr hW).symm j) (by simpa using hij)
    simpa [u', Function.onFun, hb] using this
  have hupos : ∀ i, 0 < B (u' i) (u' i) := fun i ↦ hWpos _ (u'.ne_zero i)
  have hTu : ∀ i, B T (u' i) = 0 := fun i ↦ (u' i).2
  have huT : ∀ i, B (u' i) T = 0 := fun i ↦ by rw [hs]; exact hTu i
  -- the orthonormal family
  let e : Fin 4 → E4 := Fin.cons ((√(-B T T))⁻¹ • T)
    (fun i ↦ (√(B (u' i) (u' i)))⁻¹ • (u' i : E4))
  have he : ∀ i j, B (e i) (e j) = if i = j then etaSign i else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · have h1 : √(-B T T) * √(-B T T) = -B T T := Real.mul_self_sqrt (by linarith)
      have h2 : √(-B T T) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have h3 : B T T = -(√(-B T T) * √(-B T T)) := by linarith
      simp only [e, Fin.cons_zero, map_smul, smul_apply, smul_eq_mul,
        ite_true, etaSign, Matrix.cons_val_zero]
      generalize √(-B T T) = s at *
      rw [h3]
      field_simp
    · simp [e, hTu, (Fin.succ_ne_zero j).symm]
    · simp [e, huT]
    · by_cases hij : i = j
      · subst hij
        have h1 : √(B (u' i) (u' i)) * √(B (u' i) (u' i)) = B (u' i) (u' i) :=
          Real.mul_self_sqrt (hupos i).le
        have h2 : √(B (u' i) (u' i)) ≠ 0 := (Real.sqrt_pos.mpr (hupos i)).ne'
        have h4 : etaSign i.succ = 1 := by fin_cases i <;> rfl
        simp only [e, Fin.cons_succ, map_smul, smul_apply, smul_eq_mul,
          ite_true, h4]
        generalize √(B (u' i) (u' i)) = s at *
        rw [← h1]
        field_simp
      · simp [e, hu' i j hij, hij]
  have hsign : ∀ i, etaSign i ≠ 0 := by
    intro i
    fin_cases i <;> simp [etaSign]
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 : B (∑ i, c i • e i) (e j) = 0 := by rw [hc]; simp
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      he, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    exact (mul_eq_zero.mp h1).resolve_right (hsign j)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun i j ↦ ?_⟩
  simpa using he i j

/-! ## The Kerr metric -/

private theorem lorentzAlg_kerrG_apply (σ M a : ℝ) (p v w : E4) :
    kerrG σ M a p v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3
      + kerrH M a p * ((σ * v 0 + kerrN σ a p 0 * v 1 + kerrN σ a p 1 * v 2 + kerrN σ a p 2 * v 3)
        * (σ * w 0 + kerrN σ a p 0 * w 1 + kerrN σ a p 1 * w 2 + kerrN σ a p 2 * w 3)) := by
  simp [kerrG, eta, tens, kerrL, dx, etaSign, Fin.sum_univ_four]
  ring

private theorem lorentzAlg_kerrG_symm (σ M a : ℝ) (p v w : E4) :
    kerrG σ M a p v w = kerrG σ M a p w v := by
  rw [lorentzAlg_kerrG_apply, lorentzAlg_kerrG_apply]; ring

private theorem lorentzAlg_kerrH_nonneg {M a : ℝ} {p : E4} (hM : 0 ≤ M) (hr : 0 < kerrR a p) :
    0 ≤ kerrH M a p := by
  unfold kerrH kerrS
  positivity

private theorem lorentzAlg_kerrH_le {M a : ℝ} {p : E4} (hM : 0 ≤ M) (hr : 0 < kerrR a p) :
    kerrH M a p ≤ 2 * M / kerrR a p := by
  have h1 : kerrS a p ≤ (kerrR a p ^ 2)⁻¹ := by
    unfold kerrS
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (by positivity))
  calc kerrH M a p ≤ 2 * M * kerrR a p * (kerrR a p ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * M / kerrR a p := by field_simp

private theorem lorentzAlg_norm_sq (w : E4) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

/-- On `{dt = 0}` the Kerr metric dominates the Euclidean one. -/
private theorem lorentzAlg_kerrG_spatial {σ M a : ℝ} {p : E4} (hM : 0 ≤ M) (hr : 0 < kerrR a p)
    {w : E4} (hw : w 0 = 0) : ‖w‖ ^ 2 ≤ kerrG σ M a p w w := by
  have h := mul_nonneg (lorentzAlg_kerrH_nonneg hM hr) (mul_self_nonneg
    (σ * w 0 + kerrN σ a p 0 * w 1 + kerrN σ a p 1 * w 2 + kerrN σ a p 2 * w 3))
  rw [lorentzAlg_norm_sq, lorentzAlg_kerrG_apply, hw] at *
  nlinarith

/-- A timelike vector of the Kerr metric. -/
private def lorentzAlgT (σ M a : ℝ) (p : E4) : E4 :=
  !₂[1 + kerrH M a p, -(σ * kerrH M a p * kerrN σ a p 0), -(σ * kerrH M a p * kerrN σ a p 1),
    -(σ * kerrH M a p * kerrN σ a p 2)]

private theorem lorentzAlg_T_norm {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    ‖lorentzAlgT σ M a p‖ ^ 2 = (1 + kerrH M a p) ^ 2 + kerrH M a p ^ 2 := by
  have hn := kerrN_norm hσ hr
  rw [lorentzAlg_norm_sq]
  simp only [lorentzAlgT, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination (kerrH M a p ^ 2 * σ ^ 2) * hn + kerrH M a p ^ 2 * hσ

private theorem lorentzAlg_T_timelike {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    kerrG σ M a p (lorentzAlgT σ M a p) (lorentzAlgT σ M a p) = -(1 + kerrH M a p) := by
  have hn := kerrN_norm hσ hr
  have hl : σ * (1 + kerrH M a p) + kerrN σ a p 0 * -(σ * kerrH M a p * kerrN σ a p 0)
      + kerrN σ a p 1 * -(σ * kerrH M a p * kerrN σ a p 1)
      + kerrN σ a p 2 * -(σ * kerrH M a p * kerrN σ a p 2) = σ := by
    linear_combination -(σ * kerrH M a p) * hn
  rw [lorentzAlg_kerrG_apply]
  simp only [lorentzAlgT, PiLp.toLp_apply, Matrix.cons_val]
  rw [hl]
  linear_combination (kerrH M a p ^ 2 * σ ^ 2) * hn + (kerrH M a p ^ 2 + kerrH M a p) * hσ

/-- The Kerr metric is Lorentzian wherever `r > 0`. -/
theorem isLorentzForm_kerrG {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hM : 0 ≤ M)
    (hr : 0 < kerrR a p) : IsLorentzForm (kerrG σ M a p) := by
  refine IsLorentzForm.of_timelike_of_posDef (lorentzAlg_kerrG_symm σ M a p)
    (T := lorentzAlgT σ M a p) ?_ fun w hw hw0 ↦ ?_
  · rw [lorentzAlg_T_timelike hσ hr]
    linarith [lorentzAlg_kerrH_nonneg (a := a) (p := p) hM hr]
  · have h1 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    exact lt_of_lt_of_le (by positivity) (lorentzAlg_kerrG_spatial hM hr hw)

/-- Uniform stability: a symmetric form that is close enough to the Kerr metric at a point with
`r > r₋/2` is Lorentzian, with a closeness constant independent of the point. -/
theorem exists_lorentz_radius {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    ∃ ε₀ > 0, ∀ p : E4, rMinus M a / 2 < kerrR a p → ∀ B : Form, (∀ v w, B v w = B w v) →
      ‖B - kerrG (-1) M a p‖ ≤ ε₀ → IsLorentzForm B := by
  have hM : 0 < M := ha.trans haM
  have hrm := rMinus_pos ha haM
  set K : ℝ := 4 * M / rMinus M a with hK
  have hK0 : 0 < K := by positivity
  set C : ℝ := (1 + K) ^ 2 + K ^ 2 with hC
  have hC1 : 1 < C := by rw [hC]; nlinarith
  have hC0 : 0 < C := by linarith
  refine ⟨1 / (2 * C), by positivity, fun p hp B hs hB ↦ ?_⟩
  have hr : 0 < kerrR a p := by linarith
  have hσ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hH0 := lorentzAlg_kerrH_nonneg (a := a) (p := p) hM.le hr
  have hHK : kerrH M a p ≤ K := by
    refine (lorentzAlg_kerrH_le hM.le hr).trans ?_
    rw [hK, div_le_div_iff₀ hr hrm]
    nlinarith
  have hdiff : ∀ w : E4, |B w w - kerrG (-1) M a p w w| ≤ 1 / (2 * C) * ‖w‖ ^ 2 := by
    intro w
    have h1 : ‖(B - kerrG (-1) M a p) w w‖ ≤ ‖B - kerrG (-1) M a p‖ * ‖w‖ * ‖w‖ :=
      ContinuousLinearMap.le_opNorm₂ _ w w
    have h2 : ‖B - kerrG (-1) M a p‖ * ‖w‖ * ‖w‖ ≤ 1 / (2 * C) * ‖w‖ * ‖w‖ := by gcongr
    calc |B w w - kerrG (-1) M a p w w| = ‖(B - kerrG (-1) M a p) w w‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ 1 / (2 * C) * ‖w‖ * ‖w‖ := h1.trans h2
      _ = 1 / (2 * C) * ‖w‖ ^ 2 := by ring
  refine IsLorentzForm.of_timelike_of_posDef hs (T := lorentzAlgT (-1) M a p) ?_ fun w hw hw0 ↦ ?_
  · have h1 := (abs_le.mp (hdiff (lorentzAlgT (-1) M a p))).2
    rw [lorentzAlg_T_timelike hσ hr, lorentzAlg_T_norm hσ hr] at h1
    have h2 : (1 + kerrH M a p) ^ 2 + kerrH M a p ^ 2 ≤ C := by rw [hC]; gcongr
    have h3 : 1 / (2 * C) * ((1 + kerrH M a p) ^ 2 + kerrH M a p ^ 2) ≤ 1 / (2 * C) * C := by
      gcongr
    have h4 : 1 / (2 * C) * C = 1 / 2 := by field_simp
    linarith
  · have h1 := (abs_le.mp (hdiff w)).1
    have h2 := lorentzAlg_kerrG_spatial (σ := -1) (M := M) hM.le hr hw
    have h3 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h4 : 1 / (2 * C) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le <;> linarith
    have h5 : 1 / (2 * C) * ‖w‖ ^ 2 ≤ 1 / 2 * ‖w‖ ^ 2 := by gcongr
    have h6 : 0 < ‖w‖ ^ 2 := by positivity
    linarith

end KerrCH
