import BDNK.Rest
import BDNK.Jet

/-!
# Orthonormal frames adapted to the fluid velocity
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix

/-- `e` is a `G`-orthonormal frame (its columns are the frame vectors) whose time leg is `u`. -/
structure AdaptedFrame (G : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ)
    (e : Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  unit : IsUnit e.det
  orth : eᵀ * G * e = mink
  time : ∀ a, e a 0 = u a

theorem mink_quad (c : Fin 4 → ℝ) :
    c ⬝ᵥ mink *ᵥ c = -(c 0) ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 := by
  simp [mink, dotProduct, Fin.sum_univ_four, Matrix.mulVec_diagonal]
  ring

theorem mink_mul_mink : mink * mink = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mink]

theorem exists_boost_neg (c : Fin 4 → ℝ) (hQ : -(c 0) ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 = -1)
    (h0 : c 0 ≤ 0) : ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * mink * L = mink ∧ ∀ a, L a 0 = c a := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (1 - c 0) = 1 := ⟨(1 - c 0)⁻¹, inv_mul_cancel₀ (by linarith)⟩
  refine ⟨!![1 + t * (c 0 - 1) * (1 - c 0), t * (c 0 - 1) * c 1, t * (c 0 - 1) * c 2,
      t * (c 0 - 1) * c 3;
    t * c 1 * (1 - c 0), 1 + t * c 1 * c 1, t * c 1 * c 2, t * c 1 * c 3;
    t * c 2 * (1 - c 0), t * c 2 * c 1, 1 + t * c 2 * c 2, t * c 2 * c 3;
    t * c 3 * (1 - c 0), t * c 3 * c 1, t * c 3 * c 2, 1 + t * c 3 * c 3], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mink, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply]
    · linear_combination (1 - c 0) * (1 - c 0) * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination (1 - c 0) * c 1 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination (1 - c 0) * c 2 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination (1 - c 0) * c 3 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination (1 - c 0) * c 1 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 1 * c 1 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 1 * c 2 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 1 * c 3 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination (1 - c 0) * c 2 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 2 * c 1 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 2 * c 2 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 2 * c 3 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination (1 - c 0) * c 3 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 3 * c 1 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 3 * c 2 * (t ^ 2 * hQ - 2 * t * ht)
    · linear_combination c 3 * c 3 * (t ^ 2 * hQ - 2 * t * ht)
  · intro a
    fin_cases a <;> simp
    · linear_combination (c 0 - 1) * ht
    · linear_combination c 1 * ht
    · linear_combination c 2 * ht
    · linear_combination c 3 * ht

theorem exists_boost (c : Fin 4 → ℝ) (hQ : -(c 0) ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 = -1) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℝ, Lᵀ * mink * L = mink ∧ ∀ a, L a 0 = c a := by
  rcases le_total (c 0) 0 with h0 | h0
  · exact exists_boost_neg c hQ h0
  · obtain ⟨L, hL, hL0⟩ := exists_boost_neg (fun a => -c a) (by simpa using hQ) (by simpa using h0)
    refine ⟨-L, by simpa using hL, fun a => by simp [hL0]⟩

theorem exists_adaptedFrame {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : Lorentzian G) {u : Fin 4 → ℝ}
    (hu : ∑ a, ∑ b, G a b * u a * u b = -1) : ∃ e, AdaptedFrame G u e := by
  obtain ⟨e, he, horth⟩ := hG
  have hu' : u ⬝ᵥ G *ᵥ u = -1 := by
    rw [← hu]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  set c := e⁻¹ *ᵥ u with hc
  have hec : e *ᵥ c = u := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ he, Matrix.one_mulVec]
  have hQ : c ⬝ᵥ mink *ᵥ c = -1 := by
    rw [← horth, ← hu', ← hec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [mink_quad] at hQ
  obtain ⟨L, hL, hL0⟩ := exists_boost c hQ
  have horth' : (e * L)ᵀ * G * (e * L) = mink := by
    rw [Matrix.transpose_mul]
    calc Lᵀ * eᵀ * G * (e * L) = Lᵀ * (eᵀ * G * e) * L := by simp only [Matrix.mul_assoc]
      _ = mink := by rw [horth, hL]
  refine ⟨e * L, ⟨?_, horth', fun a => ?_⟩⟩
  · have h1 := congrArg Matrix.det horth'
    have h2 : mink.det = -1 := by simp [mink, Matrix.det_diagonal, Fin.prod_univ_four]
    rw [Matrix.det_mul, h2] at h1
    refine isUnit_iff_ne_zero.2 fun h => ?_
    rw [h, mul_zero] at h1
    norm_num at h1
  · rw [← hec]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hL0]

/-- Time component of a covector in the frame. -/
def frameT (e : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Cov) : ℝ := (eᵀ *ᵥ ξ) 0

/-- Space components of a covector in the frame. -/
def frameX (e : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Cov) (j : Fin 3) : ℝ := (eᵀ *ᵥ ξ) j.succ

/-- A covector is determined by its frame components, which are arbitrary. -/
theorem exists_covector {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (b : ℝ) (κ : Fin 3 → ℝ) :
    ∃ ξ : Cov, frameT e ξ = b ∧ frameX e ξ = κ := by
  have hu : IsUnit (eᵀ).det := by rw [Matrix.det_transpose]; exact he.unit
  refine ⟨(eᵀ)⁻¹ *ᵥ (Fin.cons b κ : Fin 4 → ℝ), ?_, ?_⟩
  · simp only [frameT]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, Fin.cons_zero]
  · funext j
    simp only [frameX]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, Fin.cons_succ]

theorem covector_ext {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) {ξ ξ' : Cov}
    (h0 : frameT e ξ = frameT e ξ') (h1 : frameX e ξ = frameX e ξ') : ξ = ξ' := by
  have hu : IsUnit (eᵀ).det := by rw [Matrix.det_transpose]; exact he.unit
  have h : eᵀ *ᵥ ξ = eᵀ *ᵥ ξ' := by
    funext j
    refine Fin.cases h0 (fun i => congrFun h1 i) j
  have := congrArg (fun v => (eᵀ)⁻¹ *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using this

theorem inv_eq_frame {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) : G⁻¹ = e * mink * eᵀ := by
  apply Matrix.inv_eq_right_inv
  have h1 : eᵀ * (G * e * mink) = 1 := by
    rw [← mink_mul_mink]
    nth_rewrite 2 [← he.orth]
    simp only [Matrix.mul_assoc]
  replace h1 := mul_eq_one_comm.1 h1
  rw [← h1]
  simp only [Matrix.mul_assoc]

theorem inv_apply_frame {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (m n : Fin 4) :
    G⁻¹ m n = -(u m * u n) + ∑ j : Fin 3, e m j.succ * e n j.succ := by
  rw [inv_eq_frame he, ← he.time, ← he.time]
  simp [Matrix.mul_apply, mink, Matrix.diagonal_apply, Fin.sum_univ_succ]

theorem cometric_eq {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (ξ : Cov) :
    cometric G ξ = -(frameT e ξ) ^ 2 + ∑ j, frameX e ξ j ^ 2 := by
  simp only [cometric, inv_apply_frame he, ← he.time, frameT, frameX, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

/-- The vector with frame components `(0, U)`. -/
def liftVec (e : Matrix (Fin 4) (Fin 4) ℝ) (U : Fin 3 → ℝ) : Fin 4 → ℝ :=
  e *ᵥ (Fin.cons 0 U : Fin 4 → ℝ)

theorem frame_mulVec_injective {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) :
    Function.Injective (fun v : Fin 4 → ℝ => e *ᵥ v) := by
  intro v v' h
  have := congrArg (fun v => e⁻¹ *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ he.unit, Matrix.one_mulVec] using this

/-- `u_a (e V)^a = - V^0`. -/
theorem uLow_frame {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (V : Fin 4 → ℝ) :
    ∑ a, ∑ b, G a b * u a * (e *ᵥ V) b = - V 0 := by
  have h1 : (eᵀ * G * e) *ᵥ V = mink *ᵥ V := by rw [he.orth]
  have h2 := congrFun h1 0
  have h3 : (mink *ᵥ V) 0 = - V 0 := by simp [mink, Matrix.mulVec_diagonal]
  rw [← h3, ← h2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  generalize e *ᵥ V = Z
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, he.time, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem mem_fluidTangent_iff {φ : Fields} {p : Pt} {e : Matrix (Fin 4) (Fin 4) ℝ}
    (he : AdaptedFrame (φ.g p) (φ.u p) e) (E : ℝ) (U : Fin 4 → ℝ) :
    (E, U) ∈ fluidTangent φ p ↔ ∃ W : Fin 3 → ℝ, U = liftVec e W := by
  change (∑ a, ∑ b, φ.g p a b * φ.u p a * U b = 0) ↔ _
  constructor
  · intro h
    have hU : U = e *ᵥ (e⁻¹ *ᵥ U) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ he.unit, Matrix.one_mulVec]
    rw [hU, uLow_frame he] at h
    refine ⟨fun j => (e⁻¹ *ᵥ U) j.succ, ?_⟩
    rw [liftVec]
    nth_rewrite 1 [hU]
    congr 1
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero]; linarith
    · rw [Fin.cons_succ]
  · rintro ⟨W, rfl⟩
    rw [liftVec, uLow_frame he, Fin.cons_zero, neg_zero]

theorem liftVec_injective {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) : Function.Injective (liftVec e) := by
  intro W W' h
  have := frame_mulVec_injective he h
  exact (Fin.cons_injective2 this).2

theorem liftVec_apply (e : Matrix (Fin 4) (Fin 4) ℝ) (W : Fin 3 → ℝ) (n : Fin 4) :
    liftVec e W n = ∑ j : Fin 3, e n j.succ * W j := by
  simp [liftVec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem frameT_eq {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (ξ : Cov) :
    ∑ a, u a * ξ a = frameT e ξ := by
  simp [frameT, Matrix.mulVec, dotProduct, he.time]

theorem projUp_frame {φ : Fields} {p : Pt} {e : Matrix (Fin 4) (Fin 4) ℝ}
    (he : AdaptedFrame (φ.g p) (φ.u p) e) (m n : Fin 4) :
    φ.projUp m n p = ∑ j : Fin 3, e m j.succ * e n j.succ := by
  rw [Fields.projUp, inv_apply_frame he]; ring

theorem projUp_mulVec_frame {φ : Fields} {p : Pt} {e : Matrix (Fin 4) (Fin 4) ℝ}
    (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov) (n : Fin 4) :
    ∑ a, φ.projUp n a p * ξ a = ∑ j : Fin 3, e n j.succ * frameX e ξ j := by
  simp only [projUp_frame he, frameX, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem dot_liftVec (e : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Cov) (W : Fin 3 → ℝ) :
    ∑ a, ξ a * ∑ j : Fin 3, e a j.succ * W j = ∑ j, frameX e ξ j * W j := by
  simp only [frameX, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem projUp_quad_frame {φ : Fields} {p : Pt} {e : Matrix (Fin 4) (Fin 4) ℝ}
    (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov) :
    ∑ a, ∑ b, φ.projUp a b p * ξ a * ξ b = ∑ j, frameX e ξ j ^ 2 := by
  have h : ∀ a, ∑ b, φ.projUp a b p * ξ a * ξ b = ξ a * ∑ j : Fin 3, e a j.succ * frameX e ξ j := by
    intro a
    rw [← projUp_mulVec_frame he, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [h, dot_liftVec]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The principal symbol of the fluid equations in the rest frame. -/
theorem fluidSymbol_frame {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov) (E : ℝ)
    (W : Fin 3 → ℝ) :
    fluidSymbol C φ p ξ (E, liftVec e W) =
      e *ᵥ (Fin.cons ((C.coef (φ.ε p)).restT (frameT e ξ) (frameX e ξ) E W)
        ((C.coef (φ.ε p)).restX (frameT e ξ) (frameX e ξ) E W) : Fin 4 → ℝ) := by
  funext n
  have hv : (fun n => ∑ j : Fin 3, e n j.succ * frameX e ξ j)
      = fun n => ∑ a, φ.projUp n a p * ξ a := by
    funext n; rw [projUp_mulVec_frame he]
  rw [fluidSymbol_eq h ξ E (liftVec e W) ((mem_fluidTangent_iff he E _).2 ⟨W, rfl⟩) _ rfl
    (frameT e ξ) (∑ j, frameX e ξ j ^ 2) (∑ j, frameX e ξ j * W j)
    (fun n => ∑ j : Fin 3, e n j.succ * frameX e ξ j) (frameT_eq he ξ).symm hv
    (by rw [dot_liftVec]; exact Finset.sum_congr rfl fun b _ => by ring)
    (by simp only [liftVec_apply, dot_liftVec])]
  generalize C.coef (φ.ε p) = c
  generalize frameX e ξ = κ
  generalize frameT e ξ = b
  rw [liftVec_apply, ← he.time]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_succ (n := 3)]
  simp only [Fin.cons_zero, Fin.cons_succ, Coef.restT, Coef.restX, Algebra.algebraMap_self,
    RingHom.id_apply]
  generalize ∑ j, κ j ^ 2 = y
  generalize ∑ j, κ j * W j = w
  simp only [Fin.sum_univ_three]
  ring

theorem fluidSymbol_eq_zero_iff {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov) (E : ℝ)
    (W : Fin 3 → ℝ) :
    fluidSymbol C φ p ξ (E, liftVec e W) = 0 ↔
      (C.coef (φ.ε p)).restT (frameT e ξ) (frameX e ξ) E W = 0 ∧
      (C.coef (φ.ε p)).restX (frameT e ξ) (frameX e ξ) E W = 0 := by
  rw [fluidSymbol_frame h he]
  constructor
  · intro h0
    have h1 := frame_mulVec_injective he (a₂ := 0) (by simpa using h0)
    refine ⟨by simpa using congrFun h1 0, ?_⟩
    funext j
    simpa using congrFun h1 j.succ
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    have : (Fin.cons 0 0 : Fin 4 → ℝ) = 0 := by
      funext j; refine Fin.cases rfl (fun i => ?_) j; simp
    rw [this, Matrix.mulVec_zero]

end BDNK
