import Birkhoff.Defs
/-! # Rotations of `ℝ³` -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

/-- The cross product on `E3`. -/
def cross (X Y : E3) : E3 := WithLp.toLp 2 (crossProduct X.ofLp Y.ofLp)

namespace RotationsAux

theorem rot_ofLp (A : SO3) (y : E3) (i : Fin 3) :
    rot A y i = (A : Matrix (Fin 3) (Fin 3) ℝ) i 0 * y 0 + (A : Matrix (Fin 3) (Fin 3) ℝ) i 1 * y 1
      + (A : Matrix (Fin 3) (Fin 3) ℝ) i 2 * y 2 := by
  have : rot A y i = ((A : Matrix (Fin 3) (Fin 3) ℝ).mulVec y.ofLp) i := rfl
  rw [this, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem cross_0 (x y : E3) : cross x y 0 = x 1 * y 2 - x 2 * y 1 := by
  simp [cross, cross_apply]
theorem cross_1 (x y : E3) : cross x y 1 = x 2 * y 0 - x 0 * y 2 := by
  simp [cross, cross_apply]
theorem cross_2 (x y : E3) : cross x y 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [cross, cross_apply]

theorem inner_eq (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  ring

theorem ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

theorem mul_transpose (A : SO3) : (A : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ).transpose = 1 := by
  have := (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
  exact (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 this

theorem transpose_mul (A : SO3) : (A : Matrix (Fin 3) (Fin 3) ℝ).transpose * (A : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  have := (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
  exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 this

theorem det_eq (A : SO3) : (A : Matrix (Fin 3) (Fin 3) ℝ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).2

theorem adjugate_eq (A : SO3) :
    (A : Matrix (Fin 3) (Fin 3) ℝ).adjugate = (A : Matrix (Fin 3) (Fin 3) ℝ).transpose := by
  have h := Matrix.mul_adjugate (A : Matrix (Fin 3) (Fin 3) ℝ)
  rw [det_eq, one_smul] at h
  have := congrArg (fun B ↦ (A : Matrix (Fin 3) (Fin 3) ℝ).transpose * B) h
  simpa only [← mul_assoc, transpose_mul, one_mul, mul_one] using this

/-- The factor in the Cayley parametrisation. -/
def ck (v : E3) : ℝ := 2 / (1 + ‖v‖ ^ 2)

theorem ck_eq (v : E3) : ck v * (1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 2 := by
  have : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by positivity
  rw [ck, norm_sq_eq, ← add_assoc, ← add_assoc]
  exact div_mul_cancel₀ _ this.ne'

/-- The matrix of the Cayley rotation, explicitly. -/
def cM (k a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - k * (b ^ 2 + c ^ 2), k * (a * b - c), k * (a * c + b);
    k * (a * b + c), 1 - k * (a ^ 2 + c ^ 2), k * (b * c - a);
    k * (a * c - b), k * (b * c + a), 1 - k * (a ^ 2 + b ^ 2)]

theorem cayley_matrix (v : E3) :
    1 + (2 / (1 + ‖v‖ ^ 2)) • ((LinearMap.toMatrix' (crossProduct v.ofLp))
      + (LinearMap.toMatrix' (crossProduct v.ofLp)) * (LinearMap.toMatrix' (crossProduct v.ofLp)))
      = cM (ck v) (v 0) (v 1) (v 2) := by
  have hK : LinearMap.toMatrix' (crossProduct v.ofLp) =
      !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply, cross_apply]
  rw [hK, ← ck]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_mul_left_iff, cM] <;> ring

theorem cM_mem {k a b c : ℝ} (hk : k * (1 + a ^ 2 + b ^ 2 + c ^ 2) = 2) :
    cM k a b c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, cM]
    · linear_combination k * (b ^ 2 + c ^ 2) * hk
    · linear_combination -k * (a * b) * hk
    · linear_combination -k * (a * c) * hk
    · linear_combination -k * (a * b) * hk
    · linear_combination k * (a ^ 2 + c ^ 2) * hk
    · linear_combination -k * (b * c) * hk
    · linear_combination -k * (a * c) * hk
    · linear_combination -k * (b * c) * hk
    · linear_combination k * (a ^ 2 + b ^ 2) * hk
  · simp [Matrix.det_fin_three, cM]
    linear_combination k * (a ^ 2 + b ^ 2 + c ^ 2) * hk

theorem cayley_mem (v : E3) :
    1 + (2 / (1 + ‖v‖ ^ 2)) • ((LinearMap.toMatrix' (crossProduct v.ofLp))
      + (LinearMap.toMatrix' (crossProduct v.ofLp)) * (LinearMap.toMatrix' (crossProduct v.ofLp)))
      ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [cayley_matrix]
  exact cM_mem (ck_eq v)

end RotationsAux
open RotationsAux

theorem rot_one : rot 1 = ContinuousLinearMap.id ℝ E3 := by
  unfold rot
  exact map_one (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))
theorem rot_mul (A B : SO3) : rot (A * B) = (rot A) ∘L (rot B) := by
  unfold rot
  exact map_mul (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) _ _
theorem rot_mul_apply (A B : SO3) (y : E3) : rot (A * B) y = rot A (rot B y) := by
  rw [rot_mul]; rfl
theorem rot_inv_apply (A : SO3) (y : E3) : rot A⁻¹ (rot A y) = y := by
  rw [← rot_mul_apply, inv_mul_cancel, rot_one]; rfl
theorem inner_rot (A : SO3) (x y : E3) : ⟪rot A x, rot A y⟫ = ⟪x, y⟫ := by
  have h := transpose_mul A
  have e (i j) := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at e
  have h00 := e 0 0; have h01 := e 0 1; have h02 := e 0 2
  have h11 := e 1 1; have h12 := e 1 2; have h22 := e 2 2
  simp at h00 h01 h02 h11 h12 h22
  rw [inner_eq, inner_eq]
  simp only [rot_ofLp]
  linear_combination (x 0 * y 0) * h00 + (x 0 * y 1 + x 1 * y 0) * h01
    + (x 0 * y 2 + x 2 * y 0) * h02 + (x 1 * y 1) * h11 + (x 1 * y 2 + x 2 * y 1) * h12
    + (x 2 * y 2) * h22
theorem norm_rot (A : SO3) (x : E3) : ‖rot A x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_real_inner _ _ _ (rot A x), inner_rot, ← norm_eq_sqrt_real_inner]
theorem rot_cross (A : SO3) (x y : E3) : rot A (cross x y) = cross (rot A x) (rot A y) := by
  have h := adjugate_eq A
  rw [Matrix.adjugate_fin_three] at h
  have e (i j) := congrFun (congrFun h j) i
  simp only [Matrix.transpose_apply] at e
  apply ext3
  all_goals simp only [rot_ofLp, cross_0, cross_1, cross_2]
  · have h0 := e 0 0; have h1 := e 0 1; have h2 := e 0 2
    simp at h0 h1 h2
    linear_combination -(x 1 * y 2 - x 2 * y 1) * h0 - (x 2 * y 0 - x 0 * y 2) * h1
      - (x 0 * y 1 - x 1 * y 0) * h2
  · have h0 := e 1 0; have h1 := e 1 1; have h2 := e 1 2
    simp at h0 h1 h2
    linear_combination -(x 1 * y 2 - x 2 * y 1) * h0 - (x 2 * y 0 - x 0 * y 2) * h1
      - (x 0 * y 1 - x 1 * y 0) * h2
  · have h0 := e 2 0; have h1 := e 2 1; have h2 := e 2 2
    simp at h0 h1 h2
    linear_combination -(x 1 * y 2 - x 2 * y 1) * h0 - (x 2 * y 0 - x 0 * y 2) * h1
      - (x 0 * y 1 - x 1 * y 0) * h2
theorem rot_injective : Function.Injective rot := by
  intro A B h
  unfold rot at h
  exact Subtype.ext ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).injective h)

/-- Lagrange's identity. -/
theorem inner_cross_cross (a b c d : E3) :
    ⟪cross a b, cross c d⟫ = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp only [inner_eq, cross_0, cross_1, cross_2]
  ring

/-- Cayley parametrisation of rotations: `cayley v` is the rotation about `v` by the angle
`2 arctan ‖v‖`. -/
def cayley (v : E3) : SO3 :=
  ⟨1 + (2 / (1 + ‖v‖ ^ 2)) • ((LinearMap.toMatrix' (crossProduct v.ofLp))
      + (LinearMap.toMatrix' (crossProduct v.ofLp)) * (LinearMap.toMatrix' (crossProduct v.ofLp))),
    cayley_mem v⟩

namespace RotationsAux

theorem coe_cayley (v : E3) :
    (cayley v : Matrix (Fin 3) (Fin 3) ℝ) = cM (ck v) (v 0) (v 1) (v 2) := cayley_matrix v

theorem cross_self' (x : E3) : cross x x = 0 := by
  apply ext3 <;> simp only [cross_0, cross_1, cross_2, PiLp.zero_apply] <;> ring

theorem cross_smul_left (c : ℝ) (x y : E3) : cross (c • x) y = c • cross x y := by
  apply ext3 <;> simp only [cross_0, cross_1, cross_2, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem cross_smul_right (c : ℝ) (x y : E3) : cross x (c • y) = c • cross x y := by
  apply ext3 <;> simp only [cross_0, cross_1, cross_2, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem cross_add_right (x y z : E3) : cross x (y + z) = cross x y + cross x z := by
  apply ext3 <;> simp only [cross_0, cross_1, cross_2, PiLp.add_apply] <;> ring

theorem cross_zero_right (x : E3) : cross x 0 = 0 := by
  apply ext3 <;> simp [cross_0, cross_1, cross_2]

theorem cross_neg_right (x y : E3) : cross x (-y) = -cross x y := by
  apply ext3 <;> simp only [cross_0, cross_1, cross_2, PiLp.neg_apply] <;> ring

/-- `a × (b × c) = ⟪a, c⟫ b - ⟪a, b⟫ c`. -/
theorem cross_cross_right (a b c : E3) : cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  apply ext3 <;> simp only [cross_0, cross_1, cross_2, inner_eq, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] <;> ring

theorem cross_anticomm (x y : E3) : cross x y = -cross y x := by
  apply ext3 <;> simp only [cross_0, cross_1, cross_2, PiLp.neg_apply] <;> ring

theorem inner_cross_left (x y : E3) : ⟪x, cross x y⟫ = 0 := by
  simp only [inner_eq, cross_0, cross_1, cross_2]; ring

theorem inner_cross_right (x y : E3) : ⟪y, cross x y⟫ = 0 := by
  simp only [inner_eq, cross_0, cross_1, cross_2]; ring

/-- For a unit vector `X`: `X × (X × (X × y)) = -(X × y)`. -/
theorem cross_cube {X : E3} (hX : ‖X‖ = 1) (y : E3) :
    cross X (cross X (cross X y)) = -cross X y := by
  rw [cross_cross_right X X (cross X y), inner_cross_left, real_inner_self_eq_norm_sq, hX]
  simp

theorem rot_ext {A B : SO3} (h : ∀ y, rot A y = rot B y) : A = B :=
  rot_injective (ContinuousLinearMap.ext h)

end RotationsAux

theorem cayley_apply (v y : E3) :
    rot (cayley v) y = y + (2 / (1 + ‖v‖ ^ 2)) • (cross v y + cross v (cross v y)) := by
  apply ext3
  all_goals
    rw [rot_ofLp, coe_cayley, ← ck]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
    simp [cM]
    ring
theorem contDiff_cayley (i j : Fin 3) :
    ContDiff ℝ ∞ (fun v : E3 ↦ (cayley v : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  simp only [coe_cayley]
  have hk : ContDiff ℝ ∞ ck := by
    unfold ck
    refine contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) (fun v ↦ ?_)
    positivity
  have h0 : ContDiff ℝ ∞ (fun v : E3 ↦ v 0) := contDiff_piLp_apply 2
  have h1 : ContDiff ℝ ∞ (fun v : E3 ↦ v 1) := contDiff_piLp_apply 2
  have h2 : ContDiff ℝ ∞ (fun v : E3 ↦ v 2) := contDiff_piLp_apply 2
  fin_cases i <;> fin_cases j <;> simp [cM] <;> fun_prop
theorem cayley_zero : cayley 0 = 1 := by
  apply rot_ext
  intro y
  rw [cayley_apply, rot_one]
  have (z : E3) : cross 0 z = 0 := by
    have := cross_smul_left 0 0 z
    rwa [zero_smul, zero_smul] at this
  simp [this]
theorem cayley_fixes (v : E3) (c : ℝ) : rot (cayley v) (c • v) = c • v := by
  rw [cayley_apply, cross_smul_right, cross_self', smul_zero, cross_zero_right]
  simp
/-- An explicit rotation, smooth in `n`, taking the unit vector `n` to the unit vector `e ≠ -n`. -/
theorem cayley_align {n e : E3} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (h : 1 + ⟪n, e⟫ ≠ 0) :
    rot (cayley ((1 + ⟪n, e⟫)⁻¹ • cross n e)) n = e := by
  have hP : ‖cross n e‖ ^ 2 = 1 - ⟪n, e⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cross_cross, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hn, he, real_inner_comm n e]
    ring
  have h1 : cross (cross n e) n = e - ⟪n, e⟫ • n := by
    rw [cross_anticomm, cross_cross_right, real_inner_self_eq_norm_sq, hn]
    simp
  have h2 : cross (cross n e) (cross (cross n e) n) = -(1 - ⟪n, e⟫ ^ 2) • n := by
    rw [cross_cross_right, real_inner_self_eq_norm_sq, hP, real_inner_comm, inner_cross_left]
    module
  have h3 : 2 / (1 + ‖(1 + ⟪n, e⟫)⁻¹ • cross n e‖ ^ 2) = 1 + ⟪n, e⟫ := by
    rw [norm_smul, mul_pow, hP, Real.norm_eq_abs, sq_abs]
    generalize ⟪n, e⟫ = c at h
    have : 1 + (1 + c)⁻¹ ^ 2 * (1 - c ^ 2) = 2 / (1 + c) := by
      field_simp
      ring
    rw [this]
    field_simp
  rw [cayley_apply, h3]
  simp only [cross_smul_left, cross_smul_right]
  rw [h2, h1]
  generalize ⟪n, e⟫ = c at h
  match_scalars
  all_goals field_simp
  all_goals ring
theorem conj_cayley (A : SO3) (v : E3) : A * cayley v * A⁻¹ = cayley (rot A v) := by
  apply rot_ext
  intro y
  obtain ⟨z, rfl⟩ : ∃ z, y = rot A z := ⟨rot A⁻¹ y, by
    have := rot_inv_apply A⁻¹ y
    rwa [inv_inv, eq_comm] at this⟩
  rw [rot_mul_apply, rot_mul_apply, rot_inv_apply, cayley_apply, cayley_apply, norm_rot,
    ← rot_cross, ← rot_cross]
  simp only [map_add, map_smul]
/-- Rotations about a fixed unit vector form a one-parameter group. -/
theorem cayley_smul_mul {X : E3} (hX : ‖X‖ = 1) {a b : ℝ} (h : a * b ≠ 1) :
    cayley (a • X) * cayley (b • X) = cayley (((a + b) / (1 - a * b)) • X) := by
  apply rot_ext
  intro y
  have h1 : 0 < 1 + a ^ 2 := by positivity
  have h2 : 0 < 1 + b ^ 2 := by positivity
  have h3 : 1 - a * b ≠ 0 := fun h' ↦ h (by linarith)
  have h4 : 2 / (1 + ((a + b) / (1 - a * b)) ^ 2) =
      2 * (1 - a * b) ^ 2 / ((1 + a ^ 2) * (1 + b ^ 2)) := by
    have h5 : 1 + ((a + b) / (1 - a * b)) ^ 2 =
        ((1 + a ^ 2) * (1 + b ^ 2)) / (1 - a * b) ^ 2 := by
      field_simp
      ring
    rw [h5]
    field_simp
  rw [rot_mul_apply]
  simp only [cayley_apply, cross_smul_left, cross_smul_right, cross_add_right, cross_cube hX,
    norm_smul, hX, mul_one, Real.norm_eq_abs, sq_abs, cross_neg_right, h4]
  generalize cross X (cross X y) = w
  generalize cross X y = u
  have h5 : 1 - b * a ≠ 0 := by rwa [mul_comm b a]
  match_scalars
  all_goals field_simp
  all_goals ring
theorem axisRotation_eq_cayley (i : Fin 3) {s : ℝ} (hs : |s| < Real.pi) :
    axisRotation i s = cayley (Real.tan (s / 2) • EuclideanSpace.single i (1 : ℝ)) := by
  have hC : Real.cos (s / 2) ≠ 0 := by
    rw [abs_lt] at hs
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have hk : ck (Real.tan (s / 2) • EuclideanSpace.single i (1 : ℝ)) = 2 * Real.cos (s / 2) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (s / 2)
    rw [ck, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
      Real.tan_eq_sin_div_cos]
    have : 1 + (Real.sin (s / 2) / Real.cos (s / 2)) ^ 2 = 1 / Real.cos (s / 2) ^ 2 := by
      field_simp
      linarith
    rw [this]
    field_simp
  apply Subtype.ext
  rw [coe_cayley, hk]
  have h1 := Real.sin_sq_add_cos_sq (s / 2)
  have hc : Real.cos s = 2 * Real.cos (s / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hs' : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  change axisMatrix i s = _
  rw [Real.tan_eq_sin_div_cos]
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [axisMatrix, cM, hc, hs'] <;>
    field_simp <;> linarith

theorem RotationsAux.exists_quarterTurn' {n : E3} (hn : ‖n‖ = 1) :
    ∃ A : SO3, rot A n = n ∧ ∀ y, ⟪n, y⟫ = 0 → rot A y = cross n y := by
  refine ⟨cayley n, by simpa using cayley_fixes n 1, fun y hy ↦ ?_⟩
  rw [cayley_apply, cross_cross_right, hy, real_inner_self_eq_norm_sq, hn]
  norm_num

theorem exists_halfTurn {n : E3} (hn : ‖n‖ = 1) :
    ∃ A : SO3, rot A n = n ∧ ∀ y, ⟪n, y⟫ = 0 → rot A y = -y := by
  obtain ⟨A, h1, h2⟩ := exists_quarterTurn' hn
  refine ⟨A * A, by rw [rot_mul_apply, h1, h1], fun y hy ↦ ?_⟩
  rw [rot_mul_apply, h2 y hy, h2 _ (inner_cross_left _ _), cross_cross_right, hy,
    real_inner_self_eq_norm_sq, hn]
  simp
theorem exists_quarterTurn {n : E3} (hn : ‖n‖ = 1) :
    ∃ A : SO3, rot A n = n ∧ ∀ y, ⟪n, y⟫ = 0 → rot A y = cross n y := by
  exact exists_quarterTurn' hn
/-- The stabilizer of a unit vector determines it up to sign. -/
theorem eq_or_eq_neg_of_stabilizer {n n' : E3} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (h : ∀ A : SO3, rot A n = n → rot A n' = n') : n' = n ∨ n' = -n := by
  obtain ⟨A, h1, h2⟩ := exists_halfTurn hn
  have h3 := h A h1
  have h4 : ⟪n, n' - ⟪n, n'⟫ • n⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have h5 := h2 _ h4
  rw [map_sub, map_smul, h1, h3] at h5
  have h6 : n' = ⟪n, n'⟫ • n := by
    have : (2 : ℝ) • (n' - ⟪n, n'⟫ • n) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h5]
      simp
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)
  generalize ⟪n, n'⟫ = c at h6
  subst h6
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_eq zero_le_one] at hn'
  rcases hn' with rfl | rfl
  · left; simp
  · right; simp
/-- If all small rotations about `X` fix `n` then `X` is parallel to `n`. -/
theorem cross_eq_zero_of_fix {X n : E3} (h : ∀ᶠ a : ℝ in 𝓝 0, rot (cayley (a • X)) n = n) :
    cross X n = 0 := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 h
  have ha : ε / 2 ≠ 0 := by positivity
  have h1 := @h (ε / 2) (by simp [abs_of_pos hε]; exact hε)
  rw [cayley_apply] at h1
  have h2 : 2 / (1 + ‖(ε / 2) • X‖ ^ 2) ≠ 0 := by positivity
  have h3 := (smul_eq_zero.1 (add_eq_left.1 h1)).resolve_left h2
  simp only [cross_smul_left, cross_smul_right] at h3
  have h4 := congrArg (fun z ↦ ⟪cross X n, z⟫) h3
  simp only [inner_add_right, inner_smul_right, inner_cross_right, mul_zero, add_zero,
    inner_zero_right] at h4
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left ha)

end Birkhoff
