import ZerothLaw.Curvature
import ZerothLaw.Defs
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ricci tensor and scalar curvature of a spacetime

Symmetry and bilinearity of the Ricci tensor, basis independence of the scalar curvature, and the
linear algebra lemmas about traces and causal vectors used for the zeroth law.
-/

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

open Lorentzian

/-! ### Traces -/

section Trace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- If `T` kills `k` and maps the hyperplane `ker l ∋ k` into the line of `k`, then
`tr T = l (T n)` for any `n` with `l n = 1`. -/
theorem trace_eq_of_hyperplane (T : V →ₗ[ℝ] V) (l μ : V →ₗ[ℝ] ℝ) {k n : V} (hn : l n = 1)
    (hk : l k = 0) (hTk : T k = 0) (hT : ∀ v, l v = 0 → T v = μ (T v) • k) :
    LinearMap.trace ℝ V T = l (T n) := by
  have h : T = (μ ∘ₗ T ∘ₗ (LinearMap.id - l.smulRight n)).smulRight k + l.smulRight (T n) := by
    ext v
    have h1 := hT (v - l v • n) (by simp [hn])
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    rw [← h1]; simp
  conv_lhs => rw [h]
  rw [map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  simp [hk, hTk]

/-- Adjoint endomorphisms for a nondegenerate bilinear form have the same trace. -/
theorem trace_eq_of_adjoint (g : LinearMap.BilinForm ℝ V) (hg : g.Nondegenerate)
    (A B : V →ₗ[ℝ] V) (h : ∀ v w, g (A v) w = g v (B w)) :
    LinearMap.trace ℝ V A = LinearMap.trace ℝ V B := by
  have h1 : (g.toDual hg).conj A = Module.Dual.transpose (R := ℝ) B := by
    ext φ w
    obtain ⟨v, rfl⟩ := (g.toDual hg).surjective φ
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, Module.Dual.transpose_apply]
    rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def]
    exact h v w
  rw [← LinearMap.trace_conj' A (g.toDual hg), h1, LinearMap.trace_transpose']

/-- The trace `g^{ij} r_{ij}` in a basis is the trace of the endomorphism `A` with
`r(v, w) = g(A v, w)`. -/
theorem trace_inverse_gram_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (g : LinearMap.BilinForm ℝ V) (hg : g.Nondegenerate) (A : V →ₗ[ℝ] V) (r : V → V → ℝ)
    (h : ∀ v w, r v w = g (A v) w) :
    ((Matrix.of fun i j ↦ g (b i) (b j))⁻¹ * Matrix.of fun i j ↦ r (b i) (b j)).trace
      = LinearMap.trace ℝ V A := by
  set G : Matrix ι ι ℝ := Matrix.of fun i j ↦ g (b i) (b j) with hG
  have hGdet : IsUnit G.det := by
    have h1 : G = LinearMap.BilinForm.toMatrix b g := by
      ext i j; simp [hG, LinearMap.BilinForm.toMatrix_apply]
    rw [h1, isUnit_iff_ne_zero]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hg
  have h2 : (Matrix.of fun i j ↦ r (b i) (b j)) = (LinearMap.toMatrix b b A).transpose * G := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hG, h,
      LinearMap.toMatrix_apply]
    have h3 := congrArg (fun x ↦ g x (b j)) (b.sum_repr (A (b i)))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h3
    exact h3.symm
  rw [h2, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mul, Matrix.trace_transpose,
    LinearMap.trace_eq_matrix_trace ℝ b]

end Trace

/-! ### The metric as a bilinear form -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M)

instance instFinDimTangent (p : M) : FiniteDimensional ℝ (TangentSpace I p) :=
  inferInstanceAs (FiniteDimensional ℝ E)

/-- The metric at `p` as an algebraic bilinear form. -/
def gForm (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  LinearMap.mk₂ ℝ (fun v w ↦ S.g p v w) (by simp) (by simp) (by simp) (by simp)

@[simp] theorem gForm_apply (p : M) (v w : TangentSpace I p) : gForm S p v w = S.g p v w := rfl

theorem gForm_nondegenerate (p : M) : (gForm S p).Nondegenerate := by
  refine ⟨fun v hv ↦ S.nondegenerate p v hv, fun v hv ↦ S.nondegenerate p v fun w ↦ ?_⟩
  rw [S.symm]; exact hv w

/-! ### Causal vectors -/

/-- A causal vector orthogonal to a nonzero null vector is a multiple of it. -/
theorem causal_eq_smul_null {p : M} {W k : TangentSpace I p} (hW : S.g p W W ≤ 0)
    (hk : S.IsNull p k) (h : S.g p W k = 0) : ∃ c : ℝ, W = c • k := by
  obtain ⟨v, hv, hpos⟩ := S.exists_timelike_posDef p
  have hvk : S.g p v k ≠ 0 := by
    intro h0
    have := hpos k h0 hk.1
    rw [hk.2] at this
    exact lt_irrefl _ this
  refine ⟨S.g p v W / S.g p v k, ?_⟩
  by_contra hne
  have h1 := hpos (W - (S.g p v W / S.g p v k) • k)
    (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hvk, sub_self])
    (sub_ne_zero.2 hne)
  have h2 : S.g p k W = 0 := by rw [S.symm]; exact h
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h, h2, hk.2] at h1
  linarith

/-- A null vector is not orthogonal to the time orientation. -/
theorem null_time_ne_zero {p : M} {k : TangentSpace I p} (hk : S.IsNull p k) :
    S.g p k (S.timeOrientation p) ≠ 0 := by
  intro h0
  have hT := S.timeOrientation_timelike p
  obtain ⟨c, hc⟩ := causal_eq_smul_null S hT.le hk (by rw [S.symm]; exact h0)
  rw [hc] at hT
  simp [hk.2] at hT

/-! ### The Ricci tensor -/

variable [T2Space M] [I.Boundaryless]

/-- The Ricci tensor is symmetric. -/
theorem ricci_symm (p : M) (v w : TangentSpace I p) : S.ricci p v w = S.ricci p w v := by
  rw [ricci_eq_trace, ricci_eq_trace]
  refine trace_eq_of_adjoint (gForm S p) (gForm_nondegenerate S p) _ _ fun z y ↦ ?_
  change S.g p (Rm S p z v w) y = S.g p z (Rm S p y w v)
  rw [Rm_pair S z v w y, Rm_antisymm S p w y z, S.symm p z, Rm_pair S y w v z,
    Rm_antisymm S p v z y]
  have h1 := Rm_skew S z v y w
  have h2 := Rm_pair S z v y w
  simp only [map_neg, neg_apply]
  rw [S.symm p y] at h1
  linarith

theorem ricci_add_smul_left (p : M) (a : ℝ) (v v' w : TangentSpace I p) :
    S.ricci p (a • v + v') w = a * S.ricci p v w + S.ricci p v' w := by
  have h : RmLin S p (a • v + v') w = a • RmLin S p v w + RmLin S p v' w := by
    ext z
    change Rm S p z (a • v + v') w = a • Rm S p z v w + Rm S p z v' w
    rw [Rm_antisymm S p z, Rm_add_smul_left, Rm_antisymm S p z v, Rm_antisymm S p z v']
    module
  rw [ricci_eq_trace, ricci_eq_trace, ricci_eq_trace, h, map_add, map_smul, smul_eq_mul]

/-- The Ricci tensor as an algebraic bilinear form. -/
def ricciForm (p : M) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  LinearMap.mk₂ ℝ (fun v w ↦ S.ricci p v w)
    (fun v v' w ↦ by simpa using ricci_add_smul_left S p 1 v v' w)
    (fun a v w ↦ by
      have h0 : S.ricci p 0 w = 0 := by simpa using ricci_add_smul_left S p (-1) 0 0 w
      simpa [h0] using ricci_add_smul_left S p a v 0 w)
    (fun v w w' ↦ by
      simp only [ricci_symm S p v]
      simpa using ricci_add_smul_left S p 1 w w' v)
    (fun a v w ↦ by
      have h0 : S.ricci p 0 v = 0 := by simpa using ricci_add_smul_left S p (-1) 0 0 v
      simp only [ricci_symm S p v]
      simpa [h0] using ricci_add_smul_left S p a w 0 v)

/-- The Ricci endomorphism `R^μ_ν`. -/
def ricciEndo (p : M) : TangentSpace I p →ₗ[ℝ] TangentSpace I p :=
  (ricciForm S p).symmCompOfNondegenerate (gForm S p) (gForm_nondegenerate S p)

theorem ricciEndo_spec (p : M) (v w : TangentSpace I p) :
    S.ricci p v w = gForm S p (ricciEndo S p v) w :=
  ((ricciForm S p).symmCompOfNondegenerate_left_apply (gForm_nondegenerate S p) w v).symm

theorem scalarCurvature_eq_trace (p : M) :
    scalarCurvature S p = LinearMap.trace ℝ _ (ricciEndo S p) :=
  trace_inverse_gram_mul (Module.finBasis ℝ (TangentSpace I p)) (gForm S p)
    (gForm_nondegenerate S p) (ricciEndo S p) (S.ricci p) (ricciEndo_spec S p)

/-- The scalar curvature `g^{μν} R_{μν}` can be computed in any basis. -/
theorem scalarCurvature_eq_of_basis (p : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I p)) :
    scalarCurvature S p = ((Matrix.of fun i j ↦ S.g p (b i) (b j))⁻¹
      * Matrix.of fun i j ↦ S.ricci p (b i) (b j)).trace :=
  (scalarCurvature_eq_trace S p).trans
    (trace_inverse_gram_mul b (gForm S p) (gForm_nondegenerate S p) (ricciEndo S p) (S.ricci p)
      (ricciEndo_spec S p)).symm

end ZerothLaw
