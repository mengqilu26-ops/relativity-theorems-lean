import ZerothLaw.Regularity
import Mathlib.LinearAlgebra.Trace

/-!
# Algebraic symmetries of the curvature of a spacetime

`Spacetime.ricci` is defined in `MathlibExt` through `CovariantDerivative.extendCurvature`, the
curvature expression evaluated on coordinate extensions. We prove for the connection of a spacetime
that this expression has the symmetries of a Riemann tensor, that it computes
`∇_U ∇_V σ - ∇_V ∇_U σ` for every smooth field `σ`, and that `Spacetime.ricci` is a trace.
-/

open Bundle FiberBundle VectorField Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

open Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M)

/-- The curvature tensor `R(u, v) w` of a spacetime. -/
abbrev Rm (p : M) (u v w : TangentSpace I p) : TangentSpace I p :=
  S.connection.extendCurvature p u v w

/-- `∇_U ∇_V σ - ∇_V ∇_U σ` at `p`, for the commuting coordinate extensions `U, V` of `u, v`. -/
def comm (p : M) (u v : TangentSpace I p) (σ : Π x : M, TangentSpace I x) : TangentSpace I p :=
  S.connection (fun y ↦ S.connection σ y (extend E v y)) p u
    - S.connection (fun y ↦ S.connection σ y (extend E u y)) p v

theorem Rm_eq_comm (p : M) (u v w : TangentSpace I p) :
    Rm S p u v w = comm S p u v (extend E w) := by
  simp only [Rm, CovariantDerivative.extendCurvature, comm,
    mlieBracket_extend (mem_chart_source H p), map_zero, sub_zero]

theorem comm_antisymm (p : M) (u v : TangentSpace I p) (σ : Π x : M, TangentSpace I x) :
    comm S p u v σ = - comm S p v u σ := by simp [comm]

theorem Rm_antisymm (p : M) (u v w : TangentSpace I p) : Rm S p u v w = - Rm S p v u w :=
  S.connection.extendCurvature_antisymm p u v w

theorem Rm_self (p : M) (u w : TangentSpace I p) : Rm S p u u w = 0 := by
  rw [Rm_eq_comm]; simp [comm]

/-- Torsion-freeness on coordinate fields. -/
theorem cov_extend_comm (p : M) (u v : TangentSpace I p) :
    ∀ᶠ q in 𝓝 p, S.connection (extend E v) q (extend E u q)
      = S.connection (extend E u) q (extend E v q) := by
  filter_upwards [eventually_mem_chart (H := H) p, (vreg_extend u).eventually,
    (vreg_extend v).eventually] with q hq hu hv
  have h := S.connection.torsion_apply hu.mdiffAt hv.mdiffAt
  rw [S.torsion_eq_zero, mlieBracket_extend hq] at h
  simp only [zero_apply, sub_zero] at h
  exact (sub_eq_zero.1 h.symm)

variable [T2Space M] [I.Boundaryless]

/-- The commutator of covariant derivatives is skew for the metric. -/
theorem comm_skew {p : M} (u v : TangentSpace I p) {σ τ : Π x : M, TangentSpace I x}
    (hσ : VReg p σ) (hτ : VReg p τ) :
    S.g p (comm S p u v σ) (τ p) + S.g p (σ p) (comm S p u v τ) = 0 := by
  have hh : CMDiffAt 2 (fun y ↦ S.g y (σ y) (τ y)) p :=
    (hσ.g S hτ).self_of_nhds.of_le (by simp)
  have key : ∀ a b : TangentSpace I p,
      d% (fun q ↦ d% (fun y ↦ S.g y (σ y) (τ y)) q (extend E b q)) p a
        = S.g p (S.connection (fun y ↦ S.connection σ y (extend E b y)) p a) (τ p)
          + S.g p (S.connection σ p b) (S.connection τ p a)
          + (S.g p (S.connection σ p a) (S.connection τ p b)
          + S.g p (σ p) (S.connection (fun y ↦ S.connection τ y (extend E b y)) p a)) := by
    intro a b
    have hb := vreg_extend b
    have h1 : (fun q ↦ d% (fun y ↦ S.g y (σ y) (τ y)) q (extend E b q)) =ᶠ[𝓝 p]
        (fun q ↦ S.g q (S.connection σ q (extend E b q)) (τ q))
          + (fun q ↦ S.g q (σ q) (S.connection τ q (extend E b q))) := by
      filter_upwards [hσ.eventually, hτ.eventually] with q h2 h3
      exact d_g S h2.mdiffAt h3.mdiffAt _
    have hcσ := hb.cov S hσ
    have hcτ := hb.cov S hτ
    rw [mvfderiv_congr h1, mvfderiv_add (hcσ.g S hτ).mdiffAt (hσ.g S hcτ).mdiffAt,
      add_apply, d_g S hcσ.mdiffAt hτ.mdiffAt, d_g S hσ.mdiffAt hcτ.mdiffAt]
    simp only [extend_apply_self]
  have h := mvfderiv_extend_comm hh u v
  rw [key, key] at h
  simp only [comm, map_sub, sub_apply]
  linarith

theorem Rm_skew {p : M} (u v w z : TangentSpace I p) :
    S.g p (Rm S p u v w) z + S.g p w (Rm S p u v z) = 0 := by
  have := comm_skew S u v (vreg_extend w) (vreg_extend z)
  simpa only [Rm_eq_comm, extend_apply_self] using this

/-- The commutator on a smooth field only depends on the value of the field: it is curvature. -/
theorem comm_eq_Rm {p : M} (u v : TangentSpace I p) {σ : Π x : M, TangentSpace I x}
    (hσ : VReg p σ) : comm S p u v σ = Rm S p u v (σ p) := by
  refine sub_eq_zero.1 (S.nondegenerate p _ fun w ↦ ?_)
  have h1 := comm_skew S u v hσ (vreg_extend w)
  have h2 := comm_skew S u v (vreg_extend (σ p)) (vreg_extend w)
  simp only [extend_apply_self] at h1 h2
  rw [Rm_eq_comm, map_sub, sub_apply]
  linarith

/-- First Bianchi identity. -/
theorem Rm_bianchi {p : M} (u v w : TangentSpace I p) :
    Rm S p u v w + Rm S p v w u + Rm S p w u v = 0 := by
  have h : ∀ a b c : TangentSpace I p,
      S.connection (fun y ↦ S.connection (extend E a) y (extend E b y)) p c
        = S.connection (fun y ↦ S.connection (extend E b) y (extend E a y)) p c := by
    intro a b c
    rw [cov_congr S ((vreg_extend b).cov S (vreg_extend a)).mdiffAt (cov_extend_comm S p b a)]
  simp only [Rm_eq_comm, comm]
  rw [h w v u, h u w v, h v u w]
  abel

/-- Pair symmetry of the curvature. -/
theorem Rm_pair {p : M} (u v w z : TangentSpace I p) :
    S.g p (Rm S p u v w) z = S.g p (Rm S p w z u) v := by
  have B : ∀ a b c d : TangentSpace I p, S.g p (Rm S p a b c) d + S.g p (Rm S p b c a) d
      + S.g p (Rm S p c a b) d = 0 := by
    intro a b c d
    have := congrArg (fun x ↦ S.g p x d) (Rm_bianchi S a b c)
    simpa using this
  have A : ∀ a b c d : TangentSpace I p, S.g p (Rm S p a b c) d = - S.g p (Rm S p b a c) d := by
    intro a b c d
    rw [Rm_antisymm S p a b c]; simp
  have C : ∀ a b c d : TangentSpace I p, S.g p (Rm S p a b c) d = - S.g p (Rm S p a b d) c := by
    intro a b c d
    have := Rm_skew S a b c d
    rw [S.symm p c] at this
    linarith
  linarith [B u v w z, B v w z u, B w z u v, B z u v w,
    C v w z u, C w z v u, A z v w u, A z u w v, C u z w v, A u w z v, C w u z v,
    A z u v w, C u v z w, C v z u w]

theorem Rm_add_smul_left {p : M} (a : ℝ) (u u' v w : TangentSpace I p) :
    Rm S p (a • u + u') v w = a • Rm S p u v w + Rm S p u' v w := by
  have h : S.connection (fun y ↦ S.connection (extend E w) y (extend E (a • u + u') y)) p v
      = a • S.connection (fun y ↦ S.connection (extend E w) y (extend E u y)) p v
        + S.connection (fun y ↦ S.connection (extend E w) y (extend E u' y)) p v := by
    have h1 := ((vreg_extend u).cov S (vreg_extend w)).mdiffAt
    have h2 := ((vreg_extend u').cov S (vreg_extend w)).mdiffAt
    have h3 := ((vreg_extend (a • u + u')).cov S (vreg_extend w)).mdiffAt
    have h4 : MDiffAt (T% (a • fun y ↦ S.connection (extend E w) y (extend E u y))) p :=
      MDifferentiableAt.smul_const_section h1
    rw [cov_congr S (τ := (a • fun y ↦ S.connection (extend E w) y (extend E u y))
      + fun y ↦ S.connection (extend E w) y (extend E u' y)) h3 ?_]
    · rw [S.connection.isCovariantDerivativeOnUniv.add h4 h2,
        S.connection.isCovariantDerivativeOnUniv.smul_const a h1]
      simp
    · filter_upwards [eventually_mem_chart (H := H) p] with q hq
      simp [extend_add_smul hq]
  simp only [Rm_eq_comm, comm, map_add, map_smul, h]
  module

/-- The linear map `z ↦ R(z, v) w`. -/
def RmLin (p : M) (v w : TangentSpace I p) : TangentSpace I p →ₗ[ℝ] TangentSpace I p where
  toFun z := Rm S p z v w
  map_add' x y := by simpa using Rm_add_smul_left S 1 x y v w
  map_smul' a x := by
    have h0 : Rm S p 0 v w = 0 := by simpa using Rm_add_smul_left S (-1) 0 0 v w
    simpa [h0] using Rm_add_smul_left S a x 0 v w

/-- `Spacetime.ricci` is the trace of `z ↦ R(z, v) w`. -/
theorem ricci_eq_trace (p : M) (v w : TangentSpace I p) :
    S.ricci p v w = LinearMap.trace ℝ (TangentSpace I p) (RmLin S p v w) := by
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ (TangentSpace I p))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rfl

end ZerothLaw
