import ZerothLaw.Curvature
import ZerothLaw.Defs

/-!
# Second covariant derivative of a Killing field

For a Killing field `K` we prove `∇²_{u,v} K = R(u, K) v` (Kostant's formula, in index form
`∇_μ ∇_ν K_ρ = R_{ρνμ}{}^σ K_σ`).
-/

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

open Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : Spacetime I M)

theorem IsKillingField.vreg {S : Spacetime I M} {K : Π x : M, TangentSpace I x}
    (hK : IsKillingField S K) (p : M) : VReg p K :=
  Eventually.of_forall fun _ ↦ hK.contMDiff.contMDiffAt

/-- The second covariant derivative `∇²_{u,v} K = ∇_u ∇_V K - ∇_{∇_u V} K` at `p`, with `V` the
coordinate extension of `v`. -/
def nabla2 (K : Π x : M, TangentSpace I x) (p : M) (u v : TangentSpace I p) : TangentSpace I p :=
  S.connection (fun y ↦ S.connection K y (extend E v y)) p u
    - S.connection K p (S.connection (extend E v) p u)

variable [T2Space M] [I.Boundaryless]

variable {S} {K : Π x : M, TangentSpace I x}

/-- `∇²K` is skew in its last two arguments, by Killing's equation. -/
theorem nabla2_skew (hK : IsKillingField S K) {p : M} (u v w : TangentSpace I p) :
    S.g p (nabla2 S K p u v) w + S.g p v (nabla2 S K p u w) = 0 := by
  have hv := vreg_extend v
  have hw := vreg_extend w
  have hKp := hK.vreg p
  have hcv := hv.cov S hKp
  have hcw := hw.cov S hKp
  have h0 : (fun y ↦ S.g y (S.connection K y (extend E v y)) (extend E w y))
      + (fun y ↦ S.g y (extend E v y) (S.connection K y (extend E w y))) = fun _ ↦ (0 : ℝ) := by
    funext y; exact hK.killing y _ _
  have h1 : d% ((fun y ↦ S.g y (S.connection K y (extend E v y)) (extend E w y))
      + (fun y ↦ S.g y (extend E v y) (S.connection K y (extend E w y)))) p u = 0 := by
    rw [h0, mvfderiv_const]; rfl
  rw [mvfderiv_add (hcv.g S hw).mdiffAt (hv.g S hcw).mdiffAt, add_apply,
    d_g S hcv.mdiffAt hw.mdiffAt, d_g S hv.mdiffAt hcw.mdiffAt] at h1
  simp only [extend_apply_self] at h1
  have h2 := hK.killing p (S.connection (extend E v) p u) w
  have h3 := hK.killing p v (S.connection (extend E w) p u)
  simp only [nabla2, map_sub, sub_apply]
  linarith

/-- The alternation of `∇²K` in its first two arguments is curvature. -/
theorem nabla2_alt (hK : IsKillingField S K) {p : M} (u v : TangentSpace I p) :
    nabla2 S K p u v - nabla2 S K p v u = Rm S p u v (K p) := by
  rw [← comm_eq_Rm S u v (hK.vreg p)]
  have h := (cov_extend_comm S p u v).self_of_nhds
  simp only [extend_apply_self] at h
  simp only [nabla2, comm, h]
  abel

/-- **Kostant's formula** `∇²_{u,v} K = R(u, K) v` for a Killing field. -/
theorem nabla2_eq (hK : IsKillingField S K) {p : M} (u v w : TangentSpace I p) :
    S.g p (nabla2 S K p u v) w = S.g p (Rm S p u (K p) v) w := by
  have A : ∀ a b c : TangentSpace I p, S.g p (nabla2 S K p a b) c - S.g p (nabla2 S K p b a) c
      = S.g p (Rm S p a b (K p)) c := by
    intro a b c
    rw [← nabla2_alt hK a b, map_sub, sub_apply]
  have B : ∀ a b c : TangentSpace I p,
      S.g p (nabla2 S K p a b) c = - S.g p (nabla2 S K p a c) b := by
    intro a b c
    have := nabla2_skew hK a b c
    rw [S.symm p b] at this
    linarith
  have Bi : ∀ a b c d : TangentSpace I p, S.g p (Rm S p a b c) d + S.g p (Rm S p b c a) d
      + S.g p (Rm S p c a b) d = 0 := by
    intro a b c d
    have := congrArg (fun x ↦ S.g p x d) (Rm_bianchi S a b c)
    simpa using this
  have C : ∀ a b c d : TangentSpace I p, S.g p (Rm S p a b c) d = - S.g p (Rm S p b a c) d := by
    intro a b c d
    rw [Rm_antisymm S p a b c]; simp
  have D : ∀ a b c d : TangentSpace I p, S.g p (Rm S p a b c) d = - S.g p (Rm S p a b d) c := by
    intro a b c d
    have := Rm_skew S a b c d
    rw [S.symm p c] at this
    linarith
  -- twice the left side, from the skewness in `(v, w)` and the alternations
  have h1 : 2 * S.g p (nabla2 S K p u v) w = S.g p (Rm S p u v (K p)) w
      - S.g p (Rm S p v w (K p)) u + S.g p (Rm S p w u (K p)) v := by
    linarith [A u v w, A v w u, A w u v, B v u w, B w v u, B u w v]
  have h2 := Rm_pair S u v (K p) w
  have h3 := Rm_pair S v w (K p) u
  have h4 := Rm_pair S w u (K p) v
  linarith [Bi (K p) u v w, Bi u v w (K p), Bi v w u (K p), Bi w u v (K p),
    C (K p) u v w, D (K p) u v w, D (K p) u w v, D (K p) v w u, D (K p) w u v,
    Rm_pair S u (K p) v w, Rm_pair S v (K p) w u, Rm_pair S w (K p) u v,
    D u v w (K p), D v w u (K p), D w u v (K p), D u v (K p) w, D v w (K p) u, D w u (K p) v,
    Rm_pair S u v w (K p), Rm_pair S v w u (K p), Rm_pair S w u v (K p),
    C w (K p) u v, C u (K p) v w, C v (K p) w u]

end ZerothLaw
