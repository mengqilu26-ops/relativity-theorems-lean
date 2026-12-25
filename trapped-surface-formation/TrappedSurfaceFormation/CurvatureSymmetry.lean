import TrappedSurfaceFormation.Raychaudhuri
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The symmetries of the curvature tensor

For the Levi-Civita connection of a spacetime on `ℝ × ℝ × S²`: the two skew symmetries, the first
Bianchi identity, the pair symmetry, and the Ricci tensor as a trace.
-/

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl}

namespace Null

open Ray

/-- The germ at `p` of `Y` is that of a globally smooth field. -/
def Gl (Y : VF) (p : Cyl) : Prop := ∃ Y' : VF, (∀ q, Sm Y' q) ∧ ∀ᶠ q in 𝓝 p, Y' q = Y q

theorem gl_fld (p : Cyl) (z : TangentSpace IC p) : Gl (fld p z) p := by
  obtain ⟨u, hu, h⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) IC (ℝ × ℝ × E2) z
  obtain ⟨t, ht, hto, hpt⟩ := mem_nhds_iff.mp hu
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := IC) p).mem_iff.mp
    (hto.mem_nhds hpt)
  refine ⟨(f : Cyl → ℝ) • fld p z, ?_, ?_⟩
  · exact (ContMDiffOn.smul_section_of_tsupport f.contMDiff.contMDiffOn hto hf (h.mono ht))
  · filter_upwards [f.eventuallyEq_one] with q hq
    simp [hq]

theorem Gl.sm {Y : VF} {p : Cyl} (h : Gl Y p) : Sm Y p := by
  obtain ⟨Y', h1, h2⟩ := h
  exact (h1 p).congr (by filter_upwards [h2] with q hq using hq.symm)

/-- `∇_X Y` is smooth when `X` and `Y` are. -/
theorem sm_conn {X Y : VF} {p : Cyl} (hX : Sm X p) (hY : Gl Y p) :
    Sm (fun q ↦ S.connection Y q (X q)) p := by
  obtain ⟨Y', h1, h2⟩ := hY
  have h3 := S.connection_contMDiff.contMDiff.contMDiff (σ := Y')
    (by simpa using ContMDiff.contMDiffOn (s := univ) h1)
  have h4 : Sm (fun q ↦ S.connection Y' q (X q)) p :=
    ContMDiffAt.clm_bundle_apply (h3.contMDiffAt univ_mem) hX
  refine h4.congr ?_
  filter_upwards [h2.eventually_nhds] with q hq
  have := conn_congr (S := S) (X := Y') (Y := Y) (h1 q).df
    (by filter_upwards [hq] with r hr using hr.symm)
  rw [this]

/-- The derivatives along two fields with constant coordinates commute. -/
theorem mfderiv_comm {f : Cyl → ℝ} {p : Cyl} (hf : ContMDiffAt IC 𝓘(ℝ, ℝ) ∞ f p)
    (a b : TangentSpace IC p) :
    mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ mfderiv IC 𝓘(ℝ, ℝ) f q (fld p b q)) p a =
      mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ mfderiv IC 𝓘(ℝ, ℝ) f q (fld p a q)) p b := by
  set φ := extChartAt IC p with hφ
  set F : ℝ × ℝ × E2 → ℝ := f ∘ φ.symm with hF
  have hs : ∀ᶠ q in 𝓝 p, q ∈ φ.source := extChartAt_source_mem_nhds p
  have hFs : ContDiffAt ℝ ∞ F (φ p) := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × E2) IC ∞ φ.symm (φ p) :=
      (contMDiffOn_extChartAt_symm p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
    refine ContMDiffAt.contDiffAt (ContMDiffAt.comp (φ p) ?_ h1)
    rw [extChartAt_to_inv]
    exact hf
  have hc : ContinuousAt φ p := continuousAt_extChartAt p
  have hFd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F (φ q) := by
    have h1 : ContDiffAt ℝ 1 F (φ p) := hFs.of_le (by simp)
    filter_upwards [hc.eventually (h1.eventually (by simp))] with q hq
    exact hq.differentiableAt (by simp)
  have key : ∀ c : TangentSpace IC p, ∀ᶠ q in 𝓝 p,
      mfderiv IC 𝓘(ℝ, ℝ) f q (fld p c q) = fderiv ℝ F (φ q) c := by
    intro c
    filter_upwards [hs.eventually_nhds, hFd] with q h1 h2
    have h3 : f =ᶠ[𝓝 q] F ∘ φ := by
      filter_upwards [h1] with r hr
      simp only [hF, Function.comp_apply, φ.left_inv hr]
    have h4 : q ∈ (chartAt (ModelProd ℝ (ModelProd ℝ E2)) p).source := by
      simpa [hφ] using h1.self_of_nhds
    rw [h3.mfderiv_eq, mfderiv_comp q h2.mdifferentiableAt (mdifferentiableAt_extChartAt h4)]
    change mfderiv _ _ F (φ q) (mfderiv IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) q (fld p c q)) = _
    rw [frames_mfderiv_fld p c h4, mfderiv_eq_fderiv]
    rfl
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) (φ p) :=
    (hFs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have key2 : ∀ c d : TangentSpace IC p,
      mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ mfderiv IC 𝓘(ℝ, ℝ) f q (fld p d q)) p c =
        fderiv ℝ (fderiv ℝ F) (φ p) c d := by
    intro c d
    have h1 : (fun q ↦ mfderiv IC 𝓘(ℝ, ℝ) f q (fld p d q)) =ᶠ[𝓝 p]
        (fun x ↦ fderiv ℝ F x d) ∘ φ := key d
    have h2 : HasFDerivAt (fun x ↦ fderiv ℝ F x d) _ (φ p) :=
      hF2.hasFDerivAt.clm_apply (hasFDerivAt_const d _)
    have h3 := frames_mfderiv_fld p c (mem_chart_source _ p)
    rw [fld_self] at h3
    rw [h1.mfderiv_eq, mfderiv_comp p h2.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source _ p))]
    change mfderiv _ _ (fun x ↦ fderiv ℝ F x d) (φ p)
      (mfderiv IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) p c) = _
    rw [h3, mfderiv_eq_fderiv, h2.fderiv]
    change fderiv ℝ F (φ p) 0 + fderiv ℝ (fderiv ℝ F) (φ p) c d = _
    rw [map_zero, zero_add]
  rw [key2, key2]
  exact (hFs.isSymmSndFDerivAt (by simp)) a b

/-! ### The symmetries of the curvature -/

theorem conn_fld_symm (S : Spacetime IC Cyl) (p : Cyl) (a b : TangentSpace IC p) :
    ∀ᶠ q in 𝓝 p, S.connection (fld p b) q (fld p a q) = S.connection (fld p a) q (fld p b q) := by
  filter_upwards [mlieBracket_fld p a b, (sm_fld p a).eventually_df, (sm_fld p b).eventually_df]
    with q h1 h2 h3
  exact conn_symm h2 h3 h1

theorem sm_conn_fld (S : Spacetime IC Cyl) (p : Cyl) (a b : TangentSpace IC p) :
    Sm (fun q ↦ S.connection (fld p b) q (fld p a q)) p := sm_conn (sm_fld p a) (gl_fld p b)

/-- The curvature on fields with constant coordinates. -/
theorem curv_eq' (S : Spacetime IC Cyl) (p : Cyl) (a b c : TangentSpace IC p) :
    S.connection.extendCurvature p a b c =
      S.connection (fun q ↦ S.connection (fld p c) q (fld p b q)) p a -
        S.connection (fun q ↦ S.connection (fld p c) q (fld p a q)) p b := by
  have h3 : mlieBracket IC (fld p a) (fld p b) p = 0 := (mlieBracket_fld p a b).self_of_nhds
  change S.connection (fun q ↦ S.connection (fld p c) q (fld p b q)) p a -
      S.connection (fun q ↦ S.connection (fld p c) q (fld p a q)) p b -
      S.connection (fld p c) p (mlieBracket IC (fld p a) (fld p b) p) = _
  rw [h3, map_zero, sub_zero]

/-- `R(a, b, c, d) = g(R(a, b) c, d)`. -/
def Rm (S : Spacetime IC Cyl) (p : Cyl) (a b c d : TangentSpace IC p) : ℝ :=
  S.g p (S.connection.extendCurvature p a b c) d

theorem Rm_skew (S : Spacetime IC Cyl) (p : Cyl) (a b c d : TangentSpace IC p) :
    Rm S p a b c d = - Rm S p b a c d := by
  rw [Rm, S.connection.extendCurvature_antisymm, map_neg]
  rfl

/-- `∂_a ∂_b g(C, D)`. -/
theorem second_metric (S : Spacetime IC Cyl) (p : Cyl) (a b c d : TangentSpace IC p) :
    (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ mfderiv IC 𝓘(ℝ, ℝ)
        (fun q ↦ S.g q (fld p c q) (fld p d q)) q (fld p b q)) p a : ℝ) =
      S.g p (S.connection (fun q ↦ S.connection (fld p c) q (fld p b q)) p a) d +
      S.g p (S.connection (fld p c) p b) (S.connection (fld p d) p a) +
      (S.g p (S.connection (fld p c) p a) (S.connection (fld p d) p b) +
      S.g p c (S.connection (fun q ↦ S.connection (fld p d) q (fld p b q)) p a)) := by
  have h1 : (fun q ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ S.g q (fld p c q) (fld p d q)) q (fld p b q))
      =ᶠ[𝓝 p] (fun q ↦ S.g q (S.connection (fld p c) q (fld p b q)) (fld p d q)) +
        fun q ↦ S.g q (fld p c q) (S.connection (fld p d) q (fld p b q)) := by
    filter_upwards [(sm_fld p c).eventually_df, (sm_fld p d).eventually_df] with q h1 h2
    exact compat h1 h2 _
  have hc := sm_fld p c
  have hd := sm_fld p d
  have h2 := (contMDiffAt_metric S (sm_conn_fld S p b c) hd).mdifferentiableAt (by simp)
  have h3 := (contMDiffAt_metric S hc (sm_conn_fld S p b d)).mdifferentiableAt (by simp)
  rw [h1.mfderiv_eq, mfderiv_add h2 h3]
  have h4 := compat (S := S) (sm_conn_fld S p b c).df hd.df a
  have h5 := compat (S := S) hc.df (sm_conn_fld S p b d).df a
  simp only [fld_self] at h4 h5
  exact congrArg₂ (fun x y : ℝ ↦ x + y) h4 h5

theorem Rm_skew' (S : Spacetime IC Cyl) (p : Cyl) (a b c d : TangentSpace IC p) :
    Rm S p a b c d = - Rm S p a b d c := by
  have h : (_ : ℝ) = _ := (second_metric S p a b c d).symm.trans
    ((mfderiv_comm (contMDiffAt_metric S (sm_fld p c) (sm_fld p d)) a b).trans
      (second_metric S p b a c d))
  have h2 := S.symm p (S.connection (fun q ↦ S.connection (fld p d) q (fld p b q)) p a) c
  have h3 := S.symm p (S.connection (fun q ↦ S.connection (fld p d) q (fld p a q)) p b) c
  rw [Rm, Rm, curv_eq', curv_eq', map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, h2, h3]
  linear_combination h

theorem Rm_bianchi (S : Spacetime IC Cyl) (p : Cyl) (a b c d : TangentSpace IC p) :
    Rm S p a b c d + Rm S p b c a d + Rm S p c a b d = 0 := by
  have key : ∀ x y : TangentSpace IC p,
      S.connection (fun q ↦ S.connection (fld p x) q (fld p y q)) p =
        S.connection (fun q ↦ S.connection (fld p y) q (fld p x q)) p := fun x y ↦
    conn_congr (sm_conn_fld S p x y).df (conn_fld_symm S p y x)
  simp only [Rm, curv_eq', map_sub, _root_.sub_apply]
  rw [key c b, key a c, key b a]
  ring

theorem Rm_pair (S : Spacetime IC Cyl) (p : Cyl) (a b c d : TangentSpace IC p) :
    Rm S p a b c d = Rm S p c d a b := by
  have h1 := Rm_bianchi S p a b c d
  have h2 := Rm_bianchi S p b c d a
  have h3 := Rm_bianchi S p c d a b
  have h4 := Rm_bianchi S p d a b c
  have s1 := Rm_skew' S p
  have s2 := Rm_skew S p
  rw [s1 b c a d, s1 c a b d] at h1
  rw [s1 b c d a, s1 c d b a, s1 d b c a] at h2
  rw [s1 d a c b, s1 a c d b] at h3
  rw [s1 a b d c, s1 b d a c] at h4
  linarith [s1 b c a d, s1 c a b d, s1 c d b a, s1 d a c b, s1 a b d c, s2 b d a c, s2 d b a c,
    s2 a c b d, s2 c a b d, s1 d b c a, s1 b d a c, s1 a c d b, s1 d a b c]

/-- `z ↦ R(z, b) c` is linear. -/
theorem curv_linear' (S : Spacetime IC Cyl) (p : Cyl) (b c : TangentSpace IC p) (r s : ℝ)
    (z z' : TangentSpace IC p) :
    S.connection.extendCurvature p (r • z + s • z') b c =
      r • S.connection.extendCurvature p z b c + s • S.connection.extendCurvature p z' b c := by
  set X : VF := fun q ↦ S.connection (fld p c) q (fld p z q) with hX
  set X' : VF := fun q ↦ S.connection (fld p c) q (fld p z' q) with hX'
  have hXs : Df X p := (sm_conn_fld S p z c).df
  have hXs' : Df X' p := (sm_conn_fld S p z' c).df
  have hc := S.connection.isCovariantDerivativeOnUniv
  have h1 : Df (r • X) p :=
    MDifferentiableAt.smul_section (f := fun _ ↦ r) mdifferentiableAt_const hXs
  have h2 : Df (s • X') p :=
    MDifferentiableAt.smul_section (f := fun _ ↦ s) mdifferentiableAt_const hXs'
  have h : S.connection (fun q ↦ S.connection (fld p c) q (fld p (r • z + s • z') q)) p =
      r • S.connection X p + s • S.connection X' p := by
    rw [conn_congr (X := r • X + s • X') (mdifferentiableAt_add_section h1 h2)]
    · rw [hc.add h1 h2, hc.smul_const r hXs, hc.smul_const s hXs']
    · filter_upwards [fld_linear p r s z z'] with q hq
      rw [hq, map_add, map_smul, map_smul]
      rfl
  rw [curv_eq', curv_eq', curv_eq', h, map_add, map_smul, map_smul]
  change _ - (r • S.connection X p b + s • S.connection X' p b) = _
  module

/-- `z ↦ R(z, b) c` as a linear map. -/
def curvLin (S : Spacetime IC Cyl) (p : Cyl) (b c : TangentSpace IC p) :
    TangentSpace IC p →ₗ[ℝ] TangentSpace IC p where
  toFun z := S.connection.extendCurvature p z b c
  map_add' z z' := by simpa using curv_linear' S p b c 1 1 z z'
  map_smul' a z := by simpa using curv_linear' S p b c a 0 z 0

theorem ricci_eq_trace' (S : Spacetime IC Cyl) (p : Cyl) (b c : TangentSpace IC p) :
    S.ricci p b c = LinearMap.trace ℝ _ (curvLin S p b c) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ (TangentSpace IC p))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rfl

end Null
end ShortPulse
