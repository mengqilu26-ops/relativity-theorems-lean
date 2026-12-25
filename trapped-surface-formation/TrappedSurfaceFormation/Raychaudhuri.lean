import TrappedSurfaceFormation.Frames
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The null Raychaudhuri equation in double null gauge

`χ = ½ ∂_v γ`, and the `(∂_v, ∂_v)` component of `Ric = 0` is Raychaudhuri's equation.

The auxiliary lemmas are in the namespace `ShortPulse.Ray`. The fields `fld p z` commute with `∂_v`
near `p`, so `∇_v Z = ∇_Z ∂_v` (`Ray.conn_fld_dv`); `∂_v` is null and pregeodesic
(`Ray.conn_dv_dv`); `z ↦ R(z, ∂_v) ∂_v` is linear (`Ray.curvL`), its trace is `Ric(∂_v, ∂_v)`
(`Ray.ricci_eq_trace`) and is computed in the frame `(∂_u + b, ∂_v, e₀, e₁)` (`Ray.trace_frame`);
its components along the spheres give the transport equation of `χ` (`Ray.hasDerivAt_nullForm`).
-/

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl}

namespace Ray

/-- Vector fields on `𝓜`. -/
abbrev VF : Type := Π q : Cyl, TangentSpace IC q

/-- The vector field `X` is smooth at `p`. -/
abbrev Sm (X : VF) (p : Cyl) : Prop :=
  ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
    (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (X q)) p

/-- The vector field `X` is differentiable at `p`. -/
abbrev Df (X : VF) (p : Cyl) : Prop :=
  MDifferentiableAt IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2))
    (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (X q)) p

theorem Sm.df {X : VF} {p : Cyl} (h : Sm X p) : Df X p := h.mdifferentiableAt (by simp)

theorem Sm.eventually_df {X : VF} {p : Cyl} (h : Sm X p) : ∀ᶠ q in 𝓝 p, Df X q := by
  have h0 : ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) 1
    (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (X q)) p :=
    h.of_le (by simp)
  have h1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h0
  filter_upwards [h1] with q hq using hq.mdifferentiableAt (by simp)

theorem sm_dv (p : Cyl) : Sm dv p := contMDiff_dv p

theorem Sm.congr {X Y : VF} {p : Cyl} (h : Sm X p) (hXY : ∀ᶠ q in 𝓝 p, Y q = X q) : Sm Y p :=
  ContMDiffAt.congr_of_eventuallyEq h (by filter_upwards [hXY] with q hq; rw [hq])

theorem Df.congr {X Y : VF} {p : Cyl} (h : Df X p) (hXY : ∀ᶠ q in 𝓝 p, Y q = X q) : Df Y p :=
  MDifferentiableAt.congr_of_eventuallyEq h (by filter_upwards [hXY] with q hq; rw [hq])

/-- The connection only depends on the germ of the field. -/
theorem conn_congr {X Y : VF} {p : Cyl} (h : Df X p) (hXY : ∀ᶠ q in 𝓝 p, Y q = X q) :
    S.connection Y p = S.connection X p :=
  S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (h.congr hXY) h univ_mem hXY

/-- `∇_X ∂_v` is smooth when `X` is. -/
theorem sm_conn_dv {X : VF} {p : Cyl} (h : Sm X p) :
    Sm (fun q ↦ S.connection dv q (X q)) p := by
  have h1 := S.connection_contMDiff.contMDiff.contMDiff (σ := dv)
    (by simpa using contMDiff_dv.contMDiffOn)
  exact ContMDiffAt.clm_bundle_apply (h1.contMDiffAt univ_mem) h

/-- The connection is symmetric on commuting fields. -/
theorem conn_symm {X Y : VF} {p : Cyl} (hX : Df X p) (hY : Df Y p)
    (hXY : mlieBracket IC X Y p = 0) : S.connection Y p (X p) = S.connection X p (Y p) := by
  have h := S.connection.torsion_apply hX hY
  rw [S.torsion_eq_zero, hXY, sub_zero] at h
  exact (sub_eq_zero.mp h.symm)

/-- `fld p z` is linear in `z`, near `p`. -/
theorem fld_linear (p : Cyl) (a b : ℝ) (z z' : TangentSpace IC p) :
    ∀ᶠ q in 𝓝 p, fld p (a • z + b • z') q = a • fld p z q + b • fld p z' q := by
  set t := trivializationAt (ℝ × ℝ × E2) (TangentSpace IC : Cyl → Type _) p with ht
  have hp : p ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  filter_upwards [t.open_baseSet.mem_nhds hp] with q hq
  have key : ∀ x : TangentSpace IC p, fld p x q = t.symmₗ ℝ q (t.linearMapAt ℝ p x) := by
    intro x
    rw [t.symmₗ_apply hq, t.coe_linearMapAt_of_mem hp]
    rfl
  rw [key, key, key, map_add, map_smul, map_smul, map_add, map_smul, map_smul]

/-- `∂_v` of a metric product. -/
theorem compat {X Y : VF} {p : Cyl} (hX : Df X p) (hY : Df Y p) (z : TangentSpace IC p) :
    mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ S.g q (X q) (Y q)) p z =
      S.g p (S.connection X p z) (Y p) + S.g p (X p) (S.connection Y p z) :=
  S.metric_compatible X Y p hX hY z

/-- Metric compatibility for fields with vanishing product. -/
theorem compat_zero {X Y : VF} {p : Cyl} (hX : Df X p) (hY : Df Y p) (c : ℝ)
    (h : ∀ᶠ q in 𝓝 p, S.g q (X q) (Y q) = c) (z : TangentSpace IC p) :
    S.g p (S.connection X p z) (Y p) + S.g p (X p) (S.connection Y p z) = 0 := by
  rw [← compat hX hY z]
  have h1 : (fun q ↦ S.g q (X q) (Y q)) =ᶠ[𝓝 p] fun _ ↦ c := h
  rw [h1.mfderiv_eq, mfderiv_const]
  rfl

/-! ### Linear algebra in the frame `(∂_u + b, ∂_v, ang e₀, ang e₁)` -/

/-- The `∂_u` coordinate. -/
def cU (p : Cyl) : TangentSpace IC p →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ × E2)

/-- The `∂_v` coordinate. -/
def cV (p : Cyl) : TangentSpace IC p →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ E2).comp (LinearMap.snd ℝ ℝ (ℝ × E2))

/-- The coordinates on the sphere, corrected by the shift. -/
def cA (N : DoubleNull S) (p : Cyl) : TangentSpace IC p →ₗ[ℝ] E2 :=
  (LinearMap.snd ℝ ℝ E2).comp (LinearMap.snd ℝ ℝ (ℝ × E2)) -
    (LinearMap.fst ℝ ℝ (ℝ × E2)).smulRight (show E2 from N.b p)

/-- `ang` as a linear map. -/
def angL (p : Cyl) : E2 →ₗ[ℝ] TangentSpace IC p :=
  (LinearMap.inr ℝ ℝ (ℝ × E2)).comp (LinearMap.inr ℝ ℝ E2)

theorem angL_apply (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2) : angL p w = ang p w := rfl

theorem e2_eq (w : E2) :
    w = w 0 • (EuclideanSpace.single 0 (1 : ℝ) : E2) + w 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

theorem angL_eq (p : Cyl) (w : E2) :
    angL p w = w 0 • ang p (bas p.2.2 0) + w 1 • ang p (bas p.2.2 1) := by
  conv_lhs => rw [e2_eq w, map_add, map_smul, map_smul]
  rfl

theorem decomp_aux (a b : ℝ) (w s : E2) : ((a, b, w) : ℝ × ℝ × E2) =
    a • ((1, 0, s) : ℝ × ℝ × E2) + b • ((0, 1, 0) : ℝ × ℝ × E2) + (0, 0, w - a • s) := by
  simp

theorem du_aux (s : E2) : ((1, 0, 0) : ℝ × ℝ × E2) = (1, 0, s) - (0, 0, s) := by
  simp

theorem decomp (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p) :
    x = cU p x • duShift N.b p + cV p x • dv p + angL p (cA N p x) :=
  decomp_aux x.1 x.2.1 x.2.2 (N.b p)

theorem g_dv (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p) :
    S.g p x (dv p) = -2 * N.Ω p ^ 2 * cU p x := by
  conv_lhs => rw [decomp N p x]
  have h1 : S.g p (dv p) (dv p) = 0 := (N.out_future_null p).1.2
  have h2 := N.lapse p
  have h3 : S.g p (angL p (cA N p x)) (dv p) = 0 := by
    rw [S.symm]
    exact N.out_normal p _
  rw [S.symm] at h2
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1, h2, h3]
  ring

theorem g_ang (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p) (w : TangentSpace (𝓡 2) p.2.2) :
    S.g p x (ang p w) = S.g p (angL p (cA N p x)) (ang p w) := by
  conv_lhs => rw [decomp N p x]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, N.in_normal,
    N.out_normal]
  ring

/-- Products with the frame of the sphere, in terms of the Gram matrix. -/
theorem g_bas (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p) (j : Fin 2) :
    S.g p x (ang p (bas p.2.2 j)) =
      cA N p x 0 * gram S p 0 j + cA N p x 1 * gram S p 1 j := by
  rw [g_ang N, angL_eq p (cA N p x)]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rfl

/-- The product of two vectors orthogonal to `∂_v`. -/
theorem g_orth (N : DoubleNull S) (p : Cyl) (x y : TangentSpace IC p) (hx : cU p x = 0)
    (hy : cU p y = 0) : S.g p x y =
      cA N p y 0 * S.g p x (ang p (bas p.2.2 0)) + cA N p y 1 * S.g p x (ang p (bas p.2.2 1)) := by
  conv_lhs => rw [decomp N p y]
  have h : S.g p x (dv p) = 0 := by rw [g_dv N, hx, mul_zero]
  rw [angL_eq p (cA N p y)]
  simp only [map_add, map_smul, smul_eq_mul, h, hy]
  ring

/-- The trace of an endomorphism in the frame. -/
theorem trace_frame (N : DoubleNull S) (p : Cyl) (A : TangentSpace IC p →ₗ[ℝ] TangentSpace IC p) :
    LinearMap.trace ℝ _ A = cU p (A (duShift N.b p)) + cV p (A (dv p))
      + cA N p (A (ang p (bas p.2.2 0))) 0 + cA N p (A (ang p (bas p.2.2 1))) 1 := by
  let e : Fin 2 → (E2 →ₗ[ℝ] ℝ) := fun i ↦ (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).toLinearMap
  have hA : A = (cU p).smulRight (A (duShift N.b p)) + (cV p).smulRight (A (dv p))
      + ((e 0).comp (cA N p)).smulRight (A (ang p (bas p.2.2 0)))
      + ((e 1).comp (cA N p)).smulRight (A (ang p (bas p.2.2 1))) := by
    ext1 x
    conv_lhs => rw [decomp N p x, angL_eq p (cA N p x)]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smulRight_apply, add_assoc]
    rfl
  conv_lhs => rw [hA]
  simp only [map_add, LinearMap.trace_smulRight]
  rfl

/-! ### The null second fundamental form -/

theorem df_dv (p : Cyl) : Df dv p := (sm_dv p).df

theorem sm_fld (p : Cyl) (z : TangentSpace IC p) : Sm (fld p z) p := contMDiffAt_fld p z

/-- `∂_v` commutes with the fields `fld p z`, near `p`. -/
theorem bracket_dv_fld (p : Cyl) (z : TangentSpace IC p) :
    ∀ᶠ q in 𝓝 p, mlieBracket IC dv (fld p z) q = 0 := by
  filter_upwards [mlieBracket_fld p (dv p) z, (fld_dv p).eventually_nhds] with q h1 h2
  rw [← h1]
  have h3 : dv =ᶠ[𝓝 q] fld p (dv p) := by filter_upwards [h2] with r hr using hr.symm
  exact h3.mlieBracket_vectorField_eq (Filter.EventuallyEq.refl _ _)

/-- `∇_v Z = ∇_Z ∂_v` for `Z = fld p z`, near `p`. -/
theorem conn_fld_dv (S : Spacetime IC Cyl) (p : Cyl) (z : TangentSpace IC p) :
    ∀ᶠ q in 𝓝 p, S.connection (fld p z) q (dv q) = S.connection dv q (fld p z q) := by
  filter_upwards [bracket_dv_fld p z, (sm_fld p z).eventually_df] with q h1 h2
  exact conn_symm (df_dv q) h2 h1

theorem conn_dv_orth (N : DoubleNull S) (q : Cyl) (z : TangentSpace IC q) :
    S.g q (S.connection dv q z) (dv q) = 0 := by
  have h := compat_zero (S := S) (df_dv q) (df_dv q) 0
    (Eventually.of_forall fun r ↦ (N.out_future_null r).1.2) z
  rw [S.symm q (dv q)] at h
  linarith

theorem cU_conn_dv (N : DoubleNull S) (q : Cyl) (z : TangentSpace IC q) :
    cU q (S.connection dv q z) = 0 := by
  have h := conn_dv_orth N q z
  rw [g_dv N] at h
  have := (N.Ω_pos q).ne'
  simpa [this] using h

/-- `∂_v` is orthogonal to the fields `fld p (ang p w)`, near `p`. -/
theorem dv_orth_fld (N : DoubleNull S) (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2) :
    ∀ᶠ q in 𝓝 p, S.g q (dv q) (fld p (ang p w) q) = 0 := by
  filter_upwards [fld_ang_tangent p w] with q ⟨w', hw'⟩
  rw [hw', N.out_normal]

/-- `g(∇_z ∂_v, W) = - g(∂_v, ∇_z W)`. -/
theorem conn_dv_ang (N : DoubleNull S) (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2)
    (z : TangentSpace IC p) : S.g p (S.connection dv p z) (ang p w) =
      - S.g p (dv p) (S.connection (fld p (ang p w)) p z) := by
  have h := compat_zero (S := S) (df_dv p) (sm_fld p (ang p w)).df 0 (dv_orth_fld N p w) z
  rw [fld_self] at h
  linarith

/-- `χ` is symmetric. -/
theorem chi_symm (N : DoubleNull S) (p : Cyl) (w w' : TangentSpace (𝓡 2) p.2.2) :
    S.g p (S.connection dv p (ang p w)) (ang p w') =
      S.g p (S.connection dv p (ang p w')) (ang p w) := by
  rw [conn_dv_ang N, conn_dv_ang N]
  have h := conn_symm (S := S) (sm_fld p (ang p w)).df (sm_fld p (ang p w')).df
    (mlieBracket_fld p (ang p w) (ang p w')).self_of_nhds
  rw [fld_self, fld_self] at h
  rw [h]

theorem nullForm_symm (N : DoubleNull S) (p : Cyl) (i j : Fin 2) :
    nullForm S dv p i j = nullForm S dv p j i := chi_symm N p _ _

/-- `∂_v γ = 2 χ`. -/
theorem hasDerivAt_gram_aux (N : DoubleNull S) (u v : ℝ) (θ : S2) (i j : Fin 2) :
    HasDerivAt (fun s ↦ gram S (u, s, θ) i j) (2 * nullForm S dv (u, v, θ) i j) v := by
  set p : Cyl := (u, v, θ) with hp
  have hi := sm_fld p (ang p (bas θ i))
  have hj := sm_fld p (ang p (bas θ j))
  have h := mfderiv_dv (p := p) ((contMDiffAt_metric S hi hj).mdifferentiableAt (by simp))
  rw [compat hi.df hj.df, (conn_fld_dv S p _).self_of_nhds, (conn_fld_dv S p _).self_of_nhds,
    fld_self, fld_self, S.symm p (ang p _), chi_symm N p (bas θ j)] at h
  convert h using 1
  · funext s
    exact (congrArg₂ (fun a b ↦ S.g (u, s, θ) a b) (fld_ang p (bas θ i) u s)
      (fld_ang p (bas θ j) u s)).symm
  · rw [two_mul]
    rfl

/-! ### `∂_v` is pregeodesic -/

theorem deriv_lapse (N : DoubleNull S) (u v : ℝ) (θ : S2) :
    HasDerivAt (fun s ↦ N.Ω (u, s, θ)) (deriv (fun s ↦ N.Ω (u, s, θ)) v) v :=
  (mfderiv_dv (p := (u, v, θ))
    ((N.Ω_smooth (u, v, θ)).mdifferentiableAt (by simp))).differentiableAt.hasDerivAt

/-- `∇_v ∂_v` is orthogonal to the spheres. -/
theorem conn_dv_dv_ang (N : DoubleNull S) (q : Cyl) (w : TangentSpace (𝓡 2) q.2.2) :
    S.g q (S.connection dv q (dv q)) (ang q w) = 0 := by
  rw [conn_dv_ang N, (conn_fld_dv S q _).self_of_nhds, S.symm, conn_dv_orth N, neg_zero]

/-- `∇_v ∂_v = 2 (∂_v log Ω) ∂_v`. -/
theorem conn_dv_dv (N : DoubleNull S) (u v : ℝ) (θ : S2) :
    S.connection dv (u, v, θ) (dv (u, v, θ)) =
      (2 * deriv (fun s ↦ Real.log (N.Ω (u, s, θ))) v) • dv (u, v, θ) := by
  set p : Cyl := (u, v, θ) with hp
  set x := S.connection dv p (dv p) with hx
  have hΩ : N.Ω p ≠ 0 := (N.Ω_pos p).ne'
  have hU : cU p x = 0 := cU_conn_dv N p _
  -- the part tangent to the sphere vanishes
  have hA : cA N p x = 0 := by
    by_contra hne
    have h1 := N.spacelike p (cA N p x) hne
    have h2 : S.g p x (ang p (cA N p x)) = S.g p (ang p (cA N p x)) (ang p (cA N p x)) :=
      g_ang N p x (cA N p x)
    rw [← h2] at h1
    exact h1.ne' (conn_dv_dv_ang N p (cA N p x))
  -- the coefficient of `∂_v`
  let z : TangentSpace IC p := ((1, 0, 0) : ℝ × ℝ × E2)
  have hz := sm_fld p z
  have hg : ∀ᶠ q in 𝓝 p, S.g q (dv q) (fld p z q) = -2 * N.Ω q ^ 2 := by
    filter_upwards [fld_du p] with q hq
    have h1 : fld p z q = duShift N.b q - ang q (N.b q) := by
      rw [hq]
      exact du_aux (N.b q)
    rw [h1, map_sub, N.lapse, N.out_normal, sub_zero]
  have h1 := mfderiv_dv (p := p) ((contMDiffAt_metric S (sm_dv p) hz).mdifferentiableAt (by simp))
  rw [compat (df_dv p) hz.df, (conn_fld_dv S p _).self_of_nhds, S.symm p (dv p), conn_dv_orth N,
    add_zero, ← hx] at h1
  have h2 : HasDerivAt (fun s ↦ -2 * N.Ω (u, s, θ) ^ 2)
      (-2 * (2 * N.Ω p * deriv (fun s ↦ N.Ω (u, s, θ)) v)) v := by
    have := ((deriv_lapse N u v θ).pow 2).const_mul (-2)
    simpa using this
  have hcurve : Tendsto (fun s : ℝ ↦ ((u, s, θ) : Cyl)) (𝓝 v) (𝓝 p) :=
    (by fun_prop : Continuous fun s : ℝ ↦ ((u, s, θ) : Cyl)).tendsto v
  have h3 := h1.unique (h2.congr_of_eventuallyEq (hcurve.eventually hg))
  have hxz : S.g p x (fld p z p) = cV p x * (-2 * N.Ω p ^ 2) := by
    conv_lhs => rw [decomp N p x, hU, hA]
    rw [zero_smul, zero_add, map_zero, add_zero, map_smul, _root_.smul_apply,
      hg.self_of_nhds, smul_eq_mul]
  have hlog : deriv (fun s ↦ Real.log (N.Ω (u, s, θ))) v =
      deriv (fun s ↦ N.Ω (u, s, θ)) v / N.Ω p := ((deriv_lapse N u v θ).log hΩ).deriv
  conv_lhs => rw [decomp N p x, hU, hA]
  rw [zero_smul, zero_add, map_zero, add_zero]
  congr 1
  rw [hlog]
  rw [hxz] at h3
  field_simp
  have : N.Ω p ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
  apply mul_left_cancel₀ hΩ
  linarith

/-! ### The curvature `z ↦ R(z, ∂_v) ∂_v` -/

/-- `R(z, ∂_v) ∂_v = ∇_z ∇_v ∂_v - ∇_v ∇_Z ∂_v`, where `Z = fld p z` commutes with `∂_v`. -/
theorem curv_eq (S : Spacetime IC Cyl) (p : Cyl) (z : TangentSpace IC p) :
    S.connection.extendCurvature p z (dv p) (dv p) =
      S.connection (fun q ↦ S.connection dv q (dv q)) p z -
        S.connection (fun q ↦ S.connection dv q (fld p z q)) p (dv p) := by
  have key : ∀ᶠ q in 𝓝 p, S.connection (fld p (dv p)) q = S.connection dv q := by
    filter_upwards [(fld_dv p).eventually_nhds] with q hq using conn_congr (df_dv q) hq
  have h1 : S.connection (fun q ↦ S.connection (fld p (dv p)) q (fld p (dv p) q)) p =
      S.connection (fun q ↦ S.connection dv q (dv q)) p :=
    conn_congr (sm_conn_dv (sm_dv p)).df
      (by filter_upwards [key, fld_dv p] with q h1 h2; rw [h1, h2])
  have h2 : S.connection (fun q ↦ S.connection (fld p (dv p)) q (fld p z q)) p =
      S.connection (fun q ↦ S.connection dv q (fld p z q)) p :=
    conn_congr (sm_conn_dv (sm_fld p z)).df (by filter_upwards [key] with q h1; rw [h1])
  have h3 : mlieBracket IC (fld p z) (fld p (dv p)) p = 0 := (mlieBracket_fld p z _).self_of_nhds
  change S.connection (fun q ↦ S.connection (fld p (dv p)) q (fld p (dv p) q)) p z -
      S.connection (fun q ↦ S.connection (fld p (dv p)) q (fld p z q)) p (dv p) -
      S.connection (fld p (dv p)) p (mlieBracket IC (fld p z) (fld p (dv p)) p) = _
  rw [h1, h2, h3, map_zero, sub_zero]

theorem curv_linear (S : Spacetime IC Cyl) (p : Cyl) (a b : ℝ) (z z' : TangentSpace IC p) :
    S.connection.extendCurvature p (a • z + b • z') (dv p) (dv p) =
      a • S.connection.extendCurvature p z (dv p) (dv p) +
        b • S.connection.extendCurvature p z' (dv p) (dv p) := by
  set X : VF := fun q ↦ S.connection dv q (fld p z q) with hX
  set X' : VF := fun q ↦ S.connection dv q (fld p z' q) with hX'
  have hXs : Df X p := (sm_conn_dv (sm_fld p z)).df
  have hXs' : Df X' p := (sm_conn_dv (sm_fld p z')).df
  have hc := S.connection.isCovariantDerivativeOnUniv
  have h1 : Df (a • X) p :=
    MDifferentiableAt.smul_section (f := fun _ ↦ a) mdifferentiableAt_const hXs
  have h2 : Df (b • X') p :=
    MDifferentiableAt.smul_section (f := fun _ ↦ b) mdifferentiableAt_const hXs'
  have h : S.connection (fun q ↦ S.connection dv q (fld p (a • z + b • z') q)) p =
      a • S.connection X p + b • S.connection X' p := by
    rw [conn_congr (X := a • X + b • X') (mdifferentiableAt_add_section h1 h2)]
    · rw [hc.add h1 h2, hc.smul_const a hXs, hc.smul_const b hXs']
    · filter_upwards [fld_linear p a b z z'] with q hq
      rw [hq, map_add, map_smul, map_smul]
      rfl
  rw [curv_eq, curv_eq, curv_eq, h, map_add, map_smul, map_smul]
  change _ - (a • S.connection X p (dv p) + b • S.connection X' p (dv p)) = _
  module

/-- `z ↦ R(z, ∂_v) ∂_v` as a linear map. -/
def curvL (S : Spacetime IC Cyl) (p : Cyl) : TangentSpace IC p →ₗ[ℝ] TangentSpace IC p where
  toFun z := S.connection.extendCurvature p z (dv p) (dv p)
  map_add' z z' := by simpa using curv_linear S p 1 1 z z'
  map_smul' a z := by simpa using curv_linear S p a 0 z 0

theorem curvL_apply (S : Spacetime IC Cyl) (p : Cyl) (z : TangentSpace IC p) :
    curvL S p z = S.connection.extendCurvature p z (dv p) (dv p) := rfl

theorem ricci_eq_trace (S : Spacetime IC Cyl) (p : Cyl) :
    S.ricci p (dv p) (dv p) = LinearMap.trace ℝ _ (curvL S p) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ (TangentSpace IC p))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  rfl

theorem curvL_dv (S : Spacetime IC Cyl) (p : Cyl) : curvL S p (dv p) = 0 := by
  have h : curvL S p (dv p) = -curvL S p (dv p) :=
    S.connection.extendCurvature_antisymm p (dv p) (dv p) (dv p)
  have h2 : (2 : ℝ) • curvL S p (dv p) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- `g(R(z, ∂_v) ∂_v, ∂_v) = 0`. -/
theorem cU_curvL (N : DoubleNull S) (p : Cyl) (z : TangentSpace IC p) :
    cU p (curvL S p z) = 0 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, S.connection dv p (dv p) = κ • dv p := by
    obtain ⟨u, v, θ⟩ := p
    exact ⟨_, conn_dv_dv N u v θ⟩
  have h1 := compat_zero (S := S) (sm_conn_dv (S := S) (sm_dv p)).df (df_dv p) 0
    (Eventually.of_forall fun q ↦ conn_dv_orth N q _) z
  have h2 := compat_zero (S := S) (sm_conn_dv (S := S) (sm_fld p z)).df (df_dv p) 0
    (Eventually.of_forall fun q ↦ conn_dv_orth N q _) (dv p)
  have h0 : ∀ y, S.g p (S.connection dv p y) (S.connection dv p (dv p)) = 0 := by
    intro y
    rw [hκ, map_smul, conn_dv_orth N, smul_zero]
  rw [S.symm p (S.connection dv p (dv p)), h0, add_zero] at h1
  rw [h0, add_zero] at h2
  have h3 : S.g p (curvL S p z) (dv p) = 0 := by
    rw [curvL_apply, curv_eq, map_sub, _root_.sub_apply, h1, h2, sub_zero]
  rw [g_dv N] at h3
  have := (N.Ω_pos p).ne'
  simpa [this] using h3

/-- The transport equation of `χ` along `∂_v`. -/
theorem hasDerivAt_nullForm (N : DoubleNull S) (u v : ℝ) (θ : S2) (i j : Fin 2) :
    HasDerivAt (fun s ↦ nullForm S dv (u, s, θ) i j)
      (2 * deriv (fun s ↦ Real.log (N.Ω (u, s, θ))) v * nullForm S dv (u, v, θ) i j
        + S.g (u, v, θ) (S.connection dv (u, v, θ) (ang (u, v, θ) (bas θ i)))
            (S.connection dv (u, v, θ) (ang (u, v, θ) (bas θ j)))
        - S.g (u, v, θ) (curvL S (u, v, θ) (ang (u, v, θ) (bas θ i)))
            (ang (u, v, θ) (bas θ j))) v := by
  set p : Cyl := (u, v, θ) with hp
  set κ := 2 * deriv (fun s ↦ Real.log (N.Ω (u, s, θ))) v with hκ
  have hi := sm_fld p (ang p (bas θ i))
  have hj := sm_fld p (ang p (bas θ j))
  have hX := sm_conn_dv (S := S) hi
  have h1 := compat_zero (S := S) (sm_conn_dv (S := S) (sm_dv p)).df hj.df 0
    (by filter_upwards [fld_ang_tangent p (bas θ j)] with q ⟨w', hw'⟩
        rw [hw', conn_dv_dv_ang N]) (ang p (bas θ i))
  rw [fld_self, conn_dv_dv N u v θ, map_smul, _root_.smul_apply, smul_eq_mul, ← hκ] at h1
  have h2 := conn_dv_ang N p (bas θ j) (ang p (bas θ i))
  have h := mfderiv_dv (p := p) ((contMDiffAt_metric S hX hj).mdifferentiableAt (by simp))
  rw [compat hX.df hj.df, (conn_fld_dv S p _).self_of_nhds, fld_self, fld_self] at h
  convert h using 1
  · funext s
    exact (congrArg₂ (fun a b ↦ S.g (u, s, θ) (S.connection dv (u, s, θ) a) b)
      (fld_ang p (bas θ i) u s) (fld_ang p (bas θ j) u s)).symm
  · rw [curvL_apply, curv_eq, map_sub, _root_.sub_apply]
    change κ * S.g p (S.connection dv p (ang p (bas θ i))) (ang p (bas θ j)) + _ - _ = _
    rw [h2]
    linear_combination -h1

/-! ### Matrix computations -/

/-- The derivative of `tr_G K` when `G' = 2 K` and `K' = κ K + K aᵀ - r G`, with `K = a G` and
`tr r = 0`. -/
theorem hasDerivAt_gTr {G K : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {v κ : ℝ}
    {a r : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : ∀ i j, HasDerivAt (fun s ↦ G s i j) (2 * K v i j) v)
    (hK : ∀ i j, HasDerivAt (fun s ↦ K s i j)
      (κ * K v i j + (a j 0 * K v i 0 + a j 1 * K v i 1) - (r i 0 * G v 0 j + r i 1 * G v 1 j)) v)
    (ha : ∀ i j, K v i j = a i 0 * G v 0 j + a i 1 * G v 1 j)
    (hsG : G v 1 0 = G v 0 1) (hsK : K v 0 1 = K v 1 0) (hr : r 0 0 + r 1 1 = 0)
    (hdet : (G v).det ≠ 0) :
    HasDerivAt (fun s ↦ gTr (G s) (K s))
      (κ * gTr (G v) (K v) - gTr (G v) (K v) ^ 2 / 2 - gShearSq (G v) (K v)) v := by
  have hKa : K v = a * G v := by
    ext i j
    rw [ha, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : IsUnit (G v).det := isUnit_iff_ne_zero.mpr hdet
  have e1 : gTr (G v) (K v) = a 0 0 + a 1 1 := by
    rw [gTr, hKa, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one, Matrix.trace_fin_two]
  have e2 : gShearSq (G v) (K v) =
      a 0 0 ^ 2 + 2 * a 0 1 * a 1 0 + a 1 1 ^ 2 - (a 0 0 + a 1 1) ^ 2 / 2 := by
    have : ((G v)⁻¹ * K v * ((G v)⁻¹ * K v)).trace = (a * a).trace := by
      rw [hKa, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv_cancel_right _ _ hu, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    rw [gShearSq, this, e1, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  have e3 : (fun s ↦ gTr (G s) (K s)) = fun s ↦
      (G s 1 1 * K s 0 0 - G s 0 1 * K s 1 0 - G s 1 0 * K s 0 1 + G s 0 0 * K s 1 1) /
        (G s 0 0 * G s 1 1 - G s 0 1 * G s 1 0) := by
    funext s
    simp only [gTr, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
      Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.det_fin_two]
    ring
  rw [e1, e2, e3]
  rw [Matrix.det_fin_two] at hdet
  have hnum := ((((hG 1 1).mul (hK 0 0)).sub ((hG 0 1).mul (hK 1 0))).sub
    ((hG 1 0).mul (hK 0 1))).add ((hG 0 0).mul (hK 1 1))
  have hden := ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  refine (hnum.div hden hdet).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  rw [div_eq_iff (pow_ne_zero 2 hdet)]
  simp only [ha, hsG] at hsK ⊢
  linear_combination (G v 0 0 * G v 1 1 - G v 0 1 ^ 2) *
    (a 0 0 * G v 0 1 + a 0 1 * G v 1 1 - (a 1 0 * G v 0 0 + a 1 1 * G v 0 1)) * hsK -
    (G v 0 0 * G v 1 1 - G v 0 1 ^ 2) ^ 2 * hr

theorem gram_det_ne_zero (N : DoubleNull S) (p : Cyl) : (gram S p).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  let w : E2 := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
  have hw0 : w 0 = x 0 := by simp [w]
  have hw1 : w 1 = x 1 := by simp [w]
  have hw : w ≠ 0 := by
    intro hw
    apply hx
    funext i
    fin_cases i
    · simpa [hw] using hw0.symm
    · simpa [hw] using hw1.symm
  have h0 := congrFun hx0 0
  have h1 := congrFun hx0 1
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0 h1
  have hpos : 0 < S.g p (angL p w) (angL p w) := N.spacelike p w hw
  rw [angL_eq, hw0, hw1] at hpos
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at hpos
  change 0 < x 0 * (x 0 * gram S p 0 0 + x 1 * gram S p 1 0) +
    x 1 * (x 0 * gram S p 0 1 + x 1 * gram S p 1 1) at hpos
  rw [h0, h1] at hpos
  simp at hpos

end Ray

/-- `Ωχ = ½ ∂_v γ`. -/
theorem nullForm_dv (N : DoubleNull S) (u v : ℝ) (θ : S2) (i j : Fin 2) :
    nullForm S dv (u, v, θ) i j = deriv (fun s ↦ gram S (u, s, θ) i j) v / 2 := by
  rw [(Ray.hasDerivAt_gram_aux N u v θ i j).deriv]
  ring

/-- **Raychaudhuri's equation**: if `Ric(∂_v, ∂_v) = 0` at `(u, v, θ)` then there
`∂_v (Ω tr χ) = 2 (∂_v log Ω) Ω tr χ - ½ (Ω tr χ)² - Ω² |χ̂|²`. -/
theorem raychaudhuri (N : DoubleNull S) (u v : ℝ) (θ : S2)
    (hvac : S.ricci (u, v, θ) (dv (u, v, θ)) (dv (u, v, θ)) = 0) :
    HasDerivAt (fun s ↦ expansion S dv (u, s, θ))
      (2 * deriv (fun s ↦ Real.log (N.Ω (u, s, θ))) v * expansion S dv (u, v, θ)
        - expansion S dv (u, v, θ) ^ 2 / 2 - shearSq S dv (u, v, θ)) v := by
  set p : Cyl := (u, v, θ) with hp
  -- the components of `∇_{e_i} ∂_v` and of `R(e_i, ∂_v) ∂_v` along the sphere
  let a : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ Ray.cA N p (S.connection dv p (ang p (bas θ i))) j
  let r : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ Ray.cA N p (Ray.curvL S p (ang p (bas θ i))) j
  have hr : r 0 0 + r 1 1 = 0 := by
    rw [Ray.ricci_eq_trace, Ray.trace_frame N, Ray.cU_curvL N, Ray.curvL_dv, map_zero, zero_add,
      zero_add] at hvac
    exact hvac
  have hK : ∀ i j, HasDerivAt (fun s ↦ nullForm S dv (u, s, θ) i j)
      (2 * deriv (fun s ↦ Real.log (N.Ω (u, s, θ))) v * nullForm S dv p i j
        + (a j 0 * nullForm S dv p i 0 + a j 1 * nullForm S dv p i 1)
        - (r i 0 * gram S p 0 j + r i 1 * gram S p 1 j)) v := by
    intro i j
    refine (Ray.hasDerivAt_nullForm N u v θ i j).congr_deriv ?_
    rw [← hp, Ray.g_orth N p _ _ (Ray.cU_conn_dv N p _) (Ray.cU_conn_dv N p _),
      Ray.g_bas N p (Ray.curvL S p _) j]
    rfl
  exact Ray.hasDerivAt_gTr (Ray.hasDerivAt_gram_aux N u v θ) hK
    (fun i j ↦ Ray.g_bas N p _ j) (S.symm p _ _) (Ray.nullForm_symm N p 0 1) hr
    (Ray.gram_det_ne_zero N p)

end ShortPulse
