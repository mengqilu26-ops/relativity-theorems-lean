import TrappedSurfaceFormation.ShearAlgebra

/-!
# The transport equation of the shear along the incoming direction

The traceless part of the `(θ, θ)` components of `Ric = 0` gives the null structure equation for
`∇₃ χ̂`. Contracted with `χ̂` it is an equation for `Ω² |χ̂|²`, written here as an equation for the
derivative `∂_u` at a fixed point `θ` of the sphere.
-/

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl}

/-- The bilinear form `(w, w') ↦ g(∇_w (∇_{L̲} L), w') - g(∇_w L, L̲) g(∇_{w'} L̲, L) / (2 Ω²)` on the
sphere, with `L = ∂_v` and `L̲ = ∂_u + b`: the terms in the torsion in the equation of the shear. -/
def torsionForm (S : Spacetime IC Cyl) (N : DoubleNull S) (p : Cyl) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    S.g p (S.connection (fun q ↦ S.connection dv q (duShift N.b q)) p (ang p (bas p.2.2 i)))
        (ang p (bas p.2.2 j))
      - S.g p (S.connection dv p (ang p (bas p.2.2 i))) (duShift N.b p) *
          S.g p (S.connection (duShift N.b) p (ang p (bas p.2.2 j))) (dv p) / (2 * N.Ω p ^ 2)

namespace Null

open Ray

/-! ### The frame at `p` -/

/-- The frame of the sphere at `p`. -/
def e (p : Cyl) (i : Fin 2) : TangentSpace IC p := ang p (bas p.2.2 i)

theorem sm_shift (N : DoubleNull S) (p : Cyl) : Sm (duShift N.b) p := N.shift_smooth p

theorem g_shift (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p) :
    S.g p x (duShift N.b p) = -2 * N.Ω p ^ 2 * cV p x := by
  conv_lhs => rw [decomp N p x]
  have h1 : S.g p (duShift N.b p) (duShift N.b p) = 0 := (N.in_future_null p).1.2
  have h2 := N.lapse p
  have h3 : S.g p (angL p (cA N p x)) (duShift N.b p) = 0 := by
    rw [S.symm]
    exact N.in_normal p _
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1, h2, h3]
  ring

/-- Vectors orthogonal to `∂_v` and `∂_u + b` are tangent to the sphere. -/
theorem eq_tangent (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p)
    (h1 : S.g p x (dv p) = 0) (h2 : S.g p x (duShift N.b p) = 0) :
    x = cA N p x 0 • e p 0 + cA N p x 1 • e p 1 := by
  have hΩ := (N.Ω_pos p).ne'
  rw [g_dv N] at h1
  rw [g_shift N] at h2
  have h3 : cU p x = 0 := by simpa [hΩ] using h1
  have h4 : cV p x = 0 := by simpa [hΩ] using h2
  conv_lhs => rw [decomp N p x, h3, h4, angL_eq p (cA N p x)]
  rw [zero_smul, zero_smul, zero_add, zero_add]
  rfl

/-- If `Ric(e_i, e_j) = 0` for the frame of the sphere, the symmetric part of
`g(R(∂_u + b, e_i) ∂_v, e_j)` is a multiple of the metric of the sphere. -/
theorem Rm_symm_part (N : DoubleNull S) (p : Cyl)
    (hvac : ∀ x y : TangentSpace IC p, S.ricci p x y = 0) : ∃ r : ℝ, ∀ i j,
      Rm S p (duShift N.b p) (e p i) (dv p) (e p j) +
        Rm S p (duShift N.b p) (e p j) (dv p) (e p i) = r * gram S p i j := by
  have hdet := gram_det_ne_zero N p
  have hsym : gram S p 1 0 = gram S p 0 1 := S.symm p _ _
  rw [Matrix.det_fin_two, hsym] at hdet
  set D := gram S p 0 0 * gram S p 1 1 - gram S p 0 1 * gram S p 0 1 with hD
  set ρ := Rm S p (e p 0) (e p 1) (e p 1) (e p 0) with hρ
  refine ⟨-2 * N.Ω p ^ 2 * ρ / D, fun i j ↦ ?_⟩
  -- the components of `R(e_k, b) c` along the sphere
  have hself : ∀ b c : TangentSpace IC p, curvLin S p b c b = 0 := by
    intro b c
    have h : curvLin S p b c b = -curvLin S p b c b :=
      S.connection.extendCurvature_antisymm p b b c
    have h2 : (2 : ℝ) • curvLin S p b c b = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hswap : ∀ c : TangentSpace IC p, curvLin S p (e p 0) c (e p 1) =
      -curvLin S p (e p 1) c (e p 0) := fun c ↦
    S.connection.extendCurvature_antisymm p _ _ c
  have h1 : ∀ j k, Rm S p (e p 0) (e p 1) (e p j) (e p k) =
      cA N p (curvLin S p (e p 1) (e p j) (e p 0)) 0 * gram S p 0 k +
      cA N p (curvLin S p (e p 1) (e p j) (e p 0)) 1 * gram S p 1 k := fun j k ↦
    g_bas N p _ k
  have hs0 : ∀ a b c : TangentSpace IC p, Rm S p a b c c = 0 := by
    intro a b c
    have := Rm_skew' S p a b c c
    linarith
  have hric := hvac (e p i) (e p j)
  rw [ricci_eq_trace', trace_frame N] at hric
  have hU := g_dv N p (curvLin S p (e p i) (e p j) (duShift N.b p))
  have hV := g_shift N p (curvLin S p (e p i) (e p j) (dv p))
  change Rm S p (duShift N.b p) (e p i) (e p j) (dv p) = _ at hU
  change Rm S p (dv p) (e p i) (e p j) (duShift N.b p) = _ at hV
  rw [Rm_skew'] at hU hV
  rw [Rm_pair] at hV
  have e00 := h1 0 0
  have e01 := h1 0 1
  have e10 := h1 1 0
  have e11 := h1 1 1
  rw [hs0] at e00 e11
  rw [Rm_skew', ← hρ] at e01
  rw [← hρ] at e10
  rw [hsym] at e00 e10
  change cU p (curvLin S p (e p i) (e p j) (duShift N.b p)) +
    cV p (curvLin S p (e p i) (e p j) (dv p)) +
    cA N p (curvLin S p (e p i) (e p j) (e p 0)) 0 +
    cA N p (curvLin S p (e p i) (e p j) (e p 1)) 1 = 0 at hric
  have hs : cA N p (curvLin S p (e p i) (e p j) (e p 0)) 0 +
    cA N p (curvLin S p (e p i) (e p j) (e p 1)) 1 = ρ / D * gram S p i j := by
    have neg1 : ∀ x : TangentSpace IC p, cA N p (-x) 1 = -cA N p x 1 := by
      intro x; rw [map_neg]; rfl
    have zer : ∀ k, cA N p 0 k = 0 := by
      intro x; rw [map_zero]; rfl
    fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hself, hswap, neg1, zer, zero_add, add_zero]
      <;> rw [div_mul_eq_mul_div, eq_div_iff hdet, hD]
    · linear_combination gram S p 0 0 * e01 - gram S p 0 1 * e00
    · linear_combination gram S p 0 0 * e11 - gram S p 0 1 * e10
    · linear_combination gram S p 0 1 * e01 - gram S p 1 1 * e00 - ρ * hsym
    · linear_combination gram S p 0 1 * e11 - gram S p 1 1 * e10
  linear_combination -hU - hV + 2 * N.Ω p ^ 2 * (hric - hs)

/-! ### The derivatives along `∂_u + b` -/

theorem shift_aux (s : E2) :
    ((1, 0, s) : ℝ × ℝ × E2) = (1 : ℝ) • (1, 0, 0) + (1 : ℝ) • (0, 0, s) := by
  simp

theorem shift_aux' (s w : E2) :
    (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × E2) + (1 : ℝ) • (0, 0, w) = (1, 0, s) + (0, 0, w - s) := by
  simp

/-- The extension of `∂_u + b` with constant coordinates differs from it by a field tangent to the
spheres. -/
theorem fld_shift (N : DoubleNull S) (p : Cyl) :
    ∀ᶠ q in 𝓝 p, ∃ w : TangentSpace (𝓡 2) q.2.2,
      fld p (duShift N.b p) q = duShift N.b q + ang q w := by
  let U : TangentSpace IC p := ((1, 0, 0) : ℝ × ℝ × E2)
  have h0 : duShift N.b p = (1 : ℝ) • U + (1 : ℝ) • ang p (N.b p) :=
    shift_aux (N.b p)
  filter_upwards [fld_linear p 1 1 U (ang p (N.b p)), fld_du p, fld_ang_tangent p (N.b p)]
    with q h1 h2 ⟨w, h3⟩
  refine ⟨w - N.b q, ?_⟩
  rw [h0, h1, h2, h3]
  exact shift_aux' (N.b q) w

/-- Metric compatibility for two pairs of fields with the same product. -/
theorem compat_eq {X Y X' Y' : VF} {p : Cyl} (hX : Df X p) (hY : Df Y p) (hX' : Df X' p)
    (hY' : Df Y' p) (h : ∀ᶠ q in 𝓝 p, S.g q (X q) (Y q) = S.g q (X' q) (Y' q))
    (z : TangentSpace IC p) :
    S.g p (S.connection X p z) (Y p) + S.g p (X p) (S.connection Y p z) =
      S.g p (S.connection X' p z) (Y' p) + S.g p (X' p) (S.connection Y' p z) := by
  have h1 := compat (S := S) hX hY z
  have h2 := compat (S := S) hX' hY' z
  have h3 : (fun q ↦ S.g q (X q) (Y q)) =ᶠ[𝓝 p] fun q ↦ S.g q (X' q) (Y' q) := h
  rw [h3.mfderiv_eq] at h1
  exact h1.symm.trans h2

/-- `∇_x V - ∇_x (∂_u + b)`, with `V` the extension of `∂_u + b` with constant coordinates. -/
def dif (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p) : TangentSpace IC p :=
  S.connection (fld p (duShift N.b p)) p x - S.connection (duShift N.b) p x

theorem g_dif (N : DoubleNull S) (p : Cyl) (x : TangentSpace IC p) {Z : VF} (hZ : Df Z p)
    (h : ∀ᶠ q in 𝓝 p, ∀ w : TangentSpace (𝓡 2) q.2.2, S.g q (ang q w) (Z q) = 0) :
    S.g p (dif N p x) (Z p) = 0 := by
  have h1 := compat_eq (S := S) (sm_fld p (duShift N.b p)).df hZ (sm_shift N p).df hZ
    (by filter_upwards [h, fld_shift N p] with q h1 ⟨w, h2⟩
        rw [h2, map_add, _root_.add_apply, h1, add_zero]) x
  rw [fld_self] at h1
  rw [dif, map_sub, _root_.sub_apply]
  linarith

/-- The coefficients of `dif` in the frame. -/
def cc (N : DoubleNull S) (p : Cyl) (i j : Fin 2) : ℝ := cA N p (dif N p (e p i)) j

theorem dif_eq (N : DoubleNull S) (p : Cyl) (i : Fin 2) :
    dif N p (e p i) = cc N p i 0 • e p 0 + cc N p i 1 • e p 1 := by
  apply eq_tangent N
  · exact g_dif N p _ (df_dv p) (Eventually.of_forall fun q w ↦ by rw [S.symm, N.out_normal])
  · exact g_dif N p _ (sm_shift N p).df
      (Eventually.of_forall fun q w ↦ by rw [S.symm, N.in_normal])

theorem conn_shift (N : DoubleNull S) (p : Cyl) (i : Fin 2) :
    S.connection (fld p (duShift N.b p)) p (e p i) =
      S.connection (duShift N.b) p (e p i) + (cc N p i 0 • e p 0 + cc N p i 1 • e p 1) := by
  rw [← dif_eq, dif]
  abel

/-- `K̲` is symmetric. -/
theorem shift_symm (N : DoubleNull S) (p : Cyl) (w w' : TangentSpace (𝓡 2) p.2.2) :
    S.g p (S.connection (duShift N.b) p (ang p w)) (ang p w') =
      S.g p (S.connection (duShift N.b) p (ang p w')) (ang p w) := by
  have key : ∀ x y : TangentSpace (𝓡 2) p.2.2,
      S.g p (S.connection (duShift N.b) p (ang p x)) (ang p y) =
        - S.g p (duShift N.b p) (S.connection (fld p (ang p y)) p (ang p x)) := by
    intro x y
    have h := compat_zero (S := S) (sm_shift N p).df (sm_fld p (ang p y)).df 0
      (by filter_upwards [fld_ang_tangent p y] with q ⟨w', hw'⟩
          rw [hw', N.in_normal]) (ang p x)
    rw [fld_self] at h
    linarith
  have h := (conn_fld_symm S p (ang p w) (ang p w')).self_of_nhds
  rw [fld_self, fld_self] at h
  rw [key, key, h]

/-- The components of the metric in the extended frame. -/
def Gf (S : Spacetime IC Cyl) (p q : Cyl) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ S.g q (fld p (e p i) q) (fld p (e p j) q)

/-- The components of the null second fundamental form of `∂_v` in the extended frame. -/
def Kf (S : Spacetime IC Cyl) (p q : Cyl) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ S.g q (S.connection dv q (fld p (e p i) q)) (fld p (e p j) q)

theorem md_Gf (S : Spacetime IC Cyl) (p : Cyl) (i j : Fin 2) :
    MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ Gf S p q i j) p :=
  (contMDiffAt_metric S (sm_fld p _) (sm_fld p _)).mdifferentiableAt (by simp)

theorem md_Kf (S : Spacetime IC Cyl) (p : Cyl) (i j : Fin 2) :
    MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ Kf S p q i j) p :=
  (contMDiffAt_metric S (sm_conn_dv (sm_fld p _)) (sm_fld p _)).mdifferentiableAt (by simp)

theorem Gf_self (S : Spacetime IC Cyl) (p : Cyl) : Gf S p p = gram S p := by
  ext i j
  simp only [Gf, Matrix.of_apply, fld_self]
  rfl

theorem Kf_self (S : Spacetime IC Cyl) (p : Cyl) : Kf S p p = nullForm S dv p := by
  ext i j
  simp only [Kf, Matrix.of_apply, fld_self]
  rfl

theorem deriv_Gf (N : DoubleNull S) (p : Cyl) (i j : Fin 2) :
    (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ Gf S p q i j) p (duShift N.b p) : ℝ) =
      nullForm S (duShift N.b) p i j + nullForm S (duShift N.b) p j i
        + (cc N p i 0 * gram S p 0 j + cc N p i 1 * gram S p 1 j)
        + (cc N p j 0 * gram S p 0 i + cc N p j 1 * gram S p 1 i) := by
  have h := compat (S := S) (sm_fld p (e p i)).df (sm_fld p (e p j)).df (duShift N.b p)
  have h1 : ∀ k, S.connection (fld p (e p k)) p (duShift N.b p) =
      S.connection (duShift N.b) p (e p k) + (cc N p k 0 • e p 0 + cc N p k 1 • e p 1) := by
    intro k
    have h := (conn_fld_symm S p (e p k) (duShift N.b p)).self_of_nhds
    rw [fld_self, fld_self] at h
    rw [← h, conn_shift]
  rw [h1, h1, fld_self, fld_self] at h
  refine Eq.trans h ?_
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [S.symm p (e p i) (S.connection _ _ _), S.symm p (e p i) (e p 0), S.symm p (e p i) (e p 1)]
  change nullForm S (duShift N.b) p i j + (cc N p i 0 * gram S p 0 j + cc N p i 1 * gram S p 1 j)
    + (nullForm S (duShift N.b) p j i + (cc N p j 0 * gram S p 0 i + cc N p j 1 * gram S p 1 i)) = _
  ring

/-- Metric compatibility for a relation between four products. -/
theorem compat_eq2 {X Y : Fin 4 → VF} {p : Cyl} (hX : ∀ k, Sm (X k) p) (hY : ∀ k, Sm (Y k) p)
    (h : ∀ᶠ q in 𝓝 p, S.g q (X 0 q) (Y 0 q) + S.g q (X 1 q) (Y 1 q) =
      S.g q (X 2 q) (Y 2 q) + S.g q (X 3 q) (Y 3 q)) (z : TangentSpace IC p) :
    S.g p (S.connection (X 0) p z) (Y 0 p) + S.g p (X 0 p) (S.connection (Y 0) p z) +
      (S.g p (S.connection (X 1) p z) (Y 1 p) + S.g p (X 1 p) (S.connection (Y 1) p z)) =
    S.g p (S.connection (X 2) p z) (Y 2 p) + S.g p (X 2 p) (S.connection (Y 2) p z) +
      (S.g p (S.connection (X 3) p z) (Y 3 p) + S.g p (X 3 p) (S.connection (Y 3) p z)) := by
  have hd : ∀ k, MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ S.g q (X k q) (Y k q)) p := fun k ↦
    (contMDiffAt_metric S (hX k) (hY k)).mdifferentiableAt (by simp)
  have hc := fun k ↦ compat (S := S) (hX k).df (hY k).df z
  have h1 : ∀ k l, (mfderiv IC 𝓘(ℝ, ℝ) ((fun q ↦ S.g q (X k q) (Y k q)) +
      fun q ↦ S.g q (X l q) (Y l q)) p z : ℝ) =
      S.g p (S.connection (X k) p z) (Y k p) + S.g p (X k p) (S.connection (Y k) p z) +
      (S.g p (S.connection (X l) p z) (Y l p) + S.g p (X l p) (S.connection (Y l) p z)) := by
    intro k l
    rw [mfderiv_add (hd k) (hd l)]
    exact congrArg₂ (fun x y : ℝ ↦ x + y) (hc k) (hc l)
  have h2 : ((fun q ↦ S.g q (X 0 q) (Y 0 q)) + fun q ↦ S.g q (X 1 q) (Y 1 q)) =ᶠ[𝓝 p]
      ((fun q ↦ S.g q (X 2 q) (Y 2 q)) + fun q ↦ S.g q (X 3 q) (Y 3 q)) := h
  rw [← h1, ← h1, h2.mfderiv_eq]
  rfl

theorem curv_dv (S : Spacetime IC Cyl) (p : Cyl) (a b : TangentSpace IC p) :
    S.connection.extendCurvature p a b (dv p) =
      S.connection (fun q ↦ S.connection dv q (fld p b q)) p a -
        S.connection (fun q ↦ S.connection dv q (fld p a q)) p b := by
  have key : ∀ᶠ q in 𝓝 p, S.connection (fld p (dv p)) q = S.connection dv q := by
    filter_upwards [(fld_dv p).eventually_nhds] with q hq using conn_congr (df_dv q) hq
  have h2 : ∀ x : TangentSpace IC p,
      S.connection (fun q ↦ S.connection (fld p (dv p)) q (fld p x q)) p =
      S.connection (fun q ↦ S.connection dv q (fld p x q)) p := fun x ↦
    conn_congr (sm_conn_dv (sm_fld p x)).df (by filter_upwards [key] with q h1; rw [h1])
  rw [curv_eq', h2, h2]

/-- `∇_v ∂_v` for `v` the extension of `∂_u + b`, compared with `v = ∂_u + b`. -/
theorem conn_conn_shift (N : DoubleNull S) (p : Cyl) (i j : Fin 2) :
    S.g p (S.connection (fun q ↦ S.connection dv q (fld p (duShift N.b p) q)) p (e p i)) (e p j) =
      S.g p (S.connection (fun q ↦ S.connection dv q (duShift N.b q)) p (e p i)) (e p j)
        + (cc N p i 0 * nullForm S dv p j 0 + cc N p i 1 * nullForm S dv p j 1) := by
  have hV := sm_fld p (duShift N.b p)
  have hL := sm_shift N p
  have hW := sm_fld p (e p j)
  have hZ := sm_conn_dv (S := S) hW
  have h := compat_eq2 (S := S) (p := p)
    (X := ![fun q ↦ S.connection dv q (fld p (duShift N.b p) q), duShift N.b,
      fun q ↦ S.connection dv q (duShift N.b q), fld p (duShift N.b p)])
    (Y := ![fld p (e p j), fun q ↦ S.connection dv q (fld p (e p j) q), fld p (e p j),
      fun q ↦ S.connection dv q (fld p (e p j) q)])
    (by
      intro k
      fin_cases k
      exacts [sm_conn_dv hV, hL, sm_conn_dv hL, hV])
    (by
      intro k
      fin_cases k
      exacts [hW, hZ, hW, hZ])
    (by
      filter_upwards [fld_shift N p, fld_ang_tangent p (bas p.2.2 j)] with q ⟨w, h1⟩ ⟨w', h2⟩
      change S.g q (S.connection dv q (fld p (duShift N.b p) q)) (fld p (ang p (bas p.2.2 j)) q) +
          S.g q (duShift N.b q) (S.connection dv q (fld p (ang p (bas p.2.2 j)) q)) =
        S.g q (S.connection dv q (duShift N.b q)) (fld p (ang p (bas p.2.2 j)) q) +
          S.g q (fld p (duShift N.b p) q) (S.connection dv q (fld p (ang p (bas p.2.2 j)) q))
      rw [h1, h2]
      simp only [map_add, _root_.add_apply]
      rw [S.symm q (ang q w), chi_symm N q w w']
      ring) (e p i)
  change S.g p (S.connection (fun q ↦ S.connection dv q (fld p (duShift N.b p) q)) p (e p i))
        (fld p (e p j) p) +
      S.g p (S.connection dv p (fld p (duShift N.b p) p)) (S.connection (fld p (e p j)) p (e p i)) +
      (S.g p (S.connection (duShift N.b) p (e p i)) (S.connection dv p (fld p (e p j) p)) +
        S.g p (duShift N.b p)
          (S.connection (fun q ↦ S.connection dv q (fld p (e p j) q)) p (e p i))) =
    S.g p (S.connection (fun q ↦ S.connection dv q (duShift N.b q)) p (e p i)) (fld p (e p j) p) +
      S.g p (S.connection dv p (duShift N.b p)) (S.connection (fld p (e p j)) p (e p i)) +
      (S.g p (S.connection (fld p (duShift N.b p)) p (e p i))
          (S.connection dv p (fld p (e p j) p)) +
        S.g p (fld p (duShift N.b p) p)
          (S.connection (fun q ↦ S.connection dv q (fld p (e p j) q)) p (e p i))) at h
  rw [fld_self, fld_self, conn_shift] at h
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h
  rw [S.symm p (e p 0), S.symm p (e p 1)] at h
  change _ = _ + (cc N p i 0 * S.g p (S.connection dv p (e p j)) (e p 0) +
    cc N p i 1 * S.g p (S.connection dv p (e p j)) (e p 1))
  linarith

/-- The product of a vector orthogonal to `∂_v` with any vector. -/
theorem g_prod (N : DoubleNull S) (p : Cyl) (x y : TangentSpace IC p) (hx : cU p x = 0) :
    S.g p x y = -(S.g p x (duShift N.b p) * S.g p y (dv p)) / (2 * N.Ω p ^ 2) +
      (cA N p x 0 * S.g p y (e p 0) + cA N p x 1 * S.g p y (e p 1)) := by
  have hΩ := (N.Ω_pos p).ne'
  rw [g_shift N p x]
  conv_lhs => rw [decomp N p x, hx, angL_eq p (cA N p x)]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, zero_smul,
    zero_add]
  rw [S.symm p (dv p), S.symm p (ang p (bas p.2.2 0)), S.symm p (ang p (bas p.2.2 1))]
  change _ = _ + (cA N p x 0 * S.g p y (ang p (bas p.2.2 0)) +
    cA N p x 1 * S.g p y (ang p (bas p.2.2 1)))
  field_simp

/-- The components of `∇_{e_i} ∂_v` along the sphere. -/
def aa (N : DoubleNull S) (p : Cyl) (i j : Fin 2) : ℝ := cA N p (S.connection dv p (e p i)) j

theorem deriv_Kf (N : DoubleNull S) (p : Cyl) (i j : Fin 2) :
    (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ Kf S p q i j) p (duShift N.b p) : ℝ) =
      Rm S p (duShift N.b p) (e p i) (dv p) (e p j) + torsionForm S N p i j
        + (aa N p i 0 * nullForm S (duShift N.b) p j 0 + aa N p i 1 * nullForm S (duShift N.b) p j 1)
        + (cc N p i 0 * nullForm S dv p j 0 + cc N p i 1 * nullForm S dv p j 1)
        + (cc N p j 0 * nullForm S dv p i 0 + cc N p j 1 * nullForm S dv p i 1) := by
  have h := compat (S := S) (sm_conn_dv (S := S) (sm_fld p (e p i))).df (sm_fld p (e p j)).df
    (duShift N.b p)
  have h1 := (conn_fld_symm S p (e p j) (duShift N.b p)).self_of_nhds
  rw [fld_self, fld_self, conn_shift] at h1
  rw [← h1, fld_self, fld_self] at h
  refine Eq.trans h ?_
  have h2 := conn_conn_shift N p i j
  have h3 := g_prod N p (S.connection dv p (e p i)) (S.connection (duShift N.b) p (e p j))
    (cU_conn_dv N p _)
  rw [Rm, curv_dv]
  simp only [map_add, map_sub, map_smul, _root_.sub_apply, smul_eq_mul]
  rw [h2, h3]
  change _ + ((-(S.g p (S.connection dv p (e p i)) (duShift N.b p) *
      S.g p (S.connection (duShift N.b) p (e p j)) (dv p)) / (2 * N.Ω p ^ 2) +
      (aa N p i 0 * nullForm S (duShift N.b) p j 0 + aa N p i 1 * nullForm S (duShift N.b) p j 1)) +
      (cc N p j 0 * nullForm S dv p i 0 + cc N p j 1 * nullForm S dv p i 1)) = _ +
    (S.g p (S.connection (fun q ↦ S.connection dv q (duShift N.b q)) p (e p i)) (e p j) -
      S.g p (S.connection dv p (e p i)) (duShift N.b p) *
        S.g p (S.connection (duShift N.b) p (e p j)) (dv p) / (2 * N.Ω p ^ 2)) + _ + _ + _
  ring

/-! ### The derivative of the norm of the shear -/

/-- The line through `p` in the chart at `p`, with velocity `z`. -/
def line (p : Cyl) (z : TangentSpace IC p) (t : ℝ) : Cyl :=
  (extChartAt IC p).symm (extChartAt IC p p + t • (show ℝ × ℝ × E2 from z))

theorem line_zero (p : Cyl) (z : TangentSpace IC p) : line p z 0 = p := by
  rw [line, zero_smul, add_zero, extChartAt_to_inv]

/-- The differential of a function is its derivative along the lines of the chart at `p`. -/
theorem hasDerivAt_line {f : Cyl → ℝ} {p : Cyl} (hf : MDifferentiableAt IC 𝓘(ℝ, ℝ) f p)
    (z : TangentSpace IC p) :
    HasDerivAt (fun t : ℝ ↦ f (line p z t))
      (mfderiv IC 𝓘(ℝ, ℝ) f p z) 0 := by
  have h := hf.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h
  have h1 : HasFDerivAt (f ∘ (extChartAt IC p).symm)
      (show ℝ × ℝ × E2 →L[ℝ] ℝ from mfderiv IC 𝓘(ℝ, ℝ) f p) (extChartAt IC p p) := h
  let w : ℝ × ℝ × E2 := z
  have h2 : HasDerivAt (fun t : ℝ ↦ extChartAt IC p p + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (extChartAt IC p p)
  have h3 : HasFDerivAt (f ∘ (extChartAt IC p).symm)
      (show ℝ × ℝ × E2 →L[ℝ] ℝ from mfderiv IC 𝓘(ℝ, ℝ) f p)
      (extChartAt IC p p + (0 : ℝ) • w) := by simpa using h1
  exact h3.comp_hasDerivAt (0 : ℝ) h2

/-- Differentiability and the differential of `gShearSq (G q) (K q)`. -/
theorem mfderiv_gShearSq {G K : Cyl → Matrix (Fin 2) (Fin 2) ℝ} {p : Cyl}
    (hG : ∀ i j, MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ G q i j) p)
    (hK : ∀ i j, MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ K q i j) p) (hdet : (G p).det ≠ 0) :
    MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ gShearSq (G q) (K q)) p ∧
    ∀ z : TangentSpace IC p, (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ gShearSq (G q) (K q)) p z : ℝ) =
      dShear (G p) (K p) (Matrix.of fun i j ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ G q i j) p z)
        (Matrix.of fun i j ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ K q i j) p z) := by
  have hd : ∀ {K : Cyl → Matrix (Fin 2) (Fin 2) ℝ},
      (∀ i j, MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ K q i j) p) →
      MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ (K q).det) p := by
    intro K hK
    simp only [Matrix.det_fin_two]
    exact ((hK 0 0).mul (hK 1 1)).sub ((hK 0 1).mul (hK 1 0))
  have hn : MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ nTr (G q) (K q)) p :=
    ((((hG 1 1).mul (hK 0 0)).sub ((hG 0 1).mul (hK 1 0))).sub
      ((hG 1 0).mul (hK 0 1))).add ((hG 0 0).mul (hK 1 1))
  have hi : MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ ((G q).det)⁻¹) p :=
    DifferentiableAt.comp_mdifferentiableAt (g := fun x : ℝ ↦ x⁻¹) (f := fun q ↦ (G q).det)
      (differentiableAt_inv hdet) (hd hG)
  have hev : ∀ᶠ q in 𝓝 p, (G q).det ≠ 0 := (hd hG).continuousAt.eventually_ne hdet
  have hc : MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun _ ↦ (2 : ℝ)) p := mdifferentiableAt_const
  have hF : MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ gShearSq (G q) (K q)) p := by
    have h := (((hn.mul hn).mul (hi.mul hi)).mul
      (mdifferentiableAt_const (I := IC) (I' := 𝓘(ℝ, ℝ)) (c := (2⁻¹ : ℝ)) (x := p))).sub
      ((hc.mul (hd hK)).mul hi)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    rw [gShearSq_eq hq]
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
  refine ⟨hF, fun z ↦ ?_⟩
  have h1 := hasDerivAt_line hF z
  have h2 := hasDerivAt_gShearSq (t := 0)
    (G := fun t ↦ G (line p z t)) (K := fun t ↦ K (line p z t))
    (G' := Matrix.of fun i j ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ G q i j) p z)
    (K' := Matrix.of fun i j ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ K q i j) p z)
    (fun i j ↦ hasDerivAt_line (hG i j) z) (fun i j ↦ hasDerivAt_line (hK i j) z)
    (by rw [line_zero]; exact hdet)
  have h3 : (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ gShearSq (G q) (K q)) p z : ℝ) =
      dShear (G (line p z 0)) (K (line p z 0))
        (Matrix.of fun i j ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ G q i j) p z)
        (Matrix.of fun i j ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ K q i j) p z) := h1.unique h2
  rwa [line_zero] at h3

/-- The derivative of a function in the direction `∂_u`. -/
theorem mfderiv_du {F : Cyl → ℝ} {p : Cyl} (hF : MDifferentiableAt IC 𝓘(ℝ, ℝ) F p) :
    HasDerivAt (fun s ↦ F (s, p.2.1, p.2.2))
      (mfderiv IC 𝓘(ℝ, ℝ) F p ((1, 0, 0) : ℝ × ℝ × E2)) p.1 := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) IC (fun s : ℝ ↦ ((s, p.2.1, p.2.2) : Cyl)) p.1 _ :=
    (hasMFDerivAt_id p.1).prodMk
      ((hasMFDerivAt_const p.2.1 p.1).prodMk (hasMFDerivAt_const p.2.2 p.1))
  have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ F (s, p.2.1, p.2.2)) p.1 _ :=
    HasMFDerivAt.comp p.1 (g := F) hF.hasMFDerivAt h
  let L : ℝ →L[ℝ] ℝ := (mfderiv IC 𝓘(ℝ, ℝ) F p).comp
    ((ContinuousLinearMap.id ℝ ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (0 : ℝ →L[ℝ] E2)))
  have h'' : HasFDerivAt (fun s ↦ F (s, p.2.1, p.2.2)) L p.1 := h'.hasFDerivAt
  exact h''.hasDerivAt

/-- Near `p`, the shear can be computed in the extended frame. -/
theorem shearSq_eq (S : Spacetime IC Cyl) (N : DoubleNull S) (p : Cyl) :
    ∀ᶠ q in 𝓝 p, shearSq S dv q = gShearSq (Gf S p q) (Kf S p q) := by
  have hc : ContinuousAt (fun q ↦ (Gf S p q).det) p := by
    simp only [Matrix.det_fin_two]
    exact (((md_Gf S p 0 0).mul (md_Gf S p 1 1)).sub
      ((md_Gf S p 0 1).mul (md_Gf S p 1 0))).continuousAt
  have hd : ∀ᶠ q in 𝓝 p, (Gf S p q).det ≠ 0 :=
    hc.eventually_ne (by rw [Gf_self]; exact gram_det_ne_zero N p)
  filter_upwards [hd, fld_ang_tangent p (bas p.2.2 0), fld_ang_tangent p (bas p.2.2 1)]
    with q hq ⟨w0, h0⟩ ⟨w1, h1⟩
  let w : Fin 2 → E2 := ![w0, w1]
  have h : ∀ i, fld p (e p i) q = w i 0 • e q 0 + w i 1 • e q 1 := by
    intro i
    fin_cases i
    · exact h0.trans (angL_eq q w0)
    · exact h1.trans (angL_eq q w1)
  symm
  refine gShearSq_basis (A := Matrix.of fun i j ↦ w i j) hq ?_ ?_
  · ext i j
    simp only [Gf, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, h,
      map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change _ = (w i 0 * S.g q (e q 0) (e q 0) + w i 1 * S.g q (e q 1) (e q 0)) * w j 0 +
      (w i 0 * S.g q (e q 0) (e q 1) + w i 1 * S.g q (e q 1) (e q 1)) * w j 1
    ring
  · ext i j
    simp only [Kf, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, h,
      map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    change _ = (w i 0 * S.g q (S.connection dv q (e q 0)) (e q 0) +
        w i 1 * S.g q (S.connection dv q (e q 1)) (e q 0)) * w j 0 +
      (w i 0 * S.g q (S.connection dv q (e q 0)) (e q 1) +
        w i 1 * S.g q (S.connection dv q (e q 1)) (e q 1)) * w j 1
    ring

theorem shearSq_md (N : DoubleNull S) (p : Cyl) :
    MDifferentiableAt IC 𝓘(ℝ, ℝ) (shearSq S dv) p :=
  (mfderiv_gShearSq (md_Gf S p) (md_Kf S p)
    (by rw [Gf_self]; exact gram_det_ne_zero N p)).1.congr_of_eventuallyEq (shearSq_eq S N p)

/-- The derivative of the norm of the shear along `∂_u + b`. -/
theorem deriv_shearSq (N : DoubleNull S) (p : Cyl)
    (hvac : ∀ x y : TangentSpace IC p, S.ricci p x y = 0) :
    (mfderiv IC 𝓘(ℝ, ℝ) (shearSq S dv) p (duShift N.b p) : ℝ) =
      -(expansion S (duShift N.b) p * shearSq S dv p)
        - expansion S dv p * gPair (gram S p) (nullForm S dv p) (nullForm S (duShift N.b) p)
        + 2 * gPair (gram S p) (nullForm S dv p) (torsionForm S N p) := by
  have hdet : (Gf S p p).det ≠ 0 := by rw [Gf_self]; exact gram_det_ne_zero N p
  have h := (mfderiv_gShearSq (md_Gf S p) (md_Kf S p) hdet).2 (duShift N.b p)
  obtain ⟨r, hr⟩ := Rm_symm_part N p hvac
  have h1 : shearSq S dv =ᶠ[𝓝 p] fun q ↦ gShearSq (Gf S p q) (Kf S p q) := shearSq_eq S N p
  have h2 : (mfderiv IC 𝓘(ℝ, ℝ) (shearSq S dv) p (duShift N.b p) : ℝ) = _ :=
    (congrArg (fun L : TangentSpace IC p →L[ℝ] ℝ ↦ L (duShift N.b p)) h1.mfderiv_eq).trans h
  rw [h2, Gf_self, Kf_self]
  exact dShear_eq (R := Matrix.of fun i j ↦ Rm S p (duShift N.b p) (e p i) (dv p) (e p j))
    (a := Matrix.of (aa N p)) (c := Matrix.of (cc N p))
    (gram_det_ne_zero N p) (S.symm p _ _) (nullForm_symm N p 1 0) (shift_symm N p _ _)
    hr (fun i j ↦ g_bas N p _ j) (deriv_Gf N p) (deriv_Kf N p)

theorem sphereDeriv_shearSq (N : DoubleNull S) (u v : ℝ) (θ : S2) (w : TangentSpace (𝓡 2) θ) :
    sphereDeriv (fun θ' ↦ shearSq S dv (u, v, θ')) θ w =
      mfderiv IC 𝓘(ℝ, ℝ) (shearSq S dv) (u, v, θ) (ang (u, v, θ) w) := by
  have h := mfderiv_comp θ (g := shearSq S dv) (f := sphereAt u v) (shearSq_md N (u, v, θ))
    ((contMDiff_sphereAt u v).mdifferentiableAt (by simp))
  change mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (shearSq S dv ∘ sphereAt u v) θ w = _
  rw [h, ← mfderiv_sphereAt]
  rfl

end Null

/-- **Transport equation of the shear.** If `Ric = 0` at `p = (u, v, θ)`, then at `p`
`∂_u (Ω²|χ̂|²) = - Ω tr χ̲ · Ω²|χ̂|² - Ω tr χ ⟨Ωχ̂, Ωχ̲̂⟩ + 2 ⟨Ωχ̂, T⟩ - b · ∇(Ω²|χ̂|²)`,
where `T` is `torsionForm`. -/
theorem hasDerivAt_shearSq_u (N : DoubleNull S) (u v : ℝ) (θ : S2)
    (hvac : ∀ x y : TangentSpace IC ((u, v, θ) : Cyl), S.ricci (u, v, θ) x y = 0) :
    HasDerivAt (fun s ↦ shearSq S dv (s, v, θ))
      (-(expansion S (duShift N.b) (u, v, θ) * shearSq S dv (u, v, θ))
        - expansion S dv (u, v, θ) *
            gPair (gram S (u, v, θ)) (nullForm S dv (u, v, θ)) (nullForm S (duShift N.b) (u, v, θ))
        + 2 * gPair (gram S (u, v, θ)) (nullForm S dv (u, v, θ)) (torsionForm S N (u, v, θ))
        - sphereDeriv (fun θ' ↦ shearSq S dv (u, v, θ')) θ (N.b (u, v, θ))) u := by
  refine (Null.mfderiv_du (p := (u, v, θ)) (Null.shearSq_md N (u, v, θ))).congr_deriv ?_
  have h : (((1, 0, 0) : ℝ × ℝ × E2) : TangentSpace IC ((u, v, θ) : Cyl)) =
      duShift N.b (u, v, θ) - ang (u, v, θ) (N.b (u, v, θ)) := Ray.du_aux (N.b (u, v, θ))
  have h1 : (mfderiv IC 𝓘(ℝ, ℝ) (shearSq S dv) (u, v, θ)
        (((1, 0, 0) : ℝ × ℝ × E2) : TangentSpace IC ((u, v, θ) : Cyl)) : ℝ) =
      mfderiv IC 𝓘(ℝ, ℝ) (shearSq S dv) (u, v, θ) (duShift N.b (u, v, θ)) -
        mfderiv IC 𝓘(ℝ, ℝ) (shearSq S dv) (u, v, θ) (ang (u, v, θ) (N.b (u, v, θ))) :=
    (congrArg (mfderiv IC 𝓘(ℝ, ℝ) (shearSq S dv) (u, v, θ)) h).trans (map_sub _ _ _)
  exact h1.trans (congrArg₂ (fun x y : ℝ ↦ x - y) (Null.deriv_shearSq N _ hvac)
    (Null.sphereDeriv_shearSq N u v θ _).symm)

end ShortPulse
