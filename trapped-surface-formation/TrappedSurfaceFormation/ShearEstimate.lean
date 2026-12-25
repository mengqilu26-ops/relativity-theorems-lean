import TrappedSurfaceFormation.NullStructure
import TrappedSurfaceFormation.Regularity
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# The shear along the incoming direction under the a priori bounds

From the transport equation `hasDerivAt_shearSq_u` and the bounds `SlabBounds`:
`|∂_u (Ω²|χ̂|²) - 2 / (r₀ - u) Ω²|χ̂|²| ≤ K' δ^{-1/2}` on the slab.
-/

open Bundle Set Filter Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace ShortPulse

open Lorentzian

/-! ### Linear algebra: Cauchy-Schwarz and a bound for the traceless part -/

theorem gPair_eq (G K L : Matrix (Fin 2) (Fin 2) ℝ) :
    gPair G K L = (G.det)⁻¹ ^ 2 *
      ((G 1 1 * K 0 0 - G 0 1 * K 1 0) * (G 1 1 * L 0 0 - G 0 1 * L 1 0)
        + (G 1 1 * K 0 1 - G 0 1 * K 1 1) * (G 0 0 * L 1 0 - G 1 0 * L 0 0)
        + (G 0 0 * K 1 0 - G 1 0 * K 0 0) * (G 1 1 * L 0 1 - G 0 1 * L 1 1)
        + (G 0 0 * K 1 1 - G 1 0 * K 0 1) * (G 0 0 * L 1 1 - G 1 0 * L 0 1))
      - gTr G K * gTr G L / 2 := by
  simp only [gPair, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

theorem gShearSq_add_smul (G K L : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    gShearSq G (K + t • L) = gShearSq G L * (t * t) + 2 * gPair G K L * t + gShearSq G K := by
  simp only [gShearSq_eq, gPair_eq, gTr_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Cauchy-Schwarz for the traceless parts of symmetric forms. -/
theorem gPair_sq_le {G K L : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) (hK : K.IsSymm)
    (hL : L.IsSymm) : gPair G K L ^ 2 ≤ gShearSq G K * gShearSq G L := by
  have h : ∀ t : ℝ, 0 ≤ gShearSq G L * (t * t) + 2 * gPair G K L * t + gShearSq G K := by
    intro t
    rw [← gShearSq_add_smul]
    exact gShearSq_nonneg hG (hK.add (hL.smul t))
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- Only the symmetric part of `L` matters in `gPair G K L`. -/
theorem gPair_symmPart {G K : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.IsSymm) (hK : K.IsSymm)
    (L : Matrix (Fin 2) (Fin 2) ℝ) : gPair G K L = gPair G K ((1 / 2 : ℝ) • (L + Lᵀ)) := by
  have h1 : G 1 0 = G 0 1 := hG.apply 0 1
  have h2 : K 1 0 = K 0 1 := hK.apply 0 1
  simp only [gPair_eq, gTr_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, h1, h2]
  ring

/-- The value of a bilinear form in coordinates. -/
def bil (T : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) : ℝ :=
  x 0 * y 0 * T 0 0 + x 0 * y 1 * T 0 1 + x 1 * y 0 * T 1 0 + x 1 * y 1 * T 1 1

/-- If `|T(x, y)| ≤ c |x| |y|` then the traceless part of the symmetric form `T` has squared norm at
most `4 c²`. -/
theorem gShearSq_le {G T : Matrix (Fin 2) (Fin 2) ℝ} (hG : G.PosDef) (hT : T.IsSymm) {c : ℝ}
    (h : ∀ x y : Fin 2 → ℝ, |bil T x y| ≤ c * √(bil G x x) * √(bil G y y)) :
    gShearSq G T ≤ 4 * c ^ 2 := by
  have hA : 0 < G 0 0 := hG.diag_pos
  have hdet : 0 < G.det := hG.det_pos
  have hGs : G 1 0 = G 0 1 := by simpa using hG.isHermitian.apply 0 1
  have hTs : T 1 0 = T 0 1 := hT.apply 0 1
  rw [Matrix.det_fin_two, hGs] at hdet
  set A := G 0 0 with hAdef
  set B := G 0 1 with hBdef
  set C := G 1 1 with hCdef
  -- the orthogonal vectors `e = (1, 0)` and `f = (-B, A)`
  let e : Fin 2 → ℝ := ![1, 0]
  let f : Fin 2 → ℝ := ![-B, A]
  have hee : bil G e e = A := by simp [bil, e, hAdef]
  have hff : bil G f f = A * (A * C - B * B) := by
    simp only [bil, f, Matrix.cons_val_zero, Matrix.cons_val_one, hGs, ← hAdef, ← hBdef, ← hCdef]
    ring
  have hΔ : 0 < A * (A * C - B * B) := mul_pos hA hdet
  have h1 := h e e
  have h2 := h f f
  have h3 := h e f
  rw [hee, mul_assoc, Real.mul_self_sqrt hA.le] at h1
  rw [hff, mul_assoc, Real.mul_self_sqrt hΔ.le] at h2
  rw [hee, hff] at h3
  have h3' : bil T e f ^ 2 ≤ c ^ 2 * (A * (A * (A * C - B * B))) := by
    have := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
    rwa [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hΔ.le, mul_assoc] at this
  -- components in the orthonormal frame
  set x := bil T e e / A with hx
  set y := bil T f f / (A * (A * C - B * B)) with hy
  have hx1 : |x| ≤ c := by
    rw [hx, abs_div, abs_of_pos hA, div_le_iff₀ hA]
    exact h1
  have hy1 : |y| ≤ c := by
    rw [hy, abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    exact h2
  have hz1 : bil T e f ^ 2 / (A * (A * (A * C - B * B))) ≤ c ^ 2 := by
    rw [div_le_iff₀ (mul_pos hA hΔ)]
    exact h3'
  have hval : gShearSq G T = (x - y) ^ 2 / 2 + 2 * (bil T e f ^ 2 / (A * (A * (A * C - B * B)))) := by
    rw [gShearSq_eq, gTr_eq, Matrix.det_fin_two, hx, hy]
    simp only [bil, e, f, Matrix.cons_val_zero, Matrix.cons_val_one, hGs, hTs, ← hAdef, ← hBdef,
      ← hCdef]
    obtain ⟨Δ, hΔe⟩ : ∃ Δ, Δ = A * C - B * B := ⟨_, rfl⟩
    have hne : Δ ≠ 0 := by rw [hΔe]; exact hdet.ne'
    have hAne : A ≠ 0 := hA.ne'
    have hCe : C = (Δ + B * B) / A := by rw [hΔe]; field_simp; ring
    rw [← hΔe, hCe]
    field_simp
    ring
  rw [hval]
  have hxy : (x - y) ^ 2 ≤ (2 * c) ^ 2 := by
    apply sq_le_sq'
    · linarith [(abs_le.mp hx1).1, (abs_le.mp hy1).2]
    · linarith [(abs_le.mp hx1).2, (abs_le.mp hy1).1]
  linarith

/-! ### Bounds on the slab -/

variable {S : Spacetime IC Cyl}

/-- The incoming null second fundamental form is symmetric. -/
theorem nullForm_in_isSymm (N : DoubleNull S) (p : Cyl) :
    (nullForm S (duShift N.b) p).IsSymm := by
  have hdf : Ray.Df (duShift N.b) p := (N.shift_smooth p).mdifferentiableAt (by simp)
  have key : ∀ w w' : TangentSpace (𝓡 2) p.2.2,
      S.g p (S.connection (duShift N.b) p (ang p w)) (ang p w') =
        - S.g p (duShift N.b p) (S.connection (fld p (ang p w')) p (ang p w)) := by
    intro w w'
    have h0 : ∀ᶠ q in 𝓝 p, S.g q (duShift N.b q) (fld p (ang p w') q) = 0 := by
      filter_upwards [fld_ang_tangent p w'] with q ⟨w'', hw⟩
      rw [hw, N.in_normal]
    have h := Ray.compat_zero (S := S) hdf (Ray.sm_fld p (ang p w')).df 0 h0 (ang p w)
    rw [fld_self] at h
    linarith
  ext i j
  change S.g p (S.connection (duShift N.b) p (ang p (bas p.2.2 j))) (ang p (bas p.2.2 i)) =
    S.g p (S.connection (duShift N.b) p (ang p (bas p.2.2 i))) (ang p (bas p.2.2 j))
  rw [key, key]
  have h := Ray.conn_symm (S := S) (Ray.sm_fld p (ang p (bas p.2.2 i))).df
    (Ray.sm_fld p (ang p (bas p.2.2 j))).df
    (mlieBracket_fld p (ang p (bas p.2.2 i)) (ang p (bas p.2.2 j))).self_of_nhds
  rw [fld_self, fld_self] at h
  rw [h]

/-- A bilinear form on `T_θ S²` in the coordinates of the basis `bas θ`. -/
theorem bil_eq {p : Cyl} (T : Matrix (Fin 2) (Fin 2) ℝ)
    (F : TangentSpace IC p →L[ℝ] TangentSpace IC p →L[ℝ] ℝ)
    (hT : ∀ i j, T i j = F (ang p (bas p.2.2 i)) (ang p (bas p.2.2 j))) (x y : Fin 2 → ℝ) :
    bil T x y = F (ang p (∑ i, x i • bas p.2.2 i)) (ang p (∑ i, y i • bas p.2.2 i)) := by
  rw [← ang_sum, ← ang_sum]
  simp only [bil, hT, Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The constant in the transport estimate of the shear. -/
def transportConst (K : ℝ) : ℝ := 2 * K ^ 2 + 4 * (1 + K) * (K + 2 * K ^ 2) + K

/-- The torsion terms are bounded, in the metric of the sphere. -/
theorem abs_bil_torsionForm_le {r₀ a δ K : ℝ} {N : DoubleNull S} (hb : SlabBounds r₀ a δ K S N)
    (hK : 0 ≤ K) {u v : ℝ} (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 δ) (θ : S2) (x y : Fin 2 → ℝ) :
    |bil (torsionForm S N (u, v, θ)) x y| ≤ (K + 2 * K ^ 2) *
      √(bil (gram S (u, v, θ)) x x) * √(bil (gram S (u, v, θ)) y y) := by
  set p : Cyl := (u, v, θ) with hp
  set w : TangentSpace (𝓡 2) θ := ∑ i, x i • bas θ i with hw
  set w' : TangentSpace (𝓡 2) θ := ∑ i, y i • bas θ i with hw'
  have hG : ∀ x' : Fin 2 → ℝ, bil (gram S p) x' x' =
      S.g p (ang p (∑ i, x' i • bas θ i)) (ang p (∑ i, x' i • bas θ i)) := fun x' ↦
    bil_eq (p := p) (gram S p) (S.g p) (fun _ _ ↦ rfl) x' x'
  have hT : bil (torsionForm S N p) x y =
      S.g p (S.connection (fun q ↦ S.connection dv q (duShift N.b q)) p (ang p w)) (ang p w')
        - S.g p (S.connection dv p (ang p w)) (duShift N.b p) *
            S.g p (S.connection (duShift N.b) p (ang p w')) (dv p) / (2 * N.Ω p ^ 2) := by
    have e1 : ang p w = ∑ i, x i • ang p (bas θ i) := (ang_sum p x).symm
    have e2 : ang p w' = ∑ i, y i • ang p (bas θ i) := (ang_sum p y).symm
    rw [e1, e2]
    simp only [bil, torsionForm, Matrix.of_apply, Fin.sum_univ_two, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [hG x, hG y, hT]
  have h1 := hb.torsion_deriv u hu v hv θ w w'
  have h2 := hb.torsion_out u hu v hv θ w
  have h3 := hb.torsion_in u hu v hv θ w'
  have hΩ := hb.lapse_lower u hu v hv θ
  rw [← hp] at h1 h2 h3 hΩ
  set α := √(S.g p (ang p w) (ang p w)) with hα
  set β := √(S.g p (ang p w') (ang p w')) with hβ
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hΩ2 : (1 : ℝ) / 2 ≤ 2 * N.Ω p ^ 2 := by nlinarith
  have h4 : |S.g p (S.connection dv p (ang p w)) (duShift N.b p) *
      S.g p (S.connection (duShift N.b) p (ang p w')) (dv p) / (2 * N.Ω p ^ 2)| ≤
      2 * K ^ 2 * α * β := by
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * N.Ω p ^ 2),
      div_le_iff₀ (by linarith)]
    have h5 := mul_le_mul h2 h3 (abs_nonneg _) (mul_nonneg hK hα0)
    have h6 : 0 ≤ 2 * K ^ 2 * α * β := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hΩ2 h6]
  calc _ ≤ _ := abs_sub _ _
    _ ≤ K * α * β + 2 * K ^ 2 * α * β := add_le_add h1 h4
    _ = (K + 2 * K ^ 2) * α * β := by ring

/-- **The transport estimate of the shear**: on the slab
`|∂_u (Ω²|χ̂|²) - 2 / (r₀ - u) Ω²|χ̂|²| ≤ K' δ^{-1/2}` with `K' = transportConst K`. -/
theorem shear_transport {r₀ a δ K : ℝ} {N : DoubleNull S} (hδ : 0 < δ)
    (hb : SlabBounds r₀ a δ K S N) {u v : ℝ} (hu : u ∈ Icc 0 a) (hv : v ∈ Icc 0 δ) (θ : S2)
    (hvac : ∀ x y : TangentSpace IC ((u, v, θ) : Cyl), S.ricci (u, v, θ) x y = 0) :
    |deriv (fun s ↦ shearSq S dv (s, v, θ)) u - 2 / (r₀ - u) * shearSq S dv (u, v, θ)| ≤
      transportConst K * δ ^ (-(1 / 2) : ℝ) := by
  rw [(hasDerivAt_shearSq_u N u v θ hvac).deriv]
  have b1 := hb.outgoing_expansion u hu v hv θ
  have b2 := hb.incoming_expansion u hu v hv θ
  have b3 := hb.outgoing_shear u hu v hv θ
  have b4 := hb.incoming_shear u hu v hv θ
  have b5 := hb.shift_shear u hu v hv θ
  have hK : 0 ≤ K := (abs_nonneg _).trans b1
  have hT := abs_bil_torsionForm_le hb hK hu hv θ
  set p : Cyl := (u, v, θ) with hp
  set d := δ ^ (-(1 / 2) : ℝ) with hd
  have hd0 : 0 < d := Real.rpow_pos_of_pos hδ _
  have hd2 : δ⁻¹ = d ^ 2 := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_neg_one]
    norm_num
  have hd1 : δ ^ (1 / 2 : ℝ) * d ^ 2 = d := by
    rw [← hd2, hd, ← Real.rpow_neg_one, ← Real.rpow_add hδ]
    norm_num
  have hGs := gram_isSymm S p
  have hGp := gram_posDef N p
  have hχ := nullForm_dv_isSymm N p
  have hE0 : 0 ≤ shearSq S dv p := shearSq_nonneg N p
  rw [hd2] at b3
  -- the first term
  have t1 : |(expansion S (duShift N.b) p + 2 / (r₀ - u)) * shearSq S dv p| ≤ K ^ 2 * d := by
    rw [abs_mul, abs_of_nonneg hE0]
    calc _ ≤ (K * δ ^ (1 / 2 : ℝ)) * (K * d ^ 2) :=
          mul_le_mul b2 b3 hE0 ((abs_nonneg _).trans b2)
      _ = K ^ 2 * (δ ^ (1 / 2 : ℝ) * d ^ 2) := by ring
      _ = K ^ 2 * d := by rw [hd1]
  -- the product of the two shears
  have t2 : |gPair (gram S p) (nullForm S dv p) (nullForm S (duShift N.b) p)| ≤ K * d := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ gShearSq (gram S p) (nullForm S dv p) *
          gShearSq (gram S p) (nullForm S (duShift N.b) p) :=
          gPair_sq_le hGp hχ (nullForm_in_isSymm N p)
      _ ≤ (K * d ^ 2) * K := mul_le_mul b3 b4
          (gShearSq_nonneg hGp (nullForm_in_isSymm N p)) (by positivity)
      _ = (K * d) ^ 2 := by ring
  have t2' : |expansion S dv p *
      gPair (gram S p) (nullForm S dv p) (nullForm S (duShift N.b) p)| ≤ K ^ 2 * d := by
    rw [abs_mul]
    calc _ ≤ K * (K * d) := mul_le_mul b1 t2 (abs_nonneg _) hK
      _ = K ^ 2 * d := by ring
  -- the torsion terms
  set c := K + 2 * K ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have t3 : |gPair (gram S p) (nullForm S dv p) (torsionForm S N p)| ≤ 2 * (1 + K) * c * d := by
    rw [gPair_symmPart hGs hχ]
    have hsymm : ((1 / 2 : ℝ) • (torsionForm S N p + (torsionForm S N p)ᵀ)).IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have hle := gShearSq_le hGp hsymm (c := c) (fun x y ↦ by
      have e : bil ((1 / 2 : ℝ) • (torsionForm S N p + (torsionForm S N p)ᵀ)) x y =
          (bil (torsionForm S N p) x y + bil (torsionForm S N p) y x) / 2 := by
        simp only [bil, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
        ring
      rw [e, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_add_le _ _).trans ?_
      have h1 := hT x y
      have h2 := hT y x
      linarith)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ gShearSq (gram S p) (nullForm S dv p) *
          gShearSq (gram S p) ((1 / 2 : ℝ) • (torsionForm S N p + (torsionForm S N p)ᵀ)) :=
          gPair_sq_le hGp hχ hsymm
      _ ≤ (K * d ^ 2) * (4 * c ^ 2) := mul_le_mul b3 hle
          (gShearSq_nonneg hGp hsymm) (by positivity)
      _ ≤ (1 + K) ^ 2 * (d ^ 2 * (4 * c ^ 2)) := by
          have : K ≤ (1 + K) ^ 2 := by nlinarith
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = (2 * (1 + K) * c * d) ^ 2 := by ring
  have hsum : -(expansion S (duShift N.b) p * shearSq S dv p)
        - expansion S dv p *
            gPair (gram S p) (nullForm S dv p) (nullForm S (duShift N.b) p)
        + 2 * gPair (gram S p) (nullForm S dv p) (torsionForm S N p)
        - sphereDeriv (fun θ' ↦ shearSq S dv (u, v, θ')) θ (N.b p)
        - 2 / (r₀ - u) * shearSq S dv p =
      -((expansion S (duShift N.b) p + 2 / (r₀ - u)) * shearSq S dv p)
        - expansion S dv p *
            gPair (gram S p) (nullForm S dv p) (nullForm S (duShift N.b) p)
        + 2 * gPair (gram S p) (nullForm S dv p) (torsionForm S N p)
        - sphereDeriv (fun θ' ↦ shearSq S dv (u, v, θ')) θ (N.b p) := by ring
  rw [hsum, transportConst, ← hc]
  rw [abs_le] at t1 t2' t3 b5 ⊢
  constructor
  · nlinarith [t1.1, t1.2, t2'.1, t2'.2, t3.1, t3.2, b5.1, b5.2]
  · nlinarith [t1.1, t1.2, t2'.1, t2'.2, t3.1, t3.2, b5.1, b5.2]

end ShortPulse
