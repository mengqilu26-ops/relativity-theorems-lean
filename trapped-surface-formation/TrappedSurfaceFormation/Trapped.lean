import TrappedSurfaceFormation.Frames

/-!
# Trapped spheres of a double null foliation

`S_{u,v}` is a closed trapped surface, in the sense of `Lorentzian.Spacetime.IsClosedTrappedSurface`,
exactly when its expansions along `∂_v` and along `∂_u + b` are negative everywhere.
-/

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ShortPulse

open Lorentzian

variable {S : Spacetime IC Cyl}

/-! ### Tangent vectors in the frame `∂_v`, `∂_u + b`, `ang w` -/

private lemma tr_ang_add (p : Cyl) (w w' : TangentSpace (𝓡 2) p.2.2) :
    ang p (w + w') = ang p w + ang p w' := by
  have h (x y : E2) : ((0, 0, x + y) : ℝ × ℝ × E2) = (0, 0, x) + (0, 0, y) := by simp
  exact h w w'

private lemma tr_ang_smul (p : Cyl) (c : ℝ) (w : TangentSpace (𝓡 2) p.2.2) :
    ang p (c • w) = c • ang p w := by
  have h (x : E2) : ((0, 0, c • x) : ℝ × ℝ × E2) = c • (0, 0, x) := by simp
  exact h w

private lemma tr_ang_injective (p : Cyl) : Function.Injective (ang p) := by
  intro w w' h
  have h' : ((0, 0, w) : ℝ × ℝ × E2) = (0, 0, w') := h
  exact congrArg (fun z : ℝ × ℝ × E2 ↦ z.2.2) h'

/-- Every tangent vector is a combination of `∂_v`, `∂_u + b` and a vector tangent to the
sphere. -/
private lemma tr_decomp (b : Π p : Cyl, TangentSpace (𝓡 2) p.2.2) (p : Cyl)
    (k : TangentSpace IC p) :
    ∃ (α β : ℝ) (w : TangentSpace (𝓡 2) p.2.2),
      k = α • dv p + β • duShift b p + ang p w := by
  have h (x y : ℝ) (z s : E2) : ((x, y, z) : ℝ × ℝ × E2) =
      y • (0, 1, 0) + x • (1, 0, s) + (0, 0, z - x • s) := by simp
  let k' : ℝ × ℝ × E2 := k
  let s : E2 := b p
  exact ⟨k'.2.1, k'.1, (k'.2.2 - k'.1 • s : E2), h k'.1 k'.2.1 k'.2.2 s⟩

/-- A future null normal of `S_{u,v}` is a positive multiple of `∂_v` or of `∂_u + b`. -/
private lemma tr_null_normal (N : DoubleNull S) (p : Cyl) (k : TangentSpace IC p)
    (hk : S.IsFutureNull p k) (hn : ∀ w, S.g p k (ang p w) = 0) :
    ∃ c : ℝ, 0 < c ∧ (k = c • dv p ∨ k = c • duShift N.b p) := by
  obtain ⟨α, β, w, hkw⟩ := tr_decomp N.b p k
  obtain ⟨⟨hk0, hnull⟩, hfut⟩ := hk
  have hw : w = 0 := by
    by_contra hw
    have h1 := N.spacelike p w hw
    have h2 := hn w
    rw [hkw] at h2
    simp only [map_add, map_smul, add_apply, smul_apply,
      N.out_normal, N.in_normal, smul_zero, zero_add] at h2
    exact h1.ne' h2
  have hk' : k = α • dv p + β • duShift N.b p := by
    rw [hkw, hw]
    have : ang p 0 = 0 := rfl
    rw [this, add_zero]
  have hΩ := N.Ω_pos p
  obtain ⟨⟨-, hv⟩, hvT⟩ := N.out_future_null p
  obtain ⟨⟨-, hu⟩, huT⟩ := N.in_future_null p
  have hprod : α * β = 0 := by
    rw [hk'] at hnull
    simp only [map_add, map_smul, add_apply, smul_apply,
      hv, hu, S.symm p (duShift N.b p) (dv p), N.lapse, smul_eq_mul] at hnull
    have h3 : N.Ω p ^ 2 ≠ 0 := by positivity
    have h4 : (α * β) * N.Ω p ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_right h3
  rcases mul_eq_zero.mp hprod with h | h
  · have hk2 : k = β • duShift N.b p := by rw [hk', h, zero_smul, zero_add]
    refine ⟨β, ?_, Or.inr hk2⟩
    rw [hk2] at hfut
    simp only [map_smul, smul_apply, smul_eq_mul] at hfut
    by_contra hβ
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hβ) huT.le]
  · have hk2 : k = α • dv p := by rw [hk', h, zero_smul, add_zero]
    refine ⟨α, ?_, Or.inl hk2⟩
    rw [hk2] at hfut
    simp only [map_smul, smul_apply, smul_eq_mul] at hfut
    by_contra hα
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hα) hvT.le]

/-! ### Normal extensions -/

private lemma tr_isNormalAt_iff (u v : ℝ) (θ : S2) (k : TangentSpace IC (sphereAt u v θ)) :
    S.IsNormalAt (𝓡 2) (sphereAt u v) θ k ↔
      ∀ w : TangentSpace (𝓡 2) θ, S.g (u, v, θ) k (ang (u, v, θ) w) = 0 := by
  refine forall_congr' fun w ↦ ?_
  rw [mfderiv_sphereAt]
  rfl

/-- If `K` is differentiable at `p` and normal to the sphere near `p`, then
`g(∇_w K, w') = -g(K, ∇_w W')`, with `W'` an extension of `w'` tangent to the spheres. -/
private lemma tr_connection_normal (u v : ℝ) (θ : S2) (K : Π q : Cyl, TangentSpace IC q)
    (hK : MDifferentiableAt IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2))
      (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (K q))
      (u, v, θ))
    (hn : ∀ᶠ θ' in 𝓝 θ, S.IsNormalAt (𝓡 2) (sphereAt u v) θ' (K (sphereAt u v θ')))
    (w w' : TangentSpace (𝓡 2) θ) :
    S.g (u, v, θ) (S.connection K (u, v, θ) (ang (u, v, θ) w)) (ang (u, v, θ) w') =
      -S.g (u, v, θ) (K (u, v, θ))
        (S.connection (fld (u, v, θ) (ang (u, v, θ) w')) (u, v, θ) (ang (u, v, θ) w)) := by
  set p : Cyl := (u, v, θ) with hp
  set Y := fld p (ang p w') with hY
  have hYd := (contMDiffAt_fld p (ang p w')).mdifferentiableAt (by simp)
  have hYp : Y p = ang p w' := fld_self p _
  have hcompat := S.metric_compatible K Y p hK hYd (ang p w)
  have hsm : MDifferentiableAt (𝓡 2) IC (sphereAt u v) θ :=
    (contMDiff_sphereAt u v).mdifferentiable (by simp) θ
  have hzero : (fun q ↦ S.g q (K q) (Y q)) ∘ sphereAt u v =ᶠ[𝓝 θ] fun _ ↦ (0 : ℝ) := by
    have ht := hsm.continuousAt.eventually (fld_ang_tangent p w')
    filter_upwards [hn, ht] with θ' h1 h2
    obtain ⟨w'', hw''⟩ := h2
    have := (tr_isNormalAt_iff u v θ' _).mp h1 w''
    change S.g (sphereAt u v θ') (K (sphereAt u v θ')) (Y (sphereAt u v θ')) = 0
    rw [hY, hw'']
    exact this
  have hder : mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ S.g q (K q) (Y q)) p (ang p w) = 0 := by
    by_cases hd : MDifferentiableAt IC 𝓘(ℝ, ℝ) (fun q ↦ S.g q (K q) (Y q)) p
    · have h1 := (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) θ).congr_of_eventuallyEq
        hzero
      have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) _ θ _ := hd.hasMFDerivAt.comp θ hsm.hasMFDerivAt
      have h3 := congrArg (fun L ↦ L w) (hasMFDerivAt_unique h2 h1)
      have h4 : mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ S.g q (K q) (Y q)) p
          (mfderiv (𝓡 2) IC (sphereAt u v) θ w) = 0 := h3
      rwa [mfderiv_sphereAt] at h4
    · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
      rfl
  rw [hder, hYp] at hcompat
  exact eq_neg_of_add_eq_zero_left hcompat.symm

/-! ### The trace over an orthonormal pair -/

/-- A bilinear form on `E2` in coordinates. -/
private lemma tr_bilin_expand (B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ) (x y : E2) :
    B x y = ∑ i, ∑ j, x i * y j *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have h (z : E2) : z = z 0 • EuclideanSpace.single 0 1 + z 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [h x, h y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  ring

/-- A positive definite symmetric bilinear form on `E2` has an orthonormal pair (Gram-Schmidt). -/
private lemma tr_exists_orthonormal (B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) : ∃ e₁ e₂ : E2, B e₁ e₁ = 1 ∧ B e₂ e₂ = 1 ∧ B e₁ e₂ = 0 := by
  have normalize (x : E2) (hx : x ≠ 0) :
      B ((√(B x x))⁻¹ • x) ((√(B x x))⁻¹ • x) = 1 := by
    have h1 := hp x hx
    have h2 : √(B x x) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
    have h3 := Real.mul_self_sqrt h1.le
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linarith
  set x : E2 := EuclideanSpace.single 0 1 with hx
  set z : E2 := EuclideanSpace.single 1 1 - (B x (EuclideanSpace.single 1 1) / B x x) • x with hz
  have hx0 : x ≠ 0 := by
    intro h
    simpa [hx] using congrArg (fun t : E2 ↦ t 0) h
  have hz0 : z ≠ 0 := by
    intro h
    simpa [hz, hx] using congrArg (fun t : E2 ↦ t 1) h
  have hxz : B x z = 0 := by
    have := (hp x hx0).ne'
    simp only [hz, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  refine ⟨_, _, normalize x hx0, normalize z hz0, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hxz, mul_zero]

/-- The trace of a bilinear form `K` with respect to `G` is the sum of the diagonal values of `K`
on a `G`-orthonormal pair. -/
private lemma tr_gTr_eq (G K : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ) (hs : ∀ x y, G x y = G y x) (e₁ e₂ : E2)
    (h₁ : G e₁ e₁ = 1) (h₂ : G e₂ e₂ = 1) (h₁₂ : G e₁ e₂ = 0) :
    gTr (Matrix.of fun i j ↦ G (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Matrix.of fun i j ↦ K (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      K e₁ e₁ + K e₂ e₂ := by
  let e : Fin 2 → E2 := ![e₁, e₂]
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i a ↦ e a i
  let mat (B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hmat (B : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ) (a b : Fin 2) :
      (P.transpose * mat B * P) a b = B (e a) (e b) := by
    rw [tr_bilin_expand B (e a) (e b)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, P, mat, Matrix.of_apply]
    ring
  have hG : P.transpose * mat G * P = 1 := by
    ext a b
    rw [hmat]
    fin_cases a <;> fin_cases b <;> simp [e, h₁, h₂, h₁₂, hs e₂ e₁]
  have hG' : (P * P.transpose) * mat G = 1 := by
    have : P * (P.transpose * mat G) = 1 := mul_eq_one_comm.mp hG
    rw [Matrix.mul_assoc, this]
  change ((mat G)⁻¹ * mat K).trace = _
  rw [Matrix.inv_eq_left_inv hG', Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace_fin_two,
    hmat, hmat]
  rfl

private lemma tr_form_add (p : Cyl) (L : TangentSpace IC p →L[ℝ] TangentSpace IC p)
    (x x' y : TangentSpace (𝓡 2) p.2.2) :
    S.g p (L (ang p (x + x'))) (ang p y) =
      S.g p (L (ang p x)) (ang p y) + S.g p (L (ang p x')) (ang p y) := by
  rw [tr_ang_add, map_add, map_add, add_apply]

private lemma tr_form_smul (p : Cyl) (L : TangentSpace IC p →L[ℝ] TangentSpace IC p)
    (c : ℝ) (x y : TangentSpace (𝓡 2) p.2.2) :
    S.g p (L (ang p (c • x))) (ang p y) = c * S.g p (L (ang p x)) (ang p y) := by
  rw [tr_ang_smul, map_smul, map_smul, smul_apply, smul_eq_mul]

private lemma tr_form_add_right (p : Cyl) (L : TangentSpace IC p →L[ℝ] TangentSpace IC p)
    (x y y' : TangentSpace (𝓡 2) p.2.2) :
    S.g p (L (ang p x)) (ang p (y + y')) =
      S.g p (L (ang p x)) (ang p y) + S.g p (L (ang p x)) (ang p y') := by
  rw [tr_ang_add, map_add]

private lemma tr_form_smul_right (p : Cyl) (L : TangentSpace IC p →L[ℝ] TangentSpace IC p)
    (c : ℝ) (x y : TangentSpace (𝓡 2) p.2.2) :
    S.g p (L (ang p x)) (ang p (c • y)) = c * S.g p (L (ang p x)) (ang p y) := by
  rw [tr_ang_smul, map_smul, smul_eq_mul]

/-- The bilinear form `(x, y) ↦ g(L x, y)` on the tangent space of the sphere through `p`. -/
private def trForm (S : Spacetime IC Cyl) (p : Cyl)
    (L : TangentSpace IC p →L[ℝ] TangentSpace IC p) : E2 →ₗ[ℝ] E2 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ S.g p (L (ang p x)) (ang p y))
    (tr_form_add p L) (tr_form_smul p L) (tr_form_add_right p L) (tr_form_smul_right p L)

/-- The expansion on an orthonormal pair is the trace of the null second fundamental form. -/
private lemma tr_expansion_eq (L : Π q : Cyl, TangentSpace IC q) (p : Cyl)
    (e₁ e₂ : TangentSpace (𝓡 2) p.2.2)
    (h₁ : S.g p (ang p e₁) (ang p e₁) = 1) (h₂ : S.g p (ang p e₂) (ang p e₂) = 1)
    (h₁₂ : S.g p (ang p e₁) (ang p e₂) = 0) :
    expansion S L p = S.g p (S.connection L p (ang p e₁)) (ang p e₁) +
      S.g p (S.connection L p (ang p e₂)) (ang p e₂) :=
  tr_gTr_eq (trForm S p (ContinuousLinearMap.id ℝ _)) (trForm S p (S.connection L p))
    (fun _ _ ↦ S.symm p _ _) e₁ e₂ h₁ h₂ h₁₂

private lemma tr_exists_pair (N : DoubleNull S) (p : Cyl) :
    ∃ e₁ e₂ : TangentSpace (𝓡 2) p.2.2, S.g p (ang p e₁) (ang p e₁) = 1 ∧
      S.g p (ang p e₂) (ang p e₂) = 1 ∧ S.g p (ang p e₁) (ang p e₂) = 0 :=
  tr_exists_orthonormal (trForm S p (ContinuousLinearMap.id ℝ _))
    (fun x hx ↦ N.spacelike p x hx)

private lemma tr_pair_iff (u v : ℝ) (θ : S2) (e₁ e₂ : TangentSpace (𝓡 2) θ) :
    S.IsInducedOrthonormalPair (𝓡 2) (sphereAt u v) θ e₁ e₂ ↔
      S.g (u, v, θ) (ang (u, v, θ) e₁) (ang (u, v, θ) e₁) = 1 ∧
      S.g (u, v, θ) (ang (u, v, θ) e₂) (ang (u, v, θ) e₂) = 1 ∧
      S.g (u, v, θ) (ang (u, v, θ) e₁) (ang (u, v, θ) e₂) = 0 := by
  unfold Spacetime.IsInducedOrthonormalPair
  rw [mfderiv_sphereAt, mfderiv_sphereAt]
  rfl

/-- The expansion of a normal extension of `c • L` is `c` times the expansion along `L`. -/
private lemma tr_expansionOnPair (u v : ℝ) (θ : S2)
    (L : Π q : Cyl, TangentSpace IC q)
    (hL : ContMDiff IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
      (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (L q)))
    (hLn : ∀ p w, S.g p (L p) (ang p w) = 0) (c : ℝ) (K : Π q : Cyl, TangentSpace IC q)
    (hK : S.IsNormalExtension (𝓡 2) (sphereAt u v) θ (c • L (u, v, θ)) K)
    (e₁ e₂ : TangentSpace (𝓡 2) θ)
    (he : S.IsInducedOrthonormalPair (𝓡 2) (sphereAt u v) θ e₁ e₂) :
    S.expansionOnPair (𝓡 2) (sphereAt u v) θ K e₁ e₂ = c * expansion S L (u, v, θ) := by
  obtain ⟨h₁, h₂, h₁₂⟩ := (tr_pair_iff u v θ e₁ e₂).mp he
  obtain ⟨hKp, hKd, hKn⟩ := hK
  have hform (w w' : TangentSpace (𝓡 2) θ) :
      S.g (u, v, θ) (S.connection K (u, v, θ) (ang (u, v, θ) w)) (ang (u, v, θ) w') =
        c * S.g (u, v, θ) (S.connection L (u, v, θ) (ang (u, v, θ) w)) (ang (u, v, θ) w') := by
    rw [tr_connection_normal u v θ K hKd hKn,
      tr_connection_normal u v θ L (hL.mdifferentiable (by simp) _)
        (Eventually.of_forall fun θ' ↦ (tr_isNormalAt_iff u v θ' _).mpr fun w ↦ hLn _ w)]
    have hKp' : K (u, v, θ) = c • L (u, v, θ) := hKp
    rw [hKp', map_smul, smul_apply, smul_eq_mul, mul_neg]
  unfold Spacetime.expansionOnPair
  rw [mfderiv_sphereAt, mfderiv_sphereAt, tr_expansion_eq L (u, v, θ) e₁ e₂ h₁ h₂ h₁₂, mul_add]
  exact congrArg₂ (· + ·) (hform e₁ e₁) (hform e₂ e₂)

private lemma tr_normalExtension (u v : ℝ) (θ : S2) (L : Π q : Cyl, TangentSpace IC q)
    (hL : ContMDiff IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
      (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (L q)))
    (hLn : ∀ p w, S.g p (L p) (ang p w) = 0) (c : ℝ) :
    S.IsNormalExtension (𝓡 2) (sphereAt u v) θ (c • L (u, v, θ)) (c • L) := by
  refine ⟨rfl, ?_, Eventually.of_forall fun θ' ↦ (tr_isNormalAt_iff u v θ' _).mpr fun w ↦ ?_⟩
  · exact (hL.const_smul_section (a := c)).mdifferentiable (by simp) _
  · have h : (c • L) (sphereAt u v θ') = c • L (u, v, θ') := rfl
    rw [h, map_smul, smul_apply, hLn, smul_zero]

private lemma tr_isSpacelikeImmersion (N : DoubleNull S) (u v : ℝ) :
    S.IsSpacelikeImmersion (𝓡 2) (sphereAt u v) := by
  refine ⟨contMDiff_sphereAt u v, fun θ w w' h ↦ ?_, fun θ w hw ↦ ?_⟩
  · rw [mfderiv_sphereAt, mfderiv_sphereAt] at h
    exact tr_ang_injective (u, v, θ) h
  · rw [mfderiv_sphereAt]
    exact N.spacelike (u, v, θ) w hw

private lemma tr_isFutureTrappedAt_iff (N : DoubleNull S) (u v : ℝ) (θ : S2) :
    S.IsFutureTrappedAt (𝓡 2) (sphereAt u v) θ ↔
      expansion S dv (u, v, θ) < 0 ∧ expansion S (duShift N.b) (u, v, θ) < 0 := by
  constructor
  · rintro ⟨-, -, hall⟩
    have key (L : Π q : Cyl, TangentSpace IC q)
        (hL : ContMDiff IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
          (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (L q)))
        (hLn : ∀ p w, S.g p (L p) (ang p w) = 0) (hLf : ∀ p, S.IsFutureNull p (L p)) :
        expansion S L (u, v, θ) < 0 := by
      obtain ⟨-, ⟨e₁, e₂, he⟩, hneg⟩ := hall (L (u, v, θ)) (hLf _)
        ((tr_isNormalAt_iff u v θ _).mpr fun w ↦ hLn _ w)
      have hext := tr_normalExtension u v θ L hL hLn 1
      have h1 := tr_expansionOnPair u v θ L hL hLn 1 _ hext e₁ e₂ he
      rw [one_smul] at hext
      have h2 := hneg _ hext e₁ e₂ he
      rw [h1, one_mul] at h2
      exact h2
    exact ⟨key dv contMDiff_dv N.out_normal N.out_future_null,
      key (duShift N.b) N.shift_smooth N.in_normal N.in_future_null⟩
  · rintro ⟨hout, hin⟩
    refine ⟨by simp, ⟨dv (u, v, θ), N.out_future_null _,
      (tr_isNormalAt_iff u v θ _).mpr fun w ↦ N.out_normal _ w⟩, fun k hk hkn ↦ ?_⟩
    obtain ⟨e₁, e₂, he⟩ := tr_exists_pair N (u, v, θ)
    have key (L : Π q : Cyl, TangentSpace IC q)
        (hL : ContMDiff IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
          (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (L q)))
        (hLn : ∀ p w, S.g p (L p) (ang p w) = 0) (hneg : expansion S L (u, v, θ) < 0)
        (c : ℝ) (hc : 0 < c) (hkc : k = c • L (u, v, θ)) :
        (∃ K, S.IsNormalExtension (𝓡 2) (sphereAt u v) θ k K) ∧
        ∀ K, S.IsNormalExtension (𝓡 2) (sphereAt u v) θ k K → ∀ e₁ e₂ : TangentSpace (𝓡 2) θ,
          S.IsInducedOrthonormalPair (𝓡 2) (sphereAt u v) θ e₁ e₂ →
            S.expansionOnPair (𝓡 2) (sphereAt u v) θ K e₁ e₂ < 0 := by
      subst hkc
      refine ⟨⟨_, tr_normalExtension u v θ L hL hLn c⟩, fun K hK e₁ e₂ he ↦ ?_⟩
      rw [tr_expansionOnPair u v θ L hL hLn c K hK e₁ e₂ he]
      exact mul_neg_of_pos_of_neg hc hneg
    obtain ⟨c, hc, h | h⟩ := tr_null_normal N (u, v, θ) k hk ((tr_isNormalAt_iff u v θ k).mp hkn)
    · obtain ⟨h1, h2⟩ := key dv contMDiff_dv N.out_normal hout c hc h
      exact ⟨h1, ⟨e₁, e₂, (tr_pair_iff u v θ e₁ e₂).mpr he⟩, h2⟩
    · obtain ⟨h1, h2⟩ := key (duShift N.b) N.shift_smooth N.in_normal hin c hc h
      exact ⟨h1, ⟨e₁, e₂, (tr_pair_iff u v θ e₁ e₂).mpr he⟩, h2⟩

theorem isClosedTrappedSurface_sphereAt_iff (N : DoubleNull S) (u v : ℝ) :
    S.IsClosedTrappedSurface (𝓡 2) (sphereAt u v) ↔
      ∀ θ : S2, expansion S dv (u, v, θ) < 0 ∧ expansion S (duShift N.b) (u, v, θ) < 0 := by
  constructor
  · rintro ⟨-, -, -, -, -, -, h⟩ θ
    exact (tr_isFutureTrappedAt_iff N u v θ).mp (h θ)
  · intro h
    exact ⟨by simp, inferInstance, inferInstance, ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩,
      tr_isSpacelikeImmersion N u v, isEmbedding_sphereAt u v,
      fun θ ↦ (tr_isFutureTrappedAt_iff N u v θ).mpr (h θ)⟩

end ShortPulse
