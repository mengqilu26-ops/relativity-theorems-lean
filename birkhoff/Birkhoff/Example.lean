import Birkhoff.Main
/-! # The hypotheses of Birkhoff's theorem are satisfiable: Minkowski space

`E4` with coordinates `(t, x₁, x₂, x₃)`, the metric `-dt² + dx₁² + dx₂² + dx₃²` and the rotations of
`(x₁, x₂, x₃)`. -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff.MinkowskiExample
set_option synthInstance.maxHeartbeats 200000

/-- The matrix of a rotation acting on `(t, x)`. -/
def act (A : SO3) : E4 →L[ℝ] E4 :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j : Fin 4 ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ A.1 i' j') j) i)

theorem act_zero (A : SO3) (x : E4) : act A x 0 = x 0 := by
  simp [act, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem act_succ (A : SO3) (x : E4) (i : Fin 3) : act A x i.succ = ∑ j, A.1 i j * x j.succ := by
  simp [act, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The rotation action on `E4`. -/
instance : MulAction SO3 E4 where
  smul A x := act A x
  one_smul x := by
    change act 1 x = x
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [act_zero]
    · rw [act_succ]; simp [Matrix.one_apply]
  mul_smul A B x := by
    change act (A * B) x = act A (act B x)
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [act_zero]
    · simp only [act_succ, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]

theorem smul_def (A : SO3) (x : E4) : A • x = act A x := rfl

/-- The Minkowski form `-dt² + dx₁² + dx₂² + dx₃²`. -/
def η : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  let π : Fin 4 → (E4 →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  let c : Fin 4 → ℝ := Fin.cons (-1) fun _ ↦ 1
  ∑ i, c i • (π i).smulRight (π i)

theorem η_apply (u v : E4) : η u v = -(u 0 * v 0) + ∑ i : Fin 3, u i.succ * v i.succ := by
  simp [η, Fin.sum_univ_succ]

theorem η_lorentz : IsLorentzForm η where
  symm u v := by simp only [η_apply, mul_comm]
  exists_timelike := by
    refine ⟨EuclideanSpace.single 0 1, ?_, fun w hw hw0 ↦ ?_⟩
    · simp [η_apply]
    · have h0 : w 0 = 0 := by simpa [η_apply] using hw
      rw [η_apply, h0]
      have : 0 ≤ ∑ i : Fin 3, w i.succ * w i.succ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      rcases this.lt_or_eq with h | h
      · simpa using h
      · exfalso; apply hw0
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 h.symm
        ext i
        refine Fin.cases ?_ (fun i ↦ ?_) i
        · simpa using h0
        · simpa using h2 i (Finset.mem_univ _)

theorem η_pos {w : E4} (h0 : w 0 = 0) (hw : w ≠ 0) : 0 < η w w := by
  refine IsLorentzForm.pos_of_orthogonal η_lorentz (v := EuclideanSpace.single 0 1) ?_ ?_ hw
  · simp [η_apply]
  · simp [η_apply, h0]

/-- The Minkowski form as a bilinear form on each tangent space of `E4`. -/
def minkVal (x : E4) : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ := η

/-- The Minkowski metric on `E4`. -/
def mink : LorentzMetric E4 where
  val := minkVal
  isLorentzForm _ := η_lorentz
  contMDiff := by
    intro x
    rw [Bundle.contMDiffAt_section]
    convert! contMDiffAt_const (c := η)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, minkVal]
    rfl

theorem mink_pullback (p : E4) : mink.pullback (extChartAt (𝓡 4) p).symm = fun _ ↦ η := by
  funext y
  ext u v
  simp only [LorentzMetric.pullback_apply, mink, extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
  have : mfderiv 𝓘(ℝ, E4) (𝓡 4) (id : E4 → E4) y = ContinuousLinearMap.id ℝ E4 := mfderiv_id
  rw [this]
  rfl

theorem christoffel_const (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) (x u : E4) :
    christoffel (fun _ ↦ B) x u = 0 := by
  ext1 v
  have : koszul (fun _ ↦ B) x u v = 0 := by
    ext w; rw [koszul_apply]; simp
  rw [christoffel_apply, this, map_zero]; rfl

theorem ricci_const (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) (x v w : E4) : ricci (fun _ ↦ B) x v w = 0 := by
  have : curvature (fun _ ↦ B) x v w = 0 := by
    unfold curvature; simp [christoffel_const]
  unfold ricci
  rw [this]; simp

theorem mink_isVacuum : mink.IsVacuum := by
  intro p u v
  unfold LorentzMetric.ricciTensor
  rw [mink_pullback]
  exact ricci_const _ _ _ _

theorem mfderiv_act (A : SO3) (p : E4) :
    mfderiv (𝓡 4) (𝓡 4) (fun q : E4 ↦ A • q) p = act A := by
  rw [mfderiv_eq_fderiv]
  exact (act A).fderiv

theorem sum_rot (A : SO3) (a b : Fin 3 → ℝ) :
    ∑ i, (∑ j, A.1 i j * a j) * (∑ j, A.1 i j * b j) = ∑ i, a i * b i := by
  have h := inner_rot A (WithLp.toLp 2 a) (WithLp.toLp 2 b)
  simp only [rot, Matrix.toEuclideanCLM_toLp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct] at h
  simpa only [mul_comm] using h

theorem η_act (A : SO3) (u v : E4) : η (act A u) (act A v) = η u v := by
  simp only [η_apply, act_zero, act_succ]
  rw [sum_rot A (fun j ↦ u j.succ) (fun j ↦ v j.succ)]

/-- The spatial part of a point. -/
def space (p : E4) : E3 := WithLp.toLp 2 fun j ↦ p j.succ

/-- The point with given time coordinate and spatial part. -/
def mkPt (t : ℝ) (y : E3) : E4 := WithLp.toLp 2 (Fin.cons t fun j ↦ y j)

theorem act_mkPt (A : SO3) (t : ℝ) (y : E3) : act A (mkPt t y) = mkPt t (rot A y) := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · rw [act_zero]; simp [mkPt]
  · rw [act_succ]; simp [mkPt, rot, Matrix.mulVec, dotProduct]

theorem mkPt_space (p : E4) : mkPt (p 0) (space p) = p := by
  ext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [mkPt, space]

theorem mkPt_injective {t : ℝ} {y y' : E3} (h : mkPt t y = mkPt t y') : y = y' := by
  ext i
  have := congrArg (fun z : E4 ↦ z i.succ) h
  simpa [mkPt] using this

/-- `generator` seen in `E4`. -/
def genE (i : Fin 3) (p : E4) : E4 := generator i p

theorem genE_zero (i : Fin 3) (p : E4) : genE i p 0 = 0 := by
  have hd : DifferentiableAt ℝ (fun s : ℝ ↦ (axisRotation i s • p : E4)) 0 := by
    rw [differentiableAt_euclidean]
    intro k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp only [smul_def, act_zero]; fun_prop
    · simp only [smul_def, act_succ]
      refine DifferentiableAt.fun_sum fun j _ ↦ DifferentiableAt.mul_const ?_ _
      fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [axisRotation, axisMatrix]
  have h1 : genE i p = fderiv ℝ (fun s : ℝ ↦ (axisRotation i s • p : E4)) 0 1 := by
    unfold genE generator
    rw [mfderiv_eq_fderiv]
    rfl
  have h2 := ((EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ).hasFDerivAt.comp (0 : ℝ) hd.hasFDerivAt).fderiv
  have h3 : ((EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ) ∘ fun s : ℝ ↦ (axisRotation i s • p : E4)) =
      fun _ ↦ p 0 := by
    funext s; simp [smul_def, act_zero]
  rw [h3] at h2
  have h4 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h2
  rw [h1]
  simpa using h4.symm

theorem mink_isSphericallySymmetric : mink.IsSphericallySymmetric where
  smooth_action A hA := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    apply ContDiff.contMDiff
    rw [contDiff_euclidean]
    intro k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp only [smul_def, act_zero]; fun_prop
    · simp only [smul_def, act_succ]
      refine ContDiff.sum fun j _ ↦ ?_
      exact ((hA k j).comp contDiff_fst).mul (by fun_prop)
  isometry A p u v := by
    rw [mfderiv_act]
    exact η_act A u v
  orbit p := by
    by_cases hp : space p = 0
    · left
      intro A
      have h := mkPt_space p
      rw [← h, smul_def, act_mkPt, hp, map_zero]
    · right
      refine ⟨fun n ↦ mkPt (p 0) (‖space p‖ • (n : E3)), fun n n' h ↦ ?_, fun A n n' h ↦ ?_, ?_⟩
      · have := mkPt_injective h
        exact Subtype.ext (smul_right_injective _ (norm_ne_zero_iff.2 hp) this)
      · change mkPt _ (_ • (n' : E3)) = _
        rw [smul_def, act_mkPt, map_smul, h]
      · refine ⟨⟨‖space p‖⁻¹ • space p, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hp)]
        · simp only [smul_smul]
          rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 hp), one_smul, mkPt_space]
  spacelike p c hc := by
    refine η_pos ?_ hc
    have : (∑ i, c i • genE i p) 0 = ∑ i, c i * genE i p 0 := by
      simp [Fin.sum_univ_succ]
    exact this.trans (by simp [genE_zero])

/-- **The hypotheses of `birkhoff` are satisfiable**, with a non-empty set `{r > 0, dr ≠ 0}`. -/
theorem hypotheses_satisfiable :
    mink.IsSphericallySymmetric ∧ mink.IsVacuum ∧ mink.regularSet.Nonempty := by
  refine ⟨mink_isSphericallySymmetric, mink_isVacuum, ?_⟩
  have hp : 0 < mink.areaRadius (mkPt 0 (EuclideanSpace.single 0 1)) := by
    rw [mink_isSphericallySymmetric.areaRadius_pos_iff]
    intro h
    have h1 := h (axisRotation 2 Real.pi)
    rw [smul_def, act_mkPt] at h1
    have h2 := congrArg (fun y : E3 ↦ y 0) (mkPt_injective h1)
    simp [rot, axisRotation, axisMatrix, Matrix.mulVec, dotProduct] at h2
    norm_num at h2
  exact closure_nonempty_iff.1
    ⟨_, (birkhoff mink mink_isSphericallySymmetric mink_isVacuum).2.2.2.2.2.2 hp⟩

end Birkhoff.MinkowskiExample
