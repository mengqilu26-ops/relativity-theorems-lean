import Smarr.ManifoldDefs
import Smarr.ManifoldAlgebra
/-!
# The Komar form of a manifold in an arbitrary chart

`OrientedSpacetime.komar` is defined in the preferred chart at each point.  Here we show that it
has the same coordinate expression in every chart of the atlas (`komar_eq`).
-/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff Manifold
noncomputable section
namespace Smarr.Mfd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R4 M]

/-- The derivative of a chart, as an endomorphism of `ℝ⁴`. -/
def dch (e : OpenPartialHomeomorph M R4) (p : M) : R4 →L[ℝ] R4 := mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, R4) e p
/-- The derivative of an inverse chart, as an endomorphism of `ℝ⁴`. -/
def dchs (e : OpenPartialHomeomorph M R4) (y : R4) : R4 →L[ℝ] R4 :=
  mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, R4) e.symm y
/-- `g` at `p`, as a bilinear form on `ℝ⁴`. -/
def gAt (g : BilinField M) (p : M) : R4 →L[ℝ] R4 →L[ℝ] ℝ := g p
/-- `ξ` at `p`, as a vector of `ℝ⁴`. -/
def fAt (ξ : VField M) (p : M) : R4 := ξ p
/-- `ε` at `p`, as an alternating form on `ℝ⁴`. -/
def volAt (S : OrientedSpacetime M) (p : M) : R4 [⋀^Fin 4]→L[ℝ] ℝ := S.vol p
/-- The component of the volume form in the chart `e`. -/
def volIn (S : OrientedSpacetime M) (e : OpenPartialHomeomorph M R4) (y : R4) : ℝ :=
  S.vol (e.symm y) (frame e y)

lemma metricIn_apply (g : BilinField M) (e : OpenPartialHomeomorph M R4) (y : R4) (i j : Fin 4) :
    metricIn g e y i j
      = gAt g (e.symm y) (dchs e y (Pi.single i 1)) (dchs e y (Pi.single j 1)) := rfl

lemma fieldIn_apply (ξ : VField M) (e : OpenPartialHomeomorph M R4) (y : R4) :
    fieldIn ξ e y = dch e (e.symm y) (fAt ξ (e.symm y)) := rfl

lemma volIn_apply (S : OrientedSpacetime M) (e : OpenPartialHomeomorph M R4) (y : R4) :
    volIn S e y = volAt S (e.symm y) (fun i => dchs e y (Pi.single i 1)) := rfl

lemma vec_eq_sum (v : R4) : v = ∑ b, v b • (Pi.single b (1:ℝ) : R4) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

lemma bilin_eq_sum (B : R4 →L[ℝ] R4 →L[ℝ] ℝ) (u v : R4) :
    B u v = ∑ b, ∑ a, u a * B (Pi.single a 1) (Pi.single b 1) * v b := by
  conv_lhs => rw [vec_eq_sum u, vec_eq_sum v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- An alternating four-form on `ℝ⁴` is a multiple of the determinant. -/
lemma alt4_eq (f : R4 [⋀^Fin 4]→L[ℝ] ℝ) (v : Fin 4 → R4) :
    f v = f (fun i => Pi.single i 1) * (Matrix.of v).det := by
  have h := AlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin 4)) f.toAlternatingMap
  have h2 := congrArg (fun a => a v) h
  simp only [_root_.smul_apply, Pi.basisFun_det, smul_eq_mul] at h2
  have h3 : (⇑(Pi.basisFun ℝ (Fin 4)) : Fin 4 → R4) = fun i => Pi.single i 1 := by
    ext i : 1; simp
  rw [h3] at h2
  exact h2

section Charts
variable [IsManifold 𝓘(ℝ, R4) ∞ M]

lemma isManifold_one : IsManifold 𝓘(ℝ, R4) 1 M := IsManifold.of_le (n := ∞) (by norm_num)

lemma dchs_dch {e : OpenPartialHomeomorph M R4} (he : e ∈ atlas R4 M) {p : M} (hp : p ∈ e.source)
    (v : R4) : dchs e (e p) (dch e p v) = v := by
  have := isManifold_one (M := M)
  exact congrArg (fun L => L v)
    ((mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, R4)) he).symm_comp_deriv hp)

lemma dch_dchs {e : OpenPartialHomeomorph M R4} (he : e ∈ atlas R4 M) {y : R4} (hy : y ∈ e.target)
    (v : R4) : dch e (e.symm y) (dchs e y v) = v := by
  have := isManifold_one (M := M)
  exact congrArg (fun L => L v)
    ((mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, R4)) he).comp_symm_deriv hy)

lemma dch_chartAt (p : M) (v : R4) : dch (chartAt R4 p) p v = v := by
  have := isManifold_one (M := M)
  have h := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, R4)) (mem_chart_source R4 p)
  have h2 := tangentCoordChange_self (I := 𝓘(ℝ, R4)) (x := p) (z := p) (v := v)
    (mem_extChartAt_source p)
  exact (congrArg (fun L => L v) h).trans h2

lemma dchs_chartAt (p : M) (v : R4) : dchs (chartAt R4 p) (chartAt R4 p p) v = v := by
  have h := dchs_dch (chart_mem_atlas R4 p) (mem_chart_source R4 p) v
  rwa [dch_chartAt] at h

/-- Transition maps are smooth. -/
lemma contDiffAt_transition {e e' : OpenPartialHomeomorph M R4} (he : e ∈ atlas R4 M)
    (he' : e' ∈ atlas R4 M) {y : R4} (hy : y ∈ e'.target) (hy2 : e'.symm y ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ e'.symm) y := by
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, R4)) (n := ∞)
    (IsManifold.subset_maximalAtlas he') hy
  have h2 := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, R4)) (n := ∞)
    (IsManifold.subset_maximalAtlas he) hy2
  exact (h2.comp y h1).contDiffAt

lemma fderiv_transition {e e' : OpenPartialHomeomorph M R4} (he : e ∈ atlas R4 M)
    (he' : e' ∈ atlas R4 M) {y : R4} (hy : y ∈ e'.target) (hy2 : e'.symm y ∈ e.source) :
    fderiv ℝ (e ∘ e'.symm) y = (dch e (e'.symm y)).comp (dchs e' y) := by
  have := isManifold_one (M := M)
  have h1 := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, R4)) he' hy
  have h2 := mdifferentiableAt_atlas (I := 𝓘(ℝ, R4)) he hy2
  have h3 := mfderiv_comp y h2 h1
  rw [mfderiv_eq_fderiv] at h3
  exact h3

lemma flat_eq (g : BilinField M) (ξ : VField M) {e : OpenPartialHomeomorph M R4}
    (he : e ∈ atlas R4 M) {y : R4} (hy : y ∈ e.target) (i : Fin 4) :
    flat (metricIn g e) (fieldIn ξ e) i y
      = gAt g (e.symm y) (dchs e y (Pi.single i 1)) (fAt ξ (e.symm y)) := by
  have h : fAt ξ (e.symm y) = dchs e y (fieldIn ξ e y) := by
    have := dchs_dch he (e.map_target hy) (fAt ξ (e.symm y))
    rw [e.right_inv hy] at this
    exact this.symm
  rw [h, vec_eq_sum (fieldIn ξ e y)]
  simp only [flat, metricIn_apply, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm]

/-- `ξ♭` transforms as a one-form. -/
lemma flat_transition (g : BilinField M) (ξ : VField M) {e e' : OpenPartialHomeomorph M R4}
    (he : e ∈ atlas R4 M) (he' : e' ∈ atlas R4 M) {y : R4} (hy : y ∈ e'.target)
    (hy2 : e'.symm y ∈ e.source) (j : Fin 4) :
    flat (metricIn g e') (fieldIn ξ e') j y
      = ∑ a, fderiv ℝ (e ∘ e'.symm) y (Pi.single j 1) a
        * flat (metricIn g e) (fieldIn ξ e) a ((e ∘ e'.symm) y) := by
  rw [flat_eq g ξ he' hy, fderiv_transition he he' hy hy2]
  have h1 : ∀ a, flat (metricIn g e) (fieldIn ξ e) a ((e ∘ e'.symm) y)
      = gAt g (e'.symm y) (dchs e (e (e'.symm y)) (Pi.single a 1)) (fAt ξ (e'.symm y)) := by
    intro a
    rw [Function.comp_apply, flat_eq g ξ he (e.map_source hy2), e.left_inv hy2]
  simp only [h1]
  conv_lhs =>
    rw [← dchs_dch he hy2 (dchs e' y (Pi.single j 1)),
      vec_eq_sum (dch e (e'.symm y) (dchs e' y (Pi.single j 1)))]
  simp [map_sum, _root_.sum_apply]

/-- The Jacobian matrix of `e` at `p`, for the preferred chart at `p`. -/
def jac (e : OpenPartialHomeomorph M R4) (p : M) : Mat4 := LinearMap.toMatrix' (dch e p).toLinearMap

omit [IsManifold 𝓘(ℝ, R4) ∞ M] in
lemma jac_mulVec (e : OpenPartialHomeomorph M R4) (p : M) (u : R4) : jac e p *ᵥ u = dch e p u := by
  simp [jac, LinearMap.toMatrix'_mulVec]

omit [IsManifold 𝓘(ℝ, R4) ∞ M] in
lemma jac_apply (e : OpenPartialHomeomorph M R4) (p : M) (i j : Fin 4) :
    jac e p i j = dch e p (Pi.single j 1) i := by
  simp [jac, LinearMap.toMatrix'_apply]

lemma jac_det_ne_zero {e : OpenPartialHomeomorph M R4} (he : e ∈ atlas R4 M) {p : M}
    (hp : p ∈ e.source) : (jac e p).det ≠ 0 := by
  have h : LinearMap.toMatrix' (dchs e (e p)).toLinearMap * jac e p = 1 := by
    rw [jac, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    exact LinearMap.ext fun v => dchs_dch he hp v
  intro h0
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
  exact zero_ne_one this

omit [IsManifold 𝓘(ℝ, R4) ∞ M] in
lemma smooth_flat {S : OrientedSpacetime M} {ξ : VField M} (hξ : OrientedSpacetime.IsSmoothField ξ)
    {e : OpenPartialHomeomorph M R4} (he : e ∈ atlas R4 M) (a : Fin 4) :
    ContDiffOn ℝ ∞ (flat (metricIn S.g e) (fieldIn ξ e) a) e.target := by
  unfold flat
  exact ContDiffOn.sum fun b _ => (S.smooth_g e he a b).mul (hξ e he b)

/-- **Naturality.** The Komar form has the same coordinate expression in every chart. -/
theorem komar_eq (S : OrientedSpacetime M) {ξ : VField M} (hξ : OrientedSpacetime.IsSmoothField ξ)
    {e : OpenPartialHomeomorph M R4} (he : e ∈ atlas R4 M) {p : M} (hp : p ∈ e.source)
    (u v : R4) :
    S.komar ξ p u v = hodge2 (volIn S e (e p)) (metricIn S.g e (e p))
      (dFlat (metricIn S.g e) (fieldIn ξ e) (e p)) (dch e p u) (dch e p v) := by
  set e' := chartAt R4 p with he'
  have hea : e' ∈ atlas R4 M := chart_mem_atlas R4 p
  have hps : p ∈ e'.source := mem_chart_source R4 p
  have hy : e' p ∈ e'.target := e'.map_source hps
  have hsy : e'.symm (e' p) = p := e'.left_inv hps
  have hD : fderiv ℝ (e ∘ e'.symm) (e' p) = dch e p := by
    rw [fderiv_transition he hea hy (by rwa [hsy]), hsy]
    ext1 v
    exact congrArg (dch e p) (dchs_chartAt p v)
  have hF : dFlat (metricIn S.g e') (fieldIn ξ e') (e' p)
      = (jac e p)ᵀ * dFlat (metricIn S.g e) (fieldIn ξ e) (e p) * jac e p := by
    have := dFlat_pullback (metricIn S.g e) (metricIn S.g e') (fieldIn ξ e) (fieldIn ξ e')
      (e ∘ e'.symm) (e' p) ((contDiffAt_transition he hea hy (by rwa [hsy])).of_le (by norm_num))
      (fun a => ?_) (fun j => ?_)
    · rw [this, hD, Function.comp_apply, hsy]; rfl
    · rw [Function.comp_apply, hsy]
      exact ((smooth_flat hξ he a).contDiffAt (e.open_target.mem_nhds (e.map_source hp))
        ).differentiableAt (by norm_num)
    · have h1 : e'.target ∩ e'.symm ⁻¹' e.source ∈ 𝓝 (e' p) :=
        (e'.symm.isOpen_inter_preimage e.open_source).mem_nhds ⟨hy, by
          rw [Set.mem_preimage, hsy]; exact hp⟩
      filter_upwards [h1] with y' hy'
      exact flat_transition S.g ξ he hea hy'.1 hy'.2 j
  have hG : (Matrix.of fun i j => gAt S.g p (Pi.single i 1 : R4) (Pi.single j 1 : R4))
      = (jac e p)ᵀ * metricIn S.g e (e p) * jac e p := by
    ext i j
    have h1 := bilin_eq_sum (((gAt S.g p).bilinearComp (dchs e (e p)) (dchs e (e p))))
      (dch e p (Pi.single i 1)) (dch e p (Pi.single j 1))
    simp only [ContinuousLinearMap.bilinearComp_apply, dchs_dch he hp] at h1
    rw [Matrix.of_apply, h1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, jac_apply, metricIn_apply, e.left_inv hp,
      Finset.sum_mul]
  have hw : volAt S p (fun i => (Pi.single i 1 : R4)) = volIn S e (e p) * (jac e p).det := by
    have h1 := alt4_eq ((volAt S p).compContinuousLinearMap (dchs e (e p)))
      (fun i => dch e p (Pi.single i 1))
    have h2 : (Matrix.of fun i => dch e p (Pi.single i 1)) = (jac e p)ᵀ := by
      ext i j; simp [jac_apply]
    rw [h2, Matrix.det_transpose] at h1
    rw [volIn_apply, e.left_inv hp]
    refine Eq.trans ?_ h1
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext1 i
    exact (dchs_dch he hp _).symm
  have key := hodge2_pullback (volIn S e (e p)) (metricIn S.g e (e p))
    (dFlat (metricIn S.g e) (fieldIn ξ e) (e p)) (jac e p) (jac_det_ne_zero he hp) u v
  rw [← hw, ← hG, ← hF, jac_mulVec, jac_mulVec] at key
  exact key

end Charts

section Metric
variable (S : OrientedSpacetime M)

lemma exists_frame (p : M) : ∃ f : Fin 4 → R4,
    ∀ i j, gAt S.g p (f i) (f j) = Matrix.diagonal ![-1, 1, 1, 1] i j := S.lorentzian p

/-- `g` is symmetric. -/
lemma gAt_symm (p : M) (u v : R4) : gAt S.g p u v = gAt S.g p v u := by
  obtain ⟨f, hf⟩ := exists_frame S p
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h1 := congrArg (fun v => gAt S.g p v (f j)) hc
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, hf, map_zero,
      _root_.zero_apply, Matrix.diagonal_apply, smul_eq_mul] at h1
    fin_cases j <;> simpa using h1
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb : ∀ i, b i = f i := fun i => by simp [b]
  rw [← b.sum_repr u, ← b.sum_repr v]
  generalize b.repr u = u'
  generalize b.repr v = v'
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, hb, hf,
      Matrix.diagonal_apply, smul_eq_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma volAt_std_ne_zero (p : M) : volAt S p (fun i => Pi.single i 1) ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_frame S p
  have h1 : volAt S p f ^ 2 = -(Matrix.of fun i j => gAt S.g p (f i) (f j)).det := S.vol_sq p f
  have h2 : (Matrix.of fun i j => gAt S.g p (f i) (f j)) = Matrix.diagonal ![-1, 1, 1, 1] := by
    ext i j; exact hf i j
  rw [h2, Matrix.det_diagonal, alt4_eq] at h1
  intro h0
  rw [h0] at h1
  simp [Fin.prod_univ_four] at h1

lemma volIn_ne_zero [IsManifold 𝓘(ℝ, R4) ∞ M] {e : OpenPartialHomeomorph M R4}
    (he : e ∈ atlas R4 M) {y : R4} (hy : y ∈ e.target) : volIn S e y ≠ 0 := by
  have h1 := alt4_eq ((volAt S (e.symm y)).compContinuousLinearMap (dchs e y))
      (fun i => dch e (e.symm y) (Pi.single i 1))
  have h2 : (volAt S (e.symm y)).compContinuousLinearMap (dchs e y)
      (fun i => dch e (e.symm y) (Pi.single i 1)) = volAt S (e.symm y) fun i => Pi.single i 1 := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext1 i
    have := dchs_dch he (e.map_target hy) (Pi.single i 1)
    rwa [e.right_inv hy] at this
  intro h0
  have h3 : (volAt S (e.symm y)).compContinuousLinearMap (dchs e y) (fun i => Pi.single i 1) = 0 :=
    h0
  rw [h2, h3, zero_mul] at h1
  exact volAt_std_ne_zero S _ h1

lemma metricIn_symm (e : OpenPartialHomeomorph M R4) (y : R4) : (metricIn S.g e y).IsSymm := by
  ext i j
  exact gAt_symm S _ _ _

lemma volIn_sq (e : OpenPartialHomeomorph M R4) (y : R4) :
    volIn S e y ^ 2 = -(metricIn S.g e y).det := S.vol_sq _ _

end Metric

end Smarr.Mfd
