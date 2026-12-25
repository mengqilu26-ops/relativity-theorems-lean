import Birkhoff.Action
/-! # Reduction of a spherically symmetric metric to a warped product -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

namespace SliceAux

/-! ### Cross product -/

theorem cross_add_left (a b c : E3) : cross (a + b) c = cross a c + cross b c := by
  simp [cross]
theorem cross_smul_left (t : ℝ) (a c : E3) : cross (t • a) c = t • cross a c := by
  simp [cross]
theorem cross_add_right (a b c : E3) : cross a (b + c) = cross a b + cross a c := by
  simp [cross]
theorem cross_smul_right (t : ℝ) (a c : E3) : cross a (t • c) = t • cross a c := by
  simp [cross]
theorem cross_self (a : E3) : cross a a = 0 := by
  simp [cross]

/-- `X ↦ cross X e`. -/
def crossL (e : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ cross X e
      map_add' := fun a b ↦ cross_add_left a b e
      map_smul' := fun t a ↦ cross_smul_left t a e }

theorem crossL_apply (e X : E3) : crossL e X = cross X e := rfl

/-- `X ↦ cross e X`. -/
def crossR (e : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ cross e X
      map_add' := fun a b ↦ cross_add_right e a b
      map_smul' := fun t a ↦ cross_smul_right t e a }

theorem crossR_apply (e X : E3) : crossR e X = cross e X := rfl

theorem cross_0 (a b : E3) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
theorem cross_1 (a b : E3) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
theorem cross_2 (a b : E3) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl
theorem inner_E3 (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_cross_self_left (n y : E3) : ⟪cross n y, n⟫ = 0 := by
  rw [inner_E3, cross_0, cross_1, cross_2]; ring
theorem inner_cross_self_right (n y : E3) : ⟪cross y n, n⟫ = 0 := by
  rw [inner_E3, cross_0, cross_1, cross_2]; ring

/-- `cross (cross n y) n = y` for `y ⟂ n`, `|n| = 1`. -/
theorem cross_cross_self {n y : E3} (hn : ‖n‖ = 1) (h : ⟪n, y⟫ = 0) :
    cross (cross n y) n = y := by
  have h1 : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  rw [inner_E3] at h h1
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_0, cross_1, cross_2]
    linear_combination (y 0) * h1 - n 0 * h
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_0, cross_1, cross_2]
    linear_combination (y 1) * h1 - n 1 * h
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_0, cross_1, cross_2]
    linear_combination (y 2) * h1 - n 2 * h

theorem inner_self_one {n : E3} (hn : ‖n‖ = 1) : ⟪n, n⟫ = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, hn]; norm_num

/-! ### The aligning rotation -/

/-- Cayley parameter of the rotation taking `n` to `e`. -/
def align (e n : E3) : E3 := (1 + ⟪n, e⟫)⁻¹ • cross n e

theorem align_self (e : E3) : align e e = 0 := by simp [align, cross_self]

theorem contDiffAt_align (e : E3) {n : E3} (h : 1 + ⟪n, e⟫ ≠ 0) : ContDiffAt ℝ ∞ (align e) n := by
  unfold align
  have h1 : ContDiffAt ℝ ∞ (fun n : E3 ↦ (1 + ⟪n, e⟫)⁻¹) n :=
    ContDiffAt.inv (contDiffAt_const.add (contDiffAt_id.inner ℝ contDiffAt_const)) h
  exact h1.smul (crossL e).contDiff.contDiffAt

theorem cross_cross_left (v y : E3) : cross v (cross v y) = ⟪v, y⟫ • v - ⟪v, v⟫ • y := by
  ext i
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_0, cross_1, cross_2, inner_E3,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Derivative of the Cayley parametrisation at `0`. -/
theorem hasFDerivAt_cayley_apply (y : E3) :
    HasFDerivAt (fun v : E3 ↦ rot (cayley v) y) ((2 : ℝ) • crossL y) 0 := by
  have h0 : (fun v : E3 ↦ rot (cayley v) y) = fun v ↦
      y + (2 / (1 + ⟪v, v⟫)) • (crossL y v + (⟪v, y⟫ • v - ⟪v, v⟫ • y)) := by
    ext1 v
    rw [cayley_apply, cross_cross_left, real_inner_self_eq_norm_sq, crossL_apply]
  rw [h0]
  have hid : HasFDerivAt (fun v : E3 ↦ v) (ContinuousLinearMap.id ℝ E3) 0 := hasFDerivAt_id 0
  have h1 : HasFDerivAt (fun v : E3 ↦ ⟪v, y⟫) _ 0 := hid.inner ℝ (hasFDerivAt_const y 0)
  have h2 : HasFDerivAt (fun v : E3 ↦ (⟪v, v⟫ : ℝ)) _ 0 := hid.inner ℝ hid
  have h3 : DifferentiableAt ℝ (fun v : E3 ↦ 2 / (1 + ⟪v, v⟫)) 0 := by
    have h5 : DifferentiableAt ℝ (fun v : E3 ↦ 1 + ⟪v, v⟫) 0 := h2.differentiableAt.const_add 1
    simp only [div_eq_mul_inv]
    exact (h5.inv (by simp)).const_mul 2
  have h4 := (h3.hasFDerivAt.smul
    ((crossL y).hasFDerivAt.add ((h1.smul hid).sub (h2.smul (hasFDerivAt_const y 0))))).const_add y
  refine h4.congr_fderiv ?_
  ext X : 1
  simp

theorem hasFDerivAt_align {e : E3} (he : ‖e‖ = 1) :
    HasFDerivAt (align e) ((2⁻¹ : ℝ) • crossL e) e := by
  have hid : HasFDerivAt (fun v : E3 ↦ v) (ContinuousLinearMap.id ℝ E3) e := hasFDerivAt_id e
  have h1 : HasFDerivAt (fun v : E3 ↦ ⟪v, e⟫) _ e := hid.inner ℝ (hasFDerivAt_const e e)
  have h2 : 1 + ⟪e, e⟫ = (2 : ℝ) := by rw [inner_self_one he]; norm_num
  have h3 : DifferentiableAt ℝ (fun v : E3 ↦ (1 + ⟪v, e⟫)⁻¹) e := by
    have h5 : DifferentiableAt ℝ (fun v : E3 ↦ 1 + ⟪v, e⟫) e := h1.differentiableAt.const_add 1
    refine h5.inv ?_
    rw [h2]; norm_num
  have h4 := h3.hasFDerivAt.smul (crossL e).hasFDerivAt
  refine h4.congr_fderiv ?_
  ext X : 1
  simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, crossL_apply, cross_self, h2,
    smul_zero, add_zero]

section Action

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [MulAction SO3 M] {g : LorentzMetric M}

/-! ### Versions with values in the model spaces -/

/-- The differential of a rotation acting on `M`. -/
def dS (A : SO3) (q : M) : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) q
/-- The metric. -/
def gv (g : LorentzMetric M) (q : M) : E4 →L[ℝ] E4 →L[ℝ] ℝ := g.val q
/-- Infinitesimal rotations. -/
def gn (q : M) : E3 →L[ℝ] E4 := gen q
/-- The differential of an `ℝ³`-valued function. -/
def dN (N : M → E3) (q : M) : E4 →L[ℝ] E3 := mfderiv (𝓡 4) 𝓘(ℝ, E3) N q

theorem gv_smul (hs : g.IsSphericallySymmetric) (A : SO3) (q : M) (u v : E4) :
    gv g (A • q) (dS A q u) (dS A q v) = gv g q u v := hs.isometry A q u v

theorem gv_symm (g : LorentzMetric M) (q : M) (u v : E4) : gv g q u v = gv g q v u :=
  (g.isLorentzForm q).symm u v

theorem dS_gn (hs : g.IsSphericallySymmetric) (A : SO3) (q : M) (X : E3) :
    dS A q (gn q X) = gn (A • q) (rot A X) := hs.mfderiv_smul_gen A q X

/-! ### The slice map -/

/-- The slice map: rotate `q` so that its axis becomes `e`. -/
def slice (N : M → E3) (e : E3) (q : M) : M := cayley (align e (N q)) • q

/-- Its differential. -/
def dsl (N : M → E3) (e : E3) (q : M) : E4 →L[ℝ] E4 := mfderiv (𝓡 4) (𝓡 4) (slice N e) q

theorem rot_align {e n : E3} (hn : ‖n‖ = 1) (he : ‖e‖ = 1) (h : 1 + ⟪n, e⟫ ≠ 0) :
    rot (cayley (align e n)) n = e := cayley_align hn he h

theorem slice_smul {N : M → E3} {e : E3} (he : ‖e‖ = 1) {q : M} {A : SO3}
    (h1 : ‖N q‖ = 1) (h2 : 1 + ⟪N q, e⟫ ≠ 0) (h1' : ‖N (A • q)‖ = 1)
    (h2' : 1 + ⟪N (A • q), e⟫ ≠ 0) (hst : ∀ B : SO3, B • q = q ↔ rot B (N q) = N q)
    (hA : N (A • q) = rot A (N q)) : slice N e (A • q) = slice N e q := by
  unfold slice
  have h3 := rot_align h1 he h2
  have h4 := rot_align h1' he h2'
  set a := cayley (align e (N q))
  set a' := cayley (align e (N (A • q)))
  have h5 : (a⁻¹ * (a' * A)) • q = q := by
    rw [hst, rot_mul_apply, rot_mul_apply, ← hA, h4, ← h3, rot_inv_apply]
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h5
  exact h5

theorem slice_eq_self {N : M → E3} {e : E3} {q : M} (h : N q = e) : slice N e q = q := by
  rw [slice, h, align_self, cayley_zero, one_smul]

/-- The map `(v, q) ↦ cayley v • q`: its differential at `(0, q)`. -/
theorem mfderiv_action (hs : g.IsSphericallySymmetric) (q : M) (X : E3) (u : E4) :
    (mfderiv (𝓘(ℝ, E3).prod (𝓡 4)) (𝓡 4) (fun x : E3 × M ↦ cayley x.1 • x.2) ((0 : E3), q)
      ((X, u) : E3 × E4) : E4) = (2 : ℝ) • gn q X + u := by
  have hF : MDifferentiableAt (𝓘(ℝ, E3).prod (𝓡 4)) (𝓡 4)
      (fun x : E3 × M ↦ cayley x.1 • x.2) ((0 : E3), q) :=
    (hs.contMDiff_cayley ((0 : E3), q)).mdifferentiableAt (by simp)
  have h1 := mfderiv_prod_eq_add_apply (v := ((X, u) : E3 × E4)) hF
  refine h1.trans ?_
  have h2 := hs.mfderiv_cayley_smul q X
  have h3 : (fun z : M ↦ cayley (0 : E3) • z) = id := by
    ext1 z; rw [cayley_zero, one_smul]; rfl
  refine congrArg₂ (fun a b : E4 ↦ a + b) h2 ?_
  change mfderiv (𝓡 4) (𝓡 4) (fun z : M ↦ cayley (0 : E3) • z) q u = u
  rw [h3, mfderiv_id]
  rfl

theorem contMDiffAt_slice (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} {q : M}
    (hN : ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ N q) (h : 1 + ⟪N q, e⟫ ≠ 0) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (slice N e) q := by
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ (fun q ↦ align e (N q)) q :=
    (contDiffAt_align e h).contMDiffAt.comp q hN
  exact ContMDiffAt.comp (g := fun x : E3 × M ↦ cayley x.1 • x.2) (f := fun q ↦ (align e (N q), q))
    q (hs.contMDiff_cayley _) (h1.prodMk contMDiffAt_id)

theorem dsl_apply (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} (he : ‖e‖ = 1) {q : M}
    (hN : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E3) N q) (h : N q = e) (u : E4) :
    dsl N e q u = gn q (cross (dN N q u) e) + u := by
  have h0 : HasFDerivAt (align e) ((2⁻¹ : ℝ) • crossL e) (N q) := by
    rw [h]; exact hasFDerivAt_align he
  have h1 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E3) (fun q ↦ align e (N q)) q
      (((2⁻¹ : ℝ) • crossL e) ∘L (dN N q) : E4 →L[ℝ] E3) :=
    h0.hasMFDerivAt.comp q hN.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 4) (𝓘(ℝ, E3).prod (𝓡 4)) (fun q ↦ (align e (N q), q)) q
      ((((2⁻¹ : ℝ) • crossL e) ∘L (dN N q) : E4 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E4)) :=
    h1.prodMk (hasMFDerivAt_id q)
  have hF : MDifferentiableAt (𝓘(ℝ, E3).prod (𝓡 4)) (𝓡 4)
      (fun x : E3 × M ↦ cayley x.1 • x.2) (align e (N q), q) :=
    (hs.contMDiff_cayley _).mdifferentiableAt (by simp)
  have h3 := (HasMFDerivAt.comp (g := fun x : E3 × M ↦ cayley x.1 • x.2)
    (f := fun q ↦ (align e (N q), q)) q hF.hasMFDerivAt h2).mfderiv
  have h4 : align e (N q) = 0 := by rw [h, align_self]
  have h5 := mfderiv_action hs q (((2⁻¹ : ℝ) • crossL e) (dN N q u)) u
  rw [← h4] at h5
  have h6 : dsl N e q u = _ := DFunLike.congr_fun h3 u
  rw [h6]
  refine h5.trans ?_
  congr 1
  rw [← map_smul, _root_.smul_apply, smul_smul, crossL_apply]
  norm_num

/-- Equivariance of the axis field, infinitesimally. -/
theorem dN_gn (hs : g.IsSphericallySymmetric) {N : M → E3} {q : M}
    (hN : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E3) N q)
    (h : ∀ᶠ v in 𝓝 (0 : E3), N (cayley v • q) = rot (cayley v) (N q)) (X : E3) :
    dN N q (gn q X) = cross X (N q) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • q) 0 :=
    (ContMDiffAt.comp (g := fun x : E3 × M ↦ cayley x.1 • x.2) (f := fun v : E3 ↦ (v, q))
      0 (hs.contMDiff_cayley _) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have h0 : cayley (0 : E3) • q = q := by rw [cayley_zero, one_smul]
  have hN' : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E3) N (cayley (0 : E3) • q) (dN N q) := by
    have := hN.hasMFDerivAt
    rw [← h0] at this
    convert this using 1
    rw [h0]; rfl
  have h2 := (hN'.comp (0 : E3) h1.hasMFDerivAt).congr_of_eventuallyEq
    (f₁ := fun v : E3 ↦ rot (cayley v) (N q)) (h.mono fun v hv ↦ hv.symm)
  have h3 := hasMFDerivAt_unique h2 (hasFDerivAt_cayley_apply (N q)).hasMFDerivAt
  have h4 := DFunLike.congr_fun h3 X
  have h5 : (mfderiv 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • q) 0 X : E4) = (2 : ℝ) • gn q X :=
    hs.mfderiv_cayley_smul q X
  have h6 : dN N q ((2 : ℝ) • gn q X) = ((2 : ℝ) • crossL (N q)) X := by
    rw [← h5]; exact h4
  rw [map_smul, _root_.smul_apply] at h6
  exact smul_right_injective E3 (two_ne_zero (α := ℝ)) h6

theorem mdifferentiable_smul (hs : g.IsSphericallySymmetric) (A : SO3) (q : M) :
    MDifferentiableAt (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) q :=
  (hs.contMDiff_smul A q).mdifferentiableAt (by simp)

theorem dN_dS (hs : g.IsSphericallySymmetric) {N : M → E3} {A : SO3} {q : M}
    (hN : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E3) N q)
    (hN' : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E3) N (A • q))
    (h : ∀ᶠ q' in 𝓝 q, N (A • q') = rot A (N q')) (u : E4) :
    dN N (A • q) (dS A q u) = rot A (dN N q u) := by
  have h1 := (HasMFDerivAt.comp (g := N) (f := fun q : M ↦ A • q) q hN'.hasMFDerivAt
    (mdifferentiable_smul hs A q).hasMFDerivAt)
  have h2 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, E3) (fun q ↦ rot A (N q)) q ((rot A) ∘L (dN N q)) :=
    HasMFDerivAt.comp (g := rot A) q (rot A).hasFDerivAt.hasMFDerivAt hN.hasMFDerivAt
  have h3 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq (f₁ := fun q ↦ rot A (N q))
    (h.mono fun v hv ↦ hv.symm)) h2
  exact DFunLike.congr_fun h3 u

theorem dsl_dS (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} {A : SO3} {q : M}
    (hN' : MDifferentiableAt (𝓡 4) (𝓡 4) (slice N e) (A • q))
    (h : ∀ᶠ q' in 𝓝 q, slice N e (A • q') = slice N e q') (u : E4) :
    dsl N e (A • q) (dS A q u) = dsl N e q u := by
  have h1 := (HasMFDerivAt.comp (g := slice N e) (f := fun q : M ↦ A • q) q hN'.hasMFDerivAt
    (mdifferentiable_smul hs A q).hasMFDerivAt)
  have h3 := (h1.congr_of_eventuallyEq (f₁ := slice N e)
    (h.mono fun v hv ↦ hv.symm)).mfderiv
  exact (DFunLike.congr_fun h3 u).symm

/-- Everything we need to know about the axis field `N` at a point `q` near `p`. -/
structure Good (N : M → E3) (e : E3) (q : M) : Prop where
  norm : ∀ᶠ q' in 𝓝 q, ‖N q'‖ = 1
  stab : ∀ᶠ q' in 𝓝 q, ∀ A : SO3, A • q' = q' ↔ rot A (N q') = N q'
  ne : ∀ᶠ q' in 𝓝 q, 1 + ⟪N q', e⟫ ≠ 0
  smooth : ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ N q
  equiv : ∀ A : SO3, A • q = q → ∀ᶠ q' in 𝓝 q, N (A • q') = rot A (N q')
  infin : ∀ᶠ v in 𝓝 (0 : E3), N (cayley v • q) = rot (cayley v) (N q)
  align : ∀ᶠ q' in 𝓝 q, N (cayley (align e (N q)) • q') = rot (cayley (align e (N q))) (N q')

theorem Good.md {N : M → E3} {e : E3} {q : M} (h : Good N e q) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ, E3) N q := h.smooth.mdifferentiableAt (by simp)

/-- The slice map does not change under rotations `A` with `N ∘ A = rot A ∘ N`. -/
theorem slice_smul_eventually (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} (he : ‖e‖ = 1)
    {q : M} {A : SO3} (h : Good N e q) (h' : Good N e (A • q))
    (hA : ∀ᶠ q' in 𝓝 q, N (A • q') = rot A (N q')) :
    ∀ᶠ q' in 𝓝 q, slice N e (A • q') = slice N e q' := by
  have hc : Filter.Tendsto (fun q : M ↦ A • q) (𝓝 q) (𝓝 (A • q)) :=
    (hs.contMDiff_smul A).continuous.continuousAt
  filter_upwards [h.norm, h.stab, h.ne, hA, hc.eventually h'.norm, hc.eventually h'.ne]
    with q' h1 h2 h3 h4 h5 h6
  exact slice_smul he h1 h3 h5 h6 h2 h4

theorem inner_dN {N : M → E3} {q : M} (hN : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E3) N q)
    (h : ∀ᶠ q' in 𝓝 q, ‖N q'‖ = 1) (u : E4) : ⟪N q, dN N q u⟫ = 0 := by
  have h1 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun q ↦ (⟪N q, N q⟫ : ℝ)) q
      ((2 • innerSL ℝ (N q)) ∘L (dN N q)) := by
    have h2 : HasFDerivAt (fun y : E3 ↦ (⟪y, y⟫ : ℝ)) (2 • innerSL ℝ (N q)) (N q) := by
      have := (hasStrictFDerivAt_norm_sq (N q)).hasFDerivAt
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      exact real_inner_self_eq_norm_sq y
    exact HasMFDerivAt.comp (g := fun y : E3 ↦ (⟪y, y⟫ : ℝ)) q h2.hasMFDerivAt hN.hasMFDerivAt
  have h3 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (fun q ↦ (⟪N q, N q⟫ : ℝ)) q (0 : E4 →L[ℝ] ℝ) :=
    (hasMFDerivAt_const (1 : ℝ) q).congr_of_eventuallyEq (h.mono fun q' hq' ↦ inner_self_one hq')
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h3) u
  have h5 : (2 • innerSL ℝ (N q)) (dN N q u) = (0 : ℝ) := h4
  simpa using h5

theorem cross_anticomm (a b : E3) : cross a b = - cross b a := by
  ext i
  fin_cases i <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_0, cross_1, cross_2,
    PiLp.neg_apply] <;> ring

/-- The kernel of `dN` is orthogonal to the orbits. -/
theorem gv_ker_gn (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} (he : ‖e‖ = 1) {q : M}
    (h : Good N e q) (hq : N q = e) {u : E4} (hu : dN N q u = 0) (X : E3) :
    gv g q u (gn q X) = 0 := by
  obtain ⟨A, hA, hA'⟩ := exists_halfTurn he
  have hAq : A • q = q := by rw [h.stab.self_of_nhds, hq, hA]
  have h1 := h.equiv A hAq
  have hG : Good N e (A • q) := by rw [hAq]; exact h
  have h2 := dN_dS hs h.md hG.md h1 u
  have hsm : MDifferentiableAt (𝓡 4) (𝓡 4) (slice N e) q :=
    (contMDiffAt_slice hs h.smooth h.ne.self_of_nhds).mdifferentiableAt (by simp)
  have h3 := dsl_dS (N := N) (e := e) hs (by rw [hAq]; exact hsm)
    (slice_smul_eventually hs he h hG h1) u
  rw [hAq] at h2 h3
  rw [hu, map_zero] at h2
  rw [dsl_apply hs he h.md hq, dsl_apply hs he h.md hq, hu, h2] at h3
  have hzero : cross 0 e = 0 := (crossL e).map_zero
  rw [hzero, map_zero, zero_add, zero_add] at h3
  -- `h3 : dS A q u = u`
  have hst := h.stab.self_of_nhds
  rw [hq] at hst
  have h4 : gn q e = 0 := (hs.gen_eq_zero_iff he hst e).2 (cross_self e)
  set Y : E3 := X - (⟪e, X⟫ : ℝ) • e with hY
  have h5 : gn q X = gn q Y := by rw [hY, map_sub, map_smul, h4, smul_zero, sub_zero]
  have h6 : ⟪e, Y⟫ = 0 := by
    rw [hY, inner_sub_right, inner_smul_right, inner_self_one he, mul_one, sub_self]
  have h7 := dS_gn hs A q Y
  rw [hAq, hA' Y h6, map_neg] at h7
  have h8 := gv_smul hs A q u (gn q Y)
  rw [hAq, h3, h7, map_neg] at h8
  rw [h5]
  linarith

theorem identity_e (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} (he : ‖e‖ = 1) {q : M}
    (h : Good N e q) (hq : N q = e) (u v : E4) :
    gv g q u v = gv g q (dsl N e q u) (dsl N e q v)
      + g.areaRadius q ^ 2 * ⟪dN N q u, dN N q v⟫ := by
  have hst := h.stab.self_of_nhds
  rw [hq] at hst
  have hperp : ∀ w, ⟪e, dN N q w⟫ = 0 := fun w ↦ hq ▸ inner_dN h.md h.norm w
  have hcc : ∀ w, cross (cross (dN N q w) e) e = - dN N q w := by
    intro w
    have h1 := cross_cross_self he (hperp w)
    have h2 : cross (dN N q w) e = - cross e (dN N q w) := cross_anticomm _ _
    rw [h2, ← neg_one_smul ℝ, cross_smul_left, h1, neg_one_smul]
  have hker : ∀ w, dN N q (dsl N e q w) = 0 := by
    intro w
    rw [dsl_apply hs he h.md hq, map_add, dN_gn hs h.md h.infin, hq, hcc, neg_add_cancel]
  have hmet : gv g q (gn q (cross (dN N q u) e)) (gn q (cross (dN N q v) e)) =
      g.areaRadius q ^ 2 * ⟪dN N q u, dN N q v⟫ := by
    have := hs.metric_gen he hst (cross (dN N q u) e) (cross (dN N q v) e)
    rw [hcc, hcc, inner_neg_neg] at this
    exact this
  have hu : u = dsl N e q u - gn q (cross (dN N q u) e) := by
    rw [dsl_apply hs he h.md hq]; abel
  have hv : v = dsl N e q v - gn q (cross (dN N q v) e) := by
    rw [dsl_apply hs he h.md hq]; abel
  have h1 := gv_ker_gn hs he h hq (hker u) (cross (dN N q v) e)
  have h2 := gv_ker_gn hs he h hq (hker v) (cross (dN N q u) e)
  rw [gv_symm] at h2
  conv_lhs => rw [hu, hv]
  rw [map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, h1, h2, hmet]
  ring

/-- The metric splits into the slice part and the orbit part. -/
theorem identity (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} (he : ‖e‖ = 1) {q : M}
    (h : Good N e q) (h' : Good N e (slice N e q)) (u v : E4) :
    gv g q u v = gv g (slice N e q) (dsl N e q u) (dsl N e q v)
      + g.areaRadius q ^ 2 * ⟪dN N q u, dN N q v⟫ := by
  set A := cayley (align e (N q)) with hA
  have hsq : slice N e q = A • q := rfl
  have hq : N (A • q) = e := by
    rw [h.align.self_of_nhds]; exact rot_align h.norm.self_of_nhds he h.ne.self_of_nhds
  rw [hsq] at h' ⊢
  have h1 := identity_e hs he h' hq (dS A q u) (dS A q v)
  have h2 := slice_smul_eventually hs he h h' h.align
  have hsm : MDifferentiableAt (𝓡 4) (𝓡 4) (slice N e) (A • q) :=
    (contMDiffAt_slice hs h'.smooth h'.ne.self_of_nhds).mdifferentiableAt (by simp)
  rw [gv_smul hs, dsl_dS hs hsm h2, dsl_dS hs hsm h2, dN_dS hs h.md h'.md h.align,
    dN_dS hs h.md h'.md h.align, inner_rot, hs.areaRadius_smul] at h1
  exact h1

/-- Near `p` the axis field is `Good`. -/
theorem eventually_good {N : M → E3} {p : M}
    (h1 : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ N q)
    (h2 : ∀ᶠ q in 𝓝 p, ‖N q‖ = 1 ∧ ∀ A : SO3, A • q = q ↔ rot A (N q) = N q)
    (h3 : ∀ᶠ x : E3 × M in 𝓝 (0, p), N (cayley x.1 • x.2) = rot (cayley x.1) (N x.2))
    (h4 : ∀ᶠ q in 𝓝 p, ∀ A : SO3, A • q = q → ∀ᶠ q' in 𝓝 q, N (A • q') = rot A (N q')) :
    ∀ᶠ q in 𝓝 p, Good N (N p) q := by
  have hNc : ContinuousAt N p := h1.self_of_nhds.continuousAt
  have hp1 : (1 : ℝ) + ⟪N p, N p⟫ ≠ 0 := by
    rw [inner_self_one h2.self_of_nhds.1]; norm_num
  have h5 : ∀ᶠ q in 𝓝 p, (1 : ℝ) + ⟪N q, N p⟫ ≠ 0 :=
    ContinuousAt.eventually_ne (continuousAt_const.add (hNc.inner continuousAt_const)) hp1
  have h6 : ∀ᶠ q in 𝓝 p, ∀ᶠ v in 𝓝 (0 : E3), N (cayley v • q) = rot (cayley v) (N q) := by
    have hc : ContinuousAt (fun q : M ↦ ((0 : E3), q)) p := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually h3.eventually_nhds] with q hq
    have hc' : ContinuousAt (fun v : E3 ↦ (v, q)) 0 := continuousAt_id.prodMk continuousAt_const
    exact hc'.eventually hq
  have h7 : ∀ᶠ q in 𝓝 p, ∀ᶠ q' in 𝓝 q,
      N (cayley (align (N p) (N q)) • q') = rot (cayley (align (N p) (N q))) (N q') := by
    have hc : ContinuousAt (fun q : M ↦ (align (N p) (N q), q)) p :=
      (ContinuousAt.comp (f := N) (contDiffAt_align (N p) hp1).continuousAt hNc).prodMk
        continuousAt_id
    have h3' : ∀ᶠ x : E3 × M in 𝓝 (align (N p) (N p), p),
        N (cayley x.1 • x.2) = rot (cayley x.1) (N x.2) := by rw [align_self]; exact h3
    filter_upwards [hc.eventually h3'.eventually_nhds] with q hq
    have hc' : ContinuousAt (fun q' : M ↦ (align (N p) (N q), q')) q :=
      continuousAt_const.prodMk continuousAt_id
    exact hc'.eventually hq
  filter_upwards [h1, h2.eventually_nhds, h4, h5.eventually_nhds, h6, h7] with q a1 a2 a4 a5 a6 a7
  exact ⟨a2.mono fun _ h ↦ h.1, a2.mono fun _ h ↦ h.2, a5, a1, a4, a6, a7⟩

/-- A linear map to the plane which is injective on `ker D`. -/
theorem exists_ell {e : E3} (he : ‖e‖ = 1) (D : E4 →L[ℝ] E3) (hD : ∀ y, ⟪e, y⟫ = 0 → ∃ u, D u = y) :
    ∃ ℓ : E4 →L[ℝ] ℝ × ℝ, ∀ u, D u = 0 → ℓ u = 0 → u = 0 := by
  have h1 : (Submodule.span ℝ {e})ᗮ ≤ LinearMap.range (D : E4 →ₗ[ℝ] E3) := by
    intro y hy
    obtain ⟨u, hu⟩ := hD y (Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy)
    exact ⟨u, hu⟩
  have h2 := Submodule.finrank_mono h1
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  rw [Submodule.finrank_orthogonal_span_singleton (n := 2) (by rintro rfl; simp at he)] at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker (D : E4 →ₗ[ℝ] E3)
  have h4 : Module.finrank ℝ (LinearMap.ker (D : E4 →ₗ[ℝ] E3)) ≤ Module.finrank ℝ (ℝ × ℝ) := by
    simp at h3 ⊢; omega
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.1 h4
  obtain ⟨F, hF⟩ := LinearMap.exists_extend f
  refine ⟨LinearMap.toContinuousLinearMap F, fun u hu hu' ↦ ?_⟩
  have h5 : f ⟨u, hu⟩ = 0 := by rw [← hF]; exact hu'
  have h6 := hf (h5.trans (map_zero f).symm)
  exact congrArg Subtype.val h6

/-- Smooth lift to the sphere. -/
theorem exists_sphere_lift {N : M → E3} {p : M}
    (h1 : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ N q) (h2 : ∀ᶠ q in 𝓝 p, ‖N q‖ = 1) :
    ∃ n : M → S2, (∀ᶠ q in 𝓝 p, (n q : E3) = N q) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) (𝓡 2) ∞ n q := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (h1.and h2)
  let V : TopologicalSpace.Opens M := ⟨U, hUo⟩
  have hpS : N p ∈ Metric.sphere (0 : E3) 1 := by simpa using h2.self_of_nhds
  classical
  let n : M → S2 := fun q ↦ if h : N q ∈ Metric.sphere (0 : E3) 1 then ⟨N q, h⟩ else ⟨N p, hpS⟩
  have hn : ∀ q ∈ U, (n q : E3) = N q := by
    intro q hq
    have : N q ∈ Metric.sphere (0 : E3) 1 := by simpa using (hU q hq).2
    simp only [n, dif_pos this]
  refine ⟨n, eventually_nhds_iff.2 ⟨U, hn, hUo, hpU⟩, eventually_nhds_iff.2 ⟨U, ?_, hUo, hpU⟩⟩
  intro q hq
  have h3 : ContMDiff (𝓡 4) 𝓘(ℝ, E3) ∞ (fun x : V ↦ N x) := by
    intro x
    exact contMDiffAt_subtype_iff.2 (hU x x.2).1
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have h4 := h3.codRestrict_sphere (n := 2) (fun x ↦ by simpa using (hU x x.2).2)
  have h5 := h4 ⟨q, hq⟩
  refine contMDiffAt_subtype_iff (U := V) (x := ⟨q, hq⟩).1 ?_
  convert h5 using 1
  ext1 x
  exact Subtype.ext (hn x x.2)

omit [MulAction SO3 M] in
/-- A pair of functions near `p` whose differentials are independent on `ker D`. -/
theorem exists_coord (p : M) {e : E3} (he : ‖e‖ = 1) (D : E4 →L[ℝ] E3)
    (hD : ∀ y, ⟪e, y⟫ = 0 → ∃ u, D u = y) :
    ∃ c : M → ℝ × ℝ, (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞ c q) ∧
      ∀ u : E4, D u = 0 → (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) c p u : ℝ × ℝ) = 0 → u = 0 := by
  let L : E4 →L[ℝ] E4 := mfderiv (𝓡 4) 𝓘(ℝ, E4) (extChartAt (𝓡 4) p) p
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source p)
  obtain ⟨L', hL'⟩ := hL
  obtain ⟨ℓ, hℓ⟩ := exists_ell he D hD
  have hsm : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ, E4) ∞ (extChartAt (𝓡 4) p) q := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) p).mem_nhds (mem_extChartAt_source p)]
      with q hq
    exact contMDiffAt_extChartAt' (by simpa using hq)
  let ℓ' : E4 →L[ℝ] ℝ × ℝ := ℓ ∘L (L'.symm : E4 →L[ℝ] E4)
  refine ⟨fun q ↦ ℓ' (extChartAt (𝓡 4) p q), ?_, ?_⟩
  · filter_upwards [hsm] with q hq
    exact ℓ'.contMDiff.contMDiffAt.comp q hq
  · intro u hu h0
    have h1 : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ ℓ' (extChartAt (𝓡 4) p q)) p (ℓ' ∘L L) :=
      HasMFDerivAt.comp (g := ℓ') p ℓ'.hasFDerivAt.hasMFDerivAt
        (hsm.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h1.mfderiv] at h0
    refine hℓ u hu ?_
    have h2 : ℓ (L'.symm (L u)) = 0 := h0
    rw [← hL'] at h2
    simpa using h2

/-- The planar form of the decomposition is Lorentzian. -/
theorem lorentz_of_split {B : E4 →L[ℝ] E4 →L[ℝ] ℝ} (hB : IsLorentzForm B)
    {h : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hsymm : ∀ a b, h a b = h b a)
    {X : E4 →L[ℝ] ℝ × ℝ} {D : E4 →L[ℝ] E3} (hX : ∀ a, ∃ u, X u = a ∧ D u = 0) {r : ℝ}
    (hid : ∀ u v, B u v = h (X u) (X v) + r ^ 2 * ⟪D u, D v⟫) : IsLorentzForm h := by
  refine ⟨hsymm, ?_⟩
  obtain ⟨v₀, hv₀, -⟩ := hB.exists_timelike
  obtain ⟨v, hv, hv'⟩ := hX (X v₀)
  have h1 : h (X v₀) (X v₀) < 0 := by
    have := hid v₀ v₀
    rw [real_inner_self_eq_norm_sq] at this
    have h2 : 0 ≤ r ^ 2 * ‖D v₀‖ ^ 2 := by positivity
    linarith
  have h2 : B v v < 0 := by rw [hid, hv, hv']; simpa using h1
  refine ⟨X v₀, h1, fun b hb hb0 ↦ ?_⟩
  obtain ⟨w, hw, hw'⟩ := hX b
  have h3 : B v w = 0 := by rw [hid, hv, hv', hw, hb]; simp
  have h4 : w ≠ 0 := by rintro rfl; exact hb0 (by rw [← hw, map_zero])
  have h5 := hB.pos_of_orthogonal h2 h3 h4
  rw [hid, hw, hw'] at h5
  simpa using h5

theorem slice_axis {N : M → E3} {e : E3} (he : ‖e‖ = 1) {q : M} (h : Good N e q) :
    N (slice N e q) = e := by
  rw [slice, h.align.self_of_nhds]
  exact rot_align h.norm.self_of_nhds he h.ne.self_of_nhds

theorem slice_slice {N : M → E3} {e : E3} (he : ‖e‖ = 1) {q : M} (h : Good N e q) :
    slice N e (slice N e q) = slice N e q := slice_eq_self (slice_axis he h)

/-- All the local data at a point `q` near `p`. -/
structure Split (g : LorentzMetric M) (N : M → E3) (e : E3) (c : M → ℝ × ℝ) (n : M → S2) (q : M) :
    Prop where
  good : Good N e q
  good' : Good N e (slice N e q)
  coe_n : ∀ᶠ q' in 𝓝 q, (n q' : E3) = N q'
  smooth_n : ContMDiffAt (𝓡 4) (𝓡 2) ∞ n q
  smooth_c : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞ c (slice N e q)

/-- The coordinate map. -/
def coord (N : M → E3) (e : E3) (c : M → ℝ × ℝ) (n : M → S2) (q : M) : (ℝ × ℝ) × S2 :=
  (c (slice N e q), n q)

theorem Split.smooth_x (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} {c : M → ℝ × ℝ}
    {n : M → S2} {q : M} (h : Split g N e c n q) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q ↦ c (slice N e q)) q :=
  h.smooth_c.comp q (contMDiffAt_slice hs h.good.smooth h.good.ne.self_of_nhds)

theorem Split.smooth (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} {c : M → ℝ × ℝ}
    {n : M → S2} {q : M} (h : Split g N e c n q) :
    ContMDiffAt (𝓡 4) JW ∞ (coord N e c n) q := (h.smooth_x hs).prodMk h.smooth_n

/-- `dN = dι ∘ dn`. -/
theorem Split.dN_eq {N : M → E3} {e : E3} {c : M → ℝ × ℝ}
    {n : M → S2} {q : M} (h : Split g N e c n q) (u : E4) :
    dN N q u = dι (n q) (mfderiv (𝓡 4) (𝓡 2) n q u) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (n q) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) (n q)).mdifferentiableAt (by simp)
  have h2 := HasMFDerivAt.comp q h1.hasMFDerivAt
    (h.smooth_n.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (h2.congr_of_eventuallyEq (f₁ := N) (h.coe_n.mono fun _ hq ↦ hq.symm)).mfderiv
  exact DFunLike.congr_fun h3 u

theorem Split.mfderiv_coord (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} {c : M → ℝ × ℝ}
    {n : M → S2} {q : M} (h : Split g N e c n q) (u : E4) :
    (mfderiv (𝓡 4) JW (coord N e c n) q u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) =
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N e q)) q u, mfderiv (𝓡 4) (𝓡 2) n q u) := by
  have := mfderiv_prodMk ((h.smooth_x hs).mdifferentiableAt (by simp))
    (h.smooth_n.mdifferentiableAt (by simp))
  exact DFunLike.congr_fun this u

theorem eventually_split (hs : g.IsSphericallySymmetric) {N : M → E3} {p : M} {c : M → ℝ × ℝ}
    {n : M → S2} (hG : ∀ᶠ q in 𝓝 p, Good N (N p) q)
    (hc : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞ c q)
    (hn : ∀ᶠ q in 𝓝 p, (n q : E3) = N q) (hn' : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) (𝓡 2) ∞ n q) :
    Filter.Tendsto (slice N (N p)) (𝓝 p) (𝓝 p) ∧ ∀ᶠ q in 𝓝 p, Split g N (N p) c n q := by
  have hG0 := hG.self_of_nhds
  have hsl : Filter.Tendsto (slice N (N p)) (𝓝 p) (𝓝 p) := by
    have := (contMDiffAt_slice hs hG0.smooth hG0.ne.self_of_nhds).continuousAt
    rw [ContinuousAt, slice_eq_self rfl] at this
    exact this
  refine ⟨hsl, ?_⟩
  filter_upwards [hG, hsl.eventually hG, hn.eventually_nhds, hn', hsl.eventually hc]
    with q h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The coordinate map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coord (hs : g.IsSphericallySymmetric) {N : M → E3} {p : M}
    {c : M → ℝ × ℝ} {n : M → S2} (hS : ∀ᶠ q in 𝓝 p, Split g N (N p) c n q)
    (hc : ∀ u : E4, dN N p u = 0 → (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) c p u : ℝ × ℝ) = 0 → u = 0) :
    IsLocalDiffeomorphAt (𝓡 4) JW ∞ (coord N (N p) c n) p := by
  have hp := hS.self_of_nhds
  have he : ‖N p‖ = 1 := hp.good.norm.self_of_nhds
  refine isLocalDiffeomorphAt_of_injective (hS.mono fun q hq ↦ hq.smooth hs) (by simp) ?_
  rw [injective_iff_map_eq_zero]
  suffices H : ∀ u : E4, (mfderiv (𝓡 4) JW (coord N (N p) c n) p u :
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) = 0 → u = 0 from H
  intro u hu
  have h1 := hp.mfderiv_coord hs u
  rw [hu] at h1
  have h2 : (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N (N p) q)) p u : ℝ × ℝ) = 0 :=
    (congrArg Prod.fst h1).symm
  have h3 : (mfderiv (𝓡 4) (𝓡 2) n p u : EuclideanSpace ℝ (Fin 2)) = 0 :=
    (congrArg Prod.snd h1).symm
  have h4 : dN N p u = 0 := by
    rw [hp.dN_eq]
    exact (congrArg (dι (n p)) h3).trans (map_zero _)
  have h5 : dsl N (N p) p u = u := by
    rw [dsl_apply hs he hp.good.md rfl, h4]
    have hzero : cross 0 (N p) = 0 := (crossL (N p)).map_zero
    rw [hzero, map_zero, zero_add]
  have h6 : MDifferentiableAt (𝓡 4) (𝓡 4) (slice N (N p)) p :=
    (contMDiffAt_slice hs hp.good.smooth hp.good.ne.self_of_nhds).mdifferentiableAt (by simp)
  have h7 := (HasMFDerivAt.comp p (hp.smooth_c.mdifferentiableAt (by simp)).hasMFDerivAt
    h6.hasMFDerivAt).mfderiv
  have h8 : (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) c (slice N (N p) p) (dsl N (N p) p u) : ℝ × ℝ) = 0 := by
    rw [← h2]
    exact (DFunLike.congr_fun h7 u).symm
  rw [h5, slice_eq_self rfl] at h8
  exact hc u h4 h8

/-- The metric splits, with the planar part computed in a parametrisation `ψ` of the slice. -/
theorem Split.identity (hs : g.IsSphericallySymmetric) {N : M → E3} {e : E3} (he : ‖e‖ = 1)
    {c : M → ℝ × ℝ} {n : M → S2} {q : M} (h : Split g N e c n q) {ψ : ℝ × ℝ → M}
    (hψ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ψ (c (slice N e q)))
    (hE : ∀ᶠ q' in 𝓝 q, slice N e q' = ψ (c (slice N e q'))) (u v : E4) :
    gv g q u v = g.pullback ψ (c (slice N e q))
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N e q)) q u)
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N e q)) q v) +
        g.areaRadius (ψ (c (slice N e q))) ^ 2 * ⟪dN N q u, dN N q v⟫ := by
  have h1 := HasMFDerivAt.comp q hψ.hasMFDerivAt
    ((h.smooth_x hs).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (h1.congr_of_eventuallyEq (f₁ := slice N e) hE).mfderiv
  have h3 : ∀ w : E4, dsl N e q w = (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ψ (c (slice N e q))
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N e q)) q w) : E4) :=
    fun w ↦ DFunLike.congr_fun h2 w
  have h4 := SliceAux.identity hs he h.good h.good' u v
  have h5 : g.areaRadius (slice N e q) = g.areaRadius q := hs.areaRadius_smul _ q
  rw [h4, ← h5, h3, h3]
  have h6 : ∀ (q₁ q₂ : M) (_ : q₁ = q₂) (a b : E4) (t : ℝ),
      gv g q₁ a b + g.areaRadius q₁ ^ 2 * t = gv g q₂ a b + g.areaRadius q₂ ^ 2 * t := by
    rintro q₁ _ rfl a b t; rfl
  exact h6 _ _ hE.self_of_nhds _ _ _

theorem exists_warped (hs : g.IsSphericallySymmetric) {p : M}
    (hp : 0 < g.areaRadius p) :
    ∃ (Φ : M → (ℝ × ℝ) × S2) (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ),
      IsLocalDiffeomorphAt (𝓡 4) JW ∞ Φ p ∧
      (∀ᶠ x in 𝓝 (Φ p).1, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ ρ x ∧ IsLorentzForm (h x) ∧
        0 < ρ x) ∧
      ∀ᶠ q in 𝓝 p, g.areaRadius q = ρ (Φ q).1 ∧ ∀ u v : TangentSpace (𝓡 4) q,
        g.val q u v = warpedMetric h ρ (Φ q) (mfderiv (𝓡 4) JW Φ q u) (mfderiv (𝓡 4) JW Φ q v) := by
  obtain ⟨N, a1, a2, a3, a4⟩ := hs.exists_axisField hp
  have hG := eventually_good a1 a2 a3 a4
  have hG0 := hG.self_of_nhds
  have he : ‖N p‖ = 1 := hG0.norm.self_of_nhds
  obtain ⟨n, hn, hn'⟩ := exists_sphere_lift a1 (a2.mono fun _ h ↦ h.1)
  obtain ⟨c, hc, hc'⟩ := exists_coord p he (dN N p) (fun y hy ↦ ⟨gn p (cross (N p) y), by
    rw [dN_gn hs hG0.md hG0.infin, cross_cross_self he hy]⟩)
  obtain ⟨hsl, hS⟩ := eventually_split hs hG hc hn hn'
  have hD := isLocalDiffeomorphAt_coord hs hS hc'
  let Φ : M → (ℝ × ℝ) × S2 := coord N (N p) c n
  let ψ : ℝ × ℝ → M := fun x ↦ hD.localInverse (x, n p)
  -- the parametrisation of the slice
  have hΦp : Φ p = ((Φ p).1, n p) := rfl
  have hj : ContinuousAt (fun x : ℝ × ℝ ↦ (x, n p)) (Φ p).1 :=
    continuousAt_id.prodMk continuousAt_const
  have hψ : ∀ᶠ x in 𝓝 (Φ p).1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 4) ∞ ψ x := by
    have h1 := hj.eventually (hD.localInverse_open_source.mem_nhds hD.localInverse_mem_source)
    filter_upwards [h1] with x hx
    have h2 : ContMDiffAt JW (𝓡 4) ∞ hD.localInverse (x, n p) :=
      hD.contMDiffOn_localInverse.contMDiffAt (hD.localInverse_open_source.mem_nhds hx)
    exact h2.comp x (contMDiffAt_id.prodMk contMDiffAt_const)
  have hψp : ψ (Φ p).1 = p := hD.localInverse_left_inv hD.localInverse_mem_target
  have hleft : ∀ᶠ q in 𝓝 p, hD.localInverse (coord N (N p) c n q) = q :=
    hD.localInverse_eventuallyEq_left
  have hkey : ∀ᶠ q in 𝓝 p, slice N (N p) q = ψ (c (slice N (N p) q)) := by
    filter_upwards [hsl.eventually hleft, hsl.eventually hn, hG] with q h1 h2 h3
    have h4 : n (slice N (N p) q) = n p := by
      apply Subtype.ext
      rw [h2, slice_axis he h3, hn.self_of_nhds]
    have h5 : coord N (N p) c n (slice N (N p) q) = (c (slice N (N p) q), n p) := by
      rw [coord, slice_slice he h3, h4]
    rw [h5] at h1
    exact h1.symm
  have hΦc : Filter.Tendsto (fun q ↦ (Φ q).1) (𝓝 p) (𝓝 (Φ p).1) :=
    (hS.self_of_nhds.smooth_x hs).continuousAt
  have hid : ∀ᶠ q in 𝓝 p, ∀ u v : E4,
      gv g q u v = g.pullback ψ (c (slice N (N p) q))
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N (N p) q)) q u)
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N (N p) q)) q v) +
        g.areaRadius (ψ (c (slice N (N p) q))) ^ 2 * ⟪dN N q u, dN N q v⟫ := by
    filter_upwards [hS, hkey.eventually_nhds, hΦc.eventually hψ] with q h1 h2 h3
    exact h1.identity hs he (h3.mdifferentiableAt (by simp)) h2
  -- the planar metric is Lorentzian
  have hsymm : ∀ x a b, g.pullback ψ x a b = g.pullback ψ x b a := fun x a b ↦
    (g.isLorentzForm (ψ x)).symm _ _
  have hL0 : IsLorentzForm (g.pullback ψ (Φ p).1) := by
    refine lorentz_of_split (B := gv g p) (g.isLorentzForm p) (hsymm _)
      (X := mfderiv (𝓡 4) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ c (slice N (N p) q)) p) (D := dN N p) ?_
      hid.self_of_nhds
    intro a
    have hb : Function.Surjective (mfderiv (𝓡 4) JW (coord N (N p) c n) p) :=
      (hD.mfderivToContinuousLinearEquiv (by simp)).surjective
    obtain ⟨u, hu⟩ := hb (a, 0)
    have h1 := hS.self_of_nhds.mfderiv_coord hs u
    rw [hu] at h1
    refine ⟨u, (congrArg Prod.fst h1).symm, ?_⟩
    have h3 : (mfderiv (𝓡 4) (𝓡 2) n p u : EuclideanSpace ℝ (Fin 2)) = 0 :=
      (congrArg Prod.snd h1).symm
    exact (hS.self_of_nhds.dN_eq u).trans ((congrArg (dι (n p)) h3).trans (map_zero _))
  have hh : ∀ᶠ x in 𝓝 (Φ p).1, ContDiffAt ℝ ∞ (g.pullback ψ) x :=
    hψ.mono fun x hx ↦ g.contDiffAt_pullback hx
  have hL : ∀ᶠ x in 𝓝 (Φ p).1, IsLorentzForm (g.pullback ψ x) :=
    IsLorentzForm.eventually hh.self_of_nhds.continuousAt hL0
      (Filter.Eventually.of_forall fun x ↦ hsymm x)
  have hψc : ContinuousAt ψ (Φ p).1 := hψ.self_of_nhds.continuousAt
  have hr : ∀ᶠ x in 𝓝 (Φ p).1, 0 < g.areaRadius (ψ x) := by
    have h1 : ContinuousAt (fun x ↦ g.areaRadius (ψ x)) (Φ p).1 :=
      hs.continuous_areaRadius.continuousAt.comp hψc
    exact h1.eventually (lt_mem_nhds (by
      change 0 < g.areaRadius (ψ (Φ p).1); rw [hψp]; exact hp))
  refine ⟨Φ, g.pullback ψ, fun x ↦ g.areaRadius (ψ x), hD, ?_, ?_⟩
  · filter_upwards [hψ, hh, hL, hr] with x h1 h2 h3 h4
    exact ⟨h2, ((hs.contMDiffAt_areaRadius h4).comp x h1).contDiffAt, h3, h4⟩
  · filter_upwards [hid, hkey, hS] with q h1 h2 h3
    refine ⟨?_, ?_⟩
    · have h5 : g.areaRadius (slice N (N p) q) = g.areaRadius q := hs.areaRadius_smul _ q
      rw [← h5]
      exact congrArg g.areaRadius h2
    · suffices H : ∀ u v : E4, gv g q u v = warpedMetric (g.pullback ψ)
          (fun x ↦ g.areaRadius (ψ x)) (coord N (N p) c n q)
          (mfderiv (𝓡 4) JW (coord N (N p) c n) q u)
          (mfderiv (𝓡 4) JW (coord N (N p) c n) q v) from H
      intro u v
      rw [h1 u v, h3.dN_eq, h3.dN_eq, h3.mfderiv_coord hs u, h3.mfderiv_coord hs v]
      rfl

/-- Cayley parameter of the rotation taking the unit vector `m` to `n`. -/
def coalign (m n : E3) : E3 := (1 + ⟪m, n⟫)⁻¹ • cross m n

theorem coalign_self (m : E3) : coalign m m = 0 := by simp [coalign, cross_self]

theorem contDiffAt_coalign (m : E3) {n : E3} (h : 1 + ⟪m, n⟫ ≠ 0) :
    ContDiffAt ℝ ∞ (coalign m) n := by
  unfold coalign
  have h1 : ContDiffAt ℝ ∞ (fun n : E3 ↦ (1 + ⟪m, n⟫)⁻¹) n :=
    ContDiffAt.inv (contDiffAt_const.add (contDiffAt_const.inner ℝ contDiffAt_id)) h
  exact h1.smul (crossR m).contDiff.contDiffAt

theorem hasFDerivAt_coalign {m : E3} (hm : ‖m‖ = 1) :
    HasFDerivAt (coalign m) ((2⁻¹ : ℝ) • crossR m) m := by
  have hid : HasFDerivAt (fun v : E3 ↦ v) (ContinuousLinearMap.id ℝ E3) m := hasFDerivAt_id m
  have h1 : HasFDerivAt (fun v : E3 ↦ ⟪m, v⟫) _ m := (hasFDerivAt_const m m).inner ℝ hid
  have h2 : 1 + ⟪m, m⟫ = (2 : ℝ) := by rw [inner_self_one hm]; norm_num
  have h3 : DifferentiableAt ℝ (fun v : E3 ↦ (1 + ⟪m, v⟫)⁻¹) m := by
    have h5 : DifferentiableAt ℝ (fun v : E3 ↦ 1 + ⟪m, v⟫) m := h1.differentiableAt.const_add 1
    refine h5.inv ?_
    rw [h2]; norm_num
  have h4 := h3.hasFDerivAt.smul (crossR m).hasFDerivAt
  refine h4.congr_fderiv ?_
  ext X : 1
  simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, crossR_apply,
    cross_self, h2, smul_zero, add_zero]

/-- Near `n₀`, an equivariant map of the sphere is `n ↦ cayley (coalign n₀ n) • f n₀`. -/
theorem orbit_eventuallyEq {f : S2 → M}
    (hf : ∀ (A : SO3) (n n' : S2), (n' : E3) = rot A n → f n' = A • f n) (n₀ : S2) :
    f =ᶠ[𝓝 n₀] fun n ↦ cayley (coalign n₀ n) • f n₀ := by
  have hn₀ : ‖(n₀ : E3)‖ = 1 := by simp
  have hc : ContinuousAt (fun n : S2 ↦ (1 : ℝ) + ⟪(n₀ : E3), (n : E3)⟫) n₀ :=
    continuousAt_const.add (continuousAt_const.inner continuous_subtype_val.continuousAt)
  have h2 : (1 : ℝ) + ⟪(n₀ : E3), (n₀ : E3)⟫ ≠ 0 := by rw [inner_self_one hn₀]; norm_num
  filter_upwards [hc.eventually_ne h2] with n hn
  have hn1 : ‖(n : E3)‖ = 1 := by simp
  exact hf _ _ _ (cayley_align hn₀ hn1 hn).symm

theorem contMDiffAt_coalign (n₀ : S2) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) ∞ (fun n : S2 ↦ coalign n₀ n) n₀ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hn₀ : ‖(n₀ : E3)‖ = 1 := by simp
  have h2 : (1 : ℝ) + ⟪(n₀ : E3), (n₀ : E3)⟫ ≠ 0 := by rw [inner_self_one hn₀]; norm_num
  exact (contDiffAt_coalign (n₀ : E3) h2).contMDiffAt.comp n₀ (contMDiff_coe_sphere (n := 2) n₀)

theorem contMDiffAt_orbit (hs : g.IsSphericallySymmetric) {f : S2 → M}
    (hf : ∀ (A : SO3) (n n' : S2), (n' : E3) = rot A n → f n' = A • f n) (n₀ : S2) :
    ContMDiffAt (𝓡 2) (𝓡 4) ∞ f n₀ := by
  have h1 : ContMDiffAt (𝓡 2) (𝓡 4) ∞ (fun n : S2 ↦ cayley (coalign n₀ n) • f n₀) n₀ :=
    ContMDiffAt.comp (g := fun x : E3 × M ↦ cayley x.1 • x.2)
      (f := fun n : S2 ↦ (coalign n₀ n, f n₀)) n₀ (hs.contMDiff_cayley _)
      ((contMDiffAt_coalign n₀).prodMk contMDiffAt_const)
  exact h1.congr_of_eventuallyEq (orbit_eventuallyEq hf n₀)

/-- Derivative of `n ↦ cayley (a n) • q` where `a n₀ = 0`. -/
theorem mfderiv_cayley_comp (hs : g.IsSphericallySymmetric) (q : M) {a : S2 → E3} {n₀ : S2}
    (h0 : a n₀ = 0) {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3}
    (hA : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) a n₀ A) (w : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡 4) (fun n ↦ cayley (a n) • q) n₀ w : E4) = (2 : ℝ) • gn q (A w) := by
  have h3 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • q) (a n₀) :=
    (ContMDiffAt.comp (g := fun x : E3 × M ↦ cayley x.1 • x.2) (f := fun v : E3 ↦ (v, q))
      (a n₀) (hs.contMDiff_cayley _)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have h4 := (HasMFDerivAt.comp (g := fun v : E3 ↦ cayley v • q) n₀ h3.hasMFDerivAt hA).mfderiv
  have h5 := hs.mfderiv_cayley_smul q (A w)
  rw [← h0] at h5
  exact (DFunLike.congr_fun h4 w).trans h5

theorem mfderiv_orbit (hs : g.IsSphericallySymmetric) {f : S2 → M}
    (hf : ∀ (A : SO3) (n n' : S2), (n' : E3) = rot A n → f n' = A • f n) (n₀ : S2)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡 4) f n₀ w : E4) = gn (f n₀) (cross n₀ (dι n₀ w)) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hn₀ : ‖(n₀ : E3)‖ = 1 := by simp
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) n₀ :=
    (contMDiff_coe_sphere (n := 2) (m := ∞) n₀).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) (fun n : S2 ↦ coalign n₀ n) n₀
      (((2⁻¹ : ℝ) • crossR n₀) ∘L (dι n₀)) :=
    HasMFDerivAt.comp (g := coalign n₀) n₀ (hasFDerivAt_coalign hn₀).hasMFDerivAt h1.hasMFDerivAt
  have h4 := (orbit_eventuallyEq hf n₀).mfderiv_eq (I := 𝓡 2) (I' := 𝓡 4)
  have h5 := mfderiv_cayley_comp hs (f n₀) (coalign_self (n₀ : E3)) h2 w
  refine ((DFunLike.congr_fun h4 w).trans h5).trans ?_
  change (2 : ℝ) • gn (f n₀) (((2⁻¹ : ℝ) • crossR n₀) (dι n₀ w)) = _
  rw [← map_smul, _root_.smul_apply, smul_smul, crossR_apply]
  norm_num

theorem stab_orbit {f : S2 → M} (hinj : Function.Injective f)
    (hf : ∀ (A : SO3) (n n' : S2), (n' : E3) = rot A n → f n' = A • f n) (n : S2) (A : SO3) :
    A • f n = f n ↔ rot A n = n := by
  have hn : ‖(n : E3)‖ = 1 := by simp
  have hn' : rot A n ∈ Metric.sphere (0 : E3) 1 := by simp [norm_rot]
  rw [← hf A n ⟨rot A n, hn'⟩ rfl]
  exact ⟨fun h ↦ congrArg Subtype.val (hinj h), fun h ↦ congrArg f (Subtype.ext h)⟩

theorem areaRadius_orbit (hs : g.IsSphericallySymmetric)
    {f : S2 → M} (hinj : Function.Injective f)
    (hf : ∀ (A : SO3) (n n' : S2), (n' : E3) = rot A n → f n' = A • f n) :
    ContMDiff (𝓡 2) (𝓡 4) ∞ f ∧ ∀ (n : S2) (w w' : TangentSpace (𝓡 2) n),
      g.val (f n) (mfderiv (𝓡 2) (𝓡 4) f n w) (mfderiv (𝓡 2) (𝓡 4) f n w') =
        g.areaRadius (f n) ^ 2 * ⟪dι n w, dι n w'⟫ := by
  refine ⟨fun n ↦ contMDiffAt_orbit hs hf n, fun n ↦ ?_⟩
  suffices H : ∀ w w' : EuclideanSpace ℝ (Fin 2),
      gv g (f n) (mfderiv (𝓡 2) (𝓡 4) f n w) (mfderiv (𝓡 2) (𝓡 4) f n w') =
        g.areaRadius (f n) ^ 2 * ⟪dι n w, dι n w'⟫ from H
  intro w w'
  have hn : ‖(n : E3)‖ = 1 := by simp
  rw [mfderiv_orbit hs hf, mfderiv_orbit hs hf]
  have h1 := hs.metric_gen hn (stab_orbit hinj hf n) (cross n (dι n w)) (cross n (dι n w'))
  rw [cross_cross_self hn (inner_dι n w), cross_cross_self hn (inner_dι n w')] at h1
  exact h1

end Action

end SliceAux

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [MulAction SO3 M] {g : LorentzMetric M}

/-- **Warped product decomposition.** Near a point with `r > 0`, a spherically symmetric metric is
isometric to `h + ρ² dΩ²` on an open subset of `ℝ² × S²`, and `ρ` is the area radius. -/
theorem LorentzMetric.IsSphericallySymmetric.exists_warped (hs : g.IsSphericallySymmetric) {p : M}
    (hp : 0 < g.areaRadius p) :
    ∃ (Φ : M → (ℝ × ℝ) × S2) (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ),
      IsLocalDiffeomorphAt (𝓡 4) JW ∞ Φ p ∧
      (∀ᶠ x in 𝓝 (Φ p).1, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ ρ x ∧ IsLorentzForm (h x) ∧
        0 < ρ x) ∧
      ∀ᶠ q in 𝓝 p, g.areaRadius q = ρ (Φ q).1 ∧ ∀ u v : TangentSpace (𝓡 4) q,
        g.val q u v = warpedMetric h ρ (Φ q) (mfderiv (𝓡 4) JW Φ q u) (mfderiv (𝓡 4) JW Φ q v) :=
  SliceAux.exists_warped hs hp

/-- Every non-trivial orbit, with the metric induced by `g`, is the round sphere of radius `r`
(so its area is `4 π r²`), which justifies the name *area radius*. -/
theorem LorentzMetric.IsSphericallySymmetric.areaRadius_orbit (hs : g.IsSphericallySymmetric)
    {f : S2 → M} (hinj : Function.Injective f)
    (hf : ∀ (A : SO3) (n n' : S2), (n' : E3) = rot A n → f n' = A • f n) :
    ContMDiff (𝓡 2) (𝓡 4) ∞ f ∧ ∀ (n : S2) (w w' : TangentSpace (𝓡 2) n),
      g.val (f n) (mfderiv (𝓡 2) (𝓡 4) f n w) (mfderiv (𝓡 2) (𝓡 4) f n w') =
        g.areaRadius (f n) ^ 2 * ⟪dι n w, dι n w'⟫ :=
  SliceAux.areaRadius_orbit hs hinj hf

end Birkhoff
