import Birkhoff.ManifoldTools
import Birkhoff.Rotations
/-! # Infinitesimal rotations and the axis field of a spherically symmetric metric -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [MulAction SO3 M]

/-- The value at `p` of the infinitesimal rotation with angular velocity `X`, linear in `X`. -/
def gen (p : M) : E3 →L[ℝ] TangentSpace (𝓡 4) p :=
  let ξ : Fin 3 → E4 := fun i ↦ generator i p
  let L : E3 →L[ℝ] E4 := ∑ i, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (ξ i)
  L

theorem gen_apply (p : M) (X : E3) : gen p X = ∑ i, X i • generator i p := by
  change (∑ i, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).smulRight (generator i p : E4)) X = _
  rw [sum_apply]
  rfl

namespace ActionAux

theorem sum_single (X : E3) : ∑ i, X i • EuclideanSpace.single i (1 : ℝ) = X := by
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr X
  simpa using this

/-- `gen p` with values in the model space. -/
def genE (p : M) : E3 →L[ℝ] E4 := gen p

theorem genE_single (p : M) (i : Fin 3) :
    genE p (EuclideanSpace.single i (1 : ℝ)) = generator i p := by
  change gen p _ = _
  rw [gen_apply]
  simp

theorem genE_apply (p : M) (X : E3) :
    genE p X = ∑ i, X i • genE p (EuclideanSpace.single i (1 : ℝ)) := by
  conv_lhs => rw [← sum_single X]
  simp only [map_sum, map_smul]

end ActionAux
open ActionAux

variable {g : LorentzMetric M}

namespace LorentzMetric.IsSphericallySymmetric

theorem contMDiff_cayley (hs : g.IsSphericallySymmetric) :
    ContMDiff (𝓘(ℝ, E3).prod (𝓡 4)) (𝓡 4) ∞ (fun x : E3 × M ↦ cayley x.1 • x.2) :=
  hs.smooth_action cayley contDiff_cayley

theorem contMDiff_smul (hs : g.IsSphericallySymmetric) (A : SO3) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (fun p : M ↦ A • p) :=
  (hs.smooth_action (fun _ ↦ A) (fun _ _ ↦ contDiff_const)).comp
    (contMDiff_const (c := (0 : E3)) |>.prodMk contMDiff_id)

end LorentzMetric.IsSphericallySymmetric

namespace ActionAux

theorem contMDiff_cayley_smul (hs : g.IsSphericallySymmetric) (p : M) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 4) ∞ (fun v : E3 ↦ cayley v • p) := by
  have h : ContMDiff 𝓘(ℝ, E3) (𝓘(ℝ, E3).prod (𝓡 4)) ∞ (fun v : E3 ↦ (v, p)) :=
    contMDiff_id.prodMk contMDiff_const
  have h' := ContMDiff.comp (g := fun x : E3 × M ↦ cayley x.1 • x.2) hs.contMDiff_cayley h
  exact h'

theorem hasMFDerivAt_cayley (hs : g.IsSphericallySymmetric) (p : M) :
    HasMFDerivAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • p) 0
      ((2 : ℝ) • genE p : E3 →L[ℝ] E4) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • p) 0 :=
    (contMDiff_cayley_smul hs p).mdifferentiable (by simp) 0
  obtain ⟨D, hD⟩ : ∃ D : E3 →L[ℝ] E4,
      HasMFDerivAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • p) 0 D := ⟨_, h1.hasMFDerivAt⟩
  have key : ∀ i, genE p (EuclideanSpace.single i (1 : ℝ)) =
      D ((1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    intro i
    rw [genE_single]
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.tan (s / 2) • EuclideanSpace.single i (1 : ℝ))
        ((1 / 2 : ℝ) • EuclideanSpace.single i (1 : ℝ) : E3) 0 := by
      have h3 : HasDerivAt (fun s : ℝ ↦ Real.tan (s / 2)) (1 / 2 : ℝ) 0 := by
        have h4 : HasDerivAt Real.tan (1 / Real.cos ((0 : ℝ) / 2) ^ 2) ((0 : ℝ) / 2) :=
          Real.hasDerivAt_tan (by simp)
        have := h4.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)
        simpa [Function.comp_def] using this
      exact h3.smul_const _
    have h5 := h2.hasFDerivAt.hasMFDerivAt
    have h6 : HasMFDerivAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • p)
      ((fun s : ℝ ↦ Real.tan (s / 2) • EuclideanSpace.single i (1 : ℝ)) 0) D := by
      have : ((fun s : ℝ ↦ Real.tan (s / 2) • EuclideanSpace.single i (1 : ℝ)) 0 : E3) = 0 := by
        simp
      rw [this]; exact hD
    have h7 := h6.comp (0 : ℝ) h5
    have h8 : (fun s : ℝ ↦ axisRotation i s • p) =ᶠ[𝓝 0] ((fun v : E3 ↦ cayley v • p) ∘
        fun s : ℝ ↦ Real.tan (s / 2) • EuclideanSpace.single i (1 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos] with s hs'
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs'
      simp only [Function.comp]
      rw [axisRotation_eq_cayley i hs']
    have h9 := (h7.congr_of_eventuallyEq_abuse h8).mfderiv
    have h10 := DFunLike.congr_fun h9 (1 : ℝ)
    refine h10.trans ?_
    change D ((1 : ℝ) • _) = _
    rw [one_smul]
  have h12 : ((2 : ℝ) • genE p : E3 →L[ℝ] E4) = D := by
    ext1 X
    change (2 : ℝ) • genE p X = D X
    rw [genE_apply]
    conv_rhs => rw [← sum_single X]
    simp only [key, map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ring
  rw [h12]; exact hD

theorem hasMFDerivAt_smul (hs : g.IsSphericallySymmetric) (A : SO3) (p : M) :
    HasMFDerivAt (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) p
      (mfderiv (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) p) :=
  ((hs.contMDiff_smul A).mdifferentiable (by simp) p).hasMFDerivAt

theorem dA_genE (hs : g.IsSphericallySymmetric) (A : SO3) (p : M) (X : E3)
    {D : E4 →L[ℝ] E4} (hD : HasMFDerivAt (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) p D) :
    D (genE p X) = genE (A • p) (rot A X) := by
  have h1 : HasMFDerivAt (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) (cayley 0 • p) D := by
    rw [cayley_zero, one_smul]; exact hD
  have h2 := HasMFDerivAt.comp (g := fun q : M ↦ A • q) (f := fun v : E3 ↦ cayley v • p) (0 : E3)
    h1 (hasMFDerivAt_cayley hs p)
  have h3 : HasMFDerivAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • (A • p)) (rot A 0)
      ((2 : ℝ) • genE (A • p) : E3 →L[ℝ] E4) := by
    rw [map_zero]; exact hasMFDerivAt_cayley hs (A • p)
  have h4 := HasMFDerivAt.comp (g := fun v : E3 ↦ cayley v • (A • p)) (f := rot A) (0 : E3)
    h3 (rot A).hasFDerivAt.hasMFDerivAt
  have h5 : ((fun q : M ↦ A • q) ∘ fun v : E3 ↦ cayley v • p) =
      (fun v : E3 ↦ cayley v • (A • p)) ∘ rot A := by
    funext v
    simp only [Function.comp]
    rw [← conj_cayley, smul_smul, smul_smul, inv_mul_cancel_right]
  rw [h5] at h2
  have h6 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h4) X
  have h7 : D ((2 : ℝ) • genE p X) = (2 : ℝ) • genE (A • p) (rot A X) := h6
  rw [map_smul] at h7
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h7

end ActionAux

namespace LorentzMetric.IsSphericallySymmetric

theorem mfderiv_cayley_smul (hs : g.IsSphericallySymmetric) (p : M) (X : E3) :
    (mfderiv 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • p) 0 X : E4) = (2 : ℝ) • (gen p X : E4) := by
  rw [(hasMFDerivAt_cayley hs p).mfderiv]
  rfl

/-- Equivariance of the infinitesimal action. -/
theorem mfderiv_smul_gen (hs : g.IsSphericallySymmetric) (A : SO3) (p : M) (X : E3) :
    mfderiv (𝓡 4) (𝓡 4) (fun q : M ↦ A • q) p (gen p X) = gen (A • p) (rot A X) :=
  dA_genE hs A p X (hasMFDerivAt_smul hs A p)

end LorentzMetric.IsSphericallySymmetric

namespace ActionAux

omit [IsManifold (𝓡 4) ∞ M] [MulAction SO3 M] in
theorem mk_congr {q q' : M} (h : q = q') {w w' : E4} (hw : w = w') :
    (⟨q, w⟩ : TangentBundle (𝓡 4) M) = ⟨q', w'⟩ := by subst h; subst hw; rfl

theorem mfderiv_joint (hs : g.IsSphericallySymmetric) (p : M) (X : E3) {D : E3 × E4 →L[ℝ] E4}
    (hD : HasMFDerivAt (𝓘(ℝ, E3).prod (𝓡 4)) (𝓡 4) (fun x : E3 × M ↦ cayley x.1 • x.2)
      ((0 : E3), p) D) : D (X, 0) = (2 : ℝ) • genE p X := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E3) (𝓘(ℝ, E3).prod (𝓡 4)) (fun v : E3 ↦ (v, p)) 0
      ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] E4)) :=
    (hasMFDerivAt_id (0 : E3)).prodMk (hasMFDerivAt_const p (0 : E3))
  have h2 := HasMFDerivAt.comp (g := fun x : E3 × M ↦ cayley x.1 • x.2)
    (f := fun v : E3 ↦ (v, p)) (0 : E3) hD h1
  exact DFunLike.congr_fun (hasMFDerivAt_unique h2 (hasMFDerivAt_cayley hs p)) X

/-- The infinitesimal rotations are smooth vector fields. -/
theorem contMDiff_genSection (hs : g.IsSphericallySymmetric) (X : E3) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4)) ∞
      (fun p : M ↦ (⟨p, (2 : ℝ) • genE p X⟩ : TangentBundle (𝓡 4) M)) := by
  have h1 : ContMDiff (𝓡 4) (𝓘(ℝ, E3).tangent.prod (𝓡 4).tangent) ∞
      (fun p : M ↦ ((⟨0, X⟩, ⟨p, 0⟩) : TangentBundle 𝓘(ℝ, E3) E3 × TangentBundle (𝓡 4) M)) :=
    contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 4) : M → Type _))
  have h2 := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, E3)) (M := E3) (I' := 𝓡 4)
    (M' := M) (n := ∞)).comp h1
  have h3 := (hs.contMDiff_cayley.contMDiff_tangentMap (m := ∞) (by simp)).comp h2
  convert! h3 using 1
  funext p
  have h4 := (hs.contMDiff_cayley.mdifferentiable (by simp) ((0 : E3), p)).hasMFDerivAt
  exact (mk_congr (by simp [cayley_zero]) (mfderiv_joint hs p X h4)).symm

end ActionAux

namespace ActionAux

/-- `g p` as a bilinear form on the model space. -/
def gE (g : LorentzMetric M) (p : M) : E4 →L[ℝ] E4 →L[ℝ] ℝ := g.val p

/-- The metric on infinitesimal rotations. -/
def BB (g : LorentzMetric M) (p : M) (X Y : E3) : ℝ := gE g p (genE p X) (genE p Y)

theorem BB_eq (p : M) (X Y : E3) : BB g p X Y = g.val p (gen p X) (gen p Y) := rfl

theorem BB_single (p : M) (i j : Fin 3) :
    BB g p (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      g.val p (generator i p) (generator j p) := by
  unfold BB
  rw [genE_single, genE_single]
  rfl

theorem contMDiff_BB (hs : g.IsSphericallySymmetric) (X Y : E3) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : M ↦ BB g p X Y) := by
  have h : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun p : M ↦ g.val p ((2 : ℝ) • genE p X) ((2 : ℝ) • genE p Y)) := by
    intro p
    have h1 := (g.contMDiff p).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
      (contMDiff_genSection hs X p)
      (contMDiff_genSection hs Y p)
    rw [Bundle.contMDiffAt_section] at h1
    exact h1
  have h2 : (fun p : M ↦ BB g p X Y) = fun p : M ↦ (1 / 4 : ℝ) •
      (g.val p ((2 : ℝ) • genE p X) ((2 : ℝ) • genE p Y) : ℝ) := by
    funext p
    change gE g p (genE p X) (genE p Y) =
      (1 / 4 : ℝ) • gE g p ((2 : ℝ) • genE p X) ((2 : ℝ) • genE p Y)
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h2]
  exact ((contDiff_const (c := (1 / 4 : ℝ))).smul contDiff_id).contMDiff.comp h

theorem BB_add_left (p : M) (X X' Y : E3) : BB g p (X + X') Y = BB g p X Y + BB g p X' Y := by
  simp [BB]
theorem BB_smul_left (p : M) (c : ℝ) (X Y : E3) : BB g p (c • X) Y = c * BB g p X Y := by
  simp [BB]
theorem BB_symm (p : M) (X Y : E3) : BB g p X Y = BB g p Y X :=
  (g.isLorentzForm p).symm _ _
theorem BB_add_right (p : M) (X Y Y' : E3) : BB g p X (Y + Y') = BB g p X Y + BB g p X Y' := by
  simp [BB]
theorem BB_smul_right (p : M) (c : ℝ) (X Y : E3) : BB g p X (c • Y) = c * BB g p X Y := by
  simp [BB]

theorem BB_rot (hs : g.IsSphericallySymmetric) (A : SO3) (p : M) (X Y : E3) :
    BB g (A • p) (rot A X) (rot A Y) = BB g p X Y := by
  have h := hs.isometry A p (gen p X) (gen p Y)
  rw [hs.mfderiv_smul_gen, hs.mfderiv_smul_gen] at h
  exact h

theorem BB_nonneg (hs : g.IsSphericallySymmetric) (p : M) (X : E3) : 0 ≤ BB g p X X := by
  by_cases h : gen p X = 0
  · rw [BB_eq, h]; simp
  · rw [gen_apply] at h
    have := hs.spacelike p X.ofLp h
    rw [BB_eq, gen_apply]
    exact this.le

theorem gen_eq_zero_of_BB (hs : g.IsSphericallySymmetric) {p : M} {X : E3}
    (h : BB g p X X = 0) : gen p X = 0 := by
  by_contra h'
  rw [gen_apply] at h'
  have := hs.spacelike p X.ofLp h'
  rw [BB_eq, gen_apply] at h
  exact this.ne' h

/-- `r² = ½ ∑ᵢ B(eᵢ, eᵢ)`. -/
theorem areaRadius_eq (p : M) : g.areaRadius p =
    √((∑ i, BB g p (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) / 2) := by
  simp only [BB_single]; rfl

theorem areaRadius_sq (hs : g.IsSphericallySymmetric) (p : M) : g.areaRadius p ^ 2 =
    (∑ i, BB g p (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) / 2 := by
  rw [areaRadius_eq, Real.sq_sqrt]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ BB_nonneg hs p _) (by norm_num)

theorem areaRadius_nonneg (p : M) : 0 ≤ g.areaRadius p := Real.sqrt_nonneg _

theorem BB_expand (p : M) (X Y : E3) : BB g p X Y =
    ∑ i, ∑ j, X i * Y j *
      BB g p (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  conv_lhs => rw [← sum_single X, ← sum_single Y]
  simp only [Fin.sum_univ_three, BB_add_left, BB_add_right, BB_smul_left, BB_smul_right]
  ring

end ActionAux

namespace LorentzMetric.IsSphericallySymmetric

/-- The squared area radius `½ ∑ᵢ g(ξᵢ, ξᵢ)` is a smooth function on `M`. -/
theorem contMDiff_sum (hs : g.IsSphericallySymmetric) (i : Fin 3) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p : M ↦ g.val p (generator i p) (generator i p)) := by
  have := contMDiff_BB hs (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
  simpa only [BB_single] using this

end LorentzMetric.IsSphericallySymmetric

namespace ActionAux
theorem inner_single_single (j k : Fin 3) :
    (⟪EuclideanSpace.single j (1 : ℝ), EuclideanSpace.single k (1 : ℝ)⟫ : ℝ) =
      if j = k then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  simp

theorem rot_inv_single (A : SO3) (i j : Fin 3) :
    rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)) j = rot A (EuclideanSpace.single j (1 : ℝ)) i := by
  have h := inner_rot A (EuclideanSpace.single j (1 : ℝ))
    (rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)))
  rw [← rot_mul_apply, mul_inv_cancel, rot_one] at h
  rw [EuclideanSpace.inner_single_left] at h
  rw [ContinuousLinearMap.id_apply, EuclideanSpace.inner_single_right] at h
  simpa using h.symm

theorem sum_rot_mul (A : SO3) (j k : Fin 3) :
    ∑ i, rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)) j * rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)) k
      = if j = k then 1 else 0 := by
  rw [← inner_single_single, ← inner_rot A]
  simp only [rot_inv_single, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

theorem sum_BB_rot (A : SO3) (p : M) :
    ∑ i, BB g p (rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)))
        (rot A⁻¹ (EuclideanSpace.single i (1 : ℝ))) =
      ∑ i, BB g p (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := by
  have h : ∀ i, BB g p (rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)))
        (rot A⁻¹ (EuclideanSpace.single i (1 : ℝ))) = ∑ j, ∑ k,
          (rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)) j *
            rot A⁻¹ (EuclideanSpace.single i (1 : ℝ)) k) *
          BB g p (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) :=
    fun i ↦ BB_expand p _ _
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_rot_mul]
  simp

theorem contMDiff_sum' (hs : g.IsSphericallySymmetric) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞
      (fun p : M ↦ (∑ i, g.val p (generator i p) (generator i p)) / 2) := by
  have : (fun p : M ↦ (∑ i, g.val p (generator i p) (generator i p)) / 2) = fun p : M ↦
      (1 / 2 : ℝ) • (g.val p (generator 0 p) (generator 0 p) +
        g.val p (generator 1 p) (generator 1 p) + g.val p (generator 2 p) (generator 2 p)) := by
    funext p; rw [Fin.sum_univ_three, smul_eq_mul]; ring
  rw [this]
  exact ((contDiff_const (c := (1 / 2 : ℝ))).smul contDiff_id).contMDiff.comp
    (((hs.contMDiff_sum 0).add (hs.contMDiff_sum 1)).add (hs.contMDiff_sum 2))
end ActionAux

namespace LorentzMetric.IsSphericallySymmetric

theorem continuous_areaRadius (hs : g.IsSphericallySymmetric) : Continuous g.areaRadius :=
  Real.continuous_sqrt.comp (contMDiff_sum' hs).continuous

theorem contMDiffAt_areaRadius (hs : g.IsSphericallySymmetric) {p : M}
    (hp : 0 < g.areaRadius p) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ g.areaRadius p := by
  have h : (∑ i, g.val p (generator i p) (generator i p)) / 2 ≠ 0 := (Real.sqrt_pos.1 hp).ne'
  exact (Real.contDiffAt_sqrt h).contMDiffAt.comp p (contMDiff_sum' hs p)

theorem areaRadius_smul (hs : g.IsSphericallySymmetric) (A : SO3) (p : M) :
    g.areaRadius (A • p) = g.areaRadius p := by
  rw [areaRadius_eq, areaRadius_eq]
  congr 2
  rw [← sum_BB_rot A p]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← BB_rot hs A p, ← rot_mul_apply, mul_inv_cancel, rot_one]
  rfl

end LorentzMetric.IsSphericallySymmetric

namespace ActionAux

theorem hasMFDerivAt_curve (hs : g.IsSphericallySymmetric) (p : M) {f : ℝ → E3} {f' : E3} {a₀ : ℝ}
    (hf : HasDerivAt f f' a₀) (h0 : f a₀ = 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun a ↦ cayley (f a) • p) a₀
      (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℝ) • genE p f') : ℝ →L[ℝ] E4) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) f a₀ (ContinuousLinearMap.toSpanSingleton ℝ f') :=
    hf.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E3) (𝓡 4) (fun v : E3 ↦ cayley v • p) (f a₀)
      ((2 : ℝ) • genE p : E3 →L[ℝ] E4) := by
    rw [h0]; exact hasMFDerivAt_cayley hs p
  have h3 := HasMFDerivAt.comp (g := fun v : E3 ↦ cayley v • p) a₀ h2 h1
  have h4 : (((2 : ℝ) • genE p : E3 →L[ℝ] E4) ∘L (ContinuousLinearMap.toSpanSingleton ℝ f') :
      ℝ →L[ℝ] E4) = ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℝ) • genE p f') := by
    ext1
    simp
  exact h3.congr_mfderiv h4

theorem curve_deriv (hs : g.IsSphericallySymmetric) {p : M} {X : E3} (h : genE p X = 0)
    {b : ℝ → ℝ} {b' a₀ : ℝ} (hb : HasDerivAt b b' a₀) (hb0 : b a₀ = 0) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun a ↦ cayley (b a • X) • p) a₀ (0 : ℝ →L[ℝ] E4) := by
  have h1 := hasMFDerivAt_curve hs p (hb.smul_const X) (by rw [hb0, zero_smul])
  rw [map_smul, h, smul_zero, smul_zero] at h1
  refine h1.congr_mfderiv ?_
  ext1; simp

theorem genE_eq_zero_of_fix (hs : g.IsSphericallySymmetric) {p : M} {X : E3}
    (h : ∀ᶠ a : ℝ in 𝓝 0, cayley (a • X) • p = p) : genE p X = 0 := by
  have h1 : HasDerivAt (fun a : ℝ ↦ a • X) X 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const X
  have h2 := hasMFDerivAt_curve hs p h1 (by simp)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun _ : ℝ ↦ p) 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℝ) • genE p X) : ℝ →L[ℝ] E4) :=
    h2.congr_of_eventuallyEq_abuse (h.mono fun a ha ↦ ha.symm)
  have h5 : (ContinuousLinearMap.toSpanSingleton ℝ ((2 : ℝ) • genE p X) : ℝ →L[ℝ] E4) =
    (0 : ℝ →L[ℝ] E4) := hasMFDerivAt_unique h3 (hasMFDerivAt_const p (0 : ℝ))
  have h6 := DFunLike.congr_fun h5 (1 : ℝ)
  simpa using h6

theorem den_ne {a a₀ : ℝ} (ha : 0 < 1 + a * a₀) : (a - a₀) / (1 + a * a₀) * a₀ ≠ 1 := by
  intro h
  field_simp at h
  nlinarith [mul_self_nonneg a₀]

theorem unit_aux {a a₀ : ℝ} (ha : 0 < 1 + a * a₀) :
    (a₀ + (a - a₀) / (1 + a * a₀)) / (1 - a₀ * ((a - a₀) / (1 + a * a₀))) = a := by
  have h1 := den_ne ha
  have h2 : 1 - a₀ * ((a - a₀) / (1 + a * a₀)) ≠ 0 := by
    intro h; apply h1; linarith
  have h3 : 1 + a * a₀ ≠ 0 := ha.ne'
  rw [div_eq_iff h2]
  generalize hd : 1 + a * a₀ = d at *
  field_simp
  rw [← hd]
  ring

omit [MulAction SO3 M] in
/-- A curve in a manifold with vanishing velocity is constant. -/
theorem const_of_hasMFDerivAt_zero {c : ℝ → M}
    (hc : ∀ a, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) c a (0 : ℝ →L[ℝ] E4)) (a b : ℝ) : c a = c b := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq c).2 fun a₀ ↦ ?_) a b
  have h1 : ∀ᶠ a in 𝓝 a₀, c a ∈ (extChartAt (𝓡 4) (c a₀)).source :=
    (hc a₀).continuousAt.eventually (extChartAt_source_mem_nhds (c a₀))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ∀ a ∈ Metric.ball a₀ ε, HasFDerivAt (extChartAt (𝓡 4) (c a₀) ∘ c) (0 : ℝ →L[ℝ] E4) a := by
    intro a ha
    have h3 := (mdifferentiableAt_extChartAt (I := 𝓡 4)
      (by simpa using hb a ha : c a ∈ (chartAt E4 (c a₀)).source)).hasMFDerivAt
    have h4 := HasMFDerivAt.comp a h3 (hc a)
    have h5 := h4.hasFDerivAt
    have h6 : ∀ D : E4 →L[ℝ] E4, D ∘L (0 : ℝ →L[ℝ] E4) = 0 := fun D ↦ D.comp_zero
    exact h5.congr_fderiv (h6 _)
  have h7 : ∀ a ∈ Metric.ball a₀ ε, (extChartAt (𝓡 4) (c a₀) ∘ c) a =
      (extChartAt (𝓡 4) (c a₀) ∘ c) a₀ := by
    intro a ha
    exact Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball a₀ ε).isPreconnected
      (fun x hx ↦ (h2 x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (h2 x hx).fderiv) ha (Metric.mem_ball_self hε)
  filter_upwards [Metric.ball_mem_nhds a₀ hε] with a ha
  exact (extChartAt (𝓡 4) (c a₀)).injOn (hb a ha) (mem_extChartAt_source _) (h7 a ha)

theorem smul_eq_of_unit (hs : g.IsSphericallySymmetric) {p : M} {X : E3} (hX : ‖X‖ = 1)
    (h : genE p X = 0) (a : ℝ) : cayley (a • X) • p = p := by
  have key : ∀ a₀ : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun a ↦ cayley (a • X) • p) a₀
      (0 : ℝ →L[ℝ] E4) := by
    intro a₀
    have hpos : (1 + a₀ * a₀) ≠ 0 := by nlinarith [mul_self_nonneg a₀]
    have hd : HasDerivAt (fun a : ℝ ↦ (a - a₀) / (1 + a * a₀))
        (((1 : ℝ) * (1 + a₀ * a₀) - (a₀ - a₀) * (1 * a₀)) / (1 + a₀ * a₀) ^ 2) a₀ :=
      ((hasDerivAt_id a₀).sub_const a₀).fun_div
        (((hasDerivAt_id a₀).mul_const a₀).const_add 1) hpos
    have h1 := curve_deriv hs h hd (by simp)
    have h2 := HasMFDerivAt.comp a₀ (hasMFDerivAt_smul hs (cayley (a₀ • X))
      (cayley (((a₀ - a₀) / (1 + a₀ * a₀)) • X) • p)) h1
    have h3 : (fun a : ℝ ↦ cayley (a • X) • p) =ᶠ[𝓝 a₀]
        ((fun q : M ↦ cayley (a₀ • X) • q) ∘
          fun a : ℝ ↦ cayley (((a - a₀) / (1 + a * a₀)) • X) • p) := by
      have : ∀ᶠ a in 𝓝 a₀, 0 < 1 + a * a₀ := by
        have : ContinuousAt (fun a : ℝ ↦ 1 + a * a₀) a₀ := by fun_prop
        exact this.eventually (lt_mem_nhds (by nlinarith [mul_self_nonneg a₀]))
      filter_upwards [this] with a ha
      change cayley (a • X) • p = cayley (a₀ • X) • cayley (((a - a₀) / (1 + a * a₀)) • X) • p
      rw [smul_smul, cayley_smul_mul hX (by rw [mul_comm]; exact den_ne ha), unit_aux ha]
    refine (h2.congr_of_eventuallyEq_abuse h3).congr_mfderiv ?_
    have h6 : ∀ D : E4 →L[ℝ] E4, D ∘L (0 : ℝ →L[ℝ] E4) = 0 := fun D ↦ D.comp_zero
    exact h6 _
  have := const_of_hasMFDerivAt_zero key a 0
  simpa [cayley_zero] using this

/-- If the infinitesimal rotation `X` vanishes at `p`, then the rotations about `X` fix `p`. -/
theorem smul_eq_of_genE (hs : g.IsSphericallySymmetric) {p : M} {X : E3}
    (h : genE p X = 0) (a : ℝ) : cayley (a • X) • p = p := by
  by_cases hX : X = 0
  · simp [hX, cayley_zero]
  · have h1 := smul_eq_of_unit hs (X := ‖X‖⁻¹ • X) (p := p) (norm_smul_inv_norm hX)
      (by rw [map_smul, h, smul_zero]) (a * ‖X‖)
    rwa [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hX), mul_one] at h1

end ActionAux

namespace ActionAux

theorem cr0 (x y : E3) : cross x y 0 = x 1 * y 2 - x 2 * y 1 := by
  simp [cross, crossProduct]
theorem cr1 (x y : E3) : cross x y 1 = x 2 * y 0 - x 0 * y 2 := by
  simp [cross, crossProduct]
theorem cr2 (x y : E3) : cross x y 2 = x 0 * y 1 - x 1 * y 0 := by
  simp [cross, crossProduct]
theorem in3 (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
theorem e3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

theorem cross_smul_l (c : ℝ) (x y : E3) : cross (c • x) y = c • cross x y := by
  apply e3 <;> simp only [cr0, cr1, cr2, PiLp.smul_apply, smul_eq_mul] <;> ring
theorem cross_zero_r (x : E3) : cross x 0 = 0 := by
  apply e3 <;> simp [cr0, cr1, cr2]
theorem cross_self_z (x : E3) : cross x x = 0 := by
  apply e3 <;> simp only [cr0, cr1, cr2, PiLp.zero_apply] <;> ring
theorem cross_bac (a b c : E3) : cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  apply e3 <;>
    simp only [cr0, cr1, cr2, in3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
theorem inner_cross_l (x y : E3) : ⟪x, cross x y⟫ = 0 := by
  rw [in3, cr0, cr1, cr2]; ring
theorem inner_cross_r (x y : E3) : ⟪y, cross x y⟫ = 0 := by
  rw [in3, cr0, cr1, cr2]; ring

theorem eq_zero_of_cross {n : E3} (h : ∀ v, cross v n = 0) : n = 0 := by
  have h0 := h (EuclideanSpace.single 0 1)
  have h1 := h (EuclideanSpace.single 1 1)
  have a := congrArg (fun z : E3 ↦ z 1) h0
  have b := congrArg (fun z : E3 ↦ z 2) h0
  have c := congrArg (fun z : E3 ↦ z 2) h1
  simp only [cr1, cr2] at a b c
  apply e3 <;> simp at a b c ⊢ <;> assumption

/-- Rotations about `v` fix `n` if `v` is parallel to `n`. -/
theorem cayley_fix_of_cross {v n : E3} (h : cross v n = 0) : rot (cayley v) n = n := by
  rw [cayley_apply, h, cross_zero_r]; simp

theorem exists_orth {n : E3} (hn : ‖n‖ = 1) : ∃ b : E3, ‖b‖ = 1 ∧ ⟪n, b⟫ = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, cross v n ≠ 0 := by
    by_contra h
    push Not at h
    rw [eq_zero_of_cross h, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨‖cross v n‖⁻¹ • cross v n, norm_smul_inv_norm hv, ?_⟩
  rw [inner_smul_right, inner_cross_r, mul_zero]

theorem expand_frame {n b : E3} (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (h : ⟪n, b⟫ = 0) (X : E3) :
    X = ⟪n, X⟫ • n + ⟪b, X⟫ • b + ⟪cross n b, X⟫ • cross n b := by
  have hnn : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn]; norm_num
  have hbb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hbn : ⟪b, n⟫ = 0 := by rw [real_inner_comm]; exact h
  have hcc : ⟪cross n b, cross n b⟫ = 1 := by rw [inner_cross_cross, hnn, hbb, h]; norm_num
  have hnc := inner_cross_l n b
  have hbc := inner_cross_r n b
  have hcn : ⟪cross n b, n⟫ = 0 := by rw [real_inner_comm]; exact hnc
  have hcb : ⟪cross n b, b⟫ = 0 := by rw [real_inner_comm]; exact hbc
  rw [← sub_eq_zero]
  set Z := X - (⟪n, X⟫ • n + ⟪b, X⟫ • b + ⟪cross n b, X⟫ • cross n b) with hZ
  have h1 : ⟪n, Z⟫ = 0 := by
    simp only [hZ, inner_sub_right, inner_add_right, inner_smul_right, hnn, h, hnc]; ring
  have h2 : ⟪b, Z⟫ = 0 := by
    simp only [hZ, inner_sub_right, inner_add_right, inner_smul_right, hbb, hbn, hbc]; ring
  have h3 : ⟪cross n b, Z⟫ = 0 := by
    simp only [hZ, inner_sub_right, inner_add_right, inner_smul_right, hcc, hcn, hcb]; ring
  have h4 : cross Z (cross n b) = 0 := by
    rw [cross_bac, real_inner_comm, h2, real_inner_comm, h1]; simp
  have h5 := inner_cross_cross Z (cross n b) Z (cross n b)
  rw [h4, hcc, real_inner_comm, h3] at h5
  simpa using h5.symm

end ActionAux
namespace LorentzMetric.IsSphericallySymmetric

/-- The area radius vanishes exactly at the fixed points of the action. -/
theorem areaRadius_pos_iff (hs : g.IsSphericallySymmetric) (p : M) :
    0 < g.areaRadius p ↔ ¬ ∀ A : SO3, A • p = p := by
  constructor
  · intro h h'
    have h1 := areaRadius_sq hs p
    have h2 : ∀ X, BB g p X X = 0 := fun X ↦ by
      rw [BB, genE_eq_zero_of_fix hs (Filter.Eventually.of_forall fun a ↦ h' _)]; simp
    simp only [h2] at h1
    simp only [Finset.sum_const_zero, zero_div] at h1
    exact h.ne' (pow_eq_zero_iff two_ne_zero |>.1 h1)
  · intro h
    by_contra h'
    have h0 : g.areaRadius p = 0 := le_antisymm (not_lt.1 h') (areaRadius_nonneg p)
    have h1 := areaRadius_sq hs p
    have h2 : ∀ i, genE p (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      intro i
      apply gen_eq_zero_of_BB hs
      have h3 : ∑ i, BB g p (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = 0 := by
        rw [h0] at h1; linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ BB_nonneg hs p _).1 h3 i (Finset.mem_univ i)
    have h3 : ∀ X, genE p X = 0 := fun X ↦ by rw [genE_apply]; simp [h2]
    have h4 : ∀ v, cayley v • p = p := fun v ↦ by
      simpa using smul_eq_of_genE hs (h3 v) 1
    rcases hs.orbit p with h5 | ⟨f, hf, hf', n, rfl⟩
    · exact h h5
    · have h6 : (n : E3) = 0 := eq_zero_of_cross fun v ↦ cross_eq_zero_of_fix
        (Filter.Eventually.of_forall fun a ↦ by
          have h7 := hf' (cayley (a • v)) n ⟨rot (cayley (a • v)) n, by
            rw [mem_sphere_zero_iff_norm, norm_rot]; exact norm_eq_of_mem_sphere n⟩ rfl
          rw [h4] at h7
          exact congrArg Subtype.val (hf h7))
      have h8 := norm_eq_of_mem_sphere n
      rw [h6, norm_zero] at h8
      exact zero_ne_one h8

/-- The isotropy group of a point with `r > 0` is the group of rotations about an axis `n`. -/
theorem exists_axis (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p) :
    ∃ n : E3, ‖n‖ = 1 ∧ ∀ A : SO3, A • p = p ↔ rot A n = n := by
  rcases hs.orbit p with h | ⟨f, hf, hf', n, rfl⟩
  · exact absurd h ((hs.areaRadius_pos_iff p).1 hp)
  · refine ⟨n, norm_eq_of_mem_sphere n, fun A ↦ ?_⟩
    rw [← hf' A n ⟨rot A n, by
      rw [mem_sphere_zero_iff_norm, norm_rot]; exact norm_eq_of_mem_sphere n⟩ rfl]
    constructor
    · intro h; exact congrArg Subtype.val (hf h)
    · intro h; congr 1; exact Subtype.ext h

/-- The infinitesimal rotation `X` vanishes at `p` iff `X` is parallel to the axis of `p`. -/
theorem gen_eq_zero_iff (hs : g.IsSphericallySymmetric) {p : M} {n : E3} (hn : ‖n‖ = 1)
    (hstab : ∀ A : SO3, A • p = p ↔ rot A n = n) (X : E3) : gen p X = 0 ↔ cross X n = 0 := by
  constructor
  · intro h
    exact cross_eq_zero_of_fix (Filter.Eventually.of_forall fun a ↦
      (hstab _).1 (smul_eq_of_genE hs h a))
  · intro h
    exact genE_eq_zero_of_fix hs (Filter.Eventually.of_forall fun a ↦
      (hstab _).2 (cayley_fix_of_cross (by rw [cross_smul_l, h, smul_zero])))

end LorentzMetric.IsSphericallySymmetric

namespace ActionAux

theorem inner_cross_self {n : E3} (hn : ‖n‖ = 1) (X Y : E3) :
    ⟪cross X n, cross Y n⟫ = ⟪X, Y⟫ - ⟪n, X⟫ * ⟪n, Y⟫ := by
  rw [inner_cross_cross, real_inner_self_eq_norm_sq, hn, real_inner_comm X n]
  ring

theorem inner_frame {n b : E3} (hn : ‖n‖ = 1) (hb : ‖b‖ = 1) (h : ⟪n, b⟫ = 0) (X Y : E3) :
    ⟪cross X n, cross Y n⟫ = ⟪b, X⟫ * ⟪b, Y⟫ + ⟪cross n b, X⟫ * ⟪cross n b, Y⟫ := by
  rw [inner_cross_self hn]
  have h1 : ⟪X, Y⟫ = ⟪⟪n, X⟫ • n + ⟪b, X⟫ • b + ⟪cross n b, X⟫ • cross n b, Y⟫ := by
    rw [← expand_frame hn hb h X]
  rw [h1]
  simp only [inner_add_left, inner_smul_left, conj_trivial]
  ring

theorem BB_neg_right (p : M) (X Y : E3) : BB g p X (-Y) = -BB g p X Y := by
  simp [BB]

/-- The metric on the orbit of `p` is a multiple of the round metric. -/
theorem BB_scalar (hs : g.IsSphericallySymmetric) {p : M} {n : E3} (hn : ‖n‖ = 1)
    (hstab : ∀ A : SO3, A • p = p ↔ rot A n = n) :
    ∃ c : ℝ, ∀ X Y : E3, BB g p X Y = c * ⟪cross X n, cross Y n⟫ := by
  obtain ⟨b, hb, hnb⟩ := exists_orth hn
  obtain ⟨Q, hQ, hQ'⟩ := exists_quarterTurn hn
  have hinv : ∀ X Y, BB g p (rot Q X) (rot Q Y) = BB g p X Y := by
    intro X Y
    have h := BB_rot hs Q p X Y
    rwa [(hstab Q).2 hQ] at h
  have hQb : rot Q b = cross n b := hQ' b hnb
  have hQc : rot Q (cross n b) = -b := by
    rw [hQ' _ (inner_cross_l n b), cross_bac, hnb, real_inner_self_eq_norm_sq, hn]; simp
  have h1 : BB g p (cross n b) (cross n b) = BB g p b b := by
    have := hinv b b; rwa [hQb] at this
  have h2 : BB g p b (cross n b) = 0 := by
    have := hinv b (cross n b)
    rw [hQb, hQc, BB_neg_right, BB_symm] at this
    linarith
  have h2' : BB g p (cross n b) b = 0 := by rw [BB_symm, h2]
  have hgn : genE p n = 0 := (hs.gen_eq_zero_iff hn hstab n).2 (cross_self_z n)
  have h3 : ∀ X, BB g p n X = 0 := fun X ↦ by rw [BB, hgn]; simp
  have h3' : ∀ X, BB g p X n = 0 := fun X ↦ by rw [BB_symm, h3]
  refine ⟨BB g p b b, fun X Y ↦ ?_⟩
  rw [inner_frame hn hb hnb]
  conv_lhs => rw [expand_frame hn hb hnb X, expand_frame hn hb hnb Y]
  simp only [BB_add_left, BB_add_right, BB_smul_left, BB_smul_right, h3, h3', h1, h2, h2']
  ring

end ActionAux
namespace LorentzMetric.IsSphericallySymmetric

/-- The metric on the orbits is `r²` times the round metric. -/
theorem metric_gen (hs : g.IsSphericallySymmetric) {p : M} {n : E3} (hn : ‖n‖ = 1)
    (hstab : ∀ A : SO3, A • p = p ↔ rot A n = n) (X Y : E3) :
    g.val p (gen p X) (gen p Y) = g.areaRadius p ^ 2 * ⟪cross X n, cross Y n⟫ := by
  obtain ⟨c, hc⟩ := BB_scalar hs hn hstab
  have h1 : g.areaRadius p ^ 2 = c := by
    rw [areaRadius_sq hs p]
    have h3 : ∀ i : Fin 3, ⟪n, EuclideanSpace.single i (1 : ℝ)⟫ = n i := by
      intro i; rw [EuclideanSpace.inner_single_right]; simp
    simp only [hc, inner_cross_self hn, Fin.sum_univ_three, inner_single_single, h3, ite_true]
    have h2 := in3 n n
    rw [real_inner_self_eq_norm_sq, hn] at h2
    linear_combination (c / 2) * h2
  rw [h1, ← hc]; rfl

end LorentzMetric.IsSphericallySymmetric

namespace ActionAux

/-- The projection onto the axis of `q`, `N Nᵀ = 1 - S / r²` with `S` the metric on the
infinitesimal rotations. -/
def PP (g : LorentzMetric M) (i k : Fin 3) (q : M) : ℝ :=
  (if i = k then 1 else 0) - BB g q (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single k (1 : ℝ)) * (g.areaRadius q ^ 2)⁻¹

theorem PP_eq (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p) {n : E3}
    (hn : ‖n‖ = 1) (hstab : ∀ A : SO3, A • p = p ↔ rot A n = n) (i k : Fin 3) :
    PP g i k p = n i * n k := by
  have h3 : ∀ i : Fin 3, ⟪n, EuclideanSpace.single i (1 : ℝ)⟫ = n i := by
    intro i; rw [EuclideanSpace.inner_single_right]; simp
  have h : g.areaRadius p ^ 2 ≠ 0 := by positivity
  unfold PP
  rw [BB_eq, hs.metric_gen hn hstab, inner_cross_self hn, h3, h3, inner_single_single]
  field_simp
  ring

theorem contMDiffAt_PP (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p)
    (i k : Fin 3) : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (PP g i k) p := by
  have h1 := contMDiff_BB hs (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) p
  have h2 := hs.contMDiffAt_areaRadius hp
  have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ (if i = k then 1 else 0) - x.1 * (x.2 ^ 2)⁻¹)
      (BB g p (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)),
        g.areaRadius p) := by
    refine contDiffAt_const.sub (contDiffAt_fst.mul ((contDiffAt_snd.pow 2).inv ?_))
    exact pow_ne_zero 2 hp.ne'
  have h4 := h1.prodMk_space h2
  exact ContMDiffAt.comp (g := fun x : ℝ × ℝ ↦ (if i = k then 1 else 0) - x.1 * (x.2 ^ 2)⁻¹) p
    h3.contMDiffAt h4

/-- The axis field. -/
def NN (g : LorentzMetric M) (k : Fin 3) (q : M) : E3 :=
  WithLp.toLp 2 (fun i ↦ PP g i k q * (√(PP g k k q))⁻¹)

theorem contMDiffAt_NN (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p)
    {k : Fin 3} (hk : 0 < PP g k k p) : ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ (NN g k) p := by
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) ∞
      (fun q ↦ (fun i ↦ PP g i k q * (√(PP g k k q))⁻¹ : Fin 3 → ℝ)) p := by
    rw [contMDiffAt_pi_module_iff]
    intro i
    have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ ↦ x.1 * (√x.2)⁻¹) (PP g i k p, PP g k k p) := by
      refine contDiffAt_fst.mul ((contDiffAt_snd.sqrt hk.ne').inv ?_)
      exact (Real.sqrt_pos.2 hk).ne'
    exact h3.contMDiffAt.comp p ((contMDiffAt_PP hs hp i k).prodMk_space (contMDiffAt_PP hs hp k k))
  exact (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (n := ∞)
    (E := fun _ : Fin 3 ↦ ℝ)).contMDiff.contMDiffAt.comp p h1

/-- On `{r > 0, P_kk > 0}` the field `NN` is a unit axis. -/
theorem NN_spec (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p)
    {k : Fin 3} (hk : 0 < PP g k k p) :
    ‖NN g k p‖ = 1 ∧ ∀ A : SO3, A • p = p ↔ rot A (NN g k p) = NN g k p := by
  obtain ⟨n, hn, hstab⟩ := hs.exists_axis hp
  have h1 : NN g k p = (n k * (√(PP g k k p))⁻¹) • n := by
    ext i
    change PP g i k p * (√(PP g k k p))⁻¹ = (n k * (√(PP g k k p))⁻¹) * n i
    rw [PP_eq hs hp hn hstab i k]; ring
  have h2 : (n k * (√(PP g k k p))⁻¹) ^ 2 = 1 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hk.le]
    rw [PP_eq hs hp hn hstab k k] at hk ⊢
    rw [← pow_two, mul_inv_cancel₀]
    intro h; rw [← pow_two, h] at hk; exact lt_irrefl _ hk
  have h3 : n k * (√(PP g k k p))⁻¹ ≠ 0 := by
    intro h; rw [h] at h2; norm_num at h2
  rw [h1]
  constructor
  · have h4 : (‖(n k * (√(PP g k k p))⁻¹) • n‖) ^ 2 = 1 := by
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs, h2]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
  · intro A
    rw [hstab, map_smul, smul_right_inj h3]

theorem NN_smul (hs : g.IsSphericallySymmetric) {k : Fin 3} {A : SO3} {q : M}
    (h1 : 0 < g.areaRadius q) (h2 : 0 < PP g k k q) (h3 : 0 < PP g k k (A • q))
    (h4 : 0 < (⟪NN g k (A • q), rot A (NN g k q)⟫ : ℝ)) :
    NN g k (A • q) = rot A (NN g k q) := by
  obtain ⟨a1, a2⟩ := NN_spec hs h1 h2
  obtain ⟨b1, b2⟩ := NN_spec hs (by rwa [hs.areaRadius_smul]) h3
  have h := eq_or_eq_neg_of_stabilizer (n := rot A (NN g k q)) (n' := NN g k (A • q))
    (by rw [norm_rot, a1]) b1 (fun B hB ↦ by
      rw [← b2]
      have h5 : rot (A⁻¹ * B * A) (NN g k q) = NN g k q := by
        rw [rot_mul_apply, rot_mul_apply, hB, rot_inv_apply]
      rw [← a2, mul_smul, mul_smul, inv_smul_eq_iff] at h5
      exact h5)
  rcases h with h | h
  · exact h
  · rw [h, inner_neg_left, real_inner_self_eq_norm_sq, norm_rot, a1] at h4
    norm_num at h4

theorem continuous_cross : Continuous fun x : E3 × E3 ↦ cross x.1 x.2 := by
  unfold cross
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp [crossProduct] <;> fun_prop

theorem continuous_rot_cayley : Continuous fun x : E3 × E3 ↦ rot (cayley x.1) x.2 := by
  have h : (fun x : E3 × E3 ↦ rot (cayley x.1) x.2) = fun x : E3 × E3 ↦
      x.2 + (2 / (1 + ‖x.1‖ ^ 2)) • (cross x.1 x.2 + cross x.1 (cross x.1 x.2)) := by
    funext x; exact cayley_apply _ _
  rw [h]
  have h1 : Continuous fun x : E3 × E3 ↦ cross x.1 (cross x.1 x.2) :=
    continuous_cross.comp (continuous_fst.prodMk continuous_cross)
  have h2 : Continuous fun x : E3 × E3 ↦ 2 / (1 + ‖x.1‖ ^ 2) :=
    continuous_const.div (by fun_prop) (fun x ↦ by positivity)
  exact continuous_snd.add (h2.smul (continuous_cross.add h1))

theorem continuousAt_rot_cayley {X : Type*} [TopologicalSpace X] {f h : X → E3} {x : X}
    (hf : ContinuousAt f x) (hh : ContinuousAt h x) :
    ContinuousAt (fun y ↦ rot (cayley (f y)) (h y)) x :=
  ContinuousAt.comp (g := fun x : E3 × E3 ↦ rot (cayley x.1) x.2) (f := fun y ↦ (f y, h y))
    continuous_rot_cayley.continuousAt (hf.prodMk hh)

theorem eventually_good (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p)
    {k : Fin 3} (hk : 0 < PP g k k p) :
    ∀ᶠ q in 𝓝 p, 0 < g.areaRadius q ∧ 0 < PP g k k q :=
  (hs.continuous_areaRadius.continuousAt.eventually (lt_mem_nhds hp)).and
    ((contMDiffAt_PP hs hp k k).continuousAt.eventually (lt_mem_nhds hk))

theorem NN_near_one (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p)
    {k : Fin 3} (hk : 0 < PP g k k p) :
    ∀ᶠ x : E3 × M in 𝓝 (0, p), NN g k (cayley x.1 • x.2) = rot (cayley x.1) (NN g k x.2) := by
  have h0 : cayley (0 : E3) • p = p := by rw [cayley_zero, one_smul]
  have hc : Filter.Tendsto (fun x : E3 × M ↦ cayley x.1 • x.2) (𝓝 (0, p)) (𝓝 p) := by
    have := hs.contMDiff_cayley.continuous.tendsto ((0 : E3), p)
    simpa only [h0] using this
  have hsnd : Filter.Tendsto (fun x : E3 × M ↦ x.2) (𝓝 (0, p)) (𝓝 p) :=
    continuous_snd.tendsto ((0 : E3), p)
  have hN : ContinuousAt (NN g k) p := (contMDiffAt_NN hs hp hk).continuousAt
  have a1 : Filter.Tendsto (fun x : E3 × M ↦ NN g k (cayley x.1 • x.2)) (𝓝 (0, p))
      (𝓝 (NN g k p)) := hN.tendsto.comp hc
  have a2 : ContinuousAt (fun x : E3 × M ↦ NN g k x.2) (0, p) := hN.tendsto.comp hsnd
  have a3 : ContinuousAt (fun x : E3 × M ↦ rot (cayley x.1) (NN g k x.2)) (0, p) :=
    continuousAt_rot_cayley continuous_fst.continuousAt a2
  have a4 : Filter.Tendsto (fun x : E3 × M ↦ rot (cayley x.1) (NN g k x.2)) (𝓝 (0, p))
      (𝓝 (NN g k p)) := by
    have := a3.tendsto
    simpa only [cayley_zero, rot_one, ContinuousLinearMap.id_apply] using this
  have h3 := a1.inner a4 (𝕜 := ℝ)
  have h4 : ∀ᶠ x : E3 × M in 𝓝 (0, p),
      0 < (⟪NN g k (cayley x.1 • x.2), rot (cayley x.1) (NN g k x.2)⟫ : ℝ) := by
    refine h3.eventually (lt_mem_nhds ?_)
    rw [real_inner_self_eq_norm_sq, (NN_spec hs hp hk).1]
    norm_num
  have hU := eventually_good hs hp hk
  filter_upwards [hc.eventually hU, hsnd.eventually hU, h4] with x a1 a2 a3
  exact NN_smul hs a2.1 a2.2 a1.2 a3

theorem NN_near_stab (hs : g.IsSphericallySymmetric) {q : M} (hq : 0 < g.areaRadius q)
    {k : Fin 3} (hk : 0 < PP g k k q) {A : SO3} (hA : A • q = q) :
    ∀ᶠ q' in 𝓝 q, NN g k (A • q') = rot A (NN g k q') := by
  have hc : Filter.Tendsto (fun q' : M ↦ A • q') (𝓝 q) (𝓝 q) := by
    have := (hs.contMDiff_smul A).continuous.tendsto q
    simpa only [hA] using this
  have hN : ContinuousAt (NN g k) q := (contMDiffAt_NN hs hq hk).continuousAt
  obtain ⟨b1, b2⟩ := NN_spec hs hq hk
  have a1 : Filter.Tendsto (fun q' : M ↦ NN g k (A • q')) (𝓝 q) (𝓝 (NN g k q)) :=
    hN.tendsto.comp hc
  have a2 : Filter.Tendsto (fun q' : M ↦ rot A (NN g k q')) (𝓝 q) (𝓝 (NN g k q)) := by
    have := ((rot A).continuous.tendsto (NN g k q)).comp hN.tendsto
    rwa [(b2 A).1 hA] at this
  have h3 := a1.inner a2 (𝕜 := ℝ)
  have h4 : ∀ᶠ q' in 𝓝 q, 0 < (⟪NN g k (A • q'), rot A (NN g k q')⟫ : ℝ) := by
    refine h3.eventually (lt_mem_nhds ?_)
    rw [real_inner_self_eq_norm_sq, b1]
    norm_num
  have hU := eventually_good hs hq hk
  filter_upwards [hc.eventually hU, hU, h4] with q' a1 a2 a3
  exact NN_smul hs a2.1 a2.2 a1.2 a3

end ActionAux
namespace LorentzMetric.IsSphericallySymmetric

/-- **The axis field.** Near a point with `r > 0` the axis of the isotropy group can be chosen
smoothly and equivariantly. -/
theorem exists_axisField (hs : g.IsSphericallySymmetric) {p : M} (hp : 0 < g.areaRadius p) :
    ∃ N : M → E3, (∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ, E3) ∞ N q) ∧
      (∀ᶠ q in 𝓝 p, ‖N q‖ = 1 ∧ ∀ A : SO3, A • q = q ↔ rot A (N q) = N q) ∧
      (∀ᶠ x : E3 × M in 𝓝 (0, p), N (cayley x.1 • x.2) = rot (cayley x.1) (N x.2)) ∧
      ∀ᶠ q in 𝓝 p, ∀ A : SO3, A • q = q → ∀ᶠ q' in 𝓝 q, N (A • q') = rot A (N q') := by
  obtain ⟨n, hn, hstab⟩ := hs.exists_axis hp
  obtain ⟨k, hk⟩ : ∃ k, n k ≠ 0 := by
    by_contra h
    push Not at h
    have : n = 0 := by ext i; exact h i
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have hk0 : 0 < PP g k k p := by
    rw [PP_eq hs hp hn hstab]; exact mul_self_pos.2 hk
  have hU := eventually_good hs hp hk0
  exact ⟨NN g k, hU.mono fun q hq ↦ contMDiffAt_NN hs hq.1 hq.2,
    hU.mono fun q hq ↦ NN_spec hs hq.1 hq.2, NN_near_one hs hp hk0,
    hU.mono fun q hq A hA ↦ NN_near_stab hs hq.1 hq.2 hA⟩

end LorentzMetric.IsSphericallySymmetric

end Birkhoff
