import TrappedSurfaceFormation.FlatDevelopmentPullback
import TrappedSurfaceFormation.FlatDevelopmentReparam
import TrappedSurfaceFormation.CurvatureSymmetry
import TrappedSurfaceFormation.Example
import TrappedSurfaceFormation.Trapped

/-!
# Minkowski space as a vacuum development of the light cone data

For `0 < a < r₀` we construct a spacetime on `ℝ × ℝ × S²` in double null gauge, which on a
neighbourhood of the slab `0 ≤ u ≤ a`, `0 ≤ v` is

  `g = -2 (du ⊗ dv + dv ⊗ du) + (r₀ - u + v)² γ̊`,

that is `Ω = 1`, `b = 0`. It is the pullback of the Minkowski metric under
`(u, v, θ) ↦ (U u + W v, (r₀ - U u + W v) θ)`, where `U`, `W` are the identity near the slab and make
the radius positive everywhere (`Reparam`). So it is Ricci flat everywhere, and:

* `flat_isDevelopment`: it is a development of `minkowskiDatum`;
* `flat_slabBounds`: it satisfies `SlabBounds` with a constant that depends only on `r₀ - a`;
* `flat_not_trapped`: no sphere `S_{u,v}` in it is a closed trapped surface.
-/

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff RealInnerProductSpace Matrix

noncomputable section

namespace ShortPulse

open Lorentzian FlatPull

/-! ### Ricci flatness of the pullback -/

section Ricci

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {Φ : Cyl → V}

/-- The curvature of the pullback connection vanishes. -/
theorem pull_curvature (hΦ : IsLocal IC Φ) {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : IsMink η)
    (T : V) (hT : η T T < 0) (p : Cyl) (a b c : TangentSpace IC p) :
    (spacetime hΦ hη T hT).connection.extendCurvature p a b c = 0 := by
  rw [Null.curv_eq']
  change conn hΦ (fun q ↦ conn hΦ (fld p c) q (fld p b q)) p a -
    conn hΦ (fun q ↦ conn hΦ (fld p c) q (fld p a q)) p b = 0
  apply (hΦ.inv p).injective
  rw [map_sub, map_zero, d_conn, d_conn]
  have hhat : ∀ x : TangentSpace IC p, hat Φ (fun q ↦ conn hΦ (fld p c) q (fld p x q)) =
      fun q ↦ mvfderiv IC (hat Φ (fld p c)) q (fld p x q) := fun x ↦
    funext fun q ↦ d_conn hΦ _ q _
  have hs : ContMDiffAt IC 𝓘(ℝ, V) ∞ (hat Φ (fld p c)) p :=
    contMDiffAt_hat (hΦ.smooth p) (contMDiffAt_fld p c)
  have hs2 : ∀ x : TangentSpace IC p, MDifferentiableAt IC 𝓘(ℝ, V)
      (fun q ↦ mvfderiv IC (hat Φ (fld p c)) q (fld p x q)) p := by
    intro x
    exact mdifferentiableAt_hat hs ((contMDiffAt_fld p x).mdifferentiableAt (by simp))
  rw [hhat, hhat]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ ↦ ?_
  have hℓ : ContMDiffAt IC 𝓘(ℝ, ℝ) ∞ (fun q ↦ ℓ (hat Φ (fld p c) q)) p :=
    ℓ.contMDiff.contMDiffAt.comp p hs
  have hd1 : ∀ᶠ q in 𝓝 p, MDifferentiableAt IC 𝓘(ℝ, V) (hat Φ (fld p c)) q := by
    have h0 : ContMDiffAt IC 𝓘(ℝ, V) 1 (hat Φ (fld p c)) p := hs.of_le (by simp)
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp h0] with q hq
    exact hq.mdifferentiableAt (by simp)
  have hpush : ∀ {f : Cyl → V} {q : Cyl} (_ : MDifferentiableAt IC 𝓘(ℝ, V) f q)
      (z : TangentSpace IC q),
      (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ ℓ (f q)) q z : ℝ) = ℓ (mvfderiv IC f q z) := by
    intro f q hf z
    have h : HasMFDerivAt IC 𝓘(ℝ, ℝ) (fun q ↦ ℓ (f q)) q _ :=
      HasMFDerivAt.comp q (g := ℓ) ℓ.hasFDerivAt.hasMFDerivAt hf.hasMFDerivAt
    exact congrArg (fun L : (ℝ × ℝ × E2) →L[ℝ] ℝ ↦ L z) h.mfderiv
  have h2 : ∀ x y : TangentSpace IC p,
      (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ ℓ (hat Φ (fld p c) q)) q
        (fld p x q)) p y : ℝ) =
      ℓ (mvfderiv IC (fun q ↦ mvfderiv IC (hat Φ (fld p c)) q (fld p x q)) p y) := by
    intro x y
    rw [← hpush (hs2 x)]
    have he : (fun q ↦ (mfderiv IC 𝓘(ℝ, ℝ) (fun q ↦ ℓ (hat Φ (fld p c) q)) q (fld p x q) : ℝ))
        =ᶠ[𝓝 p] fun q ↦ ℓ (mvfderiv IC (hat Φ (fld p c)) q (fld p x q)) := by
      filter_upwards [hd1] with q hq using hpush hq _
    exact congrArg (fun L : (ℝ × ℝ × E2) →L[ℝ] ℝ ↦ L y) he.mfderiv_eq
  have h3 := Null.mfderiv_comm hℓ a b
  rw [map_sub]
  exact sub_eq_zero.2 ((h2 b a).symm.trans (h3.trans (h2 a b)))

/-- **The pullback of a flat spacetime is Ricci flat.** -/
theorem pull_ricci (hΦ : IsLocal IC Φ) {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : IsMink η)
    (T : V) (hT : η T T < 0) (p : Cyl) (b c : TangentSpace IC p) :
    (spacetime hΦ hη T hT).ricci p b c = 0 := by
  change ∑ i, (Module.finBasis ℝ (TangentSpace IC p)).coord i
    ((spacetime hΦ hη T hT).connection.extendCurvature p _ b c) = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [pull_curvature, map_zero]

theorem pull_conn (hΦ : IsLocal IC Φ) {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : IsMink η)
    (T : V) (hT : η T T < 0) (Y : Π q : Cyl, TangentSpace IC q) (p : Cyl)
    (z y : TangentSpace IC p) :
    (spacetime hΦ hη T hT).g p ((spacetime hΦ hη T hT).connection Y p z) y =
      η (mvfderiv IC (hat Φ Y) p z) (mvfderiv IC Φ p y) := by
  change form IC Φ η p (conn hΦ Y p z) y = _
  rw [form_apply, d_conn]

end Ricci

/-! ### Minkowski space and polar maps -/

/-- The Minkowski form `-t t' + ⟨x, x'⟩` on `ℝ × ℝ³`. -/
def mink : (ℝ × E3) →L[ℝ] (ℝ × E3) →L[ℝ] ℝ :=
  ip.bilinearComp (ContinuousLinearMap.snd ℝ ℝ E3)
      (ContinuousLinearMap.snd ℝ ℝ E3) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E3)
      (ContinuousLinearMap.fst ℝ ℝ E3)

theorem mink_apply (x y : ℝ × E3) : mink x y = ⟪x.2, y.2⟫ - x.1 * y.1 := rfl

theorem isMink_mink : IsMink mink where
  symm v w := by rw [mink_apply, mink_apply, real_inner_comm, mul_comm]
  sig := by
    refine ⟨(1, 0), by simp [mink_apply], fun w hw hne ↦ ?_⟩
    have h1 : w.1 = 0 := by simpa [mink_apply] using hw
    have h2 : w.2 ≠ 0 := fun h ↦ hne (Prod.ext h1 h)
    rw [mink_apply, h1]
    simpa using real_inner_self_pos.2 h2

theorem mink_time : mink ((1, 0) : ℝ × E3) (1, 0) < 0 := by simp [mink_apply]

/-- The map `(u, v, θ) ↦ (A (u, v), B (u, v) θ)`. -/
def polar (A B : ℝ × ℝ → ℝ) (q : Cyl) : ℝ × E3 :=
  (A (q.1, q.2.1), B (q.1, q.2.1) • (q.2.2 : E3))

theorem contMDiff_polar {A B : ℝ × ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    ContMDiff IC 𝓘(ℝ, ℝ × E3) ∞ (polar A B) := by
  have h1 : ContMDiff IC 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : Cyl ↦ (q.1, q.2.1)) :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have h2 : ContMDiff IC 𝓘(ℝ, E3) ∞ (fun q : Cyl ↦ (q.2.2 : E3)) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_snd)
  exact (hA.contMDiff.comp h1).prodMk_space ((hB.contMDiff.comp h1).smul h2)

theorem mvfderiv_polar {A B : ℝ × ℝ → ℝ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (p : Cyl) (α β : ℝ) (w : TangentSpace (𝓡 2) p.2.2) :
    mvfderiv IC (polar A B) p ((α, β, w) : ℝ × ℝ × E2) =
      (fderiv ℝ A (p.1, p.2.1) (α, β),
        fderiv ℝ B (p.1, p.2.1) (α, β) • (p.2.2 : E3) + B (p.1, p.2.1) • dincl p.2.2 w) := by
  have h1 : HasMFDerivAt IC 𝓘(ℝ, ℝ) (fun q : Cyl ↦ q.1) p
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × E2)) := hasMFDerivAt_fst p
  have h2 : HasMFDerivAt IC (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q : Cyl ↦ q.2) p
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2)) := hasMFDerivAt_snd p
  have h3 : HasMFDerivAt IC 𝓘(ℝ, ℝ) (fun q : Cyl ↦ q.2.1) p
      ((ContinuousLinearMap.fst ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2))) :=
    (hasMFDerivAt_fst p.2).comp p h2
  have h4 : HasMFDerivAt IC (𝓡 2) (fun q : Cyl ↦ q.2.2) p
      ((ContinuousLinearMap.snd ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2))) :=
    (hasMFDerivAt_snd p.2).comp p h2
  have h5 : HasMFDerivAt IC 𝓘(ℝ, ℝ × ℝ) (fun q : Cyl ↦ (q.1, q.2.1)) p
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × E2)).prod
        ((ContinuousLinearMap.fst ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2)))) := ⟨h1.1.prodMk h3.1, h1.2.prodMk h3.2⟩
  have hi : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) p.2.2 (dincl p.2.2) :=
    ((contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiable (by simp) p.2.2).hasMFDerivAt
  have h6 : HasMFDerivAt IC 𝓘(ℝ, E3) (fun q : Cyl ↦ (q.2.2 : E3)) p
      ((show E2 →L[ℝ] E3 from dincl p.2.2).comp
        ((ContinuousLinearMap.snd ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2)))) :=
    hi.comp p h4
  have h7 : HasMFDerivAt IC 𝓘(ℝ, (ℝ × ℝ) × E3)
      (fun q : Cyl ↦ ((q.1, q.2.1), (q.2.2 : E3))) p
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × E2)).prod
        ((ContinuousLinearMap.fst ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2)))).prod
        ((show E2 →L[ℝ] E3 from dincl p.2.2).comp
          ((ContinuousLinearMap.snd ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2))))) := ⟨h5.1.prodMk h6.1, h5.2.prodMk h6.2⟩
  have h8 : HasFDerivAt (fun z : (ℝ × ℝ) × E3 ↦ (A z.1, B z.1 • z.2)) _
      ((p.1, p.2.1), (p.2.2 : E3)) :=
    (HasFDerivAt.comp (g := A) (f := fun z : (ℝ × ℝ) × E3 ↦ z.1) ((p.1, p.2.1), (p.2.2 : E3))
      (hA (p.1, p.2.1)).hasFDerivAt hasFDerivAt_fst).prodMk
      ((HasFDerivAt.comp (g := B) (f := fun z : (ℝ × ℝ) × E3 ↦ z.1) ((p.1, p.2.1), (p.2.2 : E3))
        (hB (p.1, p.2.1)).hasFDerivAt hasFDerivAt_fst).smul hasFDerivAt_snd)
  have h9 : HasMFDerivAt IC 𝓘(ℝ, ℝ × E3) (polar A B) p _ :=
    HasMFDerivAt.comp p (g := fun z : (ℝ × ℝ) × E3 ↦ (A z.1, B z.1 • z.2)) h8.hasMFDerivAt h7
  have h10 := congrArg (fun L : (ℝ × ℝ × E2) →L[ℝ] (ℝ × E3) ↦ L (α, β, w)) h9.mfderiv
  refine h10.trans (Prod.ext rfl ?_)
  exact add_comm _ _

/-- The function `c + s f(u) + g(v)`. -/
def comb (c s : ℝ) (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := c + s * f z.1 + g z.2

theorem contDiff_comb (c s : ℝ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (comb c s f g) :=
  (contDiff_const.add (contDiff_const.mul (hf.comp contDiff_fst))).add (hg.comp contDiff_snd)

theorem fderiv_comb (c s : ℝ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : ℝ × ℝ) (α β : ℝ) :
    fderiv ℝ (comb c s f g) z (α, β) = s * deriv f z.1 * α + deriv g z.2 * β := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ f z.1) _ z :=
    (hf.differentiable (by simp) z.1).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ g z.2) _ z :=
    (hg.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt.comp z hasFDerivAt_snd
  have h3 : HasFDerivAt (comb c s f g) _ z := ((h1.const_mul s).const_add c).add h2
  rw [h3.fderiv]
  simp
  ring

theorem mvfderiv_polar_comb (c s c' s' : ℝ) {f g f' g' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf' : ContDiff ℝ ∞ f') (hg' : ContDiff ℝ ∞ g') (p : Cyl)
    (α β : ℝ) (w : TangentSpace (𝓡 2) p.2.2) :
    mvfderiv IC (polar (comb c s f g) (comb c' s' f' g')) p ((α, β, w) : ℝ × ℝ × E2) =
      (s * deriv f p.1 * α + deriv g p.2.1 * β,
        (s' * deriv f' p.1 * α + deriv g' p.2.1 * β) • (p.2.2 : E3) +
          comb c' s' f' g' (p.1, p.2.1) • dincl p.2.2 w) := by
  rw [mvfderiv_polar ((contDiff_comb c s hf hg).differentiable (by simp))
    ((contDiff_comb c' s' hf' hg').differentiable (by simp)), fderiv_comb c s hf hg,
    fderiv_comb c' s' hf' hg']

/-- Minkowski products of vectors decomposed into time, radial and spherical parts. -/
theorem mink_dec (θ : S2) (t x t' x' : ℝ) (y y' : E3) (hy : ⟪(θ : E3), y⟫ = 0)
    (hy' : ⟪(θ : E3), y'⟫ = 0) :
    mink (t, x • (θ : E3) + y) (t', x' • (θ : E3) + y') = x * x' - t * t' + ⟪y, y'⟫ := by
  have h1 : ⟪(θ : E3), (θ : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  rw [mink_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, hy',
    real_inner_comm (θ : E3) y, hy]
  ring

/-! ### The spacetime -/

variable {r₀ a : ℝ} (R : Reparam r₀ a)

namespace Reparam

/-- The radius of the sphere `S_{u,v}`. -/
def rad (z : ℝ × ℝ) : ℝ := comb r₀ (-1) R.U R.W z

theorem rad_pos (z : ℝ × ℝ) : 0 < R.rad z := by
  have := R.radius_pos z.1 z.2
  simp only [rad, comb]
  linarith

/-- The map `(u, v, θ) ↦ (U u + W v, (r₀ - U u + W v) θ)` into Minkowski space. -/
def toMink : Cyl → ℝ × E3 := polar (comb 0 1 R.U R.W) (comb r₀ (-1) R.U R.W)

theorem d_toMink (p : Cyl) (α β : ℝ) (w : TangentSpace (𝓡 2) p.2.2) :
    mvfderiv IC R.toMink p ((α, β, w) : ℝ × ℝ × E2) =
      (deriv R.U p.1 * α + deriv R.W p.2.1 * β,
        (-(deriv R.U p.1 * α) + deriv R.W p.2.1 * β) • (p.2.2 : E3) +
          R.rad (p.1, p.2.1) • dincl p.2.2 w) := by
  rw [toMink, mvfderiv_polar_comb _ _ _ _ R.U_smooth R.W_smooth R.U_smooth R.W_smooth]
  refine Prod.ext ?_ ?_
  · change 1 * deriv R.U p.1 * α + _ = _
    ring
  · change (-1 * deriv R.U p.1 * α + _) • _ + _ = _
    rw [show -1 * deriv R.U p.1 * α = -(deriv R.U p.1 * α) by ring]
    rfl

theorem form_toMink (p : Cyl) (α β α' β' : ℝ) (w w' : TangentSpace (𝓡 2) p.2.2) :
    form IC R.toMink mink p ((α, β, w) : ℝ × ℝ × E2) ((α', β', w') : ℝ × ℝ × E2) =
      -2 * (deriv R.U p.1 * deriv R.W p.2.1) * (α * β' + β * α') +
        R.rad (p.1, p.2.1) ^ 2 * round p.2.2 w w' := by
  refine (congrArg₂ (fun x y ↦ mink x y) (R.d_toMink p α β w) (R.d_toMink p α' β' w')).trans ?_
  rw [mink_dec]
  · rw [real_inner_smul_left, real_inner_smul_right, round]
    ring
  · rw [real_inner_smul_right, inner_dincl, mul_zero]
  · rw [real_inner_smul_right, inner_dincl, mul_zero]

theorem isLocal : IsLocal IC R.toMink where
  smooth := contMDiff_polar (contDiff_comb _ _ R.U_smooth R.W_smooth)
    (contDiff_comb _ _ R.U_smooth R.W_smooth)
  inv p := by
    let L : (ℝ × ℝ × E2) →ₗ[ℝ] (ℝ × E3) :=
      (show (ℝ × ℝ × E2) →L[ℝ] (ℝ × E3) from mvfderiv IC R.toMink p).toLinearMap
    have hL : ∀ x, L x = mvfderiv IC R.toMink p x := fun _ ↦ rfl
    have hU := R.U_pos p.1
    have hW := R.W_pos p.2.1
    have hr := R.rad_pos (p.1, p.2.1)
    have hinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨α, β, w₀⟩ hx
      obtain ⟨w, rfl⟩ : ∃ w : TangentSpace (𝓡 2) p.2.2, w = w₀ := ⟨w₀, rfl⟩
      have key : ∀ (α' β' : ℝ) (w' : TangentSpace (𝓡 2) p.2.2),
          -2 * (deriv R.U p.1 * deriv R.W p.2.1) * (α * β' + β * α') +
            R.rad (p.1, p.2.1) ^ 2 * round p.2.2 w w' = 0 := by
        intro α' β' w'
        refine (R.form_toMink p α β α' β' w w').symm.trans ?_
        refine (congrArg (fun x ↦ mink x _) hx).trans ?_
        rw [map_zero]
        rfl
      have hz : ∀ w : TangentSpace (𝓡 2) p.2.2, round p.2.2 w 0 = 0 := fun w ↦ by simp [round]
      have h1 := key 0 1 0
      have h2 := key 1 0 0
      have h3 := key 0 0 w
      rw [hz w] at h1 h2
      have hUW : deriv R.U p.1 * deriv R.W p.2.1 ≠ 0 := (mul_pos hU hW).ne'
      have hα : α = 0 := by
        have : (deriv R.U p.1 * deriv R.W p.2.1) * α = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hUW
      have hβ : β = 0 := by
        have : (deriv R.U p.1 * deriv R.W p.2.1) * β = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hUW
      have hw : w = 0 := by
        by_contra hne
        have h4 := round_pos p.2.2 (w := w) hne
        have h5 : 0 < R.rad (p.1, p.2.1) ^ 2 * round p.2.2 w w := by positivity
        linarith
      rw [hα, hβ, hw]
      rfl
    have hd : Module.finrank ℝ (ℝ × ℝ × E2) = Module.finrank ℝ (ℝ × E3) := by simp
    let e := (LinearEquiv.ofInjectiveOfFinrankEq L hinj hd).toContinuousLinearEquiv
    refine ⟨e, ?_⟩
    ext1 x
    rfl

/-- **The flat spacetime** on `ℝ × ℝ × S²`. -/
def flat : Spacetime IC Cyl := spacetime R.isLocal isMink_mink (1, 0) mink_time

/-- The metric is `-2 U' W' (du ⊗ dv + dv ⊗ du) + r² γ̊`. -/
theorem flat_g (p : Cyl) (α β α' β' : ℝ) (w w' : TangentSpace (𝓡 2) p.2.2) :
    R.flat.g p ((α, β, w) : ℝ × ℝ × E2) ((α', β', w') : ℝ × ℝ × E2) =
      -2 * (deriv R.U p.1 * deriv R.W p.2.1) * (α * β' + β * α') +
        R.rad (p.1, p.2.1) ^ 2 * round p.2.2 w w' := R.form_toMink p α β α' β' w w'

theorem flat_ricci (p : Cyl) (x y : TangentSpace IC p) : R.flat.ricci p x y = 0 :=
  pull_ricci R.isLocal isMink_mink (1, 0) mink_time p x y

theorem flat_conn (Y : Π q : Cyl, TangentSpace IC q) (p : Cyl) (z y : TangentSpace IC p) :
    R.flat.g p (R.flat.connection Y p z) y =
      mink (mvfderiv IC (hat R.toMink Y) p z) (mvfderiv IC R.toMink p y) :=
  pull_conn R.isLocal isMink_mink (1, 0) mink_time Y p z y

/-- `∂_u`, the incoming null normal: the shift vanishes. -/
abbrev du0 : Π p : Cyl, TangentSpace IC p := duShift fun _ ↦ 0

theorem contMDiff_du0 : ContMDiff IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
    (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (du0 q)) := by
  intro p
  refine (contMDiffAt_fld p (((1, 0, 0) : ℝ × ℝ × E2) : TangentSpace IC p)).congr_of_eventuallyEq ?_
  filter_upwards [fld_du p] with q hq
  rw [hq]
  rfl

theorem round_zero_left (θ : S2) (w : TangentSpace (𝓡 2) θ) : round θ 0 w = 0 := by simp [round]

theorem round_zero_right (θ : S2) (w : TangentSpace (𝓡 2) θ) : round θ w 0 = 0 := by simp [round]

theorem flat_time (p : Cyl) (x : TangentSpace IC p) :
    R.flat.g p x (R.flat.timeOrientation p) = mink (mvfderiv IC R.toMink p x) (1, 0) :=
  congrArg (mink (mvfderiv IC R.toMink p x)) (congrFun (hat_mpullback R.isLocal (1, 0)) p)

/-- **The double null gauge** of the flat spacetime: `Ω² = U' W'`, `b = 0`. -/
def gauge : DoubleNull R.flat where
  Ω p := √(deriv R.U p.1 * deriv R.W p.2.1)
  b _ := 0
  Ω_pos p := Real.sqrt_pos.2 (mul_pos (R.U_pos _) (R.W_pos _))
  Ω_smooth := by
    have hU : ContDiff ℝ ∞ (deriv R.U) := R.U_smooth.deriv'
    have hW : ContDiff ℝ ∞ (deriv R.W) := R.W_smooth.deriv'
    have h : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ √(deriv R.U z.1 * deriv R.W z.2) :=
      ((hU.comp contDiff_fst).mul (hW.comp contDiff_snd)).sqrt fun z ↦
        (mul_pos (R.U_pos _) (R.W_pos _)).ne'
    have h1 : ContMDiff IC 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : Cyl ↦ (q.1, q.2.1)) :=
      contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
    exact h.contMDiff.comp h1
  shift_smooth := contMDiff_du0
  out_future_null p := by
    refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
    · have h1 : ((0, 1, 0) : ℝ × ℝ × E2) = 0 := h
      simp at h1
    · refine (R.flat_g p 0 1 0 1 0 0).trans ?_
      rw [round_zero_left]; ring
    · rw [flat_time]
      have h := R.d_toMink p 0 1 0
      refine (congrArg (fun x ↦ mink x (1, 0)) h).trans_lt ?_
      rw [mink_apply]
      simpa using R.W_pos p.2.1
  out_normal p w := by
    refine (R.flat_g p 0 1 0 0 0 w).trans ?_
    rw [round_zero_left]; ring
  in_future_null p := by
    refine ⟨⟨fun h ↦ ?_, ?_⟩, ?_⟩
    · have h1 : ((1, 0, 0) : ℝ × ℝ × E2) = 0 := h
      simp at h1
    · refine (R.flat_g p 1 0 1 0 0 0).trans ?_
      rw [round_zero_left]; ring
    · rw [flat_time]
      have h := R.d_toMink p 1 0 0
      refine (congrArg (fun x ↦ mink x (1, 0)) h).trans_lt ?_
      rw [mink_apply]
      simpa using R.U_pos p.1
  in_normal p w := by
    refine (R.flat_g p 1 0 0 0 0 w).trans ?_
    rw [round_zero_left]; ring
  lapse p := by
    rw [Real.sq_sqrt (mul_pos (R.U_pos _) (R.W_pos _)).le]
    refine (R.flat_g p 0 1 1 0 0 0).trans ?_
    rw [round_zero_left]; ring
  spacelike p w hw := by
    refine lt_of_lt_of_eq ?_ (R.flat_g p 0 0 0 0 w w).symm
    have h1 := round_pos p.2.2 hw
    have h2 := R.rad_pos (p.1, p.2.1)
    have : 0 < R.rad (p.1, p.2.1) ^ 2 * round p.2.2 w w := by positivity
    linarith

/-! ### The connection coefficients -/

theorem contDiff_dU : ContDiff ℝ ∞ (deriv R.U) := R.U_smooth.deriv'

theorem contDiff_dW : ContDiff ℝ ∞ (deriv R.W) := R.W_smooth.deriv'

theorem hat_dv : hat R.toMink dv =
    polar (comb 0 0 0 (deriv R.W)) (comb 0 0 0 (deriv R.W)) := by
  funext p
  refine (R.d_toMink p 0 1 0).trans ?_
  simp [polar, comb]

theorem hat_du : hat R.toMink du0 =
    polar (comb 0 1 (deriv R.U) 0) (comb 0 (-1) (deriv R.U) 0) := by
  funext p
  refine (R.d_toMink p 1 0 0).trans ?_
  simp [polar, comb]

theorem conn_dv_ang (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2) (α' β' : ℝ)
    (w' : TangentSpace (𝓡 2) p.2.2) :
    R.flat.g p (R.flat.connection dv p (ang p w)) ((α', β', w') : ℝ × ℝ × E2) =
      deriv R.W p.2.1 * R.rad (p.1, p.2.1) * round p.2.2 w w' := by
  have h := mvfderiv_polar_comb 0 0 0 0 (f := 0) (f' := 0) contDiff_const R.contDiff_dW
    contDiff_const R.contDiff_dW p 0 0 w
  refine (R.flat_conn dv p _ _).trans ?_
  rw [hat_dv]
  refine (congrArg₂ (fun x y ↦ mink x y) h (R.d_toMink p α' β' w')).trans ?_
  rw [mink_dec]
  · rw [real_inner_smul_left, real_inner_smul_right, round]
    simp [comb]
    ring
  · rw [real_inner_smul_right, inner_dincl, mul_zero]
  · rw [real_inner_smul_right, inner_dincl, mul_zero]

theorem conn_du_ang (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2) (α' β' : ℝ)
    (w' : TangentSpace (𝓡 2) p.2.2) :
    R.flat.g p (R.flat.connection du0 p (ang p w)) ((α', β', w') : ℝ × ℝ × E2) =
      -deriv R.U p.1 * R.rad (p.1, p.2.1) * round p.2.2 w w' := by
  have h := mvfderiv_polar_comb 0 1 0 (-1) (g := 0) (g' := 0) R.contDiff_dU contDiff_const
    R.contDiff_dU contDiff_const p 0 0 w
  refine (R.flat_conn du0 p _ _).trans ?_
  rw [hat_du]
  refine (congrArg₂ (fun x y ↦ mink x y) h (R.d_toMink p α' β' w')).trans ?_
  rw [mink_dec]
  · rw [real_inner_smul_left, real_inner_smul_right, round]
    simp [comb]
    ring
  · rw [real_inner_smul_right, inner_dincl, mul_zero]
  · rw [real_inner_smul_right, inner_dincl, mul_zero]

/-- `∇_{∂_u} ∂_v = 0`. -/
theorem conn_dv_du (q : Cyl) : R.flat.connection dv q (du0 q) = 0 := by
  refine R.flat.toLorentzianMetric.nondegenerate q _ fun y ↦ ?_
  have h := mvfderiv_polar_comb 0 0 0 0 (f := 0) (f' := 0) contDiff_const R.contDiff_dW
    contDiff_const R.contDiff_dW q 1 0 0
  refine (R.flat_conn dv q _ y).trans ?_
  rw [hat_dv]
  refine (congrArg (fun x ↦ mink x _) h).trans ?_
  simp [mink_apply]

theorem gram_flat (p : Cyl) : gram R.flat p = R.rad (p.1, p.2.1) ^ 2 • roundGram p.2.2 := by
  ext i j
  refine (R.flat_g p 0 0 0 0 (bas p.2.2 i) (bas p.2.2 j)).trans ?_
  change _ = R.rad (p.1, p.2.1) ^ 2 * round p.2.2 (bas p.2.2 i) (bas p.2.2 j)
  ring

theorem nullForm_dv_flat (p : Cyl) : nullForm R.flat dv p =
    (deriv R.W p.2.1 * R.rad (p.1, p.2.1)) • roundGram p.2.2 := by
  ext i j
  exact R.conn_dv_ang p (bas p.2.2 i) 0 0 (bas p.2.2 j)

theorem nullForm_du_flat (p : Cyl) : nullForm R.flat du0 p =
    (-deriv R.U p.1 * R.rad (p.1, p.2.1)) • roundGram p.2.2 := by
  ext i j
  exact R.conn_du_ang p (bas p.2.2 i) 0 0 (bas p.2.2 j)

theorem expansion_dv_flat (p : Cyl) :
    expansion R.flat dv p = 2 * deriv R.W p.2.1 / R.rad (p.1, p.2.1) := by
  have h := (R.rad_pos (p.1, p.2.1)).ne'
  rw [expansion, gram_flat, nullForm_dv_flat, gTr_smul_smul _ (pow_ne_zero 2 h)]
  field_simp

theorem expansion_du_flat (p : Cyl) :
    expansion R.flat du0 p = -(2 * deriv R.U p.1 / R.rad (p.1, p.2.1)) := by
  have h := (R.rad_pos (p.1, p.2.1)).ne'
  rw [expansion, gram_flat, nullForm_du_flat, gTr_smul_smul _ (pow_ne_zero 2 h)]
  field_simp

theorem shearSq_dv_flat (p : Cyl) : shearSq R.flat dv p = 0 := by
  rw [shearSq, gram_flat, nullForm_dv_flat,
    gShearSq_smul_smul _ (pow_ne_zero 2 (R.rad_pos _).ne')]

theorem shearSq_du_flat (p : Cyl) : shearSq R.flat du0 p = 0 := by
  rw [shearSq, gram_flat, nullForm_du_flat,
    gShearSq_smul_smul _ (pow_ne_zero 2 (R.rad_pos _).ne')]

/-! ### Values near the slab -/

theorem U_slab {u : ℝ} (hu : u ≤ a) : R.U u = u ∧ deriv R.U u = 1 := by
  obtain ⟨c, hc, h⟩ := R.U_eq
  refine ⟨h u (by linarith), ?_⟩
  have he : R.U =ᶠ[𝓝 u] id := by
    filter_upwards [Iio_mem_nhds (show u < c by linarith)] with x hx using h x hx
  rw [he.deriv_eq, deriv_id]

theorem W_slab : ∃ c < 0, ∀ v > c, R.W v = v ∧ deriv R.W v = 1 := by
  obtain ⟨c, hc, h⟩ := R.W_eq
  refine ⟨c, hc, fun v hv ↦ ⟨h v hv, ?_⟩⟩
  have he : R.W =ᶠ[𝓝 v] id := by
    filter_upwards [Ioi_mem_nhds hv] with x hx using h x hx
  rw [he.deriv_eq, deriv_id]

theorem W_slab' {v : ℝ} (hv : 0 ≤ v) : R.W v = v ∧ deriv R.W v = 1 := by
  obtain ⟨c, hc, h⟩ := R.W_slab
  exact h v (by linarith)

theorem rad_slab {u v : ℝ} (hu : u ≤ a) (hv : 0 ≤ v) : R.rad (u, v) = r₀ - u + v := by
  simp only [rad, comb, (R.U_slab hu).1, (R.W_slab' hv).1]
  ring

end Reparam

/-! ### The theorems -/

/-- **Minkowski space in double null coordinates**, as a spacetime on `ℝ × ℝ × S²`. -/
def flatDevelopment (har : a < r₀) : Spacetime IC Cyl := (reparam har).flat

/-- Its double null gauge. -/
def flatGauge (har : a < r₀) : DoubleNull (flatDevelopment har) := (reparam har).gauge

/-- On the slab the metric is `-2 (du ⊗ dv + dv ⊗ du) + (r₀ - u + v)² γ̊`. -/
theorem flatDevelopment_metric (har : a < r₀) {u v : ℝ} (hu : u ≤ a) (hv : 0 ≤ v) (θ : S2)
    (α β α' β' : ℝ) (w w' : TangentSpace (𝓡 2) θ) :
    (flatDevelopment har).g (u, v, θ) ((α, β, w) : ℝ × ℝ × E2) ((α', β', w') : ℝ × ℝ × E2) =
      -2 * (α * β' + β * α') + (r₀ - u + v) ^ 2 * round θ w w' := by
  refine ((reparam har).flat_g (u, v, θ) α β α' β' w w').trans ?_
  simp only [((reparam har).U_slab hu).2, ((reparam har).W_slab' hv).2,
    (reparam har).rad_slab hu hv]
  ring

/-- The spacetime is Ricci flat everywhere, not only on the slab. -/
theorem flatDevelopment_ricci (har : a < r₀) (p : Cyl) (x y : TangentSpace IC p) :
    (flatDevelopment har).ricci p x y = 0 := (reparam har).flat_ricci p x y

theorem flatGauge_lapse (har : a < r₀) {u v : ℝ} (hu : u ≤ a) (hv : 0 ≤ v) (θ : S2) :
    (flatGauge har).Ω (u, v, θ) = 1 := by
  change √(deriv (reparam har).U u * deriv (reparam har).W v) = 1
  rw [((reparam har).U_slab hu).2, ((reparam har).W_slab' hv).2]
  simp

theorem flatGauge_shift (har : a < r₀) (p : Cyl) : (flatGauge har).b p = 0 := rfl

/-- **Minkowski space is a vacuum development of the data of its light cone.** -/
theorem flat_isDevelopment {δ : ℝ} (hr : 0 < r₀) (ha : 0 ≤ a) (har : a < r₀) :
    IsDevelopment (minkowskiDatum hr : CharDatum r₀ δ) a (flatDevelopment har)
      (flatGauge har) where
  vacuum _ _ _ _ _ x y := flatDevelopment_ricci har _ x y
  outgoing_metric v hv θ w w' := by
    refine (flatDevelopment_metric har ha hv.1 θ 0 0 0 0 w w').trans ?_
    change _ = (r₀ + v) ^ 2 * roundForm θ (dincl θ w) (dincl θ w')
    rw [roundForm_dincl]
    ring
  outgoing_lapse v hv θ := flatGauge_lapse har ha hv.1 θ
  incoming_metric u hu θ w w' := by
    refine (flatDevelopment_metric har hu.2 le_rfl θ 0 0 0 0 w w').trans ?_
    ring
  incoming_lapse u hu θ := flatGauge_lapse har hu.2 le_rfl θ
  incoming_shift _ _ _ := rfl
  incoming_chi u hu θ w w' := by
    refine ((reparam har).conn_dv_ang (u, 0, θ) w 0 0 w').trans ?_
    simp only [((reparam har).W_slab' le_rfl).2, (reparam har).rad_slab hu.2 le_rfl]
    ring
  incoming_torsion u hu θ w := by
    refine ((reparam har).conn_dv_ang (u, 0, θ) w 1 0 0).trans ?_
    rw [Reparam.round_zero_right, mul_zero]

/-- The constant in the bounds: `2 / (r₀ - a) + (r₀ - a)^{-3/2}`. -/
def flatK (r₀ a : ℝ) : ℝ := 2 / (r₀ - a) + 1 / ((r₀ - a) * √(r₀ - a))

theorem incoming_aux {k c v δ : ℝ} (hk : 0 < k) (hc : k ≤ c) (hv : 0 ≤ v) (hvδ : v ≤ δ) :
    |-(2 * 1 / (c + v)) + 2 / c| ≤ 1 / (k * √k) * √δ := by
  have hc0 : 0 < c := hk.trans_le hc
  have h1 : -(2 * 1 / (c + v)) + 2 / c = 2 * v / ((c + v) * c) := by field_simp; ring
  rw [h1, abs_of_nonneg (by positivity)]
  have h2 : 2 * v / ((c + v) * c) ≤ √v / (c * √c) := by
    have hs := Real.sq_sqrt hv
    have ht := Real.sq_sqrt hc0.le
    have hsc := Real.sqrt_pos.2 hc0
    have hsv := Real.sqrt_nonneg v
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 2 * √v * √c ≤ c + v := by nlinarith [sq_nonneg (√v - √c)]
    calc 2 * v * (c * √c) = √v * c * (2 * √v * √c) := by
          linear_combination (-2 * c * √c) * hs
      _ ≤ √v * c * (c + v) := by gcongr
      _ = √v * ((c + v) * c) := by ring
  refine h2.trans ?_
  rw [div_eq_mul_one_div, mul_comm]
  gcongr

/-- **Minkowski space satisfies the bounds of `SlabBounds`** with the constant
`flatK r₀ a = 2 / (r₀ - a) + (r₀ - a)^{-3/2}`, independent of `δ`. -/
theorem flat_slabBounds {δ : ℝ} (har : a < r₀) (hδ : 0 < δ) :
    SlabBounds r₀ a δ (flatK r₀ a) (flatDevelopment har) (flatGauge har) := by
  have hk : 0 < r₀ - a := by linarith
  have hK1 : 0 < 2 / (r₀ - a) := by positivity
  have hK2 : 0 < 1 / ((r₀ - a) * √(r₀ - a)) := by positivity
  have hK : 0 < flatK r₀ a := by rw [flatK]; positivity
  constructor
  · intro u hu v hv θ
    rw [flatGauge_lapse har hu.2 hv.1]
    norm_num
  · intro u hu v hv θ
    obtain ⟨c, hc, h⟩ := (reparam har).W_slab
    have he : (fun s ↦ Real.log ((flatGauge har).Ω (u, s, θ))) =ᶠ[𝓝 v] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds (show c < v by linarith [hv.1])] with s hs
      change Real.log √(deriv (reparam har).U u * deriv (reparam har).W s) = 0
      rw [((reparam har).U_slab hu.2).2, (h s hs).2]
      simp
    rw [he.deriv_eq]
    simpa using hK.le
  · intro u hu v hv θ
    have h := (reparam har).expansion_dv_flat (u, v, θ)
    simp only [((reparam har).W_slab' hv.1).2, (reparam har).rad_slab hu.2 hv.1] at h
    have h1 : 0 < r₀ - u + v := by linarith [hu.2, hv.1]
    refine (congrArg abs h).trans_le ?_
    rw [abs_of_pos (by positivity), mul_one]
    have h2 : 2 / (r₀ - u + v) ≤ 2 / (r₀ - a) := by
      gcongr
      linarith [hu.2, hv.1]
    rw [flatK]
    linarith
  · intro u hu v hv θ
    have h := (reparam har).expansion_du_flat (u, v, θ)
    simp only [((reparam har).U_slab hu.2).2, (reparam har).rad_slab hu.2 hv.1] at h
    refine (congrArg (fun x ↦ |x + 2 / (r₀ - u)|) h).trans_le ?_
    refine (incoming_aux hk (by linarith [hu.2]) hv.1 hv.2).trans ?_
    rw [← Real.sqrt_eq_rpow]
    gcongr
    rw [flatK]
    linarith
  · intro u hu v hv θ
    refine ((reparam har).shearSq_dv_flat (u, v, θ)).trans_le ?_
    positivity
  · intro u hu v hv θ
    exact ((reparam har).shearSq_du_flat (u, v, θ)).trans_le hK.le
  · intro u hu v hv θ w
    have h := (reparam har).conn_dv_ang (u, v, θ) w 1 0 0
    rw [Reparam.round_zero_right, mul_zero] at h
    refine (congrArg abs h).trans_le ?_
    rw [abs_zero]
    positivity
  · intro u hu v hv θ w
    have h := (reparam har).conn_du_ang (u, v, θ) w 0 1 0
    rw [Reparam.round_zero_right, mul_zero] at h
    refine (congrArg abs h).trans_le ?_
    rw [abs_zero]
    positivity
  · intro u hu v hv θ w w'
    have h0 : (fun q ↦ (flatDevelopment har).connection dv q (duShift (flatGauge har).b q)) =
        (0 : Π q : Cyl, TangentSpace IC q) := funext (reparam har).conn_dv_du
    rw [h0, CovariantDerivative.zero]
    have h : (flatDevelopment har).g (u, v, θ) (0 : TangentSpace IC ((u, v, θ) : Cyl))
        (ang (u, v, θ) w') = 0 := by rw [map_zero]; rfl
    refine (congrArg abs h).trans_le ?_
    rw [abs_zero]
    positivity
  · intro u hu v hv θ
    rw [flatGauge_shift, sphereDeriv, map_zero]
    refine (abs_zero (α := ℝ)).trans_le ?_
    positivity

/-- **No sphere `S_{u,v}` is trapped**, in the slab or elsewhere: `tr χ > 0`. -/
theorem flat_not_trapped (har : a < r₀) (u v : ℝ) :
    ¬ (flatDevelopment har).IsClosedTrappedSurface (𝓡 2) (sphereAt u v) := by
  rw [isClosedTrappedSurface_sphereAt_iff (flatGauge har)]
  intro h
  have h1 := (h ⟨EuclideanSpace.single 0 1, by simp⟩).1
  have h2 := (reparam har).expansion_dv_flat (u, v, ⟨EuclideanSpace.single 0 1, by simp⟩)
  have h3 := (reparam har).rad_pos (u, v)
  have h4 := (reparam har).W_pos v
  have h5 : 0 < 2 * deriv (reparam har).W v / (reparam har).rad (u, v) := by positivity
  exact absurd (h2.symm.trans_lt h1) h5.not_gt

/-- **Consistency of the definitions.** For all `0 < a < r₀` and `δ > 0` the light cone data have a
vacuum development on the slab `0 ≤ u ≤ a`, `0 ≤ v ≤ δ` which satisfies `SlabBounds` with a constant
depending only on `r₀ - a`, and in which no sphere `S_{u,v}` is trapped. -/
theorem exists_flat_development {δ : ℝ} (hr : 0 < r₀) (ha : 0 < a) (har : a < r₀) (hδ : 0 < δ) :
    ∃ (S : Spacetime IC Cyl) (N : DoubleNull S),
      IsDevelopment (minkowskiDatum hr : CharDatum r₀ δ) a S N ∧
      SlabBounds r₀ a δ (flatK r₀ a) S N ∧
      ∀ u v : ℝ, ¬ S.IsClosedTrappedSurface (𝓡 2) (sphereAt u v) :=
  ⟨flatDevelopment har, flatGauge har, flat_isDevelopment hr ha.le har, flat_slabBounds har hδ,
    flat_not_trapped har⟩

end ShortPulse
