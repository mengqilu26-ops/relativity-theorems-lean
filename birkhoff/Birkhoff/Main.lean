import Birkhoff.Slice
import Birkhoff.Planar
import Birkhoff.Models
import Birkhoff.Static
/-! # Birkhoff's theorem -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

namespace MainAux

/-! ### Generalities -/

section Diffeo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem eventually_isLocalDiffeomorphAt {f : M → N} {p : M}
    (h : IsLocalDiffeomorphAt I J ∞ f p) : ∀ᶠ q in 𝓝 p, IsLocalDiffeomorphAt I J ∞ f q := by
  obtain ⟨Φ, hp, hE⟩ := h
  filter_upwards [Φ.open_source.mem_nhds hp] with q hq
  exact ⟨Φ, hq, hE⟩

theorem map_nhds_isLocalDiffeomorphAt {f : M → N} {p : M}
    (h : IsLocalDiffeomorphAt I J ∞ f p) : Filter.map f (𝓝 p) = 𝓝 (f p) := by
  obtain ⟨Φ, hp, hE⟩ := h
  have h1 : f =ᶠ[𝓝 p] Φ.toOpenPartialHomeomorph :=
    Filter.eventuallyEq_of_mem (Φ.open_source.mem_nhds hp) hE
  rw [Filter.map_congr h1, h1.eq_of_nhds]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hp

end Diffeo

/-! ### Local warped product data -/

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

/-- `Φ` is an isometry of a neighbourhood of `p` onto an open set of `h + ρ² dΩ²`, with all the
regularity needed below. -/
structure Loc (g : LorentzMetric M) (r : M → ℝ) (p : M) (Φ : M → (ℝ × ℝ) × S2)
    (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ) : Prop where
  diffeo : IsLocalDiffeomorphAt (𝓡 4) JW ∞ Φ p
  smooth : ∀ᶠ x in 𝓝 (Φ p).1, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ ρ x ∧ IsLorentzForm (h x) ∧
    0 < ρ x
  radius : ∀ᶠ q in 𝓝 p, r q = ρ (Φ q).1
  metric : ∀ᶠ q in 𝓝 p, ∀ u v : TangentSpace (𝓡 4) q,
    g.val q u v = warpedMetric h ρ (Φ q) (mfderiv (𝓡 4) JW Φ q u) (mfderiv (𝓡 4) JW Φ q v)

variable {g : LorentzMetric M} {r : M → ℝ} {p : M} {Φ : M → (ℝ × ℝ) × S2}
  {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}

theorem Loc.map_nhds (L : Loc g r p Φ h ρ) :
    Filter.map (fun q ↦ (Φ q).1) (𝓝 p) = 𝓝 (Φ p).1 := by
  have := map_nhds_isLocalDiffeomorphAt L.diffeo
  rw [show (fun q ↦ (Φ q).1) = Prod.fst ∘ Φ from rfl, ← Filter.map_map, this, map_fst_nhds]

theorem Loc.tendsto (L : Loc g r p Φ h ρ) :
    Filter.Tendsto (fun q ↦ (Φ q).1) (𝓝 p) (𝓝 (Φ p).1) := L.map_nhds.le

theorem Loc.eventually_plane (L : Loc g r p Φ h ρ) {P : ℝ × ℝ → Prop}
    (hP : ∀ᶠ q in 𝓝 p, P (Φ q).1) : ∀ᶠ x in 𝓝 (Φ p).1, P x := by
  rw [← L.map_nhds]; exact hP

theorem Loc.eventually (L : Loc g r p Φ h ρ) : ∀ᶠ q in 𝓝 p, Loc g r q Φ h ρ := by
  filter_upwards [eventually_isLocalDiffeomorphAt L.diffeo,
    L.tendsto.eventually L.smooth.eventually_nhds, L.radius.eventually_nhds,
    L.metric.eventually_nhds] with q h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem Loc.bijective (L : Loc g r p Φ h ρ) : Function.Bijective (mfderiv (𝓡 4) JW Φ p) :=
  (L.diffeo.mfderivToContinuousLinearEquiv (by simp)).bijective

theorem Loc.metric_at (L : Loc g r p Φ h ρ) (u v : TangentSpace (𝓡 4) p) :
    g.val p u v = warpedMetric h ρ (Φ p) (mfderiv (𝓡 4) JW Φ p u) (mfderiv (𝓡 4) JW Φ p v) :=
  L.metric.self_of_nhds u v

theorem Loc.mdifferentiableAt (L : Loc g r p Φ h ρ) : MDifferentiableAt (𝓡 4) JW Φ p :=
  L.diffeo.mdifferentiableAt (by simp)

/-- The derivative of a function of the planar coordinate `(Φ q).1`. -/
theorem Loc.hasMFDerivAt_comp (L : Loc g r p Φ h ρ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × ℝ → F} (hf : DifferentiableAt ℝ f (Φ p).1) :
    HasMFDerivAt (𝓡 4) 𝓘(ℝ, F) (fun q ↦ f (Φ q).1) p
      ((fderiv ℝ f (Φ p).1) ∘L ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))) ∘L
        (mfderiv (𝓡 4) JW Φ p : E4 →L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)))) := by
  have h1 : HasMFDerivAt JW 𝓘(ℝ, ℝ × ℝ) (Prod.fst : (ℝ × ℝ) × S2 → ℝ × ℝ) (Φ p) _ :=
    hasMFDerivAt_fst (Φ p)
  have h2 := h1.comp p L.mdifferentiableAt.hasMFDerivAt
  exact (hf.hasFDerivAt.hasMFDerivAt).comp p h2

theorem Loc.contMDiffAt_comp (L : Loc g r p Φ h ρ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ × ℝ → F} (hf : ContDiffAt ℝ ∞ f (Φ p).1) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, F) ∞ (fun q ↦ f (Φ q).1) p := by
  have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q ↦ (Φ q).1) p :=
    contMDiffAt_fst.comp p L.diffeo.contMDiffAt
  exact (hf.contMDiffAt).comp p h1

/-! ### Transfer of `g⁻¹(dr, dr)` -/

theorem Loc.mfderiv_radius (L : Loc g r p Φ h ρ) (u : TangentSpace (𝓡 4) p) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) r p u = fderiv ℝ ρ (Φ p).1
      ((mfderiv (𝓡 4) JW Φ p u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).1) := by
  have h1 : r =ᶠ[𝓝 p] fun q ↦ ρ (Φ q).1 := L.radius
  have h2 := L.hasMFDerivAt_comp (L.smooth.self_of_nhds.2.1.differentiableAt (by simp))
  rw [h1.mfderiv_eq, h2.mfderiv]
  rfl

theorem Loc.mfderiv_radius_eq_zero_iff (L : Loc g r p Φ h ρ) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) r p = 0 ↔ fderiv ℝ ρ (Φ p).1 = 0 := by
  constructor
  · intro h0
    refine ContinuousLinearMap.ext fun a ↦ ?_
    obtain ⟨u, hu⟩ := L.bijective.2 (a, 0)
    have := L.mfderiv_radius u
    rw [h0, hu] at this
    exact this.symm
  · intro h0
    ext1 u
    rw [L.mfderiv_radius u, h0]
    rfl

theorem Loc.gradSq_eq (L : Loc g r p Φ h ρ) :
    g.gradSq r p = planarGradSq h ρ (Φ p).1 := by
  obtain ⟨-, -, hL, -⟩ := L.smooth.self_of_nhds
  obtain ⟨w, hw⟩ := L.bijective.2 ((h (Φ p).1).inverse (fderiv ℝ ρ (Φ p).1), 0)
  let dr : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) r p
  let B : E4 →L[ℝ] E4 →L[ℝ] ℝ := g.val p
  have hB : B.IsInvertible := (g.isLorentzForm p).isInvertible (E := E4)
  have h1 : B (w : E4) = dr := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have e1 := L.metric_at w (v : TangentSpace (𝓡 4) p)
    have e2 := L.mfderiv_radius (v : TangentSpace (𝓡 4) p)
    refine e1.trans (Eq.trans ?_ e2.symm)
    rw [hw]
    simp only [warpedMetric, map_zero, inner_zero_left, mul_zero, add_zero]
    rw [apply_inverse hL.isInvertible]
  have h3 : B.inverse dr = (w : E4) := by rw [← h1]; exact inverse_apply hB _
  have h2 : g.gradSq r p = dr (B.inverse dr) := rfl
  rw [h2, h3]
  refine (L.mfderiv_radius w).trans ?_
  rw [hw]
  rfl

end Local

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
variable {g : LorentzMetric M} {r : M → ℝ} {p : M} {Φ : M → (ℝ × ℝ) × S2}
  {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}

/-! ### The vacuum equations in coordinates `(x, y)`, `y` a stereographic coordinate -/

/-- Derivative of `(x, y) ↦ (x, σ y)`. -/
theorem hasMFDerivAt_sphereCoord {σ : ℝ × ℝ → S2}
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) JW
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((z.1, σ z.2) : (ℝ × ℝ) × S2)) z
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ z.2 : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘L
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1) z (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2) z (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ z.2 (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ z.2) :=
    (hσ.mdifferentiable (by simp) z.2).hasMFDerivAt
  exact h1.prodMk (h3.comp z h2)

theorem contMDiff_sphereCoord {σ : ℝ × ℝ → S2}
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ) :
    ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) JW ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((z.1, σ z.2) : (ℝ × ℝ) × S2)) := by
  have h1 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1) := contDiff_fst.contMDiff
  have h2 : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2) := contDiff_snd.contMDiff
  exact h1.prodMk (hσ.comp h2)

/-- A parametrisation `ψ` of a neighbourhood of `p`, inverse to `Φ` up to stereographic
coordinates on the sphere. -/
theorem Loc.exists_param (L : Loc g r p Φ h ρ) : ∃ (σ : ℝ × ℝ → S2) (ψ : (ℝ × ℝ) × (ℝ × ℝ) → M),
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ ∧
    (∀ y a b : ℝ × ℝ, ⟪dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y a),
        dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y b)⟫ =
      4 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 * (a.1 * b.1 + a.2 * b.2)) ∧
    ψ ((Φ p).1, 0) = p ∧
    ∀ᶠ z in 𝓝 (((Φ p).1, 0) : (ℝ × ℝ) × (ℝ × ℝ)),
      ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ∞ ψ z ∧ Loc g r (ψ z) Φ h ρ ∧
        Φ (ψ z) = (z.1, σ z.2) := by
  obtain ⟨σ, hσ0, hσ, hσm⟩ := exists_sphere_param (Φ p).2
  let c : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × S2 := fun z ↦ (z.1, σ z.2)
  let Ψ := L.diffeo.localInverse
  have hc : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) JW ∞ c := contMDiff_sphereCoord hσ
  have hc0 : c ((Φ p).1, 0) = Φ p := by simp [c, hσ0]
  have hct : Filter.Tendsto c (𝓝 ((Φ p).1, 0)) (𝓝 (Φ p)) := by
    have := hc.continuous.tendsto ((Φ p).1, 0)
    rwa [hc0] at this
  have hΨp : Ψ (Φ p) = p := L.diffeo.localInverse_left_inv L.diffeo.localInverse_mem_target
  have hΨt : Filter.Tendsto Ψ (𝓝 (Φ p)) (𝓝 p) := by
    have : ContinuousAt Ψ (Φ p) := L.diffeo.continuousAt_localInverse
    have := this.tendsto
    rwa [hΨp] at this
  refine ⟨σ, fun z ↦ Ψ (c z), hσ, hσm, by simp only [hc0, hΨp], ?_⟩
  have hsrc : ∀ᶠ w in 𝓝 (Φ p), w ∈ Ψ.source :=
    Ψ.open_source.mem_nhds L.diffeo.localInverse_mem_source
  filter_upwards [hct.eventually hsrc, (hΨt.comp hct).eventually L.eventually] with z hz1 hz2
  refine ⟨?_, hz2, L.diffeo.localInverse_right_inv hz1⟩
  exact (Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hz1)).comp z (hc z)

theorem param_mfderiv {σ : ℝ × ℝ → S2} {ψ : (ℝ × ℝ) × (ℝ × ℝ) → M} {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ)
    (hψ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ∞ ψ z) (L : Loc g r (ψ z) Φ h ρ)
    (he : ∀ᶠ z' in 𝓝 z, Φ (ψ z') = (z'.1, σ z'.2)) (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    (mfderiv (𝓡 4) JW Φ (ψ z) (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ψ z u) :
      (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) = (u.1, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ z.2 u.2) := by
  have h1 := L.mdifferentiableAt.hasMFDerivAt.comp z
    (hψ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hasMFDerivAt_sphereCoord hσ z).congr_of_eventuallyEq he
  have h3 := hasMFDerivAt_unique h1 h2
  exact congrArg (fun T : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦ T u) h3

theorem param_pullback {σ : ℝ × ℝ → S2} {ψ : (ℝ × ℝ) × (ℝ × ℝ) → M} {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ)
    (hσm : ∀ y a b : ℝ × ℝ, ⟪dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y a),
        dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y b)⟫ =
      4 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 * (a.1 * b.1 + a.2 * b.2))
    (hψ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ∞ ψ z) (L : Loc g r (ψ z) Φ h ρ)
    (he : ∀ᶠ z' in 𝓝 z, Φ (ψ z') = (z'.1, σ z'.2)) :
    g.pullback ψ z = warpedCoord h ρ z := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [g.pullback_apply, L.metric_at, warpedCoord_apply]
  have e1 := param_mfderiv hσ hψ L he u
  have e2 := param_mfderiv hσ hψ L he v
  have e3 := he.self_of_nhds
  unfold warpedMetric
  rw [e1, e2, e3]
  simp only
  rw [hσm]
  ring

theorem param_bijective {σ : ℝ × ℝ → S2} {ψ : (ℝ × ℝ) × (ℝ × ℝ) → M} {z : (ℝ × ℝ) × (ℝ × ℝ)}
    (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ σ)
    (hσm : ∀ y a b : ℝ × ℝ, ⟪dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y a),
        dι (σ y) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ y b)⟫ =
      4 / (1 + y.1 ^ 2 + y.2 ^ 2) ^ 2 * (a.1 * b.1 + a.2 * b.2))
    (hψ : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ∞ ψ z) (L : Loc g r (ψ z) Φ h ρ)
    (he : ∀ᶠ z' in 𝓝 z, Φ (ψ z') = (z'.1, σ z'.2)) :
    Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ψ z) := by
  let A' : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] E4 := mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ψ z
  let A : (ℝ × ℝ) × (ℝ × ℝ) →ₗ[ℝ] E4 := A'.toLinearMap
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have e1 := param_mfderiv hσ hψ L he u
    have hu' : mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (𝓡 4) ψ z u = 0 := hu
    rw [hu', map_zero] at e1
    have e2 : u.1 = 0 := (congrArg Prod.fst e1).symm
    have e3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ z.2 u.2 = 0 := (congrArg Prod.snd e1).symm
    have e4 := hσm z.2 u.2 u.2
    have e4' : dι (σ z.2) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) σ z.2 u.2) = 0 := by
      rw [e3]; exact map_zero (dι (σ z.2))
    rw [e4', inner_zero_left] at e4
    have e5 : (0 : ℝ) < 4 / (1 + z.2.1 ^ 2 + z.2.2 ^ 2) ^ 2 := by positivity
    have e6 : u.2.1 * u.2.1 + u.2.2 * u.2.2 = 0 := by
      rcases mul_eq_zero.1 e4.symm with h | h
      · exact absurd h e5.ne'
      · exact h
    have e7 : u.2.1 = 0 := by nlinarith [mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
    have e8 : u.2.2 = 0 := by nlinarith [mul_self_nonneg u.2.1, mul_self_nonneg u.2.2]
    exact Prod.ext e2 (Prod.ext e7 e8)
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = Module.finrank ℝ E4 := by simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩

/-- The reduced vacuum equations at the point `(Φ p).1`. -/
theorem Loc.planarVacuum (L : Loc g r p Φ h ρ) (hv : g.IsVacuum) : PlanarVacuum h ρ (Φ p).1 := by
  obtain ⟨σ, ψ, hσ, hσm, hψ0, hψ⟩ := L.exists_param
  obtain ⟨hh, hρ, -, hpos⟩ := L.smooth.self_of_nhds
  have hL : ∀ᶠ y in 𝓝 (Φ p).1, IsLorentzForm (h y) := L.smooth.mono fun _ hx ↦ hx.2.2.1
  refine planarVacuum_of_ricci hh hρ hL hpos fun u v ↦ ?_
  have h1 : g.pullback ψ =ᶠ[𝓝 ((Φ p).1, 0)] warpedCoord h ρ := by
    filter_upwards [hψ.eventually_nhds] with z hz
    exact param_pullback hσ hσm hz.self_of_nhds.1 hz.self_of_nhds.2.1
      (hz.mono fun z' hz' ↦ hz'.2.2)
  have h2 := hψ.self_of_nhds
  rw [← ricci_congr h1 u v, g.ricci_pullback h2.1
    (param_bijective hσ hσm h2.1 h2.2.1 (hψ.mono fun z' hz' ↦ hz'.2.2))]
  exact hv _ _ _

theorem Loc.planarSolution (L : Loc g r p Φ h ρ) (hv : g.IsVacuum) :
    PlanarSolution h ρ (Φ p).1 where
  smooth_h := L.smooth.mono fun _ hx ↦ hx.1
  smooth_ρ := L.smooth.mono fun _ hx ↦ hx.2.1
  lorentz := L.smooth.mono fun _ hx ↦ hx.2.2.1
  pos := L.smooth.mono fun _ hx ↦ hx.2.2.2
  vacuum := L.eventually_plane (L.eventually.mono fun _ Lq ↦ Lq.planarVacuum hv)

end Local

section Local

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
variable {g : LorentzMetric M} {r : M → ℝ} {p : M} {Φ : M → (ℝ × ℝ) × S2}
  {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}

/-! ### Changing the coordinates of the plane -/

theorem nondegenerate (g : LorentzMetric M) {p : M} {u : TangentSpace (𝓡 4) p}
    (hu : ∀ v : TangentSpace (𝓡 4) p, g.val p u v = 0) : u = 0 :=
  (g.isLorentzForm p).nondegenerate (E := E4) hu

theorem warpedMetric_zero_left (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ)
    (z : (ℝ × ℝ) × S2) (v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :
    h z.1 (0 : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).1 v.1 + ρ z.1 ^ 2 *
      ⟪dι z.2 (0 : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).2, dι z.2 v.2⟫ = 0 := by
  simp

/-- The derivative of `q ↦ (T (Φ q).1, (Φ q).2)`. -/
theorem Loc.hasMFDerivAt_plane (L : Loc g r p Φ h ρ) {T : ℝ × ℝ → ℝ × ℝ}
    (hT : ContDiffAt ℝ ∞ T (Φ p).1) {Φ' : M → (ℝ × ℝ) × S2}
    (hΦ' : Φ' =ᶠ[𝓝 p] fun q ↦ (T (Φ q).1, (Φ q).2)) :
    ContMDiffAt (𝓡 4) JW ∞ Φ' p ∧ ∀ u : TangentSpace (𝓡 4) p,
      (mfderiv (𝓡 4) JW Φ' p u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) =
        (fderiv ℝ T (Φ p).1 (mfderiv (𝓡 4) JW Φ p u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).1,
          (mfderiv (𝓡 4) JW Φ p u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).2) := by
  have h1 := L.hasMFDerivAt_comp (hT.differentiableAt (by simp))
  have h2 : HasMFDerivAt (𝓡 4) (𝓡 2) (fun q ↦ (Φ q).2) p _ :=
    (hasMFDerivAt_snd (Φ p)).comp p L.mdifferentiableAt.hasMFDerivAt
  constructor
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ hΦ'
    exact (L.contMDiffAt_comp hT).prodMk (contMDiffAt_snd.comp p L.diffeo.contMDiffAt)
  · intro u
    rw [((h1.prodMk h2).congr_of_eventuallyEq hΦ').mfderiv]
    rfl

/-- If `T` pulls `h' + ρ'² dΩ²` back to `h + ρ² dΩ²`, then `(T × id) ∘ Φ` is a local isometry to
`h' + ρ'² dΩ²`. -/
theorem Loc.isLocalIsometry_plane (L : Loc g r p Φ h ρ) {T : ℝ × ℝ → ℝ × ℝ}
    (hT : ∀ᶠ x in 𝓝 (Φ p).1, ContDiffAt ℝ ∞ T x) {D : Set (ℝ × ℝ)}
    {h' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ' : ℝ × ℝ → ℝ}
    (hT' : ∀ᶠ x in 𝓝 (Φ p).1, T x ∈ D ∧ ρ' (T x) = ρ x ∧ ∀ a b : ℝ × ℝ,
      h x a b = h' (T x) (fderiv ℝ T x a) (fderiv ℝ T x b))
    {Φ' : M → (ℝ × ℝ) × S2} (hΦ' : Φ' =ᶠ[𝓝 p] fun q ↦ (T (Φ q).1, (Φ q).2)) :
    IsLocalIsometryToWarped g p Φ' D h' ρ' := by
  have hmet : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) JW ∞ Φ' q ∧ (Φ' q).1 ∈ D ∧
      ∀ u v : TangentSpace (𝓡 4) q, g.val q u v =
        warpedMetric h' ρ' (Φ' q) (mfderiv (𝓡 4) JW Φ' q u) (mfderiv (𝓡 4) JW Φ' q v) := by
    filter_upwards [L.eventually, L.tendsto.eventually hT, L.tendsto.eventually hT',
      hΦ'.eventually_nhds] with q Lq h1 h2 h3
    obtain ⟨h4, h5⟩ := Lq.hasMFDerivAt_plane h1 h3
    have h6 : Φ' q = (T (Φ q).1, (Φ q).2) := h3.self_of_nhds
    refine ⟨h4, by rw [h6]; exact h2.1, fun u v ↦ ?_⟩
    rw [Lq.metric_at]
    unfold warpedMetric
    rw [h5 u, h5 v, h6]
    simp only
    rw [h2.2.1, ← h2.2.2]
  refine ⟨isLocalDiffeomorphAt_of_injective (hmet.mono fun _ hq ↦ hq.1) (by simp) ?_,
    hmet.mono fun _ hq ↦ hq.2⟩
  have hinj : Function.Injective
      (mfderiv (𝓡 4) JW Φ' p : E4 →L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine nondegenerate g (p := p) fun v ↦ ?_
    rw [hmet.self_of_nhds.2.2]
    have hu' : mfderiv (𝓡 4) JW Φ' p (u : TangentSpace (𝓡 4) p) = 0 := hu
    rw [hu']
    unfold warpedMetric
    exact warpedMetric_zero_left _ _ _ _
  exact hinj

/-! ### Minkowski space in polar coordinates -/

/-- `((t, r), n) ↦ (t, r n)`. -/
def polar (z : (ℝ × ℝ) × S2) : ℝ × E3 := (z.1.1, z.1.2 • (z.2 : E3))

/-- `((t, r), y) ↦ (t, r y)`. -/
def polarAux (z : (ℝ × ℝ) × E3) : ℝ × E3 := (z.1.1, z.1.2 • z.2)

theorem contDiff_polarAux : ContDiff ℝ ∞ polarAux := by
  unfold polarAux
  fun_prop

theorem fderiv_polarAux (z u : (ℝ × ℝ) × E3) :
    fderiv ℝ polarAux z u = (u.1.1, z.1.2 • u.2 + u.1.2 • z.2) := by
  have h1 : HasFDerivAt (fun z : (ℝ × ℝ) × E3 ↦ z.1.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E3)) z :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E3)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : (ℝ × ℝ) × E3 ↦ z.1.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E3)) z :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L (ContinuousLinearMap.fst ℝ (ℝ × ℝ) E3)).hasFDerivAt
  have h3 : HasFDerivAt (fun z : (ℝ × ℝ) × E3 ↦ z.2)
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E3) z :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E3).hasFDerivAt
  have h4 : HasFDerivAt polarAux _ z := h1.prodMk (h2.smul h3)
  rw [h4.fderiv]
  simp

theorem polar_deriv (z : (ℝ × ℝ) × S2) :
    ContMDiffAt JW 𝓘(ℝ, ℝ × E3) ∞ polar z ∧ ∀ u : TangentSpace JW z,
      (mfderiv JW 𝓘(ℝ, ℝ × E3) polar z u : ℝ × E3) =
        ((u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).1.1,
          z.1.2 • dι z.2 (u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).2 +
            (u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).1.2 • (z.2 : E3)) := by
  have hv : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ (Subtype.val : S2 → E3) := by
    have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
    exact contMDiff_coe_sphere
  have h1 : HasMFDerivAt JW 𝓘(ℝ, ℝ × ℝ) (Prod.fst : (ℝ × ℝ) × S2 → ℝ × ℝ) z _ :=
    hasMFDerivAt_fst z
  have h2 : HasMFDerivAt JW 𝓘(ℝ, E3) (fun w : (ℝ × ℝ) × S2 ↦ (w.2 : E3)) z _ :=
    ((hv.mdifferentiable (by simp) z.2).hasMFDerivAt).comp z (hasMFDerivAt_snd z)
  have h3 : HasMFDerivAt JW 𝓘(ℝ, (ℝ × ℝ) × E3) (fun w : (ℝ × ℝ) × S2 ↦ (w.1, (w.2 : E3))) z
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2))).prod
        (dι z.2 ∘L ContinuousLinearMap.snd ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have h4 := ((contDiff_polarAux.differentiable (by simp) (z.1, (z.2 : E3))).hasFDerivAt
    |>.hasMFDerivAt).comp z h3
  have h5 : polar = polarAux ∘ fun w : (ℝ × ℝ) × S2 ↦ (w.1, (w.2 : E3)) := rfl
  constructor
  · rw [h5]
    refine contDiff_polarAux.contMDiff.contMDiffAt.comp z ?_
    exact contMDiffAt_fst.prodMk_space ((hv z.2).comp z contMDiffAt_snd)
  · intro u
    rw [h5, h4.mfderiv]
    exact fderiv_polarAux _ _

theorem minkowski_polar (z : (ℝ × ℝ) × S2) (u v : TangentSpace JW z) :
    minkowski (mfderiv JW 𝓘(ℝ, ℝ × E3) polar z u) (mfderiv JW 𝓘(ℝ, ℝ × E3) polar z v) =
      warpedMetric (schwarzschildPlane 0) (fun x ↦ x.2) z u v := by
  have h1 := (polar_deriv z).2
  rw [h1 u, h1 v]
  unfold warpedMetric minkowski schwarzschildPlane
  have hn : ⟪(z.2 : E3), (z.2 : E3)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  simp only [planarForm_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_dι, real_inner_comm (z.2 : E3), hn]
  simp
  ring

/-- A local isometry to the Schwarzschild metric with `m = 0` gives one to Minkowski space. -/
theorem exists_minkowski {D : Set (ℝ × ℝ)}
    (H : IsLocalIsometryToWarped g p Φ D (schwarzschildPlane 0) (fun x ↦ x.2)) :
    ∃ Φ : M → ℝ × E3, IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, ℝ × E3) ∞ Φ p ∧
      ∀ᶠ q in 𝓝 p, ∀ u v : TangentSpace (𝓡 4) q,
        g.val q u v = minkowski (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) Φ q u)
          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) Φ q v) := by
  obtain ⟨H1, H2⟩ := H
  have key : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ × E3) ∞ (polar ∘ Φ) q ∧
      ∀ u v : TangentSpace (𝓡 4) q,
        g.val q u v = minkowski (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) (polar ∘ Φ) q u)
          (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) (polar ∘ Φ) q v) := by
    filter_upwards [H2, eventually_isLocalDiffeomorphAt H1] with q h1 h2
    refine ⟨(polar_deriv (Φ q)).1.comp q h2.contMDiffAt, fun u v ↦ ?_⟩
    rw [h1.2, ← minkowski_polar, mfderiv_comp q
      ((polar_deriv (Φ q)).1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))]
    rfl
  refine ⟨polar ∘ Φ, isLocalDiffeomorphAt_of_injective (key.mono fun _ hq ↦ hq.1) (by simp) ?_,
    key.mono fun _ hq ↦ hq.2⟩
  have hinj : Function.Injective
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) (polar ∘ Φ) p : E4 →L[ℝ] ℝ × E3) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine nondegenerate g (p := p) fun v ↦ ?_
    rw [key.self_of_nhds.2]
    have hu' : mfderiv (𝓡 4) 𝓘(ℝ, ℝ × E3) (polar ∘ Φ) p (u : TangentSpace (𝓡 4) p) = 0 := hu
    rw [hu']
    change minkowski 0 _ = 0
    simp [minkowski]
  exact hinj

end Local

section Sph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [MulAction SO3 M]
variable {g : LorentzMetric M} {p : M} {Φ : M → (ℝ × ℝ) × S2}
  {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ : ℝ × ℝ → ℝ}

/-! ### Consequences of the reduced vacuum equations -/

/-- Local warped product data exist at every point with `r > 0`. -/
theorem exists_loc (hs : g.IsSphericallySymmetric) (hp : 0 < g.areaRadius p) :
    ∃ (Φ : M → (ℝ × ℝ) × S2) (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ),
      Loc g g.areaRadius p Φ h ρ := by
  obtain ⟨Φ, h, ρ, h1, h2, h3⟩ := hs.exists_warped hp
  exact ⟨Φ, h, ρ, h1, h2, h3.mono fun _ hq ↦ hq.1, h3.mono fun _ hq ↦ hq.2⟩

theorem Loc.radius_at (L : Loc g g.areaRadius p Φ h ρ) : g.areaRadius p = ρ (Φ p).1 :=
  L.radius.self_of_nhds

theorem Loc.hawkingMass_eq (L : Loc g g.areaRadius p Φ h ρ) :
    g.hawkingMass p = planarMass h ρ (Φ p).1 := by
  unfold LorentzMetric.hawkingMass planarMass
  rw [L.gradSq_eq, L.radius_at]

/-- The Hawking mass is locally constant where `r > 0`. -/
theorem eventually_hawkingMass_eq (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum)
    (hp : 0 < g.areaRadius p) : ∀ᶠ q in 𝓝 p, g.hawkingMass q = g.hawkingMass p := by
  obtain ⟨Φ, h, ρ, L⟩ := exists_loc hs hp
  filter_upwards [L.eventually, L.tendsto.eventually (L.planarSolution hv).mass_const] with q Lq hq
  rw [Lq.hawkingMass_eq, L.hawkingMass_eq, hq]

/-- Conclusion 1 of the theorem. -/
theorem hawkingMass_const (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum) :
    ∀ p ∈ g.regularSet, ∀ q ∈ connectedComponentIn g.regularSet p,
      g.hawkingMass q = g.hawkingMass p := by
  intro p hp q hq
  have hloc : IsLocallyConstant
      (fun x : connectedComponentIn g.regularSet p ↦ g.hawkingMass (x : M)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    exact continuous_subtype_val.continuousAt.eventually
      (eventually_hawkingMass_eq hs hv (connectedComponentIn_subset _ _ x.2).1)
  have : PreconnectedSpace (connectedComponentIn g.regularSet p) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  exact hloc.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨p, mem_connectedComponentIn hp⟩

/-! ### Local form of the metric -/

/-- The Eddington-Finkelstein form near a point of the regular set. -/
theorem Loc.exists_EFForm (L : Loc g g.areaRadius p Φ h ρ) (hv : g.IsVacuum)
    (hp : p ∈ g.regularSet) : ∃ v : ℝ × ℝ → ℝ, EFForm h ρ v (g.hawkingMass p) (Φ p).1 := by
  have H := L.planarSolution hv
  have hd : fderiv ℝ ρ (Φ p).1 ≠ 0 := fun h0 ↦ hp.2 (L.mfderiv_radius_eq_zero_iff.2 h0)
  obtain ⟨v, hv1, hv2⟩ := H.exists_null_coordinate hd
  rw [L.hawkingMass_eq]
  exact ⟨v, H.smooth_ρ, hv1, H.pos.self_of_nhds, hv2⟩

/-- Schwarzschild coordinates `(t, r, n)` near a point of the regular set with `r ≠ 2m`. -/
theorem Loc.exists_schwarzschild (L : Loc g g.areaRadius p Φ h ρ) (hv : g.IsVacuum)
    (hp : p ∈ g.regularSet) (hf : 1 - 2 * g.hawkingMass p / g.areaRadius p ≠ 0)
    {D : Set (ℝ × ℝ)} (hD : IsOpen (Prod.snd '' D)) (hpD : g.areaRadius p ∈ Prod.snd '' D)
    (hD' : ∀ t t' r : ℝ, (t, r) ∈ D → (t', r) ∈ D) :
    ∃ (t : M → ℝ) (n : M → S2), IsLocalIsometryToWarped g p
      (fun q ↦ ((t q, g.areaRadius q), n q)) D (schwarzschildPlane (g.hawkingMass p))
      (fun x ↦ x.2) := by
  obtain ⟨v, hEF⟩ := L.exists_EFForm hv hp
  obtain ⟨t, ht1, ht2⟩ := hEF.exists_schwarzschild (by rwa [← L.radius_at])
  refine ⟨fun q ↦ t (Φ q).1, fun q ↦ (Φ q).2, ?_⟩
  refine L.isLocalIsometry_plane (T := fun x ↦ (t x, ρ x)) (ρ' := fun x ↦ x.2)
    (h' := schwarzschildPlane (g.hawkingMass p)) (D := D) ?_ ?_ ?_
  · filter_upwards [ht1, hEF.1] with x h1 h2 using h1.prodMk h2
  · have hc : ContinuousAt ρ (Φ p).1 := hEF.1.self_of_nhds.continuousAt
    have hpD' : ρ (Φ p).1 ∈ Prod.snd '' D := by rwa [← L.radius_at]
    filter_upwards [ht2, hc.eventually (hD.mem_nhds hpD')] with x h1 h2
    obtain ⟨⟨t', r'⟩, h3, h4⟩ := h2
    refine ⟨?_, rfl, h1⟩
    have h5 : r' = ρ x := h4
    rw [← h5]
    exact hD' _ _ _ h3
  · filter_upwards [L.radius] with q hq
    rw [hq]

theorem gradSq_eq (hp : 0 < g.areaRadius p) :
    1 - 2 * g.hawkingMass p / g.areaRadius p = g.gradSq g.areaRadius p := by
  unfold LorentzMetric.hawkingMass
  field_simp
  ring

/-- Conclusion 2 of the theorem. -/
theorem isLocallySchwarzschild (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum)
    (hp : p ∈ g.regularSet) : IsLocallySchwarzschild g p (g.hawkingMass p) := by
  obtain ⟨Φ, h, ρ, L⟩ := exists_loc hs hp.1
  have hsnd : Prod.snd '' {x : ℝ × ℝ | 0 < x.2} = Set.Ioi 0 := by
    ext r; exact ⟨fun ⟨x, h1, h2⟩ ↦ h2 ▸ h1, fun hr ↦ ⟨(0, r), hr, rfl⟩⟩
  rcases lt_trichotomy (g.hawkingMass p) 0 with hm | hm | hm
  · refine Or.inr (Or.inr ⟨hm, ?_⟩)
    have hf : 1 - 2 * g.hawkingMass p / g.areaRadius p ≠ 0 := by
      have : 2 * g.hawkingMass p / g.areaRadius p < 0 := div_neg_of_neg_of_pos (by linarith) hp.1
      linarith
    obtain ⟨t, n, H⟩ := L.exists_schwarzschild hv hp hf (D := {x | 0 < x.2})
      (by rw [hsnd]; exact isOpen_Ioi) (by rw [hsnd]; exact hp.1) (fun _ _ _ h ↦ h)
    exact ⟨_, H⟩
  · refine Or.inr (Or.inl ⟨hm, ?_⟩)
    have hf : 1 - 2 * g.hawkingMass p / g.areaRadius p ≠ 0 := by simp [hm]
    obtain ⟨t, n, H⟩ := L.exists_schwarzschild hv hp hf (D := {x | 0 < x.2})
      (by rw [hsnd]; exact isOpen_Ioi) (by rw [hsnd]; exact hp.1) (fun _ _ _ h ↦ h)
    rw [hm] at H
    exact exists_minkowski H
  · refine Or.inl ⟨hm, ?_⟩
    obtain ⟨v, hEF⟩ := L.exists_EFForm hv hp
    obtain ⟨T, hT1, hT2⟩ := hEF.exists_kruskal hm
    exact ⟨_, L.isLocalIsometry_plane hT1 hT2 Filter.EventuallyEq.rfl⟩

/-- Conclusion 3 of the theorem: Schwarzschild coordinates and staticity where `dr` is
spacelike. -/
theorem schwarzschild_and_static (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum)
    (hp : p ∈ g.regularSet) (hg : 0 < g.gradSq g.areaRadius p) :
    ∃ (t : M → ℝ) (n : M → S2), IsLocalIsometryToWarped g p
        (fun q ↦ ((t q, g.areaRadius q), n q)) {x | 0 < x.2 ∧ 2 * g.hawkingMass p < x.2}
        (schwarzschildPlane (g.hawkingMass p)) (fun x ↦ x.2) ∧ IsStaticNear g p t := by
  obtain ⟨Φ, h, ρ, L⟩ := exists_loc hs hp.1
  have hf : 0 < 1 - 2 * g.hawkingMass p / g.areaRadius p := by rwa [gradSq_eq hp.1]
  have hr : 2 * g.hawkingMass p < g.areaRadius p := by
    rw [sub_pos, div_lt_one hp.1] at hf; exact hf
  have hsnd : Prod.snd '' {x : ℝ × ℝ | 0 < x.2 ∧ 2 * g.hawkingMass p < x.2} =
      Set.Ioi 0 ∩ Set.Ioi (2 * g.hawkingMass p) := by
    ext r; exact ⟨fun ⟨x, h1, h2⟩ ↦ h2 ▸ h1, fun hr ↦ ⟨(0, r), hr, rfl⟩⟩
  obtain ⟨t, n, H⟩ := L.exists_schwarzschild hv hp hf.ne'
    (D := {x | 0 < x.2 ∧ 2 * g.hawkingMass p < x.2})
    (by rw [hsnd]; exact isOpen_Ioi.inter isOpen_Ioi) (by rw [hsnd]; exact ⟨hp.1, hr⟩)
    (fun _ _ _ h ↦ h)
  exact ⟨t, n, H, isStaticNear_of_isLocalIsometry H hp.1 hf⟩

/-- Conclusion 4 of the theorem: the warped product form near a point with `r > 0`, and the identity
`∇_a ∇_b r = (m / r²) h_ab`. -/
theorem exists_warped_hess (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum)
    (hp : 0 < g.areaRadius p) :
    ∃ (Φ : M → (ℝ × ℝ) × S2) (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ),
      IsLocalIsometryToWarped g p Φ Set.univ h ρ ∧
      (∀ᶠ x in 𝓝 (Φ p).1, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ ρ x ∧ IsLorentzForm (h x)) ∧
      ∀ᶠ q in 𝓝 p, g.areaRadius q = ρ (Φ q).1 ∧ ∀ a b : ℝ × ℝ,
        hess h ρ (Φ q).1 a b = g.hawkingMass q / g.areaRadius q ^ 2 * h (Φ q).1 a b := by
  obtain ⟨Φ, h, ρ, L⟩ := exists_loc hs hp
  refine ⟨Φ, h, ρ, ⟨L.diffeo, L.metric.mono fun q hq ↦ ⟨Set.mem_univ _, hq⟩⟩,
    L.smooth.mono fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1⟩, L.eventually.mono fun q Lq ↦ ?_⟩
  refine ⟨Lq.radius_at, fun a b ↦ ?_⟩
  rw [Lq.hawkingMass_eq, Lq.radius_at]
  exact (Lq.planarSolution hv).hess_eq a b

/-! ### The critical points of the area radius -/

/-- Conclusion 5 of the theorem: `m = r / 2` where `dr = 0`. -/
theorem hawkingMass_of_critical (hp : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g.areaRadius p = 0) :
    g.hawkingMass p = g.areaRadius p / 2 := by
  have h0 : g.gradSq g.areaRadius p = 0 := by
    unfold LorentzMetric.gradSq
    simp only [hp]
    rfl
  rw [LorentzMetric.hawkingMass, h0]
  ring

/-- Conclusion 6 of the theorem, first half. -/
theorem interior_critical_eq_empty (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum) :
    interior {p | 0 < g.areaRadius p ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g.areaRadius p = 0} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have h1 : ∀ᶠ q in 𝓝 p, 0 < g.areaRadius q ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g.areaRadius q = 0 :=
    mem_interior_iff_mem_nhds.1 hp
  obtain ⟨Φ, h, ρ, L⟩ := exists_loc hs h1.self_of_nhds.1
  refine (L.planarSolution hv).not_eventually_fderiv_eq_zero (L.eventually_plane ?_)
  filter_upwards [h1, L.eventually] with q h2 Lq
  exact Lq.mfderiv_radius_eq_zero_iff.1 h2.2

/-- Conclusion 6 of the theorem, second half. -/
theorem subset_closure_regularSet (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum) :
    {p | 0 < g.areaRadius p} ⊆ closure g.regularSet := by
  intro p hp
  by_contra hcl
  have h1 : ∀ᶠ q in 𝓝 p, q ∉ g.regularSet := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with q hq hq'
    exact hq (subset_closure hq')
  have h2 : ∀ᶠ q in 𝓝 p, 0 < g.areaRadius q :=
    (isOpen_lt continuous_const hs.continuous_areaRadius).mem_nhds hp
  have h3 : p ∈ interior
      {p | 0 < g.areaRadius p ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g.areaRadius p = 0} := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [h1, h2] with q h4 h5
    exact ⟨h5, by_contra fun h6 ↦ h4 ⟨h5, h6⟩⟩
  rw [interior_critical_eq_empty hs hv] at h3
  exact h3

end Sph

end MainAux

/-- **Birkhoff's theorem** (Jebsen 1921, Birkhoff 1923).  Let `g` be a smooth Lorentzian metric on a
four-manifold `M` with `Ric(g) = 0`, spherically symmetric under an action of `SO(3)`.  Let `r` be
the area radius and `m = (r/2)(1 - g⁻¹(dr,dr))` the Hawking mass.  Then:

1. `m` is constant on every connected component of `{r > 0, dr ≠ 0}`;
2. every point of `{r > 0, dr ≠ 0}` has a neighbourhood isometric to an open subset of the maximally
   extended Schwarzschild spacetime of mass `m`;
3. near every point where `dr` is spacelike, `g = -(1-2m/r) dt² + (1-2m/r)⁻¹ dr² + r² dΩ²` in
   suitable coordinates `(t, r, n)`, `n ∈ S²`, with `r > 2m`, and `∂_t` is a timelike Killing field
   orthogonal to the level sets of `t`, so `g` is static there;
4. near every point with `r > 0`, `g = h + r² dΩ²` with `h` a Lorentzian metric on an open subset of
   the plane, and `∇_a ∇_b r = (m / r²) h_ab`;
5. `m = r / 2` wherever `dr = 0`;
6. `{r > 0, dr = 0}` has empty interior, so `{r > 0, dr ≠ 0}` is dense in `{r > 0}`.

Remarks on the reading of the statement:
* `r` is `LorentzMetric.areaRadius`, defined through the rotation generators; the metric of the orbit
  of `p` is `r(p)²` times the round metric, so this is the radius with `Area = 4 π r²` (the area
  formula itself is not formalised);
* the coordinates in 3 and 4 and the Killing field in 3 are local, near each point; no single Killing
  field on the whole region is asserted, and the orbit space is not constructed as a manifold;
* connectedness, time orientation and the Hausdorff property of `M` are not needed. -/
theorem birkhoff {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
    [MulAction SO3 M] (g : LorentzMetric M) (hs : g.IsSphericallySymmetric) (hv : g.IsVacuum) :
    -- 1. the Hawking mass is constant on components
    (∀ p ∈ g.regularSet, ∀ q ∈ connectedComponentIn g.regularSet p,
      g.hawkingMass q = g.hawkingMass p) ∧
    -- 2. local isometry to the maximally extended Schwarzschild spacetime
    (∀ p ∈ g.regularSet, IsLocallySchwarzschild g p (g.hawkingMass p)) ∧
    -- 3. Schwarzschild coordinates and staticity where `dr` is spacelike
    (∀ p ∈ g.regularSet, 0 < g.gradSq g.areaRadius p →
      ∃ (t : M → ℝ) (n : M → S2), IsLocalIsometryToWarped g p
        (fun q ↦ ((t q, g.areaRadius q), n q)) {x | 0 < x.2 ∧ 2 * g.hawkingMass p < x.2}
        (schwarzschildPlane (g.hawkingMass p)) (fun x ↦ x.2) ∧ IsStaticNear g p t) ∧
    -- 4. warped product form and `∇_a ∇_b r = (m / r²) h_ab`
    (∀ p, 0 < g.areaRadius p →
      ∃ (Φ : M → (ℝ × ℝ) × S2) (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ : ℝ × ℝ → ℝ),
        IsLocalIsometryToWarped g p Φ Set.univ h ρ ∧
        (∀ᶠ x in 𝓝 (Φ p).1, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ ρ x ∧ IsLorentzForm (h x)) ∧
        ∀ᶠ q in 𝓝 p, g.areaRadius q = ρ (Φ q).1 ∧ ∀ a b : ℝ × ℝ,
          hess h ρ (Φ q).1 a b = g.hawkingMass q / g.areaRadius q ^ 2 * h (Φ q).1 a b) ∧
    -- 5. `m = r / 2` where `dr = 0`
    (∀ p, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g.areaRadius p = 0 → g.hawkingMass p = g.areaRadius p / 2) ∧
    -- 6. the critical set has empty interior and the regular set is dense
    interior {p | 0 < g.areaRadius p ∧ mfderiv (𝓡 4) 𝓘(ℝ, ℝ) g.areaRadius p = 0} = ∅ ∧
    {p | 0 < g.areaRadius p} ⊆ closure g.regularSet :=
  ⟨MainAux.hawkingMass_const hs hv, fun _ hp ↦ MainAux.isLocallySchwarzschild hs hv hp,
    fun _ hp hg ↦ MainAux.schwarzschild_and_static hs hv hp hg,
    fun _ hp ↦ MainAux.exists_warped_hess hs hv hp, fun _ hp ↦ MainAux.hawkingMass_of_critical hp,
    MainAux.interior_critical_eq_empty hs hv, MainAux.subset_closure_regularSet hs hv⟩

end Birkhoff
