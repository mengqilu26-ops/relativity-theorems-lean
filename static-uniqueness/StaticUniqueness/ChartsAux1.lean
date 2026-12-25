import StaticUniqueness.Conformal

/-!
# Auxiliary lemmas for `Charts.lean`: smoothness and positivity of pulled back metrics
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace StaticUniqueness

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- `pullbackMetric` computed within the domain `t` of the parametrization. -/
theorem charts_pullback_contDiffOn_self (γ : Metric M) {t : Set E3} {f : E3 → M}
    (hu : UniqueDiffOn ℝ t) (hf : ContMDiffOn 𝓘(ℝ, E3) (𝓡∂ 3) ∞ f t) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => pullbackMetric γ t f x i j) t := by
  have hσ : ∀ k : Fin 3, ContMDiffOn 𝓘(ℝ, E3) (𝓘(ℝ, E3).prod 𝓘(ℝ, E3)) ∞
      (fun x : E3 => (⟨x, bv k⟩ : TangentBundle 𝓘(ℝ, E3) E3)) t := fun k =>
    contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu.uniqueMDiffOn
  have hv : ∀ k : Fin 3, ContMDiffOn 𝓘(ℝ, E3) ((𝓡∂ 3).prod 𝓘(ℝ, E3)) ∞
      (fun x : E3 => (TotalSpace.mk' E3 (f x) (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f t x (bv k)) :
        TangentBundle (𝓡∂ 3) M)) t := fun k => hT.comp (hσ k) (fun x hx => hx)
  intro x hx
  have key : ContMDiffWithinAt 𝓘(ℝ, E3) ((𝓡∂ 3).prod 𝓘(ℝ, ℝ)) ∞
      (fun m : E3 ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (f m)
        (γ.inner (f m) (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f t m (bv i))
          (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f t m (bv j)))) t x := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := E3) (F₂ := E3)
    · exact ContMDiffAt.comp_contMDiffWithinAt x γ.contMDiff.contMDiffAt (hf x hx)
    · exact hv i x hx
    · exact hv j x hx
  simp only [contMDiffWithinAt_totalSpace] at key
  exact key.2.contDiffWithinAt

theorem charts_pullback_congr (γ : Metric M) {s t : Set E3} (f : E3 → M) {x : E3}
    (hst : t =ᶠ[𝓝 x] s) : pullbackMetric γ s f x = pullbackMetric γ t f x := by
  unfold pullbackMetric
  rw [mfderivWithin_congr_set hst]

theorem charts_pullback_contDiffOn (γ : Metric M) {s t : Set E3} {f : E3 → M}
    (hst : ∀ x ∈ t, t =ᶠ[𝓝 x] s)
    (hu : UniqueDiffOn ℝ t) (hf : ContMDiffOn 𝓘(ℝ, E3) (𝓡∂ 3) ∞ f t) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => pullbackMetric γ s f x i j) t :=
  (charts_pullback_contDiffOn_self γ hu hf i j).congr fun x hx => by
    rw [charts_pullback_congr γ f (hst x hx)]

theorem charts_sum_bv (v : Fin 3 → ℝ) : (∑ i, v i • bv i : E3) = WithLp.toLp 2 v := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

/-- The quadratic form of a Gram matrix. -/
theorem charts_gram_apply (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (L : E3 →L[ℝ] E3) (v w : Fin 3 → ℝ) :
    ∑ i, ∑ j, v i * B (L (bv i)) (L (bv j)) * w j
      = B (L (WithLp.toLp 2 v)) (L (WithLp.toLp 2 w)) := by
  rw [← charts_sum_bv v, ← charts_sum_bv w]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem charts_gram_posDef (B : E3 →L[ℝ] E3 →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) (L : E3 →L[ℝ] E3) (hL : Function.Injective L) :
    (Matrix.of fun i j : Fin 3 => B (L (bv i)) (L (bv j))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hsymm (L (bv i))]
  · intro v hv
    have h1 : star v ⬝ᵥ ((Matrix.of fun i j : Fin 3 => B (L (bv i)) (L (bv j))) *ᵥ v)
        = B (L (WithLp.toLp 2 v)) (L (WithLp.toLp 2 v)) := by
      rw [← charts_gram_apply]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum, mul_assoc]
    rw [h1]
    refine hpos _ fun h0 => hv ?_
    have := hL (h0.trans (map_zero L).symm)
    simpa using this

theorem charts_pullback_posDef (γ : Metric M) {s : Set E3} {f : E3 → M} {x : E3}
    (hinj : Function.Injective (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f s x)) :
    (pullbackMetric γ s f x).PosDef :=
  charts_gram_posDef (γ.inner (f x)) (γ.symm (f x)) (γ.pos (f x))
    (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f s x) hinj

/-- A map with a differentiable left inverse has injective derivative. -/
theorem charts_mfderivWithin_injective {s : Set E3} {f : E3 → M} {g : M → E3} {x : E3}
    (hx : x ∈ s) (hs : UniqueDiffWithinAt ℝ s x)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, E3) (𝓡∂ 3) f s x)
    (hg : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, E3) g (f x))
    (hgf : ∀ᶠ y in 𝓝[s] x, g (f y) = y) :
    ∀ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, E3) g (f x) (mfderivWithin 𝓘(ℝ, E3) (𝓡∂ 3) f s x v) = v := by
  intro v
  have h1 := mfderiv_comp_mfderivWithin x hg hf hs.uniqueMDiffWithinAt
  have h2 : mfderivWithin 𝓘(ℝ, E3) 𝓘(ℝ, E3) (g ∘ f) s x
      = mfderivWithin 𝓘(ℝ, E3) 𝓘(ℝ, E3) id s x :=
    Filter.EventuallyEq.mfderivWithin_eq hgf (hgf.self_of_nhdsWithin hx)
  rw [mfderivWithin_id hs.uniqueMDiffWithinAt, h1] at h2
  exact DFunLike.congr_fun h2 v

set_option synthInstance.maxHeartbeats 200000 in
theorem charts_smul_contMDiff (γ : Metric M) {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ψ) :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, E3 →L[ℝ] E3 →L[ℝ] ℝ)) ∞
      (fun p : M => TotalSpace.mk' (E3 →L[ℝ] E3 →L[ℝ] ℝ)
        (E := fun p : M => TangentSpace (𝓡∂ 3) p →L[ℝ] TangentSpace (𝓡∂ 3) p →L[ℝ] ℝ)
        p (ψ p • γ.inner p)) :=
  ContMDiff.smul_section hψ γ.contMDiff

end StaticUniqueness
