import StaticUniqueness.Conformal

/-!
# Coordinate calculus in a half-space (auxiliary lemmas for `Boundary`)
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

section smooth

variable {H O : Set E3}

theorem lapse_pd_contDiffOn (hH : UniqueDiffOn ℝ H) (hO : IsOpen O) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (H ∩ O)) (i : Fin 3) : ContDiffOn ℝ ∞ (pd H i f) (H ∩ O) := by
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ f (H ∩ O)) (H ∩ O) :=
    hf.fderivWithin (hH.inter hO) (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun y => fderivWithin ℝ f (H ∩ O) y (bv i)) (H ∩ O) :=
    h1.clm_apply contDiffOn_const
  refine h2.congr fun y hy => ?_
  unfold pd
  rw [fderivWithin_inter (hO.mem_nhds hy.2)]

theorem lapse_det_contDiffOn {T : Set E3} {G : MetricField}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) T) :
    ContDiffOn ℝ ∞ (fun y => (G y).det) T := by
  simp only [Matrix.det_apply']
  refine ContDiffOn.sum fun σ _ => ?_
  exact contDiffOn_const.mul (contDiffOn_prod fun i _ => hG _ _)

theorem lapse_adjugate_contDiffOn {T : Set E3} {G : MetricField}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) T) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun y => (G y).adjugate i j) T := by
  simp only [Matrix.adjugate_apply]
  refine lapse_det_contDiffOn (G := fun y => (G y).updateRow j (Pi.single i 1)) fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne h]
    exact hG a b

theorem lapse_inv_contDiffOn {T : Set E3} {G : MetricField}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) T) (hdet : ∀ y ∈ T, (G y).det ≠ 0)
    (i j : Fin 3) : ContDiffOn ℝ ∞ (fun y => (G y)⁻¹ i j) T := by
  have : ∀ y, (G y)⁻¹ i j = ((G y).det)⁻¹ * (G y).adjugate i j := by
    intro y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [this]
  exact ((lapse_det_contDiffOn hG).inv hdet).mul (lapse_adjugate_contDiffOn hG i j)

theorem lapse_christoffel_contDiffOn (hH : UniqueDiffOn ℝ H) (hO : IsOpen O) {G : MetricField}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (H ∩ O)) (hdet : ∀ y ∈ H ∩ O, (G y).det ≠ 0)
    (k i j : Fin 3) : ContDiffOn ℝ ∞ (christoffel H G k i j) (H ∩ O) := by
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => ?_)
  exact (lapse_inv_contDiffOn hG hdet k l).mul
    (((lapse_pd_contDiffOn hH hO (hG l j) i).add (lapse_pd_contDiffOn hH hO (hG l i) j)).sub
      (lapse_pd_contDiffOn hH hO (hG i j) l))

theorem lapse_ricci_contDiffOn (hH : UniqueDiffOn ℝ H) (hO : IsOpen O) {G : MetricField}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (H ∩ O)) (hdet : ∀ y ∈ H ∩ O, (G y).det ≠ 0)
    (i j : Fin 3) : ContDiffOn ℝ ∞ (ricci H G i j) (H ∩ O) := by
  have hC := lapse_christoffel_contDiffOn hH hO hG hdet
  unfold ricci
  refine ((ContDiffOn.sum fun k _ => ?_).sub (ContDiffOn.sum fun k _ => ?_)).add
    (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ => ?_)
  · exact lapse_pd_contDiffOn hH hO (hC k i j) k
  · exact lapse_pd_contDiffOn hH hO (hC k i k) j
  · exact ((hC k k l).mul (hC l i j)).sub ((hC k j l).mul (hC l i k))

theorem lapse_hessian_contDiffOn (hH : UniqueDiffOn ℝ H) (hO : IsOpen O) {G : MetricField}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (H ∩ O)) (hdet : ∀ y ∈ H ∩ O, (G y).det ≠ 0)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f (H ∩ O))
    (i j : Fin 3) : ContDiffOn ℝ ∞ (hessian H G f i j) (H ∩ O) := by
  unfold hessian
  refine (lapse_pd_contDiffOn hH hO (lapse_pd_contDiffOn hH hO hf j) i).sub
    (ContDiffOn.sum fun k _ => ?_)
  exact (lapse_christoffel_contDiffOn hH hO hG hdet k i j).mul (lapse_pd_contDiffOn hH hO hf k)

end smooth

section congr

variable {H Ω : Set E3}

theorem lapse_pd_congr (hΩ : IsOpen Ω) (hH : Ω ⊆ H) {f g : E3 → ℝ} (h : ∀ y ∈ Ω, f y = g y)
    (i : Fin 3) : ∀ y ∈ Ω, pd univ i f y = pd H i g y := by
  intro y hy
  unfold pd
  rw [fderivWithin_univ, fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hy) hH),
    (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) h).fderiv_eq]

theorem lapse_christoffel_congr (hΩ : IsOpen Ω) (hH : Ω ⊆ H) {G G' : MetricField}
    (h : ∀ y ∈ Ω, G y = G' y) (k i j : Fin 3) :
    ∀ y ∈ Ω, christoffel univ G k i j y = christoffel H G' k i j y := by
  intro y hy
  have hp : ∀ a b c, pd univ c (fun y => G y a b) y = pd H c (fun y => G' y a b) y :=
    fun a b c => lapse_pd_congr hΩ hH (fun z hz => by rw [h z hz]) c y hy
  unfold christoffel
  simp only [hp, h y hy]

theorem lapse_ricci_congr (hΩ : IsOpen Ω) (hH : Ω ⊆ H) {G G' : MetricField}
    (h : ∀ y ∈ Ω, G y = G' y) (i j : Fin 3) :
    ∀ y ∈ Ω, ricci univ G i j y = ricci H G' i j y := by
  intro y hy
  have hC := lapse_christoffel_congr hΩ hH h
  have hp : ∀ a b c d, pd univ d (christoffel univ G a b c) y = pd H d (christoffel H G' a b c) y :=
    fun a b c d => lapse_pd_congr hΩ hH (hC a b c) d y hy
  unfold ricci
  simp only [hp, fun a b c => hC a b c y hy]

theorem lapse_hessian_congr (hΩ : IsOpen Ω) (hH : Ω ⊆ H) {G G' : MetricField}
    (h : ∀ y ∈ Ω, G y = G' y) {f g : E3 → ℝ} (hf : ∀ y ∈ Ω, f y = g y) (i j : Fin 3) :
    ∀ y ∈ Ω, hessian univ G f i j y = hessian H G' g i j y := by
  intro y hy
  have hC := lapse_christoffel_congr hΩ hH h
  unfold hessian
  rw [lapse_pd_congr hΩ hH (lapse_pd_congr hΩ hH hf j) i y hy]
  simp only [fun a b c => hC a b c y hy, fun a => lapse_pd_congr hΩ hH hf a y hy]

end congr

/-- A function vanishing on the boundary plane has vanishing tangential derivatives there. -/
theorem lapse_pd_tangential {O : Set E3} (hO : IsOpen O) {f : E3 → ℝ} {y : E3} (hy : y ∈ O)
    (hy0 : y 0 = 0) (hf : DifferentiableWithinAt ℝ f {z : E3 | 0 ≤ z 0} y)
    (h0 : ∀ z ∈ O, z 0 = 0 → f z = 0) {b : Fin 3} (hb : b ≠ 0) :
    pd {z : E3 | 0 ≤ z 0} b f y = 0 := by
  have hc : ∀ t : ℝ, (y + t • bv b) 0 = 0 := by
    intro t
    simp [hy0, hb.symm]
  have hg : HasDerivAt (fun t : ℝ => y + t • bv b) (bv b) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (bv b)).const_add y
  have hf' : HasFDerivWithinAt f (fderivWithin ℝ f {z : E3 | 0 ≤ z 0} y) {z : E3 | 0 ≤ z 0}
      ((fun t : ℝ => y + t • bv b) 0) := by
    simpa using hf.hasFDerivWithinAt
  have h1 := hf'.comp_hasDerivAt (0:ℝ) hg (Eventually.of_forall fun t => (hc t).ge)
  have h2 : (f ∘ fun t : ℝ => y + t • bv b) =ᶠ[𝓝 0] fun _ => 0 := by
    have : ∀ᶠ t : ℝ in 𝓝 0, y + t • bv b ∈ O := by
      apply hg.continuousAt.eventually_mem
      apply hO.mem_nhds
      simpa using hy
    filter_upwards [this] with t ht
    exact h0 _ ht (hc t)
  exact h1.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq h2)

/-- The open half of a relatively open subset of the half-space accumulates at every point. -/
theorem lapse_mem_closure {O : Set E3} (hO : IsOpen O) {x : E3} (hx : x ∈ O) (hx0 : 0 ≤ x 0) :
    x ∈ closure (O ∩ {z : E3 | 0 < z 0}) := by
  apply hO.inter_closure
  refine ⟨hx, ?_⟩
  have := closure_open_halfSpace (n := 3) 2 0 0
  rw [this]
  exact hx0

/-- The coordinate form of the argument: if `W·Ric = ∇²W` for `x⁰ > 0`, and `W = 0`, `∂₀W ≠ 0` on
`x⁰ = 0`, then `Γ⁰ₐ_b = 0` on `x⁰ = 0`. -/
theorem lapse_christoffel_zero {H O : Set E3} (hHe : H = {z : E3 | 0 ≤ z 0})
    (hH : UniqueDiffOn ℝ H) (hO : IsOpen O) {G : MetricField}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun y => G y i j) (H ∩ O)) (hdet : ∀ y ∈ H ∩ O, (G y).det ≠ 0)
    {W : E3 → ℝ} (hW : ContDiffOn ℝ ∞ W (H ∩ O)) (hW0 : ∀ y ∈ O, y 0 = 0 → W y = 0)
    (hst : ∀ y ∈ O, 0 < y 0 → ∀ i j, W y * ricci H G i j y = hessian H G W i j y)
    {x : E3} (hx : x ∈ O) (hx0 : x 0 = 0) (hd : pd H 0 W x ≠ 0) {a b : Fin 3} (ha : a ≠ 0)
    (hb : b ≠ 0) : christoffel H G 0 a b x = 0 := by
  subst hHe
  set H : Set E3 := {z : E3 | 0 ≤ z 0} with hHdef
  have hxT : x ∈ H ∩ O := ⟨hx0.ge, hx⟩
  have hdiff : ∀ {f : E3 → ℝ}, ContDiffOn ℝ ∞ f (H ∩ O) → ∀ y ∈ H ∩ O,
      DifferentiableWithinAt ℝ f H y := by
    intro f hf y hy
    exact ((hf y hy).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin H (hO.mem_nhds hy.2))
  -- the equation at `x`, by continuity
  have hess : hessian H G W a b x = 0 := by
    have hcont : ContinuousOn (fun y => W y * ricci H G a b y - hessian H G W a b y) (H ∩ O) :=
      (hW.continuousOn.mul (lapse_ricci_contDiffOn hH hO hG hdet a b).continuousOn).sub
        (lapse_hessian_contDiffOn hH hO hG hdet hW a b).continuousOn
    have hsub : O ∩ {z : E3 | 0 < z 0} ⊆ H ∩ O := fun z hz =>
      ⟨show 0 ≤ z 0 from le_of_lt hz.2, hz.1⟩
    have hne : (𝓝[O ∩ {z : E3 | 0 < z 0}] x).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (lapse_mem_closure hO hx hx0.ge)
    have h1 := (hcont x hxT).mono hsub
    have h2 : Tendsto (fun y => W y * ricci H G a b y - hessian H G W a b y)
        (𝓝[O ∩ {z : E3 | 0 < z 0}] x) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hst y hy.1 hy.2, sub_self]
    have h3 : W x * ricci H G a b x - hessian H G W a b x = 0 := tendsto_nhds_unique h1 h2
    rw [hW0 x hx hx0, zero_mul, zero_sub, neg_eq_zero] at h3
    exact h3
  -- tangential derivatives vanish
  have ht : ∀ k : Fin 3, k ≠ 0 → ∀ y ∈ O, y 0 = 0 → pd H k W y = 0 := fun k hk y hy hy0 =>
    lapse_pd_tangential hO hy hy0 (hdiff hW y ⟨hy0.ge, hy⟩) hW0 hk
  have ht2 : pd H a (pd H b W) x = 0 :=
    lapse_pd_tangential hO hx hx0 (hdiff (lapse_pd_contDiffOn hH hO hW b) x hxT) (ht b hb) ha
  unfold hessian at hess
  rw [ht2, Fin.sum_univ_three, ht 1 (by decide) x hx hx0, ht 2 (by decide) x hx hx0] at hess
  have : christoffel H G 0 a b x * pd H 0 W x = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_right hd

end StaticUniqueness
