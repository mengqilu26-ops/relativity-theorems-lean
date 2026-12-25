import EulerShock.Defs

/-! # Differentiation under the integral sign and the divergence theorem on a slab -/

open MeasureTheory Set

namespace RelEuler

/-- A family of functions on the slab `[0,T) × ℝ³` vanishes for large `|x|`, locally uniformly
in time. -/
def SpatiallyCompact (T : ℝ) (ψ : ℝ × E3 → ℝ) : Prop :=
  ∀ τ < T, ∃ R : ℝ, ∀ t ∈ Icc 0 τ, ∀ x : E3, R ≤ ‖x‖ → ψ (t, x) = 0

theorem calc_slab_nhds {T t : ℝ} (ht : t ∈ Ioo 0 T) (x : E3) : slab T ∈ nhds (t, x) := by
  refine Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (t, x) ∈ Ioo 0 T ×ˢ (univ : Set E3) from ⟨ht, mem_univ _⟩)) ?_
  exact prod_mono Ioo_subset_Ico_self subset_rfl

theorem calc_differentiableAt {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : E3) : DifferentiableAt ℝ ψ (t, x) :=
  (hψ.contDiffAt (calc_slab_nhds ht x)).differentiableAt one_ne_zero

theorem calc_continuousOn_pd {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    (μ : Fin 4) : ContinuousOn (pd μ ψ) (Ioo 0 T ×ˢ (univ : Set E3)) := by
  have h1 : ContDiffOn ℝ 1 ψ (Ioo 0 T ×ˢ (univ : Set E3)) :=
    hψ.mono (prod_mono Ioo_subset_Ico_self subset_rfl)
  exact (h1.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_univ) le_rfl).clm_apply
    continuousOn_const

theorem calc_continuous_pd {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    (μ : Fin 4) {t : ℝ} (ht : t ∈ Ioo 0 T) : Continuous (fun x : E3 => pd μ ψ (t, x)) :=
  (calc_continuousOn_pd hψ μ).comp_continuous (by fun_prop) (fun x => ⟨ht, mem_univ x⟩)

theorem calc_continuous_slice {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContinuousOn ψ (slab T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : Continuous (fun x : E3 => ψ (t, x)) :=
  hψ.comp_continuous (by fun_prop) (fun x => ⟨ht, mem_univ x⟩)

/-- The derivatives of a spatially compact function vanish for large `|x|`. -/
theorem calc_pd_eq_zero {ψ : ℝ × E3 → ℝ} {τ R : ℝ}
    (hR : ∀ t ∈ Icc 0 τ, ∀ x : E3, R ≤ ‖x‖ → ψ (t, x) = 0) (μ : Fin 4) {t : ℝ}
    (ht : t ∈ Ioo 0 τ) {x : E3} (hx : R < ‖x‖) : pd μ ψ (t, x) = 0 := by
  have h : ψ =ᶠ[nhds (t, x)] fun _ => 0 := by
    have ho : IsOpen (Ioo 0 τ ×ˢ {y : E3 | R < ‖y‖}) :=
      isOpen_Ioo.prod (isOpen_lt continuous_const continuous_norm)
    filter_upwards [ho.mem_nhds (show (t, x) ∈ Ioo 0 τ ×ˢ {y : E3 | R < ‖y‖} from ⟨ht, hx⟩)]
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact hR s (Ioo_subset_Icc_self hs) y (le_of_lt hy)
  rw [pd, h.fderiv_eq]
  simp

theorem calc_integrable_of_zero {f : E3 → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : ∀ x : E3, R < ‖x‖ → f x = 0) : Integrable f := by
  refine hf.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) fun x hx => hR x ?_)
  simpa using hx

theorem integrable_slice {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContinuousOn ψ (slab T))
    (hs : SpatiallyCompact T ψ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Integrable (fun x : E3 => ψ (t, x)) := by
  obtain ⟨τ, h1, h2⟩ := exists_between ht.2
  obtain ⟨R, hR⟩ := hs τ h2
  exact calc_integrable_of_zero (calc_continuous_slice hψ ht)
    fun x hx => hR t ⟨ht.1, h1.le⟩ x hx.le

theorem calc_integrable_pd {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    (hs : SpatiallyCompact T ψ) (μ : Fin 4) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Integrable (fun x : E3 => pd μ ψ (t, x)) := by
  obtain ⟨τ, h1, h2⟩ := exists_between ht.2
  obtain ⟨R, hR⟩ := hs τ h2
  exact calc_integrable_of_zero (calc_continuous_pd hψ μ ht)
    fun x hx => calc_pd_eq_zero hR μ ⟨ht.1, h1⟩ hx

theorem calc_hasDerivAt_time {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x : E3) :
    HasDerivAt (fun s => ψ (s, x)) (pd 0 ψ (t, x)) t := by
  have h := (calc_differentiableAt hψ ht x).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E3)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact h.comp_hasDerivAt t h2

theorem calc_hasLineDerivAt {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    {t : ℝ} (ht : t ∈ Ioo 0 T) (i : Fin 3) (x : E3) :
    HasLineDerivAt ℝ (fun y : E3 => ψ (t, y)) (pd i.succ ψ (t, x)) x
      (EuclideanSpace.single i (1 : ℝ)) := by
  have h := (calc_differentiableAt hψ ht x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E3 => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E3) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h3 := (h.comp x h2).hasLineDerivAt (EuclideanSpace.single i (1 : ℝ))
  have h4 : ((fderiv ℝ ψ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3))
      (EuclideanSpace.single i (1 : ℝ)) = pd i.succ ψ (t, x) := by
    simp [pd, e4]
  rw [h4] at h3
  exact h3

/-- `∫ ∂_i ψ = 0`. -/
theorem calc_integral_pd_space {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    (hs : SpatiallyCompact T ψ) (i : Fin 3) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ x : E3, pd i.succ ψ (t, x) = 0 := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure E3)) (f := fun _ : E3 => (1 : ℝ)) (f' := fun _ => (0 : ℝ))
    (g := fun y : E3 => ψ (t, y)) (g' := fun y : E3 => pd i.succ ψ (t, y))
    (v := EuclideanSpace.single i (1 : ℝ)) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using calc_integrable_pd hψ hs i.succ ht)
    (by simpa using integrable_slice hψ.continuousOn hs (Ioo_subset_Ico_self ht))
    (fun x _ => (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt _)
    (fun x _ => calc_hasLineDerivAt hψ ht i x)
  simpa using h

theorem transport_integral {T : ℝ} {ψ : ℝ × E3 → ℝ} (hψ : ContDiffOn ℝ 1 ψ (slab T))
    (hs : SpatiallyCompact T ψ) :
    ContinuousOn (fun t => ∫ x : E3, ψ (t, x)) (Ico 0 T) ∧
      ∀ t ∈ Ioo 0 T, Integrable (fun x : E3 => pd 0 ψ (t, x)) ∧
        HasDerivAt (fun t => ∫ x : E3, ψ (t, x)) (∫ x : E3, pd 0 ψ (t, x)) t := by
  constructor
  · intro t ht
    obtain ⟨τ, h1, h2⟩ := exists_between ht.2
    obtain ⟨R, hR⟩ := hs τ h2
    have hc : ContinuousOn (fun t => ∫ x : E3, ψ (t, x)) (Icc 0 τ) := by
      refine continuousOn_integral_of_compact_support (f := fun t x => ψ (t, x))
        (isCompact_closedBall (0 : E3) R) ?_ ?_
      · exact hψ.continuousOn.mono (prod_mono (fun s hs => ⟨hs.1, hs.2.trans_lt h2⟩) subset_rfl)
      · intro s x hs' hx
        refine hR s hs' x ?_
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hx.le
    refine (hc t ⟨ht.1, h1.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)]
      with s hs1 hs2 using ⟨hs1.1, hs2.le⟩
  · intro t ht
    obtain ⟨a, ha0, hat⟩ := exists_between ht.1
    obtain ⟨b, htb, hbT⟩ := exists_between ht.2
    obtain ⟨τ, hbτ, hτT⟩ := exists_between hbT
    obtain ⟨R, hR⟩ := hs τ hτT
    have hsub : Icc a b ⊆ Ioo 0 T := fun s hs => ⟨ha0.trans_le hs.1, hs.2.trans_lt hbT⟩
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E3) R)).exists_bound_of_continuousOn
      ((calc_continuousOn_pd hψ 0).mono (prod_mono hsub (subset_univ (Metric.closedBall (0 : E3) R))))
    have hnhds : Icc a b ∈ nhds t := Icc_mem_nhds hat htb
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t (x : E3) => ψ (t, x))
      (F' := fun t (x : E3) => pd 0 ψ (t, x))
      (bound := (Metric.closedBall (0 : E3) R).indicator fun _ => C) hnhds ?_ ?_ ?_ ?_ ?_ ?_
    · filter_upwards [hnhds] with s hs'
      exact (calc_continuous_slice hψ.continuousOn
        (Ioo_subset_Ico_self (hsub hs'))).aestronglyMeasurable
    · exact integrable_slice hψ.continuousOn hs (Ioo_subset_Ico_self ht)
    · exact (calc_continuous_pd hψ 0 ht).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x s hs' => ?_
      by_cases hx : x ∈ Metric.closedBall (0 : E3) R
      · rw [indicator_of_mem hx]
        exact hC (s, x) ⟨hs', hx⟩
      · rw [indicator_of_notMem hx]
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        rw [calc_pd_eq_zero hR 0 ⟨(hsub hs').1, hs'.2.trans_lt hbτ⟩ hx, norm_zero]
    · exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (isCompact_closedBall (0 : E3) R).measure_ne_top)
    · exact Filter.Eventually.of_forall fun x s hs' => calc_hasDerivAt_time hψ (hsub hs') x

theorem integral_div_eq_zero {T : ℝ} {G : Fin 3 → ℝ × E3 → ℝ}
    (hG : ∀ i, ContDiffOn ℝ 1 (G i) (slab T)) (hs : ∀ i, SpatiallyCompact T (G i))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∀ i, Integrable (fun x : E3 => pd i.succ (G i) (t, x))) ∧
      ∫ x : E3, ∑ i : Fin 3, pd i.succ (G i) (t, x) = 0 := by
  have h := fun i => calc_integrable_pd (hG i) (hs i) i.succ ht
  refine ⟨h, ?_⟩
  rw [integral_finsetSum _ fun i _ => h i]
  exact Finset.sum_eq_zero fun i _ => calc_integral_pd_space (hG i) (hs i) i ht

/-- The balance law: if `φ a` and `φ F_i` are spatially compact then
`d/dt ∫ φ a = ∫ (∂_t φ a + ∂_i φ F_i) + φ (∂_t a + ∂_i F_i)`. -/
theorem balance {T : ℝ} {φ a : ℝ × E3 → ℝ} {F : Fin 3 → ℝ × E3 → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (slab T)) (ha : ContDiffOn ℝ 1 a (slab T))
    (hF : ∀ i, ContDiffOn ℝ 1 (F i) (slab T))
    (hsa : SpatiallyCompact T (fun z => φ z * a z))
    (hsF : ∀ i, SpatiallyCompact T (fun z => φ z * F i z)) :
    ContinuousOn (fun t => ∫ x : E3, φ (t, x) * a (t, x)) (Ico 0 T) ∧
      ∀ t ∈ Ioo 0 T,
        Integrable (fun x : E3 => pd 0 φ (t, x) * a (t, x) + ∑ i : Fin 3, pd i.succ φ (t, x) * F i (t, x)
          + φ (t, x) * (pd 0 a (t, x) + ∑ i : Fin 3, pd i.succ (F i) (t, x))) ∧
        HasDerivAt (fun t => ∫ x : E3, φ (t, x) * a (t, x))
          (∫ x : E3, (pd 0 φ (t, x) * a (t, x) + ∑ i : Fin 3, pd i.succ φ (t, x) * F i (t, x)
            + φ (t, x) * (pd 0 a (t, x) + ∑ i : Fin 3, pd i.succ (F i) (t, x)))) t := by
  have hpd : ∀ (μ : Fin 4) {f : ℝ × E3 → ℝ}, ContDiffOn ℝ 1 f (slab T) → ∀ t ∈ Ioo 0 T, ∀ x : E3,
      pd μ (fun z => φ z * f z) (t, x) = φ (t, x) * pd μ f (t, x) + pd μ φ (t, x) * f (t, x) := by
    intro μ f hf t ht x
    have h := ((calc_differentiableAt hφ ht x).hasFDerivAt.fun_mul
      (calc_differentiableAt hf ht x).hasFDerivAt).fderiv
    simp only [pd, h]
    simp [mul_comm]
  obtain ⟨hc, hd⟩ := transport_integral (hφ.mul ha) hsa
  refine ⟨hc, fun t ht => ?_⟩
  obtain ⟨hi, hD⟩ := hd t ht
  obtain ⟨hj, hz⟩ := integral_div_eq_zero (fun i => hφ.mul (hF i)) hsF ht
  have hj' := integrable_finsetSum Finset.univ fun i _ => hj i
  have key : (fun x : E3 => pd 0 φ (t, x) * a (t, x) + ∑ i : Fin 3, pd i.succ φ (t, x) * F i (t, x)
        + φ (t, x) * (pd 0 a (t, x) + ∑ i : Fin 3, pd i.succ (F i) (t, x))) =
      fun x : E3 => pd 0 (fun z => φ z * a z) (t, x)
        + ∑ i : Fin 3, pd i.succ (fun z => φ z * F i z) (t, x) := by
    funext x
    rw [hpd 0 ha t ht x, Finset.sum_congr rfl fun i _ => hpd i.succ (hF i) t ht x]
    simp only [Fin.sum_univ_three]
    ring
  rw [key]
  refine ⟨hi.add hj', ?_⟩
  rw [integral_add hi hj', hz, add_zero]
  exact hD

end RelEuler
