import Birkhoff.Defs
/-! # From Eddington-Finkelstein form to the Schwarzschild and Kruskal-Szekeres forms -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

namespace ModelsAux

/-- The function inverted by `kruskalRadius` is `kF (2 * m)`. -/
def kF (c r : ℝ) : ℝ := (1 - r / c) * Real.exp (r / c)

theorem hasStrictDerivAt_kF {m : ℝ} (hm : 0 < m) (r : ℝ) :
    HasStrictDerivAt (kF (2 * m)) (-(r / (4 * m ^ 2)) * Real.exp (r / (2 * m))) r := by
  have h1 : HasStrictDerivAt (fun r : ℝ ↦ r / (2 * m)) (1 / (2 * m)) r :=
    (hasStrictDerivAt_id r).div_const _
  have h2 := (h1.const_sub 1).mul h1.exp
  have e : -(1 / (2 * m)) * Real.exp (r / (2 * m)) + (1 - r / (2 * m)) *
      (Real.exp (r / (2 * m)) * (1 / (2 * m))) = -(r / (4 * m ^ 2)) * Real.exp (r / (2 * m)) := by
    field_simp
    ring
  rw [e] at h2
  exact h2

theorem contDiff_kF (m : ℝ) : ContDiff ℝ ∞ (kF (2 * m)) := by
  unfold kF
  fun_prop

theorem kF_strictAntiOn {m : ℝ} (hm : 0 < m) : StrictAntiOn (kF (2 * m)) (Set.Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (contDiff_kF m).continuous.continuousOn
  intro r hr
  rw [interior_Ici, Set.mem_Ioi] at hr
  rw [(hasStrictDerivAt_kF hm r).hasDerivAt.deriv]
  have := Real.exp_pos (r / (2 * m))
  have : 0 < r / (4 * m ^ 2) := by positivity
  nlinarith

theorem exists_kF {m s : ℝ} (hm : 0 < m) (hs : s < 1) : ∃ r ∈ Set.Ioi (0 : ℝ), kF (2 * m) r = s := by
  have hk : 0 ≤ 2 * m * (1 + |s|) := by positivity
  have h0 : kF (2 * m) 0 = 1 := by simp [kF]
  have hb : kF (2 * m) (2 * m * (1 + |s|)) ≤ s := by
    have e : 2 * m * (1 + |s|) / (2 * m) = 1 + |s| := by field_simp
    unfold kF
    rw [e]
    have h1 : 1 ≤ Real.exp (1 + |s|) := Real.one_le_exp (by positivity)
    have h2 := neg_abs_le s
    have h3 := abs_nonneg s
    nlinarith
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc' hk (contDiff_kF m).continuous.continuousOn
    (show s ∈ Set.Icc _ _ from ⟨hb, by rw [h0]; exact hs.le⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hr'⟩
  rintro rfl
  rw [h0] at hr'
  exact hs.ne hr'.symm

end ModelsAux
open ModelsAux

/-- `kruskalRadius` is well defined: for `m > 0`, `s < 1` it is the unique `r > 0` with
`(1 - r/2m) e^{r/2m} = s`. -/
theorem kruskalRadius_spec {m s : ℝ} (hm : 0 < m) (hs : s < 1) :
    0 < kruskalRadius m s ∧ (1 - kruskalRadius m s / (2 * m)) *
      Real.exp (kruskalRadius m s / (2 * m)) = s :=
  ⟨Function.invFunOn_mem (exists_kF hm hs), Function.invFunOn_eq (exists_kF hm hs)⟩

theorem ModelsAux.kF_lt_one {m r : ℝ} (hm : 0 < m) (hr : 0 < r) : kF (2 * m) r < 1 := by
  have := kF_strictAntiOn hm (Set.self_mem_Ici) (Set.mem_Ici.2 hr.le) hr
  simpa [kF] using this

theorem kruskalRadius_unique {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    kruskalRadius m ((1 - r / (2 * m)) * Real.exp (r / (2 * m))) = r := by
  have h := kruskalRadius_spec hm (kF_lt_one hm hr)
  exact (kF_strictAntiOn hm).injOn h.1.le hr.le h.2

/-- The Kruskal-Szekeres metric is smooth on `{U V < 1}`. -/
theorem contDiffOn_kruskalRadius {m : ℝ} (hm : 0 < m) :
    ContDiffOn ℝ ∞ (kruskalRadius m) (Set.Iio 1) := by
  intro s hs
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hr, hF⟩ := kruskalRadius_spec hm hs
  set r := kruskalRadius m s with hrdef
  have hd : -(r / (4 * m ^ 2)) * Real.exp (r / (2 * m)) ≠ 0 := by
    have := Real.exp_pos (r / (2 * m))
    have : 0 < r / (4 * m ^ 2) := by positivity
    nlinarith
  have hs' := ((contDiff_kF m).contDiffAt (x := r)).hasStrictFDerivAt'
    (f' := (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd) : ℝ →L[ℝ] ℝ))
    ((hasStrictDerivAt_kF hm r).hasStrictFDerivAt_equiv hd).hasFDerivAt (by simp)
  have hg := (contDiff_kF m).contDiffAt.to_localInverse hs'.hasFDerivAt (by simp)
  have hr2 := hs'.eventually_right_inverse
  have hgs := hs'.localInverse_apply_image
  have hFs : kF (2 * m) r = s := hF
  rw [hFs] at hg hr2 hgs
  have hpos : ∀ᶠ y in 𝓝 s, 0 < hs'.localInverse (kF (2 * m)) _ r y :=
    hg.continuousAt.eventually_mem (Ioi_mem_nhds (by
      change _ < hs'.localInverse (kF (2 * m)) _ r s
      rw [hgs]; exact hr))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hr2, hpos] with y hy hy'
  refine Eq.trans ?_ (kruskalRadius_unique hm hy')
  exact congrArg (kruskalRadius m) hy.symm

/-- `H` has the Eddington-Finkelstein form with null coordinate `v` near `x₀`. -/
def EFForm (h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ) (ρ v : ℝ × ℝ → ℝ) (m : ℝ) (x₀ : ℝ × ℝ) :
    Prop :=
  (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ ρ x) ∧ (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ v x) ∧ 0 < ρ x₀ ∧ ∀ᶠ x in 𝓝 x₀, ∀ a b : ℝ × ℝ,
    h x a b = -(1 - 2 * m / ρ x) * (fderiv ℝ v x a * fderiv ℝ v x b)
      + (fderiv ℝ v x a * fderiv ℝ ρ x b + fderiv ℝ ρ x a * fderiv ℝ v x b)

variable {h : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} {ρ v : ℝ × ℝ → ℝ} {m : ℝ} {x₀ : ℝ × ℝ}

/-- Away from `ρ = 2m`: `h = -(1 - 2m/ρ) dt² + (1 - 2m/ρ)⁻¹ dρ²`. -/
theorem EFForm.exists_schwarzschild (H : EFForm h ρ v m x₀) (hf : 1 - 2 * m / ρ x₀ ≠ 0) :
    ∃ t : ℝ × ℝ → ℝ, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ t x) ∧ ∀ᶠ x in 𝓝 x₀, ∀ a b : ℝ × ℝ,
      h x a b = schwarzschildPlane m (t x, ρ x) (fderiv ℝ (fun y ↦ (t y, ρ y)) x a)
        (fderiv ℝ (fun y ↦ (t y, ρ y)) x b) := by
  obtain ⟨hρ, hv, h0, H⟩ := H
  have hρc : ContinuousAt ρ x₀ := hρ.self_of_nhds.continuousAt
  have hpos : ∀ᶠ x in 𝓝 x₀, 0 < ρ x := hρc.eventually_mem (Ioi_mem_nhds h0)
  have hne : ∀ᶠ x in 𝓝 x₀, ρ x - 2 * m ≠ 0 := by
    refine (hρc.sub continuousAt_const).eventually_ne ?_
    intro h
    have h' : ρ x₀ = 2 * m := sub_eq_zero.1 h
    apply hf
    rw [← h', div_self h0.ne', sub_self]
  refine ⟨fun x ↦ v x - (ρ x + 2 * m * Real.log (ρ x - 2 * m)), ?_, ?_⟩
  · filter_upwards [hρ, hv, hne] with x h1 h2 h3
    exact h2.sub (h1.add (contDiffAt_const.mul ((h1.sub contDiffAt_const).log h3)))
  · filter_upwards [hρ, hv, hne, hpos, H] with x h1 h2 h3 h4 h5 a b
    have hρ' := (h1.differentiableAt (by simp)).hasFDerivAt
    have hv' := (h2.differentiableAt (by simp)).hasFDerivAt
    have ht := (hv'.sub (hρ'.add (((hρ'.sub_const (2 * m)).log h3).const_mul (2 * m)))).prodMk hρ'
    have e : fderiv ℝ (fun y ↦ (v y - (ρ y + 2 * m * Real.log (ρ y - 2 * m)), ρ y)) x = _ :=
      ht.fderiv
    rw [e, h5, schwarzschildPlane, planarForm_apply]
    simp only [ContinuousLinearMap.prod_apply, sub_apply,
      add_apply, smul_apply, smul_eq_mul]
    have h6 : 1 - 2 * m / ρ x = (ρ x - 2 * m) / ρ x := by field_simp
    rw [h6]
    field_simp
    ring

/-- For `m > 0`, at *every* point (including `ρ = 2m`), `h` is the pull-back of the Kruskal-Szekeres
metric by a smooth map `T = (U, V)` into `{U V < 1}`. -/
theorem EFForm.exists_kruskal (H : EFForm h ρ v m x₀) (hm : 0 < m) :
    ∃ T : ℝ × ℝ → ℝ × ℝ, (∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ ∞ T x) ∧ ∀ᶠ x in 𝓝 x₀, (T x).1 * (T x).2 < 1 ∧
      kruskalRadius m ((T x).1 * (T x).2) = ρ x ∧ ∀ a b : ℝ × ℝ,
      h x a b = kruskalPlane m (T x) (fderiv ℝ T x a) (fderiv ℝ T x b) := by
  obtain ⟨hρ, hv, h0, H⟩ := H
  have hρc : ContinuousAt ρ x₀ := hρ.self_of_nhds.continuousAt
  have hpos : ∀ᶠ x in 𝓝 x₀, 0 < ρ x := hρc.eventually_mem (Ioi_mem_nhds h0)
  refine ⟨fun x ↦ (kF (2 * m) (ρ x) * Real.exp (-(v x / (4 * m))), Real.exp (v x / (4 * m))), ?_, ?_⟩
  · filter_upwards [hρ, hv] with x h1 h2
    exact (((contDiff_kF m).contDiffAt.comp x h1).mul (h2.div_const _).neg.exp).prodMk
      (h2.div_const _).exp
  · filter_upwards [hρ, hv, hpos, H] with x h1 h2 h4 h5
    have hUV : kF (2 * m) (ρ x) * Real.exp (-(v x / (4 * m))) * Real.exp (v x / (4 * m)) =
        kF (2 * m) (ρ x) := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hk : kruskalRadius m (kF (2 * m) (ρ x)) = ρ x := kruskalRadius_unique hm h4
    refine ⟨?_, ?_, fun a b ↦ ?_⟩
    · simp only [hUV]
      exact kF_lt_one hm h4
    · simp only [hUV]
      exact hk
    have hρ' := (h1.differentiableAt (by simp)).hasFDerivAt
    have hv' := (h2.differentiableAt (by simp)).hasFDerivAt
    have hF' := (hasStrictDerivAt_kF hm (ρ x)).hasDerivAt.comp_hasFDerivAt x hρ'
    have hw := hv'.const_mul (4 * m)⁻¹
    have ht := (hF'.mul hw.neg.exp).prodMk hw.exp
    have e0 : (fun y ↦ (kF (2 * m) (ρ y) * Real.exp (-(v y / (4 * m))), Real.exp (v y / (4 * m)))) =
      (fun y ↦ (kF (2 * m) (ρ y) * Real.exp (-((4 * m)⁻¹ * v y)), Real.exp ((4 * m)⁻¹ * v y))) := by
      funext y
      simp only [div_eq_inv_mul]
    have e : fderiv ℝ (fun y ↦ (kF (2 * m) (ρ y) * Real.exp (-(v y / (4 * m))),
        Real.exp (v y / (4 * m)))) x = _ := (congrArg (fun f ↦ fderiv ℝ f x) e0).trans ht.fderiv
    rw [e, h5, kruskalPlane, planarForm_apply]
    simp only [hUV, hk]
    simp only [ContinuousLinearMap.prod_apply, neg_apply,
      add_apply, smul_apply, smul_eq_mul,
      Function.comp_apply, Pi.neg_apply]
    have e1 : Real.exp (-((4 * m)⁻¹ * v x)) = (Real.exp ((4 * m)⁻¹ * v x))⁻¹ := Real.exp_neg _
    have e2 : Real.exp (-ρ x / (2 * m)) = (Real.exp (ρ x / (2 * m)))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [e1, e2, kF]
    have p1 := (Real.exp_pos ((4 * m)⁻¹ * v x)).ne'
    have p2 := (Real.exp_pos (ρ x / (2 * m))).ne'
    generalize Real.exp ((4 * m)⁻¹ * v x) = X at p1 ⊢
    generalize Real.exp (ρ x / (2 * m)) = Y at p2 ⊢
    field_simp
    ring

end Birkhoff
