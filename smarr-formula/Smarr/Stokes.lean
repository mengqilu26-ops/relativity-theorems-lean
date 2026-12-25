import Smarr.Defs
/-! # Stokes' theorem between two spheres for a closed two-form on the exterior of the unit ball -/
open Matrix MeasureTheory
open scoped ContDiff
noncomputable section
namespace Smarr

theorem hasDerivAt_sph_θ (r θ φ : ℝ) : HasDerivAt (fun s => sph r s φ) (eθ r θ φ) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [sph, eθ] using ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.cos φ)
  · simpa [sph, eθ] using ((Real.hasDerivAt_sin θ).const_mul r).mul_const (Real.sin φ)
  · simpa [sph, eθ] using (Real.hasDerivAt_cos θ).const_mul r

theorem hasDerivAt_sph_φ (r θ φ : ℝ) : HasDerivAt (fun s => sph r θ s) (eφ r θ φ) φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [sph, eφ] using (Real.hasDerivAt_cos φ).const_mul (r * Real.sin θ)
  · simpa [sph, eφ] using (Real.hasDerivAt_sin φ).const_mul (r * Real.sin θ)
  · simpa [sph, eφ] using hasDerivAt_const φ (r * Real.cos θ)

private lemma line0 (r θ φ : ℝ) :
    HasDerivAt (fun s : ℝ => (![s, θ, φ] : R3)) (Pi.single 0 1) r := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_id' r
  · simpa using hasDerivAt_const r θ
  · simpa using hasDerivAt_const r φ

private lemma line1 (r θ φ : ℝ) :
    HasDerivAt (fun s : ℝ => (![r, s, φ] : R3)) (Pi.single 1 1) θ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_const θ r
  · simpa using hasDerivAt_id' θ
  · simpa using hasDerivAt_const θ φ

private lemma line2 (r θ φ : ℝ) :
    HasDerivAt (fun s : ℝ => (![r, θ, s] : R3)) (Pi.single 2 1) φ := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using hasDerivAt_const φ r
  · simpa using hasDerivAt_const φ θ
  · simpa using hasDerivAt_id' φ

private lemma swap2 {f : ℝ → ℝ → ℝ} (hf : Continuous f.uncurry) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, f x y = ∫ y in c..d, ∫ x in a..b, f x y := by
  apply intervalIntegral_intervalIntegral_swap
  have : IntegrableOn f.uncurry (Set.uIcc a b ×ˢ Set.uIcc c d) :=
    hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  exact this.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- The divergence theorem on the box `[1,r] × [0,π] × [0,2π]`, for a field whose second component
vanishes on the faces `θ = 0, π` and whose third component is `2π`-periodic. -/
private lemma flux_const (U : Set R3) (hU : IsOpen U) (hsub : ∀ q : R3, 1 ≤ q 0 → q ∈ U)
    (F : Fin 3 → R3 → ℝ) (hF : ∀ i, ContDiffOn ℝ 1 (F i) U)
    (hdiv : ∀ q : R3, 1 ≤ q 0 → fderiv ℝ (F 0) q (Pi.single 0 1) - fderiv ℝ (F 1) q (Pi.single 1 1)
      + fderiv ℝ (F 2) q (Pi.single 2 1) = 0)
    (h1 : ∀ s φ, F 1 ![s, 0, φ] = 0) (h1' : ∀ s φ, F 1 ![s, Real.pi, φ] = 0)
    (h2 : ∀ s θ, F 2 ![s, θ, 0] = F 2 ![s, θ, 2 * Real.pi]) (r : ℝ) (hr : 1 ≤ r) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F 0 ![r, θ, φ] =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), F 0 ![1, θ, φ] := by
  set D : Fin 3 → ℝ → ℝ → ℝ → ℝ := fun i s θ φ =>
    fderiv ℝ (F i) ![max 1 s, θ, φ] (Pi.single i 1) with hD
  have hdiff : ∀ i, ∀ q : R3, 1 ≤ q 0 → HasFDerivAt (F i) (fderiv ℝ (F i) q) q := fun i q hq =>
    (((hF i).contDiffAt (hU.mem_nhds (hsub q hq))).differentiableAt one_ne_zero).hasFDerivAt
  have hDc : ∀ i, Continuous (fun p : ℝ × ℝ × ℝ => D i p.1 p.2.1 p.2.2) := by
    intro i
    have h : ContinuousOn (fderiv ℝ (F i)) U := (hF i).continuousOn_fderiv_of_isOpen hU le_rfl
    have hc : Continuous (fun p : ℝ × ℝ × ℝ => (![max 1 p.1, p.2.1, p.2.2] : R3)) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact (h.comp_continuous hc (fun p => hsub _ (by simp))).clm_apply continuous_const
  have hD0 : ∀ i, ∀ θ φ, Continuous (fun s => D i s θ φ) := fun i θ φ =>
    (hDc i).comp (by fun_prop : Continuous (fun s : ℝ => (s, θ, φ)))
  have hD1 : ∀ i, ∀ s φ, Continuous (fun θ => D i s θ φ) := fun i s φ =>
    (hDc i).comp (by fun_prop : Continuous (fun θ : ℝ => (s, θ, φ)))
  have hD2 : ∀ i, ∀ s θ, Continuous (fun φ => D i s θ φ) := fun i s θ =>
    (hDc i).comp (by fun_prop : Continuous (fun φ : ℝ => (s, θ, φ)))
  have hdivD : ∀ s θ φ, D 0 s θ φ = D 1 s θ φ - D 2 s θ φ := by
    intro s θ φ
    have := hdiv ![max 1 s, θ, φ] (by simp)
    simp only [hD]
    linarith
  -- the three one-dimensional integrations
  have I0 : ∀ θ φ, ∫ s in (1 : ℝ)..r, D 0 s θ φ = F 0 ![r, θ, φ] - F 0 ![1, θ, φ] := by
    intro θ φ
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => F 0 ![s, θ, φ]) ?_
      ((hD0 0 θ φ).intervalIntegrable _ _)
    intro s hs
    rw [Set.uIcc_of_le hr] at hs
    have := (hdiff 0 ![s, θ, φ] (by simpa using hs.1)).comp_hasDerivAt s (line0 s θ φ)
    simpa [hD, max_eq_right hs.1, Function.comp_def] using this
  have I1 : ∀ s φ, ∫ θ in (0 : ℝ)..Real.pi, D 1 s θ φ = 0 := by
    intro s φ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => F 1 ![max 1 s, θ, φ]) ?_
      ((hD1 1 s φ).intervalIntegrable _ _), h1, h1', sub_zero]
    intro θ _
    exact (hdiff 1 ![max 1 s, θ, φ] (by simp)).comp_hasDerivAt θ (line1 (max 1 s) θ φ)
  have I2 : ∀ s θ, ∫ φ in (0 : ℝ)..(2 * Real.pi), D 2 s θ φ = 0 := by
    intro s θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => F 2 ![max 1 s, θ, φ]) ?_
      ((hD2 2 s θ).intervalIntegrable _ _), h2, sub_self]
    intro φ _
    exact (hdiff 2 ![max 1 s, θ, φ] (by simp)).comp_hasDerivAt φ (line2 (max 1 s) θ φ)
  -- continuity of the inner integrals
  have hJ : ∀ i, Continuous (fun p : ℝ × ℝ => ∫ s in (1 : ℝ)..r, D i s p.1 p.2) := by
    intro i
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) s => D i s p.1 p.2)
    exact (hDc i).comp (by fun_prop : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.1, p.1.2)))
  have hJφ : ∀ i θ, Continuous (fun φ => ∫ s in (1 : ℝ)..r, D i s θ φ) := fun i θ =>
    (hJ i).comp (by fun_prop : Continuous (fun φ : ℝ => (θ, φ)))
  have hK : ∀ i, Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (1 : ℝ)..r, D i s θ φ) :=
    fun i => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => ∫ s in (1 : ℝ)..r, D i s θ φ) (hJ i) _ _
  have hE : ∀ s, 1 ≤ s → Continuous (fun p : ℝ × ℝ => F 0 ![s, p.1, p.2]) := by
    intro s hs
    refine (hF 0).continuousOn.comp_continuous ?_ (fun p => hsub _ (by simpa using hs))
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hEφ : ∀ s, 1 ≤ s → ∀ θ, Continuous (fun φ => F 0 ![s, θ, φ]) := fun s hs θ =>
    (hE s hs).comp (by fun_prop : Continuous (fun φ : ℝ => (θ, φ)))
  have hG : ∀ s, 1 ≤ s → Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), F 0 ![s, θ, φ]) :=
    fun s hs => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ => F 0 ![s, θ, φ]) (hE s hs) _ _
  -- the two boundary contributions vanish
  have V1 : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (1 : ℝ)..r, D 1 s θ φ
      = 0 := by
    rw [swap2 (f := fun θ φ => ∫ s in (1 : ℝ)..r, D 1 s θ φ) (hJ 1)]
    have : ∀ φ, ∫ θ in (0 : ℝ)..Real.pi, ∫ s in (1 : ℝ)..r, D 1 s θ φ = 0 := by
      intro φ
      rw [swap2 (f := fun θ s => D 1 s θ φ)
        ((hDc 1).comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.2, p.1, φ))))]
      simp [I1]
    simp [this]
  have V2 : ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (1 : ℝ)..r, D 2 s θ φ
      = 0 := by
    have : ∀ θ, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (1 : ℝ)..r, D 2 s θ φ = 0 := by
      intro θ
      rw [swap2 (f := fun φ s => D 2 s θ φ)
        ((hDc 2).comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.2, θ, p.1))))]
      simp [I2]
    simp [this]
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub ((hG r hr).intervalIntegrable _ _)
    ((hG 1 le_rfl).intervalIntegrable _ _)]
  have : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi), F 0 ![r, θ, φ])
      - ∫ φ in (0 : ℝ)..(2 * Real.pi), F 0 ![1, θ, φ]
      = (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (1 : ℝ)..r, D 1 s θ φ)
        - ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (1 : ℝ)..r, D 2 s θ φ := by
    intro θ
    rw [← intervalIntegral.integral_sub ((hEφ r hr θ).intervalIntegrable _ _)
      ((hEφ 1 le_rfl θ).intervalIntegrable _ _),
      ← intervalIntegral.integral_sub ((hJφ 1 θ).intervalIntegrable _ _)
      ((hJφ 2 θ).intervalIntegrable _ _)]
    congr 1
    ext φ
    rw [← I0, ← intervalIntegral.integral_sub ((hD0 1 θ φ).intervalIntegrable _ _)
      ((hD0 2 θ φ).intervalIntegrable _ _)]
    simp only [hdivD]
  simp only [this]
  rw [intervalIntegral.integral_sub ((hK 1).intervalIntegrable _ _)
    ((hK 2).intervalIntegrable _ _), V1, V2, sub_zero]

/-- Spherical coordinates as a map `ℝ³ → ℝ³`. -/
private def S (q : R3) : R3 := sph (q 0) (q 1) (q 2)

private lemma S_smooth : ContDiff ℝ ∞ S := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [S, sph] <;> fun_prop

private lemma S_fderiv1 (q : R3) : fderiv ℝ S q (Pi.single 1 1) = eθ (q 0) (q 1) (q 2) := by
  have hq : q = ![q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
  have h : HasFDerivAt S (fderiv ℝ S q) ![q 0, q 1, q 2] := by
    rw [← hq]; exact (S_smooth.differentiable (by simp) q).hasFDerivAt
  have h' : HasDerivAt (S ∘ fun s => ![q 0, s, q 2]) (eθ (q 0) (q 1) (q 2)) (q 1) :=
    hasDerivAt_sph_θ (q 0) (q 1) (q 2)
  exact (h.comp_hasDerivAt (q 1) (line1 (q 0) (q 1) (q 2))).unique h'

private lemma S_fderiv2 (q : R3) : fderiv ℝ S q (Pi.single 2 1) = eφ (q 0) (q 1) (q 2) := by
  have hq : q = ![q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
  have h : HasFDerivAt S (fderiv ℝ S q) ![q 0, q 1, q 2] := by
    rw [← hq]; exact (S_smooth.differentiable (by simp) q).hasFDerivAt
  have h' : HasDerivAt (S ∘ fun s => ![q 0, q 1, s]) (eφ (q 0) (q 1) (q 2)) (q 2) :=
    hasDerivAt_sph_φ (q 0) (q 1) (q 2)
  exact (h.comp_hasDerivAt (q 2) (line2 (q 0) (q 1) (q 2))).unique h'

private lemma S_fderiv0 (q : R3) : fderiv ℝ S q (Pi.single 0 1) = sph 1 (q 1) (q 2) := by
  have hq : q = ![q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
  have h : HasFDerivAt S (fderiv ℝ S q) ![q 0, q 1, q 2] := by
    rw [← hq]; exact (S_smooth.differentiable (by simp) q).hasFDerivAt
  refine (h.comp_hasDerivAt (q 0) (line0 (q 0) (q 1) (q 2))).unique ?_
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [S, sph, Function.comp_def, mul_assoc] using
      (hasDerivAt_id (q 0)).mul_const (Real.sin (q 1) * Real.cos (q 2))
  · simpa [S, sph, Function.comp_def, mul_assoc] using
      (hasDerivAt_id (q 0)).mul_const (Real.sin (q 1) * Real.sin (q 2))
  · simpa [S, sph, Function.comp_def, mul_assoc] using
      (hasDerivAt_id (q 0)).mul_const (Real.cos (q 1))

private lemma S_mem (q : R3) (hq : 1 ≤ q 0) : S q ∈ Ext := by
  have h : S q 0 ^ 2 + S q 1 ^ 2 + S q 2 ^ 2 = q 0 ^ 2 := by
    simp only [S, sph, Matrix.cons_val]
    linear_combination (q 0 ^ 2 * Real.sin (q 1) ^ 2) * Real.sin_sq_add_cos_sq (q 2)
      + q 0 ^ 2 * Real.sin_sq_add_cos_sq (q 1)
  simp only [Ext, Set.mem_ofPred_eq]
  rw [h]; nlinarith

/-- The flux of a closed two-form through the sphere of radius `r ≥ 1` is that through the unit
sphere. -/
theorem flux_eq_of_closed (N : Set R3) (hN : IsOpen N) (hExt : Ext ⊆ N)
    (β : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ) (hβ : ContDiffOn ℝ ∞ β N)
    (hclosed : ∀ x ∈ Ext, extDeriv β x = 0) (r : ℝ) (hr : 1 ≤ r) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        β (sph r θ φ) ![eθ r θ φ, eφ r θ φ] =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        β (sph 1 θ φ) ![eθ 1 θ φ, eφ 1 θ φ] := by
  set e : Fin 3 → R3 := fun i => Pi.single i 1 with he
  set γ : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ := fun q =>
    (β (S q)).compContinuousLinearMap (fderiv ℝ S q) with hγ
  have hU : IsOpen (S ⁻¹' N) := hN.preimage S_smooth.continuous
  have hγs : ContDiffOn ℝ 1 γ (S ⁻¹' N) := by
    have h1 : ContDiffOn ℝ 1 (fun q => β (S q)) (S ⁻¹' N) :=
      (hβ.comp S_smooth.contDiffOn (fun _ h => h)).of_le (by simp)
    have h2 : ContDiff ℝ 1 (fderiv ℝ S) := S_smooth.fderiv_right (by simp)
    have h3 : ContDiff ℝ 1 (ContinuousAlternatingMap.compContinuousLinearMapCLM :
        (R3 →L[ℝ] R3) → (R3 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (R3 [⋀^Fin 2]→L[ℝ] ℝ)) := by
      rw [← contDiffOn_univ]
      exact (ContinuousAlternatingMap.cpolynomialOn_compContinuousLinearMapCLM _).contDiffOn
    exact (h3.comp h2).contDiffOn.clm_apply h1
  have hγv : ∀ v : Fin 2 → R3, ContDiffOn ℝ 1 (fun q => γ q v) (S ⁻¹' N) := fun v =>
    (ContinuousAlternatingMap.apply ℝ R3 ℝ v).contDiff.comp_contDiffOn hγs
  have hγa : ∀ q u v, γ q ![u, v] = β (S q) ![fderiv ℝ S q u, fderiv ℝ S q v] := by
    intro q u v
    simp only [hγ, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have e02 : (1 : Fin 3).removeNth e = ![Pi.single 0 1, Pi.single 2 1] := by
    ext i; fin_cases i <;> rfl
  have e01 : (2 : Fin 3).removeNth e = ![Pi.single 0 1, Pi.single 1 1] := by
    ext i; fin_cases i <;> rfl
  have key := flux_const (S ⁻¹' N) hU (fun q hq => hExt (S_mem q hq))
    (fun i q => γ q (i.removeNth e)) (fun i => hγv _) ?_ ?_ ?_ ?_ r hr
  · have h0 : (0 : Fin 3).removeNth e = ![Pi.single 1 1, Pi.single 2 1] := by
      ext i; fin_cases i <;> rfl
    simp only [h0, hγa, S_fderiv1, S_fderiv2] at key
    exact key
  · intro q hq
    have hmem := S_mem q hq
    have h1 : extDeriv γ q = 0 := by
      rw [hγ, extDeriv_pullback (r := ∞)
        ((hβ.contDiffAt (hN.mem_nhds (hExt hmem))).differentiableAt (by simp))
        S_smooth.contDiffAt (by simp), hclosed _ hmem]
      ext; simp
    have h2 := extDeriv_apply
      ((hγs.contDiffAt (hU.mem_nhds (hExt hmem))).differentiableAt one_ne_zero) e
    rw [h1, Fin.sum_univ_three] at h2
    have hei : ∀ i, e i = Pi.single i 1 := fun _ => rfl
    simp only [hei, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, neg_one_sq,
      one_smul, neg_smul] at h2
    have h3 : (0 : R3 [⋀^Fin 3]→L[ℝ] ℝ) e = 0 := rfl
    rw [h3] at h2
    linarith
  · intro s φ
    rw [e02, hγa, S_fderiv2]
    exact (β _).map_coord_zero 1 (by ext i; fin_cases i <;> simp [eφ])
  · intro s φ
    rw [e02, hγa, S_fderiv2]
    exact (β _).map_coord_zero 1 (by ext i; fin_cases i <;> simp [eφ])
  · intro s θ
    rw [e01, hγa, hγa, S_fderiv0, S_fderiv0, S_fderiv1, S_fderiv1]
    simp [S, sph, eθ]

end Smarr
