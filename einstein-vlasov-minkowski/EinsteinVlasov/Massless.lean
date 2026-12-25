import EinsteinVlasov.Completeness

/-! # Dispersal of massless matter on a decaying background: `T = O(t^{-2+})` -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

/-- The set of momenta of size at most `R` within distance `θ` of the axis `ℝ x` has volume at
most `8 R θ²`. -/
theorem volume_momentum_cylinder_le {x : Space} (hx : x ≠ 0) {R θ : ℝ} (hR : 0 ≤ R)
    (hθ : 0 ≤ θ) :
    volume {p : Space | ‖p‖ ≤ R ∧ ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ θ}
      ≤ ENNReal.ofReal (8 * R * θ ^ 2) := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  set v : Fin 3 → Space := fun _ => (‖x‖⁻¹ : ℝ) • x with hv
  have horth : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    constructor
    · rintro ⟨i, hi⟩
      change ‖(‖x‖⁻¹ : ℝ) • x‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [mem_singleton_iff] at hi hj
      exact absurd (by simp [hi, hj]) hij
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = (‖x‖⁻¹ : ℝ) • x := hb 0 rfl
  have hmp := b.measurePreserving_repr
  have hmp2 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  set r : Fin 3 → ℝ := ![R, θ, θ] with hr
  have hsub : {p : Space | ‖p‖ ≤ R ∧ ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ θ} ⊆
      b.repr ⁻¹' ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        (Icc (fun i => - r i) r)) := by
    rintro p ⟨hp1, hp2⟩
    have hx0 : x = ‖x‖ • b 0 := by
      rw [hb0, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have key : ∀ i, |⟪b i, p⟫| ≤ r i := by
      intro i
      have h1 : ∀ q : Space, |⟪b i, q⟫| ≤ ‖q‖ := fun q => by
        have := abs_real_inner_le_norm (b i) q
        rwa [b.norm_eq_one, one_mul] at this
      have h2 : i ≠ 0 → |⟪b i, p⟫| ≤ θ := by
        intro hi
        have h3 : ⟪b i, x⟫ = 0 := by
          rw [hx0, inner_smul_right, b.inner_eq_zero hi, mul_zero]
        have h4 := h1 (p - (⟪x, p⟫ / ‖x‖ ^ 2) • x)
        rw [inner_sub_right, inner_smul_right, h3, mul_zero, sub_zero] at h4
        exact h4.trans hp2
      fin_cases i
      · exact (h1 p).trans hp1
      · exact h2 (by decide)
      · exact h2 (by decide)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := (abs_le.1 (key i)).1
      simpa [OrthonormalBasis.repr_apply_apply] using this
    · have := (abs_le.1 (key i)).2
      simpa [OrthonormalBasis.repr_apply_apply] using this
  refine (measure_mono hsub).trans ?_
  have hm1 : MeasurableSet (Icc (fun i => - r i) r) := measurableSet_Icc
  rw [hmp.measure_preimage (hmp2.measurable hm1).nullMeasurableSet,
    hmp2.measure_preimage hm1.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Fin.prod_univ_three, hr]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

theorem massless_abs_eta_le (u v : Spacetime) : |eta u v| ≤ 2 * ‖u‖ * ‖v‖ := by
  rw [eta_apply]
  have h1 : |u.1 * v.1| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul (norm_fst_le u) (norm_fst_le v) (abs_nonneg _) (norm_nonneg _)
  have h2 : |⟪u.2, v.2⟫| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (norm_snd_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem massless_abs_bil_le (B : Bil Spacetime) (u v : Spacetime) : |B u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ := by
  have := B.le_opNorm₂ u v
  rwa [Real.norm_eq_abs] at this

theorem massless_abs_sub_le (B : Bil Spacetime) (u v : Spacetime) :
    |B u v - eta u v| ≤ ‖B - eta‖ * ‖u‖ * ‖v‖ := by
  have := massless_abs_bil_le (B - eta) u v
  simpa using this

theorem massless_abs_g_le {B : Bil Spacetime} (hB : ‖B - eta‖ ≤ 1 / 100) (u v : Spacetime) :
    |B u v| ≤ 3 * ‖u‖ * ‖v‖ := by
  have h1 := massless_abs_sub_le B u v
  have h2 := massless_abs_eta_le u v
  have h3 : ‖B - eta‖ * ‖u‖ * ‖v‖ ≤ 1 / 100 * ‖u‖ * ‖v‖ := by gcongr
  have h4 : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  rw [abs_le] at *
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- Integration of a derivative bound `‖F'‖ ≤ A + ε M (1+s)^{δ-1}`. -/
theorem massless_integrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F F' : ℝ → E}
    {t A M ε δ : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (hε : ε ≤ δ)
    (hF : ∀ s ∈ Icc 0 t, HasDerivWithinAt F (F' s) (Icc 0 t) s)
    (hb : ∀ s ∈ Icc 0 t, ‖F' s‖ ≤ A + ε * M * (1 + s) ^ (δ - 1)) :
    ‖F t - F 0‖ ≤ A * t + M * (1 + t) ^ δ := by
  have hBd : ∀ s ∈ Icc (0:ℝ) t, HasDerivAt (fun s : ℝ => A * s + M * (1 + s) ^ δ)
      (A + δ * M * (1 + s) ^ (δ - 1)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 s := (hasDerivAt_id s).const_add 1
    have h2 := h1.rpow_const (p := δ) (Or.inl (by linarith [hs.1]))
    have h3 := ((hasDerivAt_id s).const_mul A).add (h2.const_mul M)
    have h4 : A * 1 + M * (1 * δ * (1 + s) ^ (δ - 1)) = A + δ * M * (1 + s) ^ (δ - 1) := by ring
    rw [h4] at h3
    exact h3
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := t)
    (f := fun s => F s - F 0) (f' := F') (B := fun s : ℝ => A * s + M * (1 + s) ^ δ)
    (B' := fun s => A + δ * M * (1 + s) ^ (δ - 1))
    (fun s hs => ((hF s hs).continuousWithinAt).sub continuousWithinAt_const)
    (fun s hs => ((hF s ⟨hs.1, hs.2.le⟩).sub_const (F 0)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1)))
    (by simpa using hM)
    (fun s hs => (hBd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hBd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs => (hb s ⟨hs.1, hs.2.le⟩).trans (by
      have : 0 ≤ (1 + s) ^ (δ - 1) := Real.rpow_nonneg (by linarith [hs.1]) _
      gcongr))
  exact key ⟨ht, le_rfl⟩


theorem massless_decay {ε δ t r : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    ε * (1 + t) ^ δ / (1 + t + r) ≤ ε * (1 + t) ^ (δ - 1) := by
  have h1 : 0 < 1 + t := by linarith
  rw [Real.rpow_sub h1, Real.rpow_one, mul_div_assoc]
  have : 0 ≤ (1 + t) ^ δ := Real.rpow_nonneg h1.le _
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left this h1 (by linarith)) hε

variable {g : Spacetime → Bil Spacetime} {ε δ : ℝ}

theorem massless_h_le (hg : MetricDecay g ε δ) (hε : 0 ≤ ε) {z : Spacetime} (hz : 0 ≤ z.1) :
    ‖g z - eta‖ ≤ ε * (1 + z.1) ^ (δ - 1) :=
  (hg.h_le z.1 z.2 hz).trans (massless_decay hε hz (norm_nonneg _))

theorem massless_h_mul_le (hg : MetricDecay g ε δ) {z : Spacetime} (hz : 0 ≤ z.1) :
    ‖g z - eta‖ * (z.1 + ‖z.2‖) ≤ ε * (1 + z.1) ^ δ := by
  have h1 := hg.h_le z.1 z.2 hz
  have h2 : 0 < 1 + z.1 + ‖z.2‖ := by positivity
  rw [le_div_iff₀ h2] at h1
  have h3 : 0 ≤ ‖g z - eta‖ := norm_nonneg _
  have h4 : ‖g (z.1, z.2) - eta‖ = ‖g z - eta‖ := rfl
  rw [h4] at h1
  nlinarith

/-- Change of the momentum `g(P, L γ)` of a linear vector field along a massless characteristic. -/
theorem massless_momentum {γ P : ℝ → Spacetime} {t A B M : ℝ} (hg : MetricDecay g ε δ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hεδ : ε ≤ δ) (hδ' : δ ≤ 1 / 8) (ht : 0 ≤ t)
    (hγ : IsCharacteristicOn 0 g γ P (Icc 0 t)) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hPM : ∀ s ∈ Icc 0 t, (P s).1 ≤ M) (L : Spacetime →L[ℝ] Spacetime)
    (hL : ∀ s ∈ Icc 0 t, |(1 / 2) * fderiv ℝ g (γ s) (L (γ s)) (P s) (P s)
      + g (γ s) (P s) (L (P s))| ≤ ε * (1 + s) ^ (δ - 1) * B * (P s).1 ^ 2)
    (hA : |g (γ 0) (P 0) (L (γ 0))| ≤ A) :
    |g (γ t) (P t) (L (γ t))| ≤ A + B * M * (1 + t) ^ δ := by
  have key := massless_integrate (F := fun s => g (γ s) (P s) (L (γ s))) (A := 0) (M := B * M) (ε := ε)
    (δ := δ) ht (by positivity) hεδ
    (fun s hs => hasDerivWithinAt_momentum hε hε1 (by linarith) hg hγ.pregeodesic hs
      (by rw [hγ.time s hs]; exact hs.1) (L.hasFDerivAt))
    (by
      intro s hs
      have hP := hγ.future s hs
      have h0 : 0 ≤ (1 + s) ^ (δ - 1) := Real.rpow_nonneg (by linarith [hs.1]) _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hP), zero_add, inv_mul_le_iff₀ hP]
      refine (hL s hs).trans ?_
      have := hPM s hs
      calc ε * (1 + s) ^ (δ - 1) * B * (P s).1 ^ 2
          = (P s).1 * (ε * (B * (P s).1) * (1 + s) ^ (δ - 1)) := by ring
        _ ≤ (P s).1 * (ε * (B * M) * (1 + s) ^ (δ - 1)) := by gcongr)
  rw [Real.norm_eq_abs] at key
  have h1 := abs_sub_abs_le_abs_sub (g (γ t) (P t) (L (γ t))) (g (γ 0) (P 0) (L (γ 0)))
  linarith

/-- The rotation vector field `⟪a,x⟫ b - ⟪b,x⟫ a`. -/
def masslessRot (a b : Space) : Spacetime →L[ℝ] Spacetime :=
  (ContinuousLinearMap.inr ℝ ℝ Space).comp
    ((((innerSL ℝ a).smulRight b) - ((innerSL ℝ b).smulRight a)).comp
      (ContinuousLinearMap.snd ℝ ℝ Space))

theorem masslessRot_apply (a b : Space) (z : Spacetime) :
    masslessRot a b z = (0, ⟪a, z.2⟫ • b - ⟪b, z.2⟫ • a) := by
  simp [masslessRot]

theorem masslessRot_norm_le (a b : Space) (z : Spacetime) :
    ‖masslessRot a b z‖ ≤ 2 * ‖a‖ * ‖b‖ * ‖z.2‖ := by
  rw [masslessRot_apply, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a z.2) (norm_nonneg b)
  have h2 := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm b z.2) (norm_nonneg a)
  nlinarith

theorem masslessRot_eta (a b : Space) (v : Spacetime) : eta v (masslessRot a b v) = 0 := by
  rw [eta_apply, masslessRot_apply]
  simp only [mul_zero, neg_zero, zero_add, inner_sub_right, inner_smul_right]
  rw [real_inner_comm a v.2, real_inner_comm b v.2]
  ring

variable {γ P : ℝ → Spacetime} {t M K : ℝ}

theorem massless_near (hg : MetricDecay g ε δ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hδ' : δ ≤ 1 / 8) {z : Spacetime} (hz : 0 ≤ z.1) :
    ‖g z - eta‖ ≤ 1 / 100 := (hg.norm_sub_eta_le hε (by linarith) hz).trans hε1

theorem massless_P_norm (hg : MetricDecay g ε δ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hδ' : δ ≤ 1 / 8)
    (hγ : IsCharacteristicOn 0 g γ P (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖P s‖ ≤ 2 * (P s).1 :=
  norm_le_of_causal (massless_near hg hε hε1 hδ' (by rw [hγ.time s hs]; exact hs.1))
    (by rw [hγ.shell s hs]; norm_num) (hγ.future s hs).le

/-- Angular momentum along a massless characteristic. -/
theorem massless_angular (hg : MetricDecay g ε δ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hεδ : ε ≤ δ) (hδ' : δ ≤ 1 / 8) (ht : 0 ≤ t)
    (hγ : IsCharacteristicOn 0 g γ P (Icc 0 t)) (hM : 0 ≤ M)
    (hPM : ∀ s ∈ Icc 0 t, (P s).1 ≤ M) (hK : ‖(γ 0).2‖ ≤ K) (a b : Space) :
    |g (γ t) (P t) (masslessRot a b (γ t))| ≤
      (12 * K + 10 * (1 + t) ^ δ) * M * ‖a‖ * ‖b‖ := by
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have key := massless_momentum (A := 12 * K * M * ‖a‖ * ‖b‖) (B := 10 * ‖a‖ * ‖b‖) (M := M)
    hg hε hε1 hεδ hδ' ht hγ (by positivity) hM hPM (masslessRot a b) ?_ ?_
  · refine key.trans (le_of_eq ?_)
    ring
  · intro s hs
    have hz : 0 ≤ (γ s).1 := by rw [hγ.time s hs]; exact hs.1
    have hP0 := hγ.future s hs
    have hP := massless_P_norm hg hε hε1 hδ' hγ hs
    have hH := massless_h_le hg hε hz
    have h1 := hg.rotation (γ s).1 (γ s).2 hz a b
    have h2 := massless_decay (δ := δ) hε hz (norm_nonneg (γ s).2)
    rw [hγ.time s hs] at h2 hH
    have hD : 0 ≤ ε * (1 + s) ^ (δ - 1) := (norm_nonneg _).trans hH
    set D := ε * (1 + s) ^ (δ - 1) with hDdef
    have h3 : ‖fderiv ℝ g (γ s) (masslessRot a b (γ s))‖ ≤ D * ‖a‖ * ‖b‖ := by
      rw [masslessRot_apply]
      refine h1.trans ?_
      rw [hγ.time s hs]
      gcongr
    have h4 := massless_abs_bil_le (fderiv ℝ g (γ s) (masslessRot a b (γ s))) (P s) (P s)
    have h5 := massless_abs_sub_le (g (γ s)) (P s) (masslessRot a b (P s))
    rw [masslessRot_eta, sub_zero] at h5
    have h6 := masslessRot_norm_le a b (P s)
    have h7 := (norm_snd_le (P s)).trans hP
    have h8 : |fderiv ℝ g (γ s) (masslessRot a b (γ s)) (P s) (P s)|
        ≤ D * ‖a‖ * ‖b‖ * (2 * (P s).1) * (2 * (P s).1) := by
      refine h4.trans ?_
      gcongr
    have h9 : |g (γ s) (P s) (masslessRot a b (P s))|
        ≤ D * (2 * (P s).1) * (2 * ‖a‖ * ‖b‖ * (2 * (P s).1)) := by
      refine h5.trans ?_
      gcongr
      refine h6.trans ?_
      gcongr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    nlinarith
  · have hz : 0 ≤ (γ 0).1 := by rw [hγ.time 0 h0]
    have hP := (massless_P_norm hg hε hε1 hδ' hγ h0).trans
      (mul_le_mul_of_nonneg_left (hPM 0 h0) (by norm_num))
    refine (massless_abs_g_le (massless_near hg hε hε1 hδ' hz) _ _).trans ?_
    have h6 := masslessRot_norm_le a b (γ 0)
    calc 3 * ‖P 0‖ * ‖masslessRot a b (γ 0)‖ ≤ 3 * (2 * M) * (2 * ‖a‖ * ‖b‖ * K) := by
          gcongr
          refine h6.trans ?_
          gcongr
      _ = _ := by ring

/-- Scaling momentum along a massless characteristic. -/
theorem massless_scaling (hg : MetricDecay g ε δ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hεδ : ε ≤ δ) (hδ' : δ ≤ 1 / 8) (ht : 0 ≤ t)
    (hγ : IsCharacteristicOn 0 g γ P (Icc 0 t)) (hM : 0 ≤ M)
    (hPM : ∀ s ∈ Icc 0 t, (P s).1 ≤ M) (hK : ‖(γ 0).2‖ ≤ K) :
    |g (γ t) (P t) (γ t)| ≤ (6 * K + 2 * (1 + t) ^ δ) * M := by
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have key := massless_momentum (A := 6 * K * M) (B := 2) (M := M)
    hg hε hε1 hεδ hδ' ht hγ (by positivity) hM hPM (ContinuousLinearMap.id ℝ Spacetime) ?_ ?_
  · refine key.trans (le_of_eq ?_)
    ring
  · intro s hs
    have hz : 0 ≤ (γ s).1 := by rw [hγ.time s hs]; exact hs.1
    have hP0 := hγ.future s hs
    have hP := massless_P_norm hg hε hε1 hδ' hγ hs
    have h1 := hg.scaling (γ s).1 (γ s).2 hz
    have h2 := massless_decay (δ := δ) hε hz (norm_nonneg (γ s).2)
    have h3 := h1.trans h2
    have h3' : ‖fderiv ℝ g (γ s) (γ s)‖ ≤ ε * (1 + (γ s).1) ^ (δ - 1) := h3
    rw [hγ.time s hs] at h3'
    have hD : 0 ≤ ε * (1 + s) ^ (δ - 1) := (norm_nonneg _).trans h3'
    have h4 := massless_abs_bil_le (fderiv ℝ g (γ s) (γ s)) (P s) (P s)
    have h5 := hγ.shell s hs
    simp only [ContinuousLinearMap.id_apply]
    rw [h5, abs_le]
    have h8 : |fderiv ℝ g (γ s) (γ s) (P s) (P s)|
        ≤ ε * (1 + s) ^ (δ - 1) * (2 * (P s).1) * (2 * (P s).1) := by
      refine h4.trans ?_
      gcongr
    rw [abs_le] at h8
    constructor <;> nlinarith [h8.1, h8.2]
  · have hz : 0 ≤ (γ 0).1 := by rw [hγ.time 0 h0]
    have hP := (massless_P_norm hg hε hε1 hδ' hγ h0).trans
      (mul_le_mul_of_nonneg_left (hPM 0 h0) (by norm_num))
    refine (massless_abs_g_le (massless_near hg hε hε1 hδ' hz) _ _).trans ?_
    have h6 : ‖γ 0‖ ≤ K := by
      rw [Prod.norm_def, hγ.time 0 h0]
      rw [norm_zero]
      exact max_le ((norm_nonneg _).trans hK) hK
    calc 3 * ‖P 0‖ * ‖γ 0‖ ≤ 3 * (2 * M) * K := by gcongr
      _ = _ := by ring

/-- Speed bound along a massless characteristic. -/
theorem massless_speed (hg : MetricDecay g ε δ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hεδ : ε ≤ δ) (hδ' : δ ≤ 1 / 8) (ht : 0 ≤ t)
    (hγ : IsCharacteristicOn 0 g γ P (Icc 0 t)) (hK : ‖(γ 0).2‖ ≤ K) :
    ‖(γ t).2‖ ≤ K + t + 2 * (1 + t) ^ δ := by
  have key := massless_integrate (F := fun s => (γ s).2) (F' := fun s => ((P s).1)⁻¹ • (P s).2)
    (A := 1) (M := 2) (ε := ε) (δ := δ) ht (by norm_num) hεδ ?_ ?_
  · have := norm_sub_norm_le (γ t).2 (γ 0).2
    linarith
  · intro s hs
    have h := (hγ.pregeodesic s hs).1
    have h2 := (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt s h
    exact h2
  · intro s hs
    have hz : 0 ≤ (γ s).1 := by rw [hγ.time s hs]; exact hs.1
    have hP0 := hγ.future s hs
    have hH := massless_h_le hg hε hz
    rw [hγ.time s hs] at hH
    have h1 := norm_snd_le_of_causal (massless_near hg hε hε1 hδ' hz)
      (by rw [hγ.shell s hs]; norm_num) hP0.le
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hP0, inv_mul_le_iff₀ hP0]
    refine h1.trans ?_
    nlinarith


theorem massless_axis (x p : Space) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a b : Space, |⟪a, x⟫ * ⟪b, p⟫ - ⟪b, x⟫ * ⟪a, p⟫| ≤ C * (‖a‖ * ‖b‖)) :
    ‖x‖ * ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ C := by
  set w := p - (⟪x, p⟫ / ‖x‖ ^ 2) • x with hw
  rcases eq_or_ne x 0 with hx | hx
  · rwa [hx, norm_zero, zero_mul]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  rcases eq_or_ne w 0 with hw0 | hw0
  · rwa [hw0, norm_zero, mul_zero]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hwx : ⟪w, x⟫ = 0 := by
    rw [hw, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm]
    field_simp
    ring
  have hwp : ⟪w, p⟫ = ‖w‖ ^ 2 := by
    have h1 : p = w + (⟪x, p⟫ / ‖x‖ ^ 2) • x := by rw [hw]; abel
    conv_lhs => rw [h1]
    rw [inner_add_right, inner_smul_right, hwx, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have h1 := (abs_le.1 (h x w)).2
  rw [hwx, zero_mul, sub_zero, real_inner_self_eq_norm_sq, hwp] at h1
  have h7 : (‖x‖ * ‖w‖) * (‖x‖ * ‖w‖) ≤ (‖x‖ * ‖w‖) * C := by linarith
  exact le_of_mul_le_mul_left h7 (by positivity)

set_option maxHeartbeats 400000 in
/-- All estimates along one massless characteristic, given the energy growth factor `3 (1+t)^δ`. -/
theorem massless_char {K' : ℝ} (hg : MetricDecay g ε δ) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hεδ : ε ≤ δ) (hδ' : δ ≤ 1 / 8) (ht : 0 ≤ t)
    (hγ : IsCharacteristicOn 0 g γ P (Icc 0 t)) (hK : ‖(γ 0).2‖ ≤ K) (hK' : ‖(P 0).2‖ ≤ K')
    (hE : ∀ s ∈ Icc 0 t, -(g (γ t) (P t) dt) ≤ 3 * (1 + t) ^ δ * -(g (γ s) (P s) dt) ∧
      -(g (γ s) (P s) dt) ≤ 3 * (1 + t) ^ δ * -(g (γ t) (P t) dt)) :
    (P t).1 ≤ 24 * K' * (1 + t) ^ δ ∧ ‖(P t).2‖ ≤ 2 * (P t).1 ∧
    |t - ‖(γ t).2‖| ≤ (72 * K + 28) * ((1 + t) ^ δ) ^ 2 ∧
    ‖(γ t).2‖ * ‖(P t).2 - (⟪(γ t).2, (P t).2⟫ / ‖(γ t).2‖ ^ 2) • (γ t).2‖ ≤
      (144 * K + 124) * ((1 + t) ^ δ) ^ 2 * (P t).1 := by
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have h1t : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hδ0 : 0 ≤ δ := hε.trans hεδ
  have hW : 1 ≤ (1 + t) ^ δ := Real.one_le_rpow (by linarith) hδ0
  have hz : ∀ s ∈ Icc 0 t, 0 ≤ (γ s).1 := fun s hs => by rw [hγ.time s hs]; exact hs.1
  have hnear : ∀ s ∈ Icc 0 t, ‖g (γ s) - eta‖ ≤ 1 / 100 := fun s hs =>
    massless_near hg hε hε1 hδ' (hz s hs)
  have hcaus : ∀ s ∈ Icc 0 t, g (γ s) (P s) (P s) ≤ 0 := fun s hs => by
    rw [hγ.shell s hs]; norm_num
  have hP1 : ∀ s ∈ Icc 0 t, (P s).1 / 2 ≤ -(g (γ s) (P s) dt) := fun s hs =>
    le_neg_dt_of_causal (hnear s hs) (hcaus s hs) (hγ.future s hs).le
  have hP2 : ∀ s ∈ Icc 0 t, -(g (γ s) (P s) dt) ≤ 2 * (P s).1 := fun s hs =>
    neg_dt_le_of_causal (hnear s hs) (hcaus s hs) (hγ.future s hs).le
  have hmul := massless_h_mul_le hg (hz t h1t)
  rw [hγ.time t h1t] at hmul
  have hnt := hnear t h1t
  have hWsq : (1 + t) ^ δ ≤ ((1 + t) ^ δ) ^ 2 := by nlinarith
  have he := hγ.future t h1t
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hPt := massless_P_norm hg hε hε1 hδ' hγ h1t
  have hεW : ε * (1 + t) ^ δ ≤ (1 + t) ^ δ := by nlinarith
  have hsp := massless_speed hg hε hε1 hεδ hδ' ht hγ hK
  have hns := norm_snd_le_of_causal hnt (hcaus t h1t) he.le
  have hPM : ∀ s ∈ Icc 0 t, (P s).1 ≤ 12 * (1 + t) ^ δ * (P t).1 := by
    intro s hs
    have h1 := hP1 s hs
    have h2 := (hE s hs).2
    have h3 := mul_le_mul_of_nonneg_left (hP2 t h1t)
      (by positivity : 0 ≤ 3 * (1 + t) ^ δ)
    nlinarith
  have hstart : (P t).1 ≤ 24 * K' * (1 + t) ^ δ := by
    have h1 := hP1 t h1t
    have h2 := (hE 0 h0).1
    have h3 := hP2 0 h0
    have h4 := energy_le_of_shell le_rfl (hnear 0 h0) (hγ.shell 0 h0) (hγ.future 0 h0).le
    have h5 : -(g (γ 0) (P 0) dt) ≤ 4 * K' := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 3 * (1 + t) ^ δ)
    nlinarith
  have hA := massless_angular hg hε hε1 hεδ hδ' ht hγ (by positivity) hPM hK
  have hS := massless_scaling hg hε hε1 hεδ hδ' ht hγ (by positivity) hPM hK
  have hT := hγ.time t h1t
  set W := (1 + t) ^ δ with hWdef
  set e := (P t).1 with hedef
  set x := (γ t).2 with hxdef
  set p := (P t).2 with hpdef
  set H := ‖g (γ t) - eta‖ with hHdef
  have hH0 : 0 ≤ H := norm_nonneg _
  refine ⟨hstart, by nlinarith, ?_, ?_⟩
  · -- distance to the light cone
    have h1 := massless_abs_sub_le (g (γ t)) (P t) (γ t)
    have h2 : eta (P t) (γ t) = -(e * t) + ⟪p, x⟫ := by rw [eta_apply, hT]
    have h3 : ‖γ t‖ ≤ t + ‖x‖ := by
      rw [Prod.norm_def, hT, Real.norm_eq_abs, abs_of_nonneg ht]
      exact max_le (by linarith [norm_nonneg x]) (by linarith)
    have h4 : H * ‖P t‖ * ‖γ t‖ ≤ 2 * e * W := by
      calc H * ‖P t‖ * ‖γ t‖ ≤ H * (2 * e) * (t + ‖x‖) := by gcongr
        _ = 2 * e * (H * (t + ‖x‖)) := by ring
        _ ≤ 2 * e * W := by
          have := hmul.trans hεW
          gcongr
    have h5 : ⟪p, x⟫ ≤ e * (‖x‖ + 2 * W) := by
      calc ⟪p, x⟫ ≤ ‖p‖ * ‖x‖ := real_inner_le_norm _ _
        _ ≤ (1 + 2 * H) * e * ‖x‖ := by gcongr
        _ = e * (‖x‖ + 2 * (H * ‖x‖)) := by ring
        _ ≤ e * (‖x‖ + 2 * W) := by
          have : H * ‖x‖ ≤ W := by
            refine le_trans ?_ (hmul.trans hεW)
            nlinarith
          gcongr
    have h6 : (6 * K + 2 * W) * (12 * W * e) ≤ e * ((72 * K + 24) * W ^ 2) := by
      have : 72 * K * W ≤ 72 * K * W ^ 2 := by gcongr
      nlinarith
    have h7 : e * t ≤ e * (‖x‖ + (72 * K + 28) * W ^ 2) := by
      rw [h2] at h1
      have h8 := (abs_le.1 (hS.trans h6)).1
      have h9 := (abs_le.1 (h1.trans h4)).2
      have h10 : e * W ≤ e * W ^ 2 := by gcongr
      nlinarith
    have h8 := le_of_mul_le_mul_left h7 he
    rw [abs_le]
    constructor
    · nlinarith
    · linarith
  · -- distance to the axis
    refine massless_axis x p (by positivity) fun a b => ?_
    have h1 := massless_abs_sub_le (g (γ t)) (P t) (masslessRot a b (γ t))
    have h2 : eta (P t) (masslessRot a b (γ t)) = ⟪a, x⟫ * ⟪b, p⟫ - ⟪b, x⟫ * ⟪a, p⟫ := by
      rw [masslessRot_apply, eta_apply]
      simp only [mul_zero, neg_zero, zero_add]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_comm p b,
        real_inner_comm p a]
    have h3 := masslessRot_norm_le a b (γ t)
    rw [← hxdef] at h3
    have hHx : H * ‖x‖ ≤ W ^ 2 := by
      refine le_trans ?_ ((hmul.trans hεW).trans hWsq)
      exact mul_le_mul_of_nonneg_left (by linarith) hH0
    have h4 : H * ‖P t‖ * ‖masslessRot a b (γ t)‖ ≤ 4 * W ^ 2 * e * (‖a‖ * ‖b‖) := by
      calc H * ‖P t‖ * ‖masslessRot a b (γ t)‖ ≤ H * (2 * e) * (2 * ‖a‖ * ‖b‖ * ‖x‖) := by gcongr
        _ = 4 * (H * ‖x‖) * e * (‖a‖ * ‖b‖) := by ring
        _ ≤ 4 * W ^ 2 * e * (‖a‖ * ‖b‖) := by gcongr
    have h5 : (12 * K + 10 * W) * (12 * W * e) * ‖a‖ * ‖b‖
        ≤ (144 * K + 120) * W ^ 2 * e * (‖a‖ * ‖b‖) := by
      have h : 144 * K * W * e ≤ 144 * K * W ^ 2 * e := by gcongr
      have : (12 * K + 10 * W) * (12 * W * e) ≤ (144 * K + 120) * W ^ 2 * e := by
        linarith
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h6 := (hA a b).trans h5
    rw [h2] at h1
    have h7 := h1.trans h4
    rw [abs_le] at h6 h7 ⊢
    constructor
    · linarith [h6.1, h7.2]
    · linarith [h6.2, h7.1]


theorem massless_proj_le (y p : Space) : ‖p - (⟪y, p⟫ / ‖y‖ ^ 2) • y‖ ≤ ‖p‖ := by
  rcases eq_or_ne y 0 with hy | hy
  · simp [hy]
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm y p]
  have h : ‖p‖ ^ 2 - 2 * (⟪y, p⟫ / ‖y‖ ^ 2 * ⟪y, p⟫) + (⟪y, p⟫ / ‖y‖ ^ 2) ^ 2 * ‖y‖ ^ 2
      = ‖p‖ ^ 2 - ⟪y, p⟫ ^ 2 / ‖y‖ ^ 2 := by field_simp; ring
  rw [h]
  linarith [show 0 ≤ ⟪y, p⟫ ^ 2 / ‖y‖ ^ 2 by positivity]

theorem massless_mom_zero (g : Spacetime → Bil Spacetime) (z : Spacetime) : mom 0 g z 0 = 0 := by
  have h : ((0 : ℝ), (0 : Space)) = 0 := rfl
  simp [mom, energy, h]

theorem massless_stBasis_norm (μ : Fin 4) : ‖stBasis μ‖ ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [stBasis, Prod.norm_def]
  · simp [stBasis, Prod.norm_def, spaceBasis]

/-- Pointwise bound of the integrand of the energy-momentum tensor. -/
theorem massless_integrand {z v : Spacetime} {a F₀ : ℝ} (hz : ‖g z - eta‖ ≤ 1 / 100)
    (hv : g z v v ≤ 0) (h0 : 0 < v.1) (ha : |a| ≤ F₀) (μ ν : Fin 4) :
    ‖a * g z v (stBasis μ) * g z v (stBasis ν)
      * (√|(Coord.gDown stBasis g z).det| / (-(g z v dt)))‖ ≤ 720 * F₀ * v.1 := by
  have h1 : ∀ μ, |g z v (stBasis μ)| ≤ 6 * v.1 := fun μ => by
    refine (massless_abs_g_le hz v (stBasis μ)).trans ?_
    calc 3 * ‖v‖ * ‖stBasis μ‖ ≤ 3 * (2 * v.1) * 1 := by
          gcongr
          · exact norm_le_of_causal hz hv h0.le
          · exact massless_stBasis_norm μ
      _ = 6 * v.1 := by ring
  have h2 : √|(Coord.gDown stBasis g z).det| ≤ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact (abs_det_gDown_le hz).trans (by norm_num)
  have h3 := le_neg_dt_of_causal hz hv h0.le
  have h4 : 0 < -(g z v dt) := by linarith
  have h5 : √|(Coord.gDown stBasis g z).det| / (-(g z v dt)) ≤ 20 / v.1 := by
    rw [div_le_div_iff₀ h4 h0]
    nlinarith [Real.sqrt_nonneg |(Coord.gDown stBasis g z).det|]
  have h6 : 0 ≤ √|(Coord.gDown stBasis g z).det| / (-(g z v dt)) := by positivity
  have hF : 0 ≤ F₀ := (abs_nonneg _).trans ha
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg h6]
  calc |a| * |g z v (stBasis μ)| * |g z v (stBasis ν)|
        * (√|(Coord.gDown stBasis g z).det| / (-(g z v dt)))
      ≤ F₀ * (6 * v.1) * (6 * v.1) * (20 / v.1) := by
        gcongr
        · exact h1 μ
        · exact h1 ν
    _ = 720 * F₀ * v.1 := by field_simp; ring

/-- The integral bound from a bound of the momentum support by a thin cylinder. -/
theorem massless_integral {f : Spacetime → Space → ℝ} {z : Spacetime} {F₀ M R θ : ℝ} {x : Space}
    (hx : x ≠ 0) (hsymm : ∀ u v, g z u v = g z v u)
    (hz : ‖g z - eta‖ ≤ 1 / 100) (hF : 0 ≤ F₀) (hR : 0 ≤ R) (hθ : 0 ≤ θ) (hM : 0 ≤ M)
    (h : ∀ p, p ≠ 0 → f z p ≠ 0 → |f z p| ≤ F₀ ∧ (mom 0 g z p).1 ≤ M ∧ ‖p‖ ≤ R ∧
      ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ θ) (μ ν : Fin 4) :
    |energyMomentum 0 g f μ ν z| ≤ 720 * F₀ * M * (8 * R * θ ^ 2) := by
  set S := {p : Space | ‖p‖ ≤ R ∧ ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ θ} with hS
  have hvol := volume_momentum_cylinder_le hx hR hθ
  rw [← hS] at hvol
  have hvol2 : volume.real S ≤ 8 * R * θ ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  unfold energyMomentum
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)]
  · rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 720 * F₀ * M)
      (hvol.trans_lt ENNReal.ofReal_lt_top) ?_).trans ?_
    · intro p _
      by_cases hp : p = 0
      · subst hp
        rw [massless_mom_zero]
        simp only [map_zero, zero_apply, mul_zero, zero_mul, norm_zero]
        positivity
      by_cases hfp : f z p = 0
      · rw [hfp]
        simp only [zero_mul, norm_zero]
        positivity
      obtain ⟨h1, h2, -, -⟩ := h p hp hfp
      obtain ⟨h3, h4⟩ := mom_spec le_rfl hsymm hz p (Or.inr hp)
      refine (massless_integrand hz (by rw [h3]; norm_num) h4 h1 μ ν).trans ?_
      gcongr
    · gcongr
  · intro p hp
    by_cases hp0 : p = 0
    · subst hp0
      rw [massless_mom_zero]
      simp
    by_cases hfp : f z p = 0
    · rw [hfp]; simp
    obtain ⟨-, -, h1, h2⟩ := h p hp0 hfp
    exact absurd ⟨h1, h2⟩ hp

/-- The estimates of `massless_char` at every point of the momentum support. -/
theorem massless_support {K K' δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
      ∀ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (ε F₀ : ℝ),
        0 ≤ ε → ε ≤ ε₀ → MetricDecay g ε δ → IsVlasovSolution 0 g f →
        (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
        ∀ (t : ℝ) (x p : Space), 0 ≤ t → p ≠ 0 → f (t, x) p ≠ 0 →
          |f (t, x) p| ≤ F₀ ∧
          (mom 0 g (t, x) p).1 ≤ 24 * K' * (1 + t) ^ δ ∧ ‖p‖ ≤ 2 * (mom 0 g (t, x) p).1 ∧
          |t - ‖x‖| ≤ (72 * K + 28) * ((1 + t) ^ δ) ^ 2 ∧
          ‖x‖ * ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤
            (144 * K + 124) * ((1 + t) ^ δ) ^ 2 * (mom 0 g (t, x) p).1 := by
  obtain ⟨ε₁, C, hε₁, hε₁', hC, hgrow⟩ := energy_growth
  obtain ⟨ε₂, hε₂, hε₂', hchar⟩ := exists_characteristic
  refine ⟨min (min ε₁ ε₂) (min (δ / C) δ), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hε₁'), ?_⟩
  intro g f ε F₀ hε hεle hg hf hsupp hF t x p ht hp hfp
  have hle1 : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : ε ≤ ε₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : ε ≤ δ / C := hεle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hle4 : ε ≤ δ := hεle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCε : C * ε ≤ δ := by rwa [le_div_iff₀ hC, mul_comm] at hle3
  have hCε0 : 0 ≤ C * ε := by positivity
  have hε100 : ε ≤ 1 / 100 := hle1.trans hε₁'
  obtain ⟨γ, P, hγ, hγt, hPt⟩ := hchar 0 g ε δ le_rfl hε hle2 hδ.le hδ' hg t x p ht (Or.inr hp)
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have h1t : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  have hconst := vlasov_const le_rfl hε hε100 (by linarith) hg hf ht hγ h1t
  have hP2 : (P t).2 = p := by rw [hPt]; rfl
  rw [hγt, hP2] at hconst
  have hγ0 : γ 0 = (0, (γ 0).2) := Prod.ext (hγ.time 0 h0) rfl
  rw [hγ0] at hconst
  have hs := hsupp (γ 0).2 (P 0).2 (by rw [← hconst]; exact hfp)
  have hfac : ∀ s ∈ Icc 0 t, Real.exp (C * ε) * ((1 + t) / (1 + s)) ^ (C * ε)
      ≤ 3 * (1 + t) ^ δ := by
    intro s hs
    have h1 : Real.exp (C * ε) ≤ 3 :=
      (Real.exp_le_exp.2 (by linarith : C * ε ≤ 1)).trans Real.exp_one_lt_three.le
    have h2 : (1 + t) / (1 + s) ≤ 1 + t :=
      div_le_self (by linarith) (by linarith [hs.1])
    have h3 : 0 ≤ (1 + t) / (1 + s) := div_nonneg (by linarith) (by linarith [hs.1])
    have h4 : ((1 + t) / (1 + s)) ^ (C * ε) ≤ (1 + t) ^ δ :=
      (Real.rpow_le_rpow h3 h2 hCε0).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hCε)
    have h5 : 0 ≤ ((1 + t) / (1 + s)) ^ (C * ε) := Real.rpow_nonneg h3 _
    gcongr
  have key := massless_char hg hε hε100 hle4 hδ' ht hγ hs.1 hs.2 (by
    intro s hs
    have hsub : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.1
    have hpos : ∀ σ ∈ Icc 0 t, 0 ≤ (γ σ).1 := fun σ hσ => by rw [hγ.time σ hσ]; exact hσ.1
    have hfc : ∀ σ ∈ Icc 0 t, FutureCausal g (γ σ) (P σ) := fun σ hσ =>
      ⟨by rw [hγ.shell σ hσ]; norm_num, hγ.future σ hσ⟩
    have h1 := hgrow g ε δ (fun s => ((P s).1)⁻¹) γ P s t hε hle1 hδ.le hδ' hg hs.2
      (fun σ hσ => inv_pos.2 (hγ.future σ (hsub hσ)))
      (fun σ hσ => ⟨((hγ.pregeodesic σ (hsub hσ)).1).mono hsub,
        ((hγ.pregeodesic σ (hsub hσ)).2).mono hsub⟩)
      (fun σ hσ => hpos σ (hsub hσ)) (fun σ hσ => hfc σ (hsub hσ))
    have hE : ∀ σ ∈ Icc 0 t, 0 ≤ -(g (γ σ) (P σ) dt) := fun σ hσ => by
      have h2 := le_neg_dt_of_causal (massless_near hg hε hε100 hδ' (hpos σ hσ)) (hfc σ hσ).1
        (hfc σ hσ).2.le
      have h3 := (hfc σ hσ).2
      linarith
    rw [hγ.time t h1t, hγ.time s hs] at h1
    exact ⟨h1.1.trans (mul_le_mul_of_nonneg_right (hfac s hs) (hE s hs)),
      h1.2.trans (mul_le_mul_of_nonneg_right (hfac s hs) (hE t h1t))⟩)
  rw [hγt, hP2, hPt] at key
  exact ⟨by rw [hconst]; exact hF _ _, key⟩

/-- **Massless particles.** On a background with the decay rates `MetricDecay` of small size, a
solution of the massless Vlasov equation with compactly supported data is supported near the light
cone `|t - |x|| ≤ C (1+t)^{4δ}`, and its energy-momentum tensor decays like `t^{-2+10δ}`. -/
theorem massless_dispersal {K K' δ : ℝ} (hK : 0 < K) (hK' : 0 < K') (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (ε F₀ : ℝ),
        0 ≤ ε → ε ≤ ε₀ → MetricDecay g ε δ → IsVlasovSolution 0 g f →
        (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
        (∀ (t : ℝ) (x p : Space), 0 ≤ t → p ≠ 0 → f (t, x) p ≠ 0 →
          |t - ‖x‖| ≤ C * (1 + t) ^ (4 * δ) ∧ ‖p‖ ≤ C * (1 + t) ^ δ) ∧
        ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
          |energyMomentum 0 g f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ (-2 + 10 * δ) := by
  obtain ⟨ε₀, hε₀, hε₀', hsup⟩ := massless_support (K := K) (K' := K') hδ hδ'
  set c₁ := 144 * K + 124 with hc₁
  set c₂ := 72 * K + 28 with hc₂
  have hc₁0 : 0 < c₁ := by positivity
  have hc₂0 : 0 < c₂ := by positivity
  set A := 96 * K' * c₁ + 192 * K' * (1 + c₂) ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set D := 720 * (24 * K') * (8 * (48 * K') * A ^ 2) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨ε₀, c₂ + 48 * K' + D, hε₀, by positivity, ?_⟩
  intro g f ε F₀ hε hεle hg hf hsupp hF
  have hest := hsup g f ε F₀ hε hεle hg hf hsupp hF
  have hF0 : 0 ≤ F₀ := (abs_nonneg _).trans (hF 0 0)
  refine ⟨?_, ?_⟩
  · intro t x p ht hp hfp
    obtain ⟨-, h1, h2, h3, -⟩ := hest t x p ht hp hfp
    have hW : 1 ≤ (1 + t) ^ δ := Real.one_le_rpow (by linarith) hδ.le
    constructor
    · refine h3.trans ?_
      have h4 : (1 + t) ^ (4 * δ) = ((1 + t) ^ δ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        congr 1; push_cast; ring
      rw [h4]
      have h5 : ((1 + t) ^ δ) ^ 2 ≤ ((1 + t) ^ δ) ^ 4 := pow_le_pow_right₀ hW (by norm_num)
      have h6 : c₂ ≤ c₂ + 48 * K' + D := by linarith
      gcongr
    · refine (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))).trans ?_
      have h6 : 2 * (24 * K') ≤ c₂ + 48 * K' + D := by linarith
      calc 2 * (24 * K' * (1 + t) ^ δ) = 2 * (24 * K') * (1 + t) ^ δ := by ring
        _ ≤ _ := by gcongr
  · intro t x ht μ ν
    set W := (1 + t) ^ δ with hWdef
    have hW : 1 ≤ W := Real.one_le_rpow (by linarith) hδ.le
    have hT : 0 < 1 + t := by linarith
    have hz : ‖g (t, x) - eta‖ ≤ 1 / 100 := massless_near hg hε (hεle.trans hε₀') hδ' ht
    have hsymm := hg.symm (t, x) ht
    -- an axis along which the momentum support is a thin cylinder
    obtain ⟨y, hy, hyb⟩ : ∃ y : Space, y ≠ 0 ∧ ∀ p, p ≠ 0 → f (t, x) p ≠ 0 →
        ‖p - (⟪y, p⟫ / ‖y‖ ^ 2) • y‖ ≤ A * W ^ 3 / (1 + t) := by
      by_cases hx : (1 + t) / 4 ≤ ‖x‖
      · have hx0 : 0 < ‖x‖ := lt_of_lt_of_le (by linarith) hx
        refine ⟨x, norm_pos_iff.1 hx0, fun p hp hfp => ?_⟩
        obtain ⟨-, h1, -, -, h4⟩ := hest t x p ht hp hfp
        rw [le_div_iff₀ hT]
        set w := ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ with hw
        have hw0 : 0 ≤ w := norm_nonneg _
        calc w * (1 + t) = 4 * ((1 + t) / 4 * w) := by ring
          _ ≤ 4 * (‖x‖ * w) := by gcongr
          _ ≤ 4 * (c₁ * W ^ 2 * (24 * K' * W)) := by
            have : c₁ * W ^ 2 * (mom 0 g (t, x) p).1 ≤ c₁ * W ^ 2 * (24 * K' * W) := by gcongr
            linarith
          _ = 96 * K' * c₁ * W ^ 3 := by ring
          _ ≤ A * W ^ 3 := by
            have : 96 * K' * c₁ ≤ A := by
              rw [hA]; linarith [show 0 ≤ 192 * K' * (1 + c₂) ^ 2 by positivity]
            gcongr
      · refine ⟨spaceBasis 0, by simp [spaceBasis], fun p hp hfp => ?_⟩
        obtain ⟨-, h1, h2, h3, -⟩ := hest t x p ht hp hfp
        have hp1 : ‖p‖ ≤ 48 * K' * W := by linarith
        have hproj : ‖p - (⟪spaceBasis 0, p⟫ / ‖spaceBasis 0‖ ^ 2) • spaceBasis 0‖ ≤ ‖p‖ :=
          massless_proj_le _ _
        refine hproj.trans ?_
        rw [le_div_iff₀ hT]
        -- here `t` is bounded
        have hWr : W ^ 2 ≤ √(1 + t) := by
          rw [hWdef, ← Real.rpow_natCast, ← Real.rpow_mul hT.le, Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        have hr1 : 1 ≤ √(1 + t) := Real.one_le_sqrt.2 (by linarith)
        have hr2 : √(1 + t) ^ 2 = 1 + t := Real.sq_sqrt hT.le
        push Not at hx
        have h5 : t - ‖x‖ ≤ c₂ * W ^ 2 := (abs_le.1 h3).2
        have h6 : c₂ * W ^ 2 ≤ c₂ * √(1 + t) := by gcongr
        have h7 : √(1 + t) ≤ 2 * (1 + c₂) := by nlinarith
        have h8 : 1 + t ≤ 4 * (1 + c₂) ^ 2 := by nlinarith
        calc ‖p‖ * (1 + t) ≤ 48 * K' * W * (4 * (1 + c₂) ^ 2) := by gcongr
          _ = 192 * K' * (1 + c₂) ^ 2 * W ^ 1 := by ring
          _ ≤ A * W ^ 3 := by
            have h9 : 192 * K' * (1 + c₂) ^ 2 ≤ A := by
              rw [hA]; linarith [show 0 ≤ 96 * K' * c₁ by positivity]
            have h10 : W ^ 1 ≤ W ^ 3 := pow_le_pow_right₀ hW (by norm_num)
            gcongr
    have key := massless_integral (f := f) (M := 24 * K' * W) (R := 48 * K' * W)
      (θ := A * W ^ 3 / (1 + t)) hy hsymm hz hF0 (by positivity) (by positivity) (by positivity)
      (fun p hp hfp => by
        obtain ⟨h0, h1, h2, -, -⟩ := hest t x p ht hp hfp
        exact ⟨h0, h1, by linarith, hyb p hp hfp⟩) μ ν
    refine key.trans ?_
    have h1 : 720 * F₀ * (24 * K' * W) * (8 * (48 * K' * W) * (A * W ^ 3 / (1 + t)) ^ 2)
        = D * F₀ * (W ^ 8 / (1 + t) ^ 2) := by
      rw [hD]; field_simp
    have h2 : W ^ 8 / (1 + t) ^ 2 ≤ (1 + t) ^ (-2 + 10 * δ) := by
      have h3 : W ^ 8 / (1 + t) ^ 2 = (1 + t) ^ (8 * δ - 2) := by
        have h5 : W ^ 8 = (1 + t) ^ (8 * δ) := by
          rw [hWdef, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
          congr 1; push_cast; ring
        rw [Real.rpow_sub hT, h5, Real.rpow_two]
      rw [h3]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [h1]
    have h3 : D ≤ c₂ + 48 * K' + D := by linarith [show 0 ≤ K' from hK'.le]
    have h4 : 0 ≤ W ^ 8 / (1 + t) ^ 2 := by positivity
    gcongr

end EinsteinVlasov
