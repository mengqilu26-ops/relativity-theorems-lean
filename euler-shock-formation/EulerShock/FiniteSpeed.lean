import EulerShock.Conservation
import EulerShock.Calculus

/-! # Finite propagation speed at the background sound speed -/

open MeasureTheory Set

namespace RelEuler

theorem fs_slab_mem_nhds {T : ℝ} {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) : slab T ∈ nhds z := by
  have h1 : (Ioo 0 T) ×ˢ (univ : Set E3) ∈ nhds z :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  exact Filter.mem_of_superset h1 (prod_mono Ioo_subset_Ico_self subset_rfl)

theorem fs_diffAt {T : ℝ} {f : ℝ × E3 → ℝ} (hf : ContDiffOn ℝ 1 f (slab T)) {z : ℝ × E3}
    (hz : z.1 ∈ Ioo 0 T) : DifferentiableAt ℝ f z :=
  (hf.contDiffAt (fs_slab_mem_nhds hz)).differentiableAt one_ne_zero

theorem fs_pd_bounded {T : ℝ} {f : ℝ × E3 → ℝ} (hf : ContDiffOn ℝ 1 f (slab T)) (μ : Fin 4)
    {K : Set (ℝ × E3)} (hK : IsCompact K) (hKs : K ⊆ slab T) :
    ∃ C, ∀ z ∈ K, z.1 ∈ Ioo 0 T → |pd μ f z| ≤ C := by
  have hu : UniqueDiffOn ℝ (slab T) := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hc := (hf.continuousOn_fderivWithin hu le_rfl).mono hKs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨C * ‖e4 μ‖, fun z hz hz1 => ?_⟩
  have h1 := hC z hz
  rw [fderivWithin_of_mem_nhds (fs_slab_mem_nhds hz1)] at h1
  unfold pd
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)

/-- quadratic form -/
noncomputable def fsQ (A : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4)
    (s V : Fin 4 → ℝ) : ℝ := ∑ a, ∑ b, A μ a b s * V a * V b

/-- the state domain -/
def fsΩ : Set (Fin 4 → ℝ) := {s | 0 < s 0}

theorem fsΩ_open : IsOpen fsΩ := isOpen_lt continuous_const (continuous_apply 0)

theorem fs_lipschitz {A : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA : ∀ μ a b, ContDiffOn ℝ 1 (A μ a b) fsΩ) {S : Set (Fin 4 → ℝ)} (hS : IsCompact S)
    (hSΩ : S ⊆ fsΩ) :
    ∃ L, 0 ≤ L ∧ ∀ μ a b, ∀ s ∈ S, ∀ s' ∈ S, |A μ a b s - A μ a b s'| ≤ L * ‖s - s'‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨m, hm, hmin⟩ := hS.exists_isMinOn hne (continuous_apply (0 : Fin 4)).continuousOn
  obtain ⟨M, hM⟩ := hS.isBounded.exists_norm_le
  set lo : Fin 4 → ℝ := Fin.cons (m 0) (fun _ => -M) with hlo
  set hi : Fin 4 → ℝ := fun _ => M with hhi
  have hsub : S ⊆ Icc lo hi := by
    intro s hs
    have h1 : ∀ i, |s i| ≤ M := fun i => (norm_le_pi_norm s i).trans (hM s hs)
    refine ⟨fun i => ?_, fun i => (abs_le.1 (h1 i)).2⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hlo] using hmin hs
    · simpa [hlo] using (abs_le.1 (h1 i.succ)).1
  have hIΩ : Icc lo hi ⊆ fsΩ := by
    intro s hs
    have h1 := hs.1 0
    have h2 : 0 < m 0 := hSΩ hm
    simp only [hlo, Fin.cons_zero] at h1
    exact lt_of_lt_of_le h2 h1
  have hex : ∀ i : Fin 4 × Fin 4 × Fin 4, ∃ L : NNReal,
      LipschitzOnWith L (A i.1 i.2.1 i.2.2) (Icc lo hi) := fun i =>
    ((hA i.1 i.2.1 i.2.2).mono hIΩ).exists_lipschitzOnWith one_ne_zero (convex_Icc lo hi)
      isCompact_Icc
  choose L hL using hex
  obtain ⟨L0, hL0⟩ := Finite.exists_le L
  refine ⟨L0, L0.2, fun μ a b s hs s' hs' => ?_⟩
  have := (hL (μ, a, b)).dist_le_mul s (hsub hs) s' (hsub hs')
  rw [Real.dist_eq, dist_eq_norm] at this
  exact this.trans (by gcongr; exact_mod_cast hL0 (μ, a, b))


theorem fs_coercive {A : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA : ∀ μ a b, ContDiffOn ℝ 1 (A μ a b) fsΩ)
    (hpos : ∀ s ∈ fsΩ, ∀ V : Fin 4 → ℝ, V ≠ 0 → 0 < fsQ A 0 s V)
    {S : Set (Fin 4 → ℝ)} (hS : IsCompact S) (hSΩ : S ⊆ fsΩ) :
    ∃ c, 0 < c ∧ ∀ s ∈ S, ∀ V, c * ‖V‖ ^ 2 ≤ fsQ A 0 s V := by
  have hcpt : IsCompact (S ×ˢ Metric.sphere (0 : Fin 4 → ℝ) 1) := hS.prod (isCompact_sphere _ _)
  have hcont : ContinuousOn (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => fsQ A 0 q.1 q.2)
      (S ×ˢ Metric.sphere (0 : Fin 4 → ℝ) 1) := by
    unfold fsQ
    refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
    have h1 : ContinuousOn (fun q : (Fin 4 → ℝ) × (Fin 4 → ℝ) => A 0 a b q.1)
        (S ×ˢ Metric.sphere (0 : Fin 4 → ℝ) 1) :=
      ((hA 0 a b).continuousOn.mono hSΩ).comp continuousOn_fst fun q hq => hq.1
    exact (h1.mul (by fun_prop)).mul (by fun_prop)
  rcases (S ×ˢ Metric.sphere (0 : Fin 4 → ℝ) 1).eq_empty_or_nonempty with he | hne
  · have hS0 : S = ∅ := by
      rcases prod_eq_empty_iff.1 he with h | h
      · exact h
      · exact absurd h (NormedSpace.sphere_nonempty.2 zero_le_one).ne_empty
    exact ⟨1, one_pos, by simp [hS0]⟩
  obtain ⟨q, hq, hmin⟩ := hcpt.exists_isMinOn hne hcont
  have hq2 : q.2 ≠ 0 := by
    intro h0
    have := hq.2
    simp [h0] at this
  refine ⟨_, hpos q.1 (hSΩ hq.1) q.2 hq2, fun s hs V => ?_⟩
  by_cases hV : V = 0
  · simp [hV, fsQ]
  have hn : 0 < ‖V‖ := norm_pos_iff.2 hV
  have hmem : (s, ‖V‖⁻¹ • V) ∈ S ×ˢ Metric.sphere (0 : Fin 4 → ℝ) 1 := by
    refine ⟨hs, ?_⟩
    simp [norm_smul, hn.ne']
  have h1 : fsQ A 0 q.1 q.2 ≤ fsQ A 0 s (‖V‖⁻¹ • V) := hmin hmem
  have h2 : fsQ A 0 s (‖V‖⁻¹ • V) = (‖V‖⁻¹) ^ 2 * fsQ A 0 s V := by
    simp only [fsQ, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h2] at h1
  calc fsQ A 0 q.1 q.2 * ‖V‖ ^ 2 ≤ (‖V‖⁻¹) ^ 2 * fsQ A 0 s V * ‖V‖ ^ 2 := by gcongr
    _ = fsQ A 0 s V := by field_simp

theorem fs_pd_Q {T : ℝ} {A : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ} {s₂ V : ℝ × E3 → Fin 4 → ℝ}
    (hB : ∀ μ a b, ContDiffOn ℝ 1 (fun z => A μ a b (s₂ z)) (slab T))
    (hV : ∀ a, ContDiffOn ℝ 1 (fun z => V z a) (slab T))
    (hsymm : ∀ μ a b s, A μ a b s = A μ b a s)
    {z : ℝ × E3} (hz : z.1 ∈ Ioo 0 T) (μ : Fin 4) :
    pd μ (fun w => fsQ A μ (s₂ w) (V w)) z
      = ∑ a, ∑ b, pd μ (fun w => A μ a b (s₂ w)) z * V z a * V z b
        + 2 * ∑ a, V z a * ∑ b, A μ a b (s₂ z) * pd μ (fun w => V w b) z := by
  have hBd := fun a b => (fs_diffAt (hB μ a b) hz).hasFDerivAt
  have hVd := fun a => (fs_diffAt (hV a) hz).hasFDerivAt
  have h1 : HasFDerivAt (fun w => fsQ A μ (s₂ w) (V w)) _ z :=
    HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ =>
      ((hBd a b).mul (hVd a)).mul (hVd b)
  unfold pd
  rw [h1.fderiv]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply]
  have h2 : ∑ a, V z a * ∑ b, A μ a b (s₂ z) * (fderiv ℝ (fun w => V w b) z) (e4 μ)
      = ∑ a, ∑ b, A μ a b (s₂ z) * V z b * (fderiv ℝ (fun w => V w a) z) (e4 μ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm μ b a]; ring
  rw [two_mul]
  nth_rewrite 2 [h2]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem fs_div {T : ℝ} {A : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA : ∀ μ a b, ContDiffOn ℝ 1 (A μ a b) fsΩ) (hsymm : ∀ μ a b s, A μ a b s = A μ b a s)
    {s₁ s₂ : ℝ × E3 → Fin 4 → ℝ} (hs₁ : ContDiffOn ℝ 1 s₁ (slab T)) (hs₂ : ContDiffOn ℝ 1 s₂ (slab T))
    (hΩ₁ : ∀ z ∈ slab T, s₁ z ∈ fsΩ) (hΩ₂ : ∀ z ∈ slab T, s₂ z ∈ fsΩ)
    (heq₁ : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T → ∀ a, ∑ μ, ∑ b, A μ a b (s₁ z) * pd μ (fun w => s₁ w b) z = 0)
    (heq₂ : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T → ∀ a, ∑ μ, ∑ b, A μ a b (s₂ z) * pd μ (fun w => s₂ w b) z = 0)
    {K : Set (ℝ × E3)} (hK : IsCompact K) (hKs : K ⊆ slab T) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, z.1 ∈ Ioo 0 T →
      ∑ μ, pd μ (fun w => fsQ A μ (s₂ w) (s₁ w - s₂ w)) z ≤ C * ‖s₁ z - s₂ z‖ ^ 2 := by
  have hB : ∀ μ a b, ContDiffOn ℝ 1 (fun z => A μ a b (s₂ z)) (slab T) := fun μ a b =>
    (hA μ a b).comp hs₂ hΩ₂
  have hs₁' : ∀ a, ContDiffOn ℝ 1 (fun z => s₁ z a) (slab T) := fun a => contDiffOn_pi.1 hs₁ a
  have hs₂' : ∀ a, ContDiffOn ℝ 1 (fun z => s₂ z a) (slab T) := fun a => contDiffOn_pi.1 hs₂ a
  have hV : ∀ a, ContDiffOn ℝ 1 (fun z => (s₁ z - s₂ z) a) (slab T) := fun a =>
    (hs₁' a).sub (hs₂' a)
  -- constants
  have hSc : IsCompact (s₁ '' K ∪ s₂ '' K) :=
    (hK.image_of_continuousOn (hs₁.continuousOn.mono hKs)).union
      (hK.image_of_continuousOn (hs₂.continuousOn.mono hKs))
  have hSΩ : s₁ '' K ∪ s₂ '' K ⊆ fsΩ := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact hΩ₁ z (hKs hz)
    · exact hΩ₂ z (hKs hz)
  obtain ⟨L, hL0, hL⟩ := fs_lipschitz hA hSc hSΩ
  have hex1 : ∀ i : Fin 4 × Fin 4 × Fin 4, ∃ C, ∀ z ∈ K, z.1 ∈ Ioo 0 T →
      |pd i.1 (fun w => A i.1 i.2.1 i.2.2 (s₂ w)) z| ≤ C := fun i =>
    fs_pd_bounded (hB _ _ _) _ hK hKs
  choose C1 hC1 using hex1
  obtain ⟨D1, hD1⟩ := Finite.exists_le C1
  have hex2 : ∀ i : Fin 4 × Fin 4, ∃ C, ∀ z ∈ K, z.1 ∈ Ioo 0 T →
      |pd i.1 (fun w => s₁ w i.2) z| ≤ C := fun i => fs_pd_bounded (hs₁' _) _ hK hKs
  choose C2 hC2 using hex2
  obtain ⟨D2, hD2⟩ := Finite.exists_le C2
  refine ⟨64 * |D1| + 128 * (L * |D2|), by positivity, fun z hz hz1 => ?_⟩
  have hd1 : ∀ μ a b, |pd μ (fun w => A μ a b (s₂ w)) z| ≤ |D1| := fun μ a b =>
    ((hC1 (μ, a, b) z hz hz1).trans (hD1 _)).trans (le_abs_self _)
  have hd2 : ∀ μ b, |pd μ (fun w => s₁ w b) z| ≤ |D2| := fun μ b =>
    ((hC2 (μ, b) z hz hz1).trans (hD2 _)).trans (le_abs_self _)
  set v : ℝ := ‖s₁ z - s₂ z‖ with hv
  have hv0 : 0 ≤ v := norm_nonneg _
  have hVv : ∀ a, |(s₁ z - s₂ z) a| ≤ v := fun a => norm_le_pi_norm (s₁ z - s₂ z) a
  have hLz : ∀ μ a b, |A μ a b (s₂ z) - A μ a b (s₁ z)| ≤ L * v := by
    intro μ a b
    rw [hv, norm_sub_rev]
    exact hL μ a b _ (Or.inr ⟨z, hz, rfl⟩) _ (Or.inl ⟨z, hz, rfl⟩)
  have hpdV : ∀ μ b, pd μ (fun w => (s₁ w - s₂ w) b) z
      = pd μ (fun w => s₁ w b) z - pd μ (fun w => s₂ w b) z := by
    intro μ b
    unfold pd
    have := (fs_diffAt (hs₁' b) hz1).hasFDerivAt.sub (fs_diffAt (hs₂' b) hz1).hasFDerivAt
    have h2 : fderiv ℝ (fun w => (s₁ w - s₂ w) b) z = _ := this.fderiv
    rw [h2]; rfl
  simp only [fs_pd_Q hB hV hsymm hz1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hR : ∀ a, |∑ μ, ∑ b, A μ a b (s₂ z) * pd μ (fun w => (s₁ w - s₂ w) b) z|
      ≤ 16 * (L * v * |D2|) := by
    intro a
    have e1 : ∑ μ, ∑ b, A μ a b (s₂ z) * pd μ (fun w => (s₁ w - s₂ w) b) z
        = ∑ μ, ∑ b, (A μ a b (s₂ z) - A μ a b (s₁ z)) * pd μ (fun w => s₁ w b) z := by
      simp only [hpdV, mul_sub, sub_mul, Finset.sum_sub_distrib, heq₁ z hz1 a, heq₂ z hz1 a]
    rw [e1]
    calc |∑ μ, ∑ b, (A μ a b (s₂ z) - A μ a b (s₁ z)) * pd μ (fun w => s₁ w b) z|
        ≤ ∑ μ : Fin 4, ∑ b : Fin 4, L * v * |D2| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_))
          rw [abs_mul]
          exact mul_le_mul (hLz μ a b) (hd2 μ b) (abs_nonneg _) (by positivity)
      _ = 16 * (L * v * |D2|) := by simp; ring
  have hI : ∑ μ, ∑ a, ∑ b, pd μ (fun w => A μ a b (s₂ w)) z * (s₁ z - s₂ z) a * (s₁ z - s₂ z) b
      ≤ 64 * (|D1| * v * v) := by
    calc _ ≤ ∑ μ : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, |D1| * v * v := by
          refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul]
          have := hd1 μ a b
          have := hVv a
          have := hVv b
          gcongr
      _ = 64 * (|D1| * v * v) := by simp; ring
  have hII : ∑ μ, ∑ a, (s₁ z - s₂ z) a * ∑ b, A μ a b (s₂ z) * pd μ (fun w => (s₁ w - s₂ w) b) z
      ≤ 4 * (v * (16 * (L * v * |D2|))) := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc _ ≤ ∑ a : Fin 4, v * (16 * (L * v * |D2|)) := by
          refine Finset.sum_le_sum fun a _ => (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (hVv a) (hR a) (abs_nonneg _) hv0
      _ = _ := by simp
  nlinarith [hI, hII]

theorem fs_hasDerivAt_maxsq (y : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max y 0) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · have h1 : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with x hx
      simp [max_eq_right hx.le]
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h1
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, smul_zero, sub_zero]
    norm_num
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h2 : |max x 0| ≤ |x| := by
      rcases le_total x 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h]
    rw [Real.norm_eq_abs] at hx ⊢
    rw [abs_pow, Real.norm_eq_abs, sq]
    exact mul_le_mul (h2.trans hx.le) h2 (abs_nonneg _) hc.le
  · have h1 : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[nhds y] fun y => y ^ 2 := by
      filter_upwards [lt_mem_nhds h] with x hx
      simp [max_eq_left hx.le]
    rw [max_eq_left h.le]
    have := (hasDerivAt_pow 2 y).congr_of_eventuallyEq h1
    simpa using this

theorem fs_contDiff_maxsq : ContDiff ℝ 1 (fun y : ℝ => (max y 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (fs_hasDerivAt_maxsq y).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ => (max y 0) ^ 2) = fun y => 2 * max y 0 from
    funext fun y => (fs_hasDerivAt_maxsq y).deriv]
  fun_prop

/-- quadratic cone function -/
noncomputable def fsq (σ t₀ : ℝ) (x₀ : E3) (z : ℝ × E3) : ℝ :=
  σ ^ 2 * (t₀ - z.1) ^ 2 - ‖z.2 - x₀‖ ^ 2

/-- cone cutoff -/
noncomputable def fsφ (σ t₀ : ℝ) (x₀ : E3) (z : ℝ × E3) : ℝ := (max (fsq σ t₀ x₀ z) 0) ^ 2

theorem fsq_contDiff (σ t₀ : ℝ) (x₀ : E3) : ContDiff ℝ 1 (fsq σ t₀ x₀) := by
  unfold fsq
  exact (contDiff_const.mul ((contDiff_const.sub contDiff_fst).pow 2)).sub
    ((contDiff_snd.sub contDiff_const).norm_sq ℝ)

theorem fsφ_contDiff (σ t₀ : ℝ) (x₀ : E3) : ContDiff ℝ 1 (fsφ σ t₀ x₀) :=
  fs_contDiff_maxsq.comp (fsq_contDiff σ t₀ x₀)

theorem fsq_hasFDerivAt (σ t₀ : ℝ) (x₀ : E3) (z : ℝ × E3) :
    HasFDerivAt (fsq σ t₀ x₀)
      ((-(2 * σ ^ 2 * (t₀ - z.1))) • ContinuousLinearMap.fst ℝ ℝ E3
        - (2 : ℝ) • (innerSL ℝ (z.2 - x₀)).comp (ContinuousLinearMap.snd ℝ ℝ E3)) z := by
  have h1 : HasFDerivAt (fun z : ℝ × E3 => t₀ - z.1) (-ContinuousLinearMap.fst ℝ ℝ E3) z :=
    hasFDerivAt_fst.const_sub t₀
  have h2 : HasFDerivAt (fun z : ℝ × E3 => z.2 - x₀) (ContinuousLinearMap.snd ℝ ℝ E3) z :=
    hasFDerivAt_snd.sub_const x₀
  have h3 := ((h1.pow 2).const_mul (σ ^ 2)).sub h2.norm_sq
  refine h3.congr_fderiv ?_
  ext v
  · simp; ring
  · simp

theorem fs_pd_φ (σ t₀ : ℝ) (x₀ : E3) (z : ℝ × E3) :
    pd 0 (fsφ σ t₀ x₀) z = -(4 * max (fsq σ t₀ x₀ z) 0 * (σ ^ 2 * (t₀ - z.1))) ∧
    ∀ i : Fin 3, pd i.succ (fsφ σ t₀ x₀) z = -(4 * max (fsq σ t₀ x₀ z) 0 * (z.2 - x₀) i) := by
  have h := (fs_hasDerivAt_maxsq (fsq σ t₀ x₀ z)).comp_hasFDerivAt z (fsq_hasFDerivAt σ t₀ x₀ z)
  have h' : fderiv ℝ (fsφ σ t₀ x₀) z = _ := h.fderiv
  unfold pd
  rw [h']
  constructor
  · simp [e4]; ring
  · intro i
    simp [e4, EuclideanSpace.inner_single_right]; ring

theorem fs_spc {T σ t₀ : ℝ} (hσ : 0 ≤ σ) (ht₀ : t₀ ∈ Ico 0 T) (x₀ : E3) (f : ℝ × E3 → ℝ) :
    SpatiallyCompact T (fun z => fsφ σ t₀ x₀ z * f z) := by
  intro τ hτ
  refine ⟨‖x₀‖ + σ * T, fun t ht x hx => ?_⟩
  have h1 : σ * T ≤ ‖x - x₀‖ := by linarith [norm_sub_norm_le x x₀]
  have h2 : |t₀ - t| ≤ T := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hT : 0 ≤ T := (abs_nonneg _).trans h2
  have h3 : (t₀ - t) ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; gcongr
  have h4 : (σ * T) ^ 2 ≤ ‖x - x₀‖ ^ 2 := by gcongr
  have h5 : fsq σ t₀ x₀ (t, x) ≤ 0 := by
    have : σ ^ 2 * (t₀ - t) ^ 2 ≤ σ ^ 2 * T ^ 2 := by gcongr
    simp only [fsq]
    linarith [mul_pow σ T 2]
  simp [fsφ, max_eq_right h5]

/-- Energy estimate in a cone. -/
theorem fs_cone {T σ t₀ C : ℝ} (hσ : 0 < σ) (ht₀ : t₀ ∈ Ioo 0 T) (x₀ : E3)
    {a : ℝ × E3 → ℝ} {F : Fin 3 → ℝ × E3 → ℝ}
    (ha : ContDiffOn ℝ 1 a (slab T)) (hF : ∀ i, ContDiffOn ℝ 1 (F i) (slab T))
    (ha0 : ∀ z ∈ slab T, 0 ≤ a z)
    (hflux : ∀ z ∈ slab T, ∀ e : E3, ‖e‖ ≤ 1 → ∑ i, e i * F i z ≤ σ * a z)
    (hdiv : ∀ t ∈ Ioo 0 t₀, ∀ x, ‖x - x₀‖ ≤ σ * t₀ →
      pd 0 a (t, x) + ∑ i : Fin 3, pd i.succ (F i) (t, x) ≤ C * a (t, x))
    (hdata : ∀ x, ‖x - x₀‖ ≤ σ * t₀ → a (0, x) = 0) :
    ∀ t ∈ Ico 0 t₀, ∀ x, ‖x - x₀‖ < σ * (t₀ - t) → a (t, x) = 0 := by
  have hφc : ContDiffOn ℝ 1 (fsφ σ t₀ x₀) (slab T) := (fsφ_contDiff σ t₀ x₀).contDiffOn
  have ht₀' : t₀ ∈ Ico 0 T := ⟨ht₀.1.le, ht₀.2⟩
  have hsa := fs_spc hσ.le ht₀' x₀ a
  obtain ⟨hcont, hder⟩ := balance hφc ha hF hsa (fun i => fs_spc hσ.le ht₀' x₀ (F i))
  set e : ℝ → ℝ := fun t => ∫ x : E3, fsφ σ t₀ x₀ (t, x) * a (t, x) with he
  have hφ0 : ∀ z, 0 ≤ fsφ σ t₀ x₀ z := fun z => sq_nonneg _
  have hint : ∀ t ∈ Ico 0 T, Integrable (fun x : E3 => fsφ σ t₀ x₀ (t, x) * a (t, x)) :=
    fun t ht => integrable_slice (hφc.continuousOn.mul ha.continuousOn) hsa ht
  -- radius
  have hrad : ∀ t ≤ t₀, ∀ x, 0 < fsq σ t₀ x₀ (t, x) → ‖x - x₀‖ < σ * (t₀ - t) := by
    intro t ht x hx
    have h1 : 0 ≤ σ * (t₀ - t) := mul_nonneg hσ.le (by linarith)
    refine lt_of_pow_lt_pow_left₀ 2 h1 ?_
    simp only [fsq] at hx
    rw [mul_pow]; linarith
  have hineq : ∀ t ∈ Ioo 0 t₀, deriv e t ≤ C * e t := by
    intro t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans ht₀.2⟩
    obtain ⟨hi, hd⟩ := hder t htT
    rw [hd.deriv]
    simp only [he]
    rw [← integral_const_mul]
    refine integral_mono hi ((hint t ⟨ht.1.le, htT.2⟩).const_mul C) fun x => ?_
    have hz : ((t, x) : ℝ × E3) ∈ slab T := ⟨⟨ht.1.le, htT.2⟩, mem_univ _⟩
    obtain ⟨hp0, hpi⟩ := fs_pd_φ σ t₀ x₀ (t, x)
    simp only [hp0, hpi]
    rcases le_or_gt (fsq σ t₀ x₀ (t, x)) 0 with hq | hq
    · simp [fsφ, max_eq_right hq]
    · have hr := hrad t ht.2.le x hq
      have hr0 : 0 < σ * (t₀ - t) := mul_pos hσ (by linarith [ht.2])
      have h1 := hflux (t, x) hz (-(σ * (t₀ - t))⁻¹ • (x - x₀)) (by
        rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, inv_mul_le_iff₀ hr0]
        linarith)
      have h2 : ∑ i, (-(σ * (t₀ - t))⁻¹ • (x - x₀)) i * F i (t, x)
          = -(σ * (t₀ - t))⁻¹ * ∑ i, (x - x₀) i * F i (t, x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [PiLp.smul_apply, smul_eq_mul]; ring
      rw [h2] at h1
      set S := ∑ i, (x - x₀) i * F i (t, x) with hS
      have h3 : 0 ≤ σ ^ 2 * (t₀ - t) * a (t, x) + S := by
        have := mul_le_mul_of_nonneg_left h1 hr0.le
        have h4 : σ * (t₀ - t) * (-(σ * (t₀ - t))⁻¹ * S) = -S := by
          rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hr0.ne']; ring
        rw [h4] at this
        nlinarith
      have h5 := hdiv t ht x (hr.le.trans (by nlinarith [ht.1]))
      have h6 : ∑ i : Fin 3, -(4 * max (fsq σ t₀ x₀ (t, x)) 0 * (x - x₀) i) * F i (t, x)
          = -(4 * max (fsq σ t₀ x₀ (t, x)) 0) * S := by
        rw [hS, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h6]
      have h7 : 0 ≤ max (fsq σ t₀ x₀ (t, x)) 0 := le_max_right _ _
      have h8 := mul_le_mul_of_nonneg_left h5 (hφ0 (t, x))
      have h9 := mul_nonneg h7 h3
      nlinarith
  have he0 : ∀ t ∈ Ico 0 T, 0 ≤ e t := fun t ht =>
    integral_nonneg fun x => mul_nonneg (hφ0 _) (ha0 _ ⟨ht, mem_univ _⟩)
  have hezero : e 0 = 0 := by
    simp only [he]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    rcases le_or_gt (fsq σ t₀ x₀ (0, x)) 0 with hq | hq
    · simp [fsφ, max_eq_right hq]
    · have hr := hrad 0 ht₀.1.le x hq
      rw [sub_zero] at hr
      simp [hdata x hr.le]
  have hanti : AntitoneOn (fun t => Real.exp (-C * t) * e t) (Icc 0 t₀) := by
    have hsub : Icc 0 t₀ ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt ht₀.2⟩
    have hd : ∀ t ∈ Ioo 0 t₀, HasDerivAt (fun t => Real.exp (-C * t) * e t)
        (Real.exp (-C * t) * (-C * 1) * e t + Real.exp (-C * t) * deriv e t) t := by
      intro t ht
      have h1 := (hder t ⟨ht.1, ht.2.trans ht₀.2⟩).2.differentiableAt.hasDerivAt
      exact (((hasDerivAt_id t).const_mul (-C)).exp).mul h1
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact ContinuousOn.mul (by fun_prop) (hcont.mono hsub)
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t ht).deriv]
      have := mul_le_mul_of_nonneg_left (hineq t ht) (Real.exp_pos (-C * t)).le
      linarith
  intro t ht x hx
  have htT : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans ht₀.2⟩
  have het : e t = 0 := by
    have h1 := hanti ⟨le_rfl, ht₀.1.le⟩ ⟨ht.1, ht.2.le⟩ ht.1
    simp only [hezero, mul_zero] at h1
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (Real.exp_pos _)) (he0 t htT)
  have hcx : Continuous (fun x : E3 => fsφ σ t₀ x₀ (t, x) * a (t, x)) := by
    have : ContinuousOn (fun z => fsφ σ t₀ x₀ z * a z) (slab T) :=
      hφc.continuousOn.mul ha.continuousOn
    rw [← continuousOn_univ]
    exact this.comp (by fun_prop) fun x _ => ⟨htT, mem_univ _⟩
  have hz0 : (fun x : E3 => fsφ σ t₀ x₀ (t, x) * a (t, x)) = 0 := by
    have h1 := (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (hφ0 (t, x)) (ha0 _ ⟨htT, mem_univ _⟩)) (hint t htT)).1 het
    exact (hcx.ae_eq_iff_eq volume continuous_const).1 h1
  have h1 : fsφ σ t₀ x₀ (t, x) * a (t, x) = 0 := congrFun hz0 x
  have h2 : 0 < fsq σ t₀ x₀ (t, x) := by
    simp only [fsq]
    have : ‖x - x₀‖ ^ 2 < (σ * (t₀ - t)) ^ 2 := by gcongr
    rw [mul_pow] at this; linarith
  have h3 : fsφ σ t₀ x₀ (t, x) ≠ 0 := by
    simp only [fsφ, max_eq_left h2.le]; positivity
  exact (mul_eq_zero.1 h1).resolve_left h3

theorem fs_contDiffOn_Q {T : ℝ} {A : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA : ∀ μ a b, ContDiffOn ℝ 1 (A μ a b) fsΩ)
    {s₁ s₂ : ℝ × E3 → Fin 4 → ℝ} (hs₁ : ContDiffOn ℝ 1 s₁ (slab T)) (hs₂ : ContDiffOn ℝ 1 s₂ (slab T))
    (hΩ₂ : ∀ z ∈ slab T, s₂ z ∈ fsΩ) (μ : Fin 4) :
    ContDiffOn ℝ 1 (fun w => fsQ A μ (s₂ w) (s₁ w - s₂ w)) (slab T) := by
  have hV : ∀ a, ContDiffOn ℝ 1 (fun z => (s₁ z - s₂ z) a) (slab T) := fun a =>
    (contDiffOn_pi.1 hs₁ a).sub (contDiffOn_pi.1 hs₂ a)
  unfold fsQ
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
    (((hA μ a b).comp hs₂ hΩ₂).mul (hV a)).mul (hV b)

/-- Domain of dependence for quasilinear symmetric hyperbolic systems with propagation speed
at most `σ`. -/
theorem fs_symhyp {T σ : ℝ} (hσ : 0 < σ) {A : Fin 4 → Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ}
    (hA : ∀ μ a b, ContDiffOn ℝ 1 (A μ a b) fsΩ) (hsymm : ∀ μ a b s, A μ a b s = A μ b a s)
    (hpos : ∀ s ∈ fsΩ, ∀ V : Fin 4 → ℝ, V ≠ 0 → 0 < fsQ A 0 s V)
    {s₁ s₂ : ℝ × E3 → Fin 4 → ℝ} (hs₁ : ContDiffOn ℝ 1 s₁ (slab T)) (hs₂ : ContDiffOn ℝ 1 s₂ (slab T))
    (hΩ₁ : ∀ z ∈ slab T, s₁ z ∈ fsΩ) (hΩ₂ : ∀ z ∈ slab T, s₂ z ∈ fsΩ)
    (heq₁ : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T → ∀ a, ∑ μ, ∑ b, A μ a b (s₁ z) * pd μ (fun w => s₁ w b) z = 0)
    (heq₂ : ∀ z : ℝ × E3, z.1 ∈ Ioo 0 T → ∀ a, ∑ μ, ∑ b, A μ a b (s₂ z) * pd μ (fun w => s₂ w b) z = 0)
    (hflux : ∀ z ∈ slab T, ∀ e : E3, ‖e‖ ≤ 1 → ∀ V,
      ∑ i : Fin 3, e i * fsQ A i.succ (s₂ z) V ≤ σ * fsQ A 0 (s₂ z) V)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T) (x₀ : E3)
    (hdata : ∀ x, ‖x - x₀‖ ≤ σ * t₀ → s₁ (0, x) = s₂ (0, x)) :
    ∀ t ∈ Icc 0 t₀, ∀ x, ‖x - x₀‖ ≤ σ * (t₀ - t) → s₁ (t, x) = s₂ (t, x) := by
  rcases eq_or_lt_of_le ht₀.1 with h0 | h0
  · subst h0
    intro t ht x hx
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    exact hdata x (by simpa using hx)
  have hK : IsCompact (Icc 0 t₀ ×ˢ Metric.closedBall x₀ (σ * t₀)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKs : Icc 0 t₀ ×ˢ Metric.closedBall x₀ (σ * t₀) ⊆ slab T :=
    prod_mono (fun t ht => ⟨ht.1, ht.2.trans_lt ht₀.2⟩) (subset_univ _)
  obtain ⟨C, hC0, hC⟩ := fs_div hA hsymm hs₁ hs₂ hΩ₁ hΩ₂ heq₁ heq₂ hK hKs
  obtain ⟨c, hc0, hc⟩ := fs_coercive hA hpos (hK.image_of_continuousOn (hs₂.continuousOn.mono hKs))
    (by rintro _ ⟨z, hz, rfl⟩; exact hΩ₂ z (hKs hz))
  have hQ0 : ∀ z ∈ slab T, ∀ V, 0 ≤ fsQ A 0 (s₂ z) V := by
    intro z hz V
    by_cases hV : V = 0
    · simp [hV, fsQ]
    · exact (hpos _ (hΩ₂ z hz) V hV).le
  have key := fs_cone (C := C / c) hσ ⟨h0, ht₀.2⟩ x₀
    (fs_contDiffOn_Q hA hs₁ hs₂ hΩ₂ 0) (fun i => fs_contDiffOn_Q hA hs₁ hs₂ hΩ₂ i.succ)
    (fun z hz => hQ0 z hz _) (fun z hz e he => hflux z hz e he _)
    (fun t ht x hx => by
      have hz : ((t, x) : ℝ × E3) ∈ Icc 0 t₀ ×ˢ Metric.closedBall x₀ (σ * t₀) :=
        ⟨⟨ht.1.le, ht.2.le⟩, mem_closedBall_iff_norm.2 hx⟩
      have h1 := hC (t, x) hz ⟨ht.1, ht.2.trans ht₀.2⟩
      rw [Fin.sum_univ_succ] at h1
      refine h1.trans ?_
      have h2 := hc _ ⟨(t, x), hz, rfl⟩ (s₁ (t, x) - s₂ (t, x))
      calc C * ‖s₁ (t, x) - s₂ (t, x)‖ ^ 2 = C / c * (c * ‖s₁ (t, x) - s₂ (t, x)‖ ^ 2) := by
            field_simp
        _ ≤ _ := by gcongr)
    (fun x hx => by simp [hdata x hx, fsQ])
  have key2 : ∀ t ∈ Ico 0 t₀, ∀ x, ‖x - x₀‖ < σ * (t₀ - t) → s₁ (t, x) = s₂ (t, x) := by
    intro t ht x hx
    by_contra hne
    have h1 := hpos _ (hΩ₂ (t, x) ⟨⟨ht.1, ht.2.trans ht₀.2⟩, mem_univ _⟩) _ (sub_ne_zero.2 hne)
    exact h1.ne' (key t ht x hx)
  intro t ht x hx
  -- approach the point from inside the cone
  let γ : ℝ → ℝ × E3 := fun l => ((1 - l) * t, x₀ + (1 - l) • (x - x₀))
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = (t, x) := by simp [γ]
  have hmem : ∀ l ∈ Icc (0 : ℝ) 1, γ l ∈ slab T := by
    intro l hl
    refine ⟨⟨mul_nonneg (by linarith [hl.2]) ht.1, ?_⟩, mem_univ _⟩
    have : (1 - l) * t ≤ 1 * t := by gcongr; exacts [ht.1, by linarith [hl.1]]
    simp only [γ]
    linarith [ht.2, ht₀.2]
  have heqγ : ∀ l ∈ Ioc (0 : ℝ) 1, s₁ (γ l) = s₂ (γ l) := by
    intro l hl
    have hl1 : 0 ≤ 1 - l := by linarith [hl.2]
    have h3 : (1 - l) * t ≤ (1 - l) * t₀ := by gcongr; exact ht.2
    have h4 : (1 - l) * t₀ < t₀ := by nlinarith [hl.1]
    refine key2 _ ⟨mul_nonneg hl1 ht.1, by linarith⟩ _ ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl1]
    calc (1 - l) * ‖x - x₀‖ ≤ (1 - l) * (σ * (t₀ - t)) := by gcongr
      _ = σ * ((1 - l) * t₀ - (1 - l) * t) := by ring
      _ < _ := by gcongr
  have hc1 : ContinuousOn (fun l => s₁ (γ l) - s₂ (γ l)) (Icc 0 1) :=
    (hs₁.continuousOn.comp hγ.continuousOn hmem).sub (hs₂.continuousOn.comp hγ.continuousOn hmem)
  have h5 : Filter.Tendsto (fun l => s₁ (γ l) - s₂ (γ l)) (nhdsWithin 0 (Ioc 0 1))
      (nhds (s₁ (γ 0) - s₂ (γ 0))) :=
    (hc1 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
  have h6 : Filter.Tendsto (fun l => s₁ (γ l) - s₂ (γ l)) (nhdsWithin 0 (Ioc 0 1)) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    rw [heqγ l hl, sub_self]
  have : (nhdsWithin (0 : ℝ) (Ioc 0 1)).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
  have h7 := tendsto_nhds_unique h5 h6
  rw [hγ0] at h7
  exact sub_eq_zero.1 h7

/-! ### The Euler system in symmetric hyperbolic form -/

/-- Lorentz factor as a function of the state `(n, U)`. -/
noncomputable def fsGam (s : Fin 4 → ℝ) : ℝ := √(1 + (s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2))

/-- four-velocity as a function of the state -/
noncomputable def fsu (s : Fin 4 → ℝ) (μ : Fin 4) : ℝ :=
  Fin.cases (fsGam s) (fun i : Fin 3 => s i.succ) μ

/-- off-diagonal coefficients -/
noncomputable def fsr (s : Fin 4 → ℝ) (μ : Fin 4) (i : Fin 3) : ℝ :=
  Fin.cases (s i.succ / fsGam s) (fun j : Fin 3 => if j = i then 1 else 0) μ

/-- The symmetric coefficient matrices of the relativistic Euler system. -/
noncomputable def fsA (eos : EOS) (μ a b : Fin 4) (s : Fin 4 → ℝ) : ℝ :=
  Fin.cases
    (Fin.cases (deriv eos.h (s 0) * fsu s μ / s 0) (fun j : Fin 3 => deriv eos.h (s 0) * fsr s μ j) b)
    (fun i : Fin 3 => Fin.cases (deriv eos.h (s 0) * fsr s μ i)
      (fun j : Fin 3 => eos.h (s 0) * fsu s μ *
        ((if i = j then 1 else 0) - s i.succ * s j.succ / fsGam s ^ 2)) b) a

theorem fsGam_pos (s : Fin 4 → ℝ) : 0 < fsGam s := Real.sqrt_pos.2 (by positivity)

theorem fsGam_sq (s : Fin 4 → ℝ) : fsGam s ^ 2 = 1 + (s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2) :=
  Real.sq_sqrt (by positivity)

theorem fsGam_contDiff : ContDiff ℝ 1 fsGam := by
  unfold fsGam
  exact ContDiff.sqrt (by fun_prop) fun s => by positivity

theorem fsA_contDiffOn (eos : EOS) (μ a b : Fin 4) : ContDiffOn ℝ 1 (fsA eos μ a b) fsΩ := by
  have h0 : ContDiffOn ℝ 1 (fun s : Fin 4 → ℝ => s 0) fsΩ := by fun_prop
  have hh : ContDiffOn ℝ 1 (fun s : Fin 4 → ℝ => eos.h (s 0)) fsΩ :=
    (eos.contDiffOn_h.of_le (by norm_num)).comp h0 fun s hs => hs
  have hk : ContDiffOn ℝ 1 (fun s : Fin 4 → ℝ => deriv eos.h (s 0)) fsΩ :=
    (eos.contDiffOn_h.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).comp h0 fun s hs => hs
  have hg : ContDiffOn ℝ 1 fsGam fsΩ := fsGam_contDiff.contDiffOn
  have hu : ContDiffOn ℝ 1 (fun s => fsu s μ) fsΩ := by
    unfold fsu
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact hg
    · simp only [Fin.cases_succ]; fun_prop
  have hr : ∀ i, ContDiffOn ℝ 1 (fun s => fsr s μ i) fsΩ := by
    intro i
    unfold fsr
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact ContDiffOn.div (by fun_prop) hg fun s _ => (fsGam_pos s).ne'
    · simp only [Fin.cases_succ]; fun_prop
  unfold fsA
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · exact (hk.mul hu).div h0 fun s hs => (show 0 < s 0 from hs).ne'
  · exact hk.mul (hr j)
  · exact hk.mul (hr i)
  · refine (hh.mul hu).mul (contDiffOn_const.sub (ContDiffOn.div (by fun_prop) (hg.pow 2)
      fun s _ => (pow_pos (fsGam_pos s) 2).ne'))

theorem fsA_symm (eos : EOS) (μ a b : Fin 4) (s : Fin 4 → ℝ) : fsA eos μ a b s = fsA eos μ b a s := by
  unfold fsA
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · rfl
  · rfl
  · rfl
  · simp only [Fin.cases_succ, eq_comm, mul_comm (s i.succ)]

theorem fsQ_zero (eos : EOS) (s V : Fin 4 → ℝ) :
    fsQ (fsA eos) 0 s V = deriv eos.h (s 0) * fsGam s / s 0 * V 0 ^ 2
      + 2 * deriv eos.h (s 0) * V 0 * ((s 1 * V 1 + s 2 * V 2 + s 3 * V 3) / fsGam s)
      + eos.h (s 0) * fsGam s * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2
        - (s 1 * V 1 + s 2 * V 2 + s 3 * V 3) ^ 2 / fsGam s ^ 2) := by
  simp only [fsQ, fsA, fsu, fsr, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Fin.succ_inj]
  simp [Fin.ext_iff]
  ring

theorem fsQ_flux (eos : EOS) (s V : Fin 4 → ℝ) (e : E3) :
    ∑ i : Fin 3, e i * fsQ (fsA eos) i.succ s V
      = deriv eos.h (s 0) * (s 1 * e 0 + s 2 * e 1 + s 3 * e 2) / s 0 * V 0 ^ 2
      + 2 * deriv eos.h (s 0) * V 0 * (e 0 * V 1 + e 1 * V 2 + e 2 * V 3)
      + eos.h (s 0) * (s 1 * e 0 + s 2 * e 1 + s 3 * e 2) * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2
        - (s 1 * V 1 + s 2 * V 2 + s 3 * V 3) ^ 2 / fsGam s ^ 2) := by
  simp only [fsQ, fsA, fsu, fsr, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Fin.succ_inj]
  simp [Fin.ext_iff]
  ring

theorem fsA_pos (eos : EOS) (s : Fin 4 → ℝ) (hs : s ∈ fsΩ) (V : Fin 4 → ℝ) (hV : V ≠ 0) :
    0 < fsQ (fsA eos) 0 s V := by
  have hn : 0 < s 0 := hs
  have hk := eos.deriv_h_pos hn
  have hkh : s 0 * deriv eos.h (s 0) < eos.h (s 0) := eos.sound_lt_one _ hn
  have hg := fsGam_pos s
  have hg2 := fsGam_sq s
  rw [fsQ_zero]
  set g := fsGam s
  set k := deriv eos.h (s 0)
  set h := eos.h (s 0)
  set n := s 0
  have hid : g * (k * g / n * V 0 ^ 2 + 2 * k * V 0 * ((s 1 * V 1 + s 2 * V 2 + s 3 * V 3) / g)
      + h * g * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2 - (s 1 * V 1 + s 2 * V 2 + s 3 * V 3) ^ 2 / g ^ 2))
      = k / n * (V 0 ^ 2 + ((s 1 * V 0 + n * V 1) ^ 2 + (s 2 * V 0 + n * V 2) ^ 2
          + (s 3 * V 0 + n * V 3) ^ 2))
        + h * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2) - n * k * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2)
        + h * ((s 1 * V 2 - s 2 * V 1) ^ 2 + (s 2 * V 3 - s 3 * V 2) ^ 2
          + (s 3 * V 1 - s 1 * V 3) ^ 2) := by
    field_simp
    rw [hg2]; ring
  have hQ : 0 < V 0 ^ 2 + ((s 1 * V 0 + n * V 1) ^ 2 + (s 2 * V 0 + n * V 2) ^ 2
          + (s 3 * V 0 + n * V 3) ^ 2) := by
    by_contra hcon
    push Not at hcon
    have h0 : V 0 = 0 := by
      have : V 0 ^ 2 ≤ 0 := by
        linarith [sq_nonneg (s 1 * V 0 + n * V 1),
        sq_nonneg (s 2 * V 0 + n * V 2), sq_nonneg (s 3 * V 0 + n * V 3)]
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm this (sq_nonneg _))
    simp only [h0, mul_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hcon
    have hz : ∀ x : ℝ, (n * x) ^ 2 ≤ 0 → x = 0 := by
      intro x hx
      have := (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hx (sq_nonneg _))
      exact (mul_eq_zero.1 this).resolve_left hn.ne'
    have h1 : V 1 = 0 := hz _ (by linarith [sq_nonneg (n * V 2), sq_nonneg (n * V 3)])
    have h2 : V 2 = 0 := hz _ (by linarith [sq_nonneg (n * V 1), sq_nonneg (n * V 3)])
    have h3 : V 3 = 0 := hz _ (by linarith [sq_nonneg (n * V 2), sq_nonneg (n * V 1)])
    refine hV (funext fun i => ?_)
    fin_cases i <;> assumption
  refine (mul_pos_iff_of_pos_left hg).1 ?_
  rw [hid]
  have e1 := mul_pos (div_pos hk hn) hQ
  have hh : 0 < h := eos.h_pos hn
  have e2 : 0 ≤ (h - n * k) * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2) :=
    mul_nonneg (by linarith) (by positivity)
  have e3 : 0 ≤ h * ((s 1 * V 2 - s 2 * V 1) ^ 2 + (s 2 * V 3 - s 3 * V 2) ^ 2
          + (s 3 * V 1 - s 1 * V 3) ^ 2) := by positivity
  linarith

/-- The state vector `(n, U)`. -/
noncomputable def fsst (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) (z : ℝ × E3) : Fin 4 → ℝ :=
  Fin.cons (n z) (fun i => U z i)

theorem fsst_gam (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3) (z : ℝ × E3) :
    fsGam (fsst n U z) = lorentz (U z) := by
  rw [fsGam, lorentz, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem fsst_contDiffOn {eos : EOS} {T : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}
    (sol : IsC1Solution eos T n U) : ContDiffOn ℝ 1 (fsst n U) (slab T) := by
  rw [contDiffOn_pi]
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact sol.contDiffOn_n
  · exact contDiffOn_euclidean.1 sol.contDiffOn_U i

theorem fsst_eq {eos : EOS} {T : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}
    (sol : IsC1Solution eos T n U) (z : ℝ × E3) (hz : z.1 ∈ Ioo 0 T) (a : Fin 4) :
    ∑ μ, ∑ b, fsA eos μ a b (fsst n U z) * pd μ (fun w => fsst n U w b) z = 0 := by
  have hn : 0 < n z := sol.pos z ⟨⟨hz.1.le, hz.2⟩, mem_univ _⟩
  have hP := sol.primitive_particle hz
  have hM := sol.primitive_momentum hz
  have hg := fsGam_pos (fsst n U z)
  have hg2 := fsGam_sq (fsst n U z)
  have e0 : ∀ w, fsst n U w 0 = n w := fun w => rfl
  have e1 : ∀ w (i : Fin 3), fsst n U w i.succ = U w i := fun w i => rfl
  have e1' : fsst n U z 1 = U z 0 := rfl
  have e2' : fsst n U z 2 = U z 1 := rfl
  have e3' : fsst n U z 3 = U z 2 := rfl
  rw [e1', e2', e3'] at hg2
  rw [← fsst_gam n U z] at hP hM
  have hM0 := hM 0
  have hM1 := hM 1
  have hM2 := hM 2
  clear hM
  have hr : fsGam (fsst n U z) * (fsGam (fsst n U z))⁻¹ = 1 := mul_inv_cancel₀ hg.ne'
  have hm : n z * (n z)⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
  refine Fin.cases ?_ (fun i => ?_) a
  · clear hM0 hM1 hM2
    simp only [fsA, fsu, fsr, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, Fin.succ_inj, e0, e1] at hP ⊢
    simp [Fin.ext_iff] at hP ⊢
    generalize fsGam (fsst n U z) = g at *
    simp only [div_eq_mul_inv] at hP ⊢
    linear_combination (deriv eos.h (n z) * (n z)⁻¹) * hP - deriv eos.h (n z) *
      (((U z) 0 * pd 0 (fun w => (U w) 0) z + (U z) 1 * pd 0 (fun w => (U w) 1) z
        + (U z) 2 * pd 0 (fun w => (U w) 2) z) * g⁻¹
        + (pd 1 (fun w => (U w) 0) z + pd 2 (fun w => (U w) 1) z + pd 3 (fun w => (U w) 2) z)) * hm
  · clear hP
    simp only [fsA, fsu, fsr, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
      Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, e0, e1]
      at hM0 hM1 hM2 ⊢
    fin_cases i
    · simp [Fin.ext_iff] at hM0 hM1 hM2 ⊢
      generalize fsGam (fsst n U z) = g at *
      simp only [div_eq_mul_inv, ← inv_pow] at hM0 hM1 hM2 ⊢
      generalize g⁻¹ = r at *
      linear_combination hM0 - U z 0 * r ^ 2 * (U z 0 * hM0 + U z 1 * hM1 + U z 2 * hM2)
        - deriv eos.h (n z) * U z 0 * (g * pd 0 n z + (U z 0 * pd 1 n z + U z 1 * pd 2 n z
          + U z 2 * pd 3 n z)) * r ^ 2 * hg2
        + deriv eos.h (n z) * U z 0 * (-(r * pd 0 n z) + (g * pd 0 n z + (U z 0 * pd 1 n z
          + U z 1 * pd 2 n z + U z 2 * pd 3 n z)) * (1 + g * r)) * hr
    · simp [Fin.ext_iff] at hM0 hM1 hM2 ⊢
      generalize fsGam (fsst n U z) = g at *
      simp only [div_eq_mul_inv, ← inv_pow] at hM0 hM1 hM2 ⊢
      generalize g⁻¹ = r at *
      linear_combination hM1 - U z 1 * r ^ 2 * (U z 0 * hM0 + U z 1 * hM1 + U z 2 * hM2)
        - deriv eos.h (n z) * U z 1 * (g * pd 0 n z + (U z 0 * pd 1 n z + U z 1 * pd 2 n z
          + U z 2 * pd 3 n z)) * r ^ 2 * hg2
        + deriv eos.h (n z) * U z 1 * (-(r * pd 0 n z) + (g * pd 0 n z + (U z 0 * pd 1 n z
          + U z 1 * pd 2 n z + U z 2 * pd 3 n z)) * (1 + g * r)) * hr
    · simp [Fin.ext_iff] at hM0 hM1 hM2 ⊢
      generalize fsGam (fsst n U z) = g at *
      simp only [div_eq_mul_inv, ← inv_pow] at hM0 hM1 hM2 ⊢
      generalize g⁻¹ = r at *
      linear_combination hM2 - U z 2 * r ^ 2 * (U z 0 * hM0 + U z 1 * hM1 + U z 2 * hM2)
        - deriv eos.h (n z) * U z 2 * (g * pd 0 n z + (U z 0 * pd 1 n z + U z 1 * pd 2 n z
          + U z 2 * pd 3 n z)) * r ^ 2 * hg2
        + deriv eos.h (n z) * U z 2 * (-(r * pd 0 n z) + (g * pd 0 n z + (U z 0 * pd 1 n z
          + U z 1 * pd 2 n z + U z 2 * pd 3 n z)) * (1 + g * r)) * hr

theorem fsst_mem {eos : EOS} {T : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}
    (sol : IsC1Solution eos T n U) : ∀ z ∈ slab T, fsst n U z ∈ fsΩ := fun z hz => sol.pos z hz

theorem fsst_inj {n₁ n₂ : ℝ × E3 → ℝ} {U₁ U₂ : ℝ × E3 → E3} {z : ℝ × E3} :
    fsst n₁ U₁ z = fsst n₂ U₂ z ↔ n₁ z = n₂ z ∧ U₁ z = U₂ z := by
  constructor
  · intro h
    refine ⟨congrFun h 0, ?_⟩
    ext i
    exact congrFun h i.succ
  · rintro ⟨h1, h2⟩
    simp only [fsst, h1, h2]

theorem finite_speed_flux {eos : EOS} {nb : ℝ} (hnb : 0 < nb) (V : Fin 4 → ℝ) (e : E3) (he : ‖e‖ ≤ 1) :
    ∑ i : Fin 3, e i * fsQ (fsA eos) i.succ (Fin.cons nb 0) V
      ≤ eos.cs nb * fsQ (fsA eos) 0 (Fin.cons nb 0) V := by
  have hk := eos.deriv_h_pos hnb
  have hh := eos.h_pos hnb
  have hσ := eos.cs_pos hnb
  have hσ2 : eos.cs nb ^ 2 * eos.h nb = nb * deriv eos.h nb := by
    rw [eos.cs_sq hnb, EOS.cs2]; field_simp
  have he2 : e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2 ≤ 1 := by
    have h1 := EuclideanSpace.norm_sq_eq e
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
    rw [← h1]
    exact pow_le_one₀ (norm_nonneg _) he
  have s0 : (Fin.cons nb 0 : Fin 4 → ℝ) 0 = nb := rfl
  have s1 : (Fin.cons nb 0 : Fin 4 → ℝ) 1 = 0 := rfl
  have s2 : (Fin.cons nb 0 : Fin 4 → ℝ) 2 = 0 := rfl
  have s3 : (Fin.cons nb 0 : Fin 4 → ℝ) 3 = 0 := rfl
  have hg : fsGam (Fin.cons nb 0) = 1 := by simp [fsGam, s1, s2, s3]
  rw [fsQ_flux, fsQ_zero, hg, s0, s1, s2, s3]
  set k := deriv eos.h nb
  set h := eos.h nb
  set σ := eos.cs nb
  have hhe : h = nb * k / σ ^ 2 := by field_simp; linarith
  rw [hhe, ← sub_nonneg]
  have hid : σ * (k * 1 / nb * V 0 ^ 2 + 2 * k * V 0 * ((0 * V 1 + 0 * V 2 + 0 * V 3) / 1)
      + nb * k / σ ^ 2 * 1 * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2
        - (0 * V 1 + 0 * V 2 + 0 * V 3) ^ 2 / 1 ^ 2))
      - (k * (0 * e 0 + 0 * e 1 + 0 * e 2) / nb * V 0 ^ 2
      + 2 * k * V 0 * (e 0 * V 1 + e 1 * V 2 + e 2 * V 3)
      + nb * k / σ ^ 2 * (0 * e 0 + 0 * e 1 + 0 * e 2) * (V 1 ^ 2 + V 2 ^ 2 + V 3 ^ 2
        - (0 * V 1 + 0 * V 2 + 0 * V 3) ^ 2 / 1 ^ 2))
      = k / (nb * σ) * ((σ * V 0 * e 0 - nb * V 1) ^ 2 + (σ * V 0 * e 1 - nb * V 2) ^ 2
        + (σ * V 0 * e 2 - nb * V 3) ^ 2 + (σ * V 0) ^ 2 * (1 - (e 0 ^ 2 + e 1 ^ 2 + e 2 ^ 2))) := by
    field_simp
    ring
  rw [hid]
  have := mul_nonneg (sq_nonneg (σ * V 0)) (sub_nonneg.2 he2)
  positivity

/-- A `C¹` solution whose data are the constant state outside the unit ball is the constant state
outside the ball of radius `1 + c̄_s t`. -/
theorem finite_speed {eos : EOS} {T nb : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3} (hnb : 0 < nb)
    (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x))) :
    ∀ t ∈ Ico 0 T, ∀ x : E3, 1 + eos.cs nb * t ≤ ‖x‖ → n (t, x) = nb ∧ U (t, x) = 0 := by
  intro t ht x hx
  have key := fs_symhyp (eos.cs_pos hnb) (fsA_contDiffOn eos) (fsA_symm eos) (fsA_pos eos)
    (s₂ := fun _ => Fin.cons nb 0) (fsst_contDiffOn sol) contDiffOn_const (fsst_mem sol)
    (fun z _ => hnb) (fsst_eq sol) (fun z _ a => by simp [pd]) (fun z _ e he V =>
      finite_speed_flux hnb V e he) ht x (fun y hy => by
        have h1 : 1 ≤ ‖y‖ := by
          have := norm_sub_norm_le x (x - y)
          rw [sub_sub_cancel, norm_sub_rev] at this
          linarith
        exact (fsst_inj (n₂ := fun _ => nb) (U₂ := fun _ => 0)).2 (hdata y h1))
    t ⟨ht.1, le_rfl⟩ x (by simp)
  exact (fsst_inj (n₂ := fun _ => nb) (U₂ := fun _ => 0)).1 key

end RelEuler
