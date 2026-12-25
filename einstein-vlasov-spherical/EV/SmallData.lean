/- Small data: dispersion estimate and bootstrap. -/
import EV.RedLocal
import EV.Trick
import EV.SmallDataAux4

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-- continuity argument: an estimate that improves itself holds on the whole interval -/
theorem sd_bootstrap {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f) {R η : ℝ}
    (hη : 0 < η) (hsp : ∀ t ∈ I, ∀ x, R + t < ‖x‖ → rho (f t) x = 0)
    (h0 : ∀ x, rho (f 0) x < η)
    (hstep : ∀ t ∈ I, (∀ s ∈ Icc 0 t, ∀ x, rho (f s) x ≤ η / (1 + s) ^ 3) →
      ∀ x, rho (f t) x < η / (1 + t) ^ 3) {T : ℝ} (hT : T ∈ I) :
    ∀ s ∈ Icc 0 T, ∀ x, rho (f s) x ≤ η / (1 + s) ^ 3 := by
  have hT0 := hI.nonneg T hT
  -- continuous extension in time
  set ψ : ℝ × E3 → ℝ := fun q => rho (f (clamp T q.1)) q.2 - η / (1 + clamp T q.1) ^ 3 with hψ
  have hcl : Continuous (clamp T) := by unfold clamp; fun_prop
  have hpos : ∀ s, 0 < (1 + clamp T s) ^ 3 := fun s => by
    have := (clamp_mem hT0 s).1; positivity
  have hψc : Continuous ψ := by
    refine Continuous.sub ?_ (continuous_const.div (by fun_prop) (fun q => (hpos _).ne'))
    exact (Fam.rho_c1 hI h.toFam).continuousOn.comp_continuous
      (f := fun q : ℝ × E3 => (clamp T q.1, q.2)) (by fun_prop)
      (fun q => ⟨hI.icc T hT (clamp_mem hT0 _), mem_univ _⟩)
  have hψe : ∀ s ∈ Icc 0 T, ∀ x, ψ (s, x) = rho (f s) x - η / (1 + s) ^ 3 := fun s hs x => by
    simp only [hψ, clamp_of_mem hs]
  set S : Set ℝ := {t | ∀ s ∈ Icc 0 t, ∀ x, ψ (s, x) ≤ 0} with hS
  have hsub : Icc 0 T ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have hcS : IsClosed S := by
        rw [← isSeqClosed_iff_isClosed]
        intro u t hu ht s hs x
        have h1 : Tendsto (fun n => ψ (max 0 (min s (u n)), x)) atTop (𝓝 (ψ (max 0 (min s t), x))) := by
          have : Continuous fun τ : ℝ => ψ (max 0 (min s τ), x) := by fun_prop
          exact (this.tendsto t).comp ht
        rw [min_eq_left hs.2, max_eq_right hs.1] at h1
        refine le_of_tendsto h1 ?_
        rcases hs.1.eq_or_lt with hz | hz
        · -- `s = 0`
          refine Eventually.of_forall fun n => ?_
          have e : max 0 (min s (u n)) = 0 := by rw [← hz]; simp
          rw [e, hψe 0 ⟨le_rfl, hT0⟩]
          have := h0 x
          simp only [add_zero, one_pow, div_one]; linarith
        · have h3 : ∀ᶠ n in atTop, 0 < u n := ht.eventually (lt_mem_nhds (hz.trans_le hs.2))
          filter_upwards [h3] with n hn
          exact hu n _ ⟨le_max_left _ _, max_le hn.le (min_le_right _ _)⟩ x
      exact hcS.inter isClosed_Icc
    · intro s hs x
      have : s = 0 := le_antisymm hs.2 hs.1
      rw [this, hψe 0 ⟨le_rfl, hT0⟩]
      have := h0 x
      simp only [add_zero, one_pow, div_one]; linarith
    · rintro t ⟨htS, ht⟩
      have htT : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
      have htI := hI.icc T hT htT
      have hlt : ∀ x, ψ (t, x) < 0 := by
        intro x
        rw [hψe t htT]
        have := hstep t htI (fun s hs y => by
          have h1 := htS s hs y
          rw [hψe s ⟨hs.1, hs.2.trans ht.2.le⟩] at h1; linarith) x
        linarith
      have hK : IsCompact (Metric.closedBall (0 : E3) (R + T)) := isCompact_closedBall _ _
      have h1 : ∀ᶠ s in 𝓝 t, ∀ x ∈ Metric.closedBall (0 : E3) (R + T), ψ (s, x) < 0 := by
        refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
        exact (hψc.tendsto (t, x)).eventually (gt_mem_nhds (hlt x))
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
      filter_upwards [Ioo_mem_nhdsGT (lt_min (by linarith : t < t + δ) ht.2)] with τ hτ s hs x
      rcases le_or_gt s t with hst | hst
      · exact htS s ⟨hs.1, hst⟩ x
      · have hs1 : s < t + δ := hs.2.trans_lt (hτ.2.trans_le (min_le_left _ _))
        have hs2 : s ≤ T := hs.2.trans (hτ.2.le.trans (min_le_right _ _))
        by_cases hx : x ∈ Metric.closedBall (0 : E3) (R + T)
        · exact (hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith) x hx).le
        · have hx' : R + s < ‖x‖ := by
            rw [mem_closedBall_zero_iff, not_le] at hx; linarith
          rw [hψe s ⟨hs.1, hs2⟩, hsp s (hI.icc T hT ⟨hs.1, hs2⟩) x hx', zero_sub]
          have : 0 < 1 + s := by linarith [hs.1]
          have : 0 < η / (1 + s) ^ 3 := by positivity
          linarith
  intro s hs x
  have h1 := hsub (right_mem_Icc.2 hT0) s hs x
  rw [hψe s hs] at h1
  linarith

theorem small_data (R P : ℝ) (hR : 0 ≤ R) (hP : 0 ≤ P) : ∃ ε0 > 0, ∃ C, 0 ≤ C ∧
    ∀ (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ), TimeInt I → IsRed I f →
    (∀ x v, f 0 x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ P) → ∀ ε, 0 ≤ ε → ε ≤ ε0 → (∀ x v, f 0 x v ≤ ε) →
    ∀ t ∈ I, (∀ x v, f t x v ≠ 0 → ‖x‖ ≤ R + t ∧ ‖v‖ ≤ P + 1) ∧
      (∀ x, rho (f t) x ≤ C * ε / (1 + t) ^ 3) ∧ ∀ x, 1 / 2 ≤ DD (f t) x := by
  obtain ⟨η, hη, C, hC, himp⟩ := sd_improve R P hR hP
  obtain ⟨C2, hC2, hrho⟩ := exists_rho_le P
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (C + C2 + 1) := ⟨_, rfl⟩
  have hNp : 0 < N := by rw [hN]; positivity
  refine ⟨η / N, by positivity, C, hC, ?_⟩
  intro I f hI h hsupp ε hε hεη hf0 t ht
  have hεN : ε * N ≤ η := (le_div_iff₀ hNp).1 hεη
  have hCε : C * ε < η := by
    rw [hN] at hεN
    rcases hε.eq_or_lt with hz | hz
    · rw [← hz]; simpa using hη
    · nlinarith [mul_nonneg hC hε, mul_nonneg hC2 hε]
  have hC2ε : C2 * ε < η := by
    rw [hN] at hεN
    rcases hε.eq_or_lt with hz | hz
    · rw [← hz]; simpa using hη
    · nlinarith [mul_nonneg hC hε, mul_nonneg hC2 hε]
  have h0I := hI.zero_mem
  have hsl0 : Slice ε R P (f 0) := by
    obtain ⟨-, _, _, _, -, -, -, hs⟩ := h.toFam.slice hI h0I
    exact ⟨hs.cont, hs.nonneg, hf0, hs.symm, hsupp⟩
  have H : SdHyp R P η I f t := by
    refine ⟨hI, h, hsupp, ht, sd_bootstrap hI h (R := R) hη ?_ ?_ ?_ ht⟩
    · intro s hs x hx
      obtain ⟨F, Pb, hsl⟩ := sd_sliceAt hI h hsupp hs
      exact hsl.rho_supp x hx
    · intro x
      exact (hrho ε R (f 0) hsl0 x).trans_lt hC2ε
    · intro s hs hb x
      have hs0 := hI.nonneg s hs
      have := (himp I f s ⟨hI, h, hsupp, hs, hb⟩ ε hε hf0 s ⟨hs0, le_rfl⟩).2.1 x
      refine this.trans_lt ?_
      have : 0 < 1 + s := by linarith
      gcongr
  exact himp I f t H ε hε hf0 t ⟨hI.nonneg t ht, le_rfl⟩

end EV
