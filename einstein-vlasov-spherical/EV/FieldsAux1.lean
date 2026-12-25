/- Auxiliary analysis for EV.Fields: parametric integrals over `[0,1]` and reflection extension in time. -/
import EV.Moments

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-! ### Integrals over `[0,1]` depending on a parameter -/
section param
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]

theorem fld_tube {Y : Type*} [TopologicalSpace Y] {G : Y × ℝ → F} {O : Set (Y × ℝ)} (hO : IsOpen O)
    (hG : ContinuousOn G O) {q₀ : Y} (hq : ∀ s ∈ Icc (0:ℝ) 1, (q₀, s) ∈ O) :
    ∃ V : Set Y, IsOpen V ∧ q₀ ∈ V ∧ ∃ C : ℝ, ∀ q ∈ V, ∀ s ∈ Icc (0:ℝ) 1, (q, s) ∈ O ∧ ‖G (q, s)‖ ≤ C := by
  have hc : ContinuousOn (fun s : ℝ => G (q₀, s)) (Icc 0 1) :=
    hG.comp (by fun_prop) (fun s hs => hq s hs)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hO' : IsOpen (O ∩ (fun p => ‖G p‖) ⁻¹' Iio (C + 1)) := hG.norm.isOpen_inter_preimage hO isOpen_Iio
  have hsub : ({q₀} : Set Y) ×ˢ Icc (0:ℝ) 1 ⊆ O ∩ (fun p => ‖G p‖) ⁻¹' Iio (C + 1) := by
    rintro ⟨q, s⟩ ⟨h1, h2⟩
    have h1 : q = q₀ := h1
    subst h1
    have := hC s h2
    exact ⟨hq s h2, by simp only [mem_preimage, mem_Iio]; linarith⟩
  obtain ⟨V, W, hV, -, hqV, hW, hVW⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hO' hsub
  refine ⟨V, hV, hqV rfl, C + 1, fun q hqV s hs => ?_⟩
  have := hVW (mk_mem_prod hqV (hW hs))
  exact ⟨this.1, le_of_lt this.2⟩

variable [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem fld_aesm {Y : Type*} [TopologicalSpace Y] {G : Y × ℝ → F} {O : Set (Y × ℝ)}
    (hG : ContinuousOn G O) {q : Y} (hq : ∀ s ∈ Icc (0:ℝ) 1, (q, s) ∈ O) :
    ContinuousOn (fun s : ℝ => G (q, s)) (Icc 0 1) :=
  hG.comp (by fun_prop) (fun s hs => hq s hs)

omit [NormedSpace ℝ F] in
theorem fld_aesm' {G : ℝ → F} (hG : ContinuousOn G (Icc 0 1)) :
    AEStronglyMeasurable G (volume.restrict (uIoc (0:ℝ) 1)) := by
  rw [uIoc_of_le zero_le_one]
  exact (hG.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

theorem fld_continuousAt_iint {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {G : Y × ℝ → F} {O : Set (Y × ℝ)} (hO : IsOpen O)
    (hG : ContinuousOn G O) {q₀ : Y} (hq : ∀ s ∈ Icc (0:ℝ) 1, (q₀, s) ∈ O) :
    ContinuousAt (fun q => ∫ s in (0:ℝ)..1, G (q, s)) q₀ := by
  obtain ⟨V, hV, hqV, C, hC⟩ := fld_tube hO hG hq
  apply intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => C)
  · filter_upwards [hV.mem_nhds hqV] with q hq
    exact fld_aesm' (fld_aesm hG fun s hs => (hC q hq s hs).1)
  · filter_upwards [hV.mem_nhds hqV] with q hq
    refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact (hC q hq s (Ioc_subset_Icc_self hs)).2
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact (hG.continuousAt (hO.mem_nhds (hq s (Ioc_subset_Icc_self hs)))).comp
      (f := fun q => (q, s)) (by fun_prop)

theorem fld_hasFDerivAt_iint {G : X × ℝ → F} {G' : X × ℝ → X →L[ℝ] F} {O : Set (X × ℝ)} (hO : IsOpen O)
    (hG : ContinuousOn G O) (hG' : ContinuousOn G' O)
    (hd : ∀ p ∈ O, HasFDerivAt (fun q => G (q, p.2)) (G' p) p.1)
    {q₀ : X} (hq : ∀ s ∈ Icc (0:ℝ) 1, (q₀, s) ∈ O) :
    HasFDerivAt (fun q => ∫ s in (0:ℝ)..1, G (q, s)) (∫ s in (0:ℝ)..1, G' (q₀, s)) q₀ := by
  obtain ⟨V, hV, hqV, C, hC⟩ := fld_tube hO hG' hq
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F' := fun q s => G' (q, s)) (hV.mem_nhds hqV)
  · filter_upwards [hV.mem_nhds hqV] with q hq
    exact fld_aesm' (fld_aesm hG fun s hs => (hC q hq s hs).1)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact fld_aesm hG hq
  · exact fld_aesm' (fld_aesm hG' hq)
  · refine Eventually.of_forall fun s hs q hqV => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact (hC q hqV s (Ioc_subset_Icc_self hs)).2
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun s hs q hqV => ?_
    rw [uIoc_of_le zero_le_one] at hs
    exact hd (q, s) (hC q hqV s (Ioc_subset_Icc_self hs)).1

theorem fld_contDiffOn_of_hasFDerivAt {U : Set X} (hU : IsOpen U) {f : X → F} {f' : X → X →L[ℝ] F}
    (hd : ∀ x ∈ U, HasFDerivAt f (f' x) x) (hc : ContinuousOn f' U) : ContDiffOn ℝ 1 f U := by
  have := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) (f := f) hU.uniqueDiffOn).2
    ⟨by simp, f', contDiffOn_zero.2 hc, fun x hx => (hd x hx).hasFDerivWithinAt⟩
  simpa using this

/-- partial derivative in the first variable -/
theorem fld_partial {G : X × ℝ → F} {O : Set (X × ℝ)} (hO : IsOpen O) (hG : ContDiffOn ℝ 1 G O) :
    ContinuousOn (fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ X ℝ)) O ∧
    ∀ p ∈ O, HasFDerivAt (fun q => G (q, p.2))
      ((fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ X ℝ)) p.1 := by
  constructor
  · have := hG.continuousOn_fderiv_of_isOpen hO le_rfl
    exact this.clm_comp continuousOn_const
  · intro p hp
    have h1 : HasFDerivAt G (fderiv ℝ G p) (p.1, p.2) :=
      ((hG.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hp)).hasFDerivAt
    exact h1.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)

theorem fld_contDiffAt_iint {G : X × ℝ → F} {O : Set (X × ℝ)} (hO : IsOpen O)
    (hG : ContDiffOn ℝ 1 G O) {q₀ : X} (hq : ∀ s ∈ Icc (0:ℝ) 1, (q₀, s) ∈ O) :
    ContDiffAt ℝ 1 (fun q => ∫ s in (0:ℝ)..1, G (q, s)) q₀ := by
  obtain ⟨hc, hd⟩ := fld_partial hO hG
  obtain ⟨V, hV, hqV, C, hC⟩ := fld_tube hO hc hq
  refine (fld_contDiffOn_of_hasFDerivAt hV (f' := fun q => ∫ s in (0:ℝ)..1,
    (fderiv ℝ G (q, s)).comp (ContinuousLinearMap.inl ℝ X ℝ)) ?_ ?_).contDiffAt (hV.mem_nhds hqV)
  · intro q hq
    exact fld_hasFDerivAt_iint hO hG.continuousOn hc hd (fun s hs => (hC q hq s hs).1)
  · intro q hq
    exact (fld_continuousAt_iint hO hc (fun s hs => (hC q hq s hs).1)).continuousWithinAt

/-! ### Gluing and reflection -/

theorem fld_glue {f : X → F} {Dp Dn : X → X →L[ℝ] F} {V P N : Set X} (hV : IsOpen V)
    (hP : IsClosed P) (hN : IsClosed N) (hPN : P ∪ N = univ)
    (hp : ∀ q ∈ V ∩ P, HasFDerivWithinAt f (Dp q) P q) (hn : ∀ q ∈ V ∩ N, HasFDerivWithinAt f (Dn q) N q)
    (cp : ContinuousOn Dp (V ∩ P)) (cn : ContinuousOn Dn (V ∩ N))
    (he : ∀ q ∈ V, q ∈ P → q ∈ N → Dp q = Dn q) : ContDiffOn ℝ 1 f V := by
  classical
  set D : X → X →L[ℝ] F := fun q => if q ∈ P then Dp q else Dn q with hD
  have hDp : ∀ q ∈ P, D q = Dp q := fun q hq => by simp [hD, hq]
  have hDn : ∀ q ∈ V, q ∈ N → D q = Dn q := fun q hq hqN => by
    by_cases h : q ∈ P
    · simp [hD, h, he q hq h hqN]
    · simp [hD, h]
  refine fld_contDiffOn_of_hasFDerivAt hV (f' := D) ?_ ?_
  · intro q hq
    rw [← hasFDerivWithinAt_univ, ← hPN]
    refine HasFDerivWithinAt.union ?_ ?_
    · by_cases h : q ∈ P
      · rw [hDp q h]; exact hp q ⟨hq, h⟩
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hP.closure_eq])
    · by_cases h : q ∈ N
      · rw [hDn q hq h]; exact hn q ⟨hq, h⟩
      · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hN.closure_eq])
  · intro q hq
    have hVu : V = (V ∩ P) ∪ (V ∩ N) := by rw [← inter_union_distrib_left, hPN, inter_univ]
    rw [hVu]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases h : q ∈ P
      · exact (cp q ⟨hq, h⟩).congr (fun y hy => hDp y hy.2) (hDp q h)
      · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
        have := closure_mono inter_subset_right hc
        rwa [hP.closure_eq] at this
    · by_cases h : q ∈ N
      · exact (cn q ⟨hq, h⟩).congr (fun y hy => hDn y hy.1 hy.2) (hDn q hq h)
      · refine continuousWithinAt_of_notMem_closure fun hc => h ?_
        have := closure_mono inter_subset_right hc
        rwa [hN.closure_eq] at this

/-- reflection extension to negative times -/
def refl {Z : Type*} (G : ℝ × Z → F) (q : ℝ × Z) : F :=
  if 0 ≤ q.1 then G q else (2:ℝ) • G (0, q.2) - G (-q.1, q.2)

theorem refl_contDiffOn {G : ℝ × X → F} {T : ℝ} (hT : 0 < T)
    (hG : ContDiffOn ℝ 1 G (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ 1 (refl G) (Ioo (-T) T ×ˢ univ) := by
  set S : Set (ℝ × X) := Ico 0 T ×ˢ univ with hS
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  set D := fderivWithin ℝ G S with hDdef
  have hDc : ContinuousOn D S := hG.continuousOn_fderivWithin hSu le_rfl
  have hDd : ∀ q ∈ S, HasFDerivWithinAt G (D q) S q := fun q hq =>
    ((hG.differentiableOn one_ne_zero) q hq).hasFDerivWithinAt
  let L0 : ℝ × X →L[ℝ] ℝ × X := (0 : ℝ × X →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ X)
  let L1 : ℝ × X →L[ℝ] ℝ × X := (-ContinuousLinearMap.fst ℝ ℝ X).prod (ContinuousLinearMap.snd ℝ ℝ X)
  have hL0 : ∀ q, L0 q = (0, q.2) := fun q => by simp [L0]
  have hL1 : ∀ q, L1 q = (-q.1, q.2) := fun q => by simp [L1]
  have hV : IsOpen (Ioo (-T) T ×ˢ (univ : Set X)) := isOpen_Ioo.prod isOpen_univ
  have m0 : ∀ q, L0 q ∈ S := fun q => by rw [hL0]; exact ⟨⟨le_rfl, hT⟩, mem_univ _⟩
  have m1 : ∀ q ∈ (Ioo (-T) T ×ˢ (univ : Set X)) ∩ {q | q.1 ≤ 0}, L1 q ∈ S := fun q hq => by
    rw [hL1]
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hq
    have h3 : q.1 ≤ 0 := h3
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, mem_univ _⟩
  refine fld_glue (P := {q : ℝ × X | 0 ≤ q.1}) (N := {q : ℝ × X | q.1 ≤ 0}) (Dp := D)
    (Dn := fun q => (2:ℝ) • (D (L0 q)).comp L0 - (D (L1 q)).comp L1) hV
    (isClosed_le continuous_const continuous_fst) (isClosed_le continuous_fst continuous_const)
    ?_ ?_ ?_ ?_ ?_ ?_
  · ext q; simpa using le_total 0 q.1
  · intro q hq
    have hqS : q ∈ S := ⟨⟨hq.2, hq.1.1.2⟩, mem_univ _⟩
    have h1 : S ∈ 𝓝[{q : ℝ × X | 0 ≤ q.1}] q := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hq.1)] with y h1 h2
      exact ⟨⟨h1, h2.1.2⟩, mem_univ _⟩
    refine ((hDd q hqS).mono_of_mem_nhdsWithin h1).congr (fun y hy => ?_) ?_
    · simp only [mem_ofPred_eq] at hy; simp [refl, hy]
    · have := hq.2; simp only [mem_ofPred_eq] at this; simp [refl, this]
  · intro q hq
    have h1 : (Ioo (-T) T ×ˢ (univ : Set X)) ∩ {q | q.1 ≤ 0} ∈ 𝓝[{q : ℝ × X | q.1 ≤ 0}] q :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hq.1)) self_mem_nhdsWithin
    have h2 := (hDd _ (m0 q)).comp q (L0.hasFDerivAt.hasFDerivWithinAt
      (s := (Ioo (-T) T ×ˢ (univ : Set X)) ∩ {q | q.1 ≤ 0})) (fun y _ => m0 y)
    have h3 := (hDd _ (m1 q hq)).comp q (L1.hasFDerivAt.hasFDerivWithinAt
      (s := (Ioo (-T) T ×ˢ (univ : Set X)) ∩ {q | q.1 ≤ 0})) (fun y hy => m1 y hy)
    have key : ∀ y : ℝ × X, y.1 ≤ 0 → refl G y = (2:ℝ) • G (L0 y) - G (L1 y) := fun y hy => by
      rw [hL0, hL1]
      rcases hy.eq_or_lt with h | h
      · obtain ⟨a, b⟩ := y
        simp only at h; subst h
        simp [refl, two_smul]
      · simp [refl, not_le.2 h]
    refine (((h2.const_smul (2:ℝ)).sub h3).mono_of_mem_nhdsWithin h1).congr (fun y hy => ?_) ?_
    · exact key y hy
    · exact key q hq.2
  · exact hDc.mono fun q hq => ⟨⟨hq.2, hq.1.1.2⟩, mem_univ _⟩
  · refine ContinuousOn.sub (ContinuousOn.fun_const_smul ?_ _) ?_
    · exact (hDc.comp L0.continuous.continuousOn (fun q _ => m0 q)).clm_comp continuousOn_const
    · exact (hDc.comp L1.continuous.continuousOn (fun q hq => m1 q hq)).clm_comp continuousOn_const
  · intro q hq h1 h2
    obtain ⟨a, b⟩ := q
    have : a = 0 := le_antisymm h2 h1
    subst this
    have e0 : L0 (0, b) = (0, b) := by simp [hL0]
    have e1 : L1 (0, b) = (0, b) := by simp [hL1]
    simp only [e0, e1]
    refine ContinuousLinearMap.ext fun y => ?_
    have : L0 y + L0 y - L1 y = y := by rw [hL0, hL1]; ext <;> simp
    change D (0, b) y = (2:ℝ) • D (0, b) (L0 y) - D (0, b) (L1 y)
    rw [two_smul, ← map_add, ← map_sub, this]

end param

end EV
