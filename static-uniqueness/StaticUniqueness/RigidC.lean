import StaticUniqueness.Conformal

/-! Topology of exterior domains of `ℝ³` for `Rigid.lean`. -/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem rigid_rank : 1 < Module.rank ℝ E3 := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
  simp

theorem rigid_isPreconnected_exterior {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsPreconnected {x : E3 | ρ < ‖x‖} := by
  have h1 : IsPreconnected (Metric.sphere (0 : E3) 1 ×ˢ Ioi ρ) :=
    (isPreconnected_sphere rigid_rank 0 1).prod isPreconnected_Ioi
  have h2 := h1.image (fun q : E3 × ℝ => q.2 • q.1) (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · intro hx
    have hx' : ρ < ‖x‖ := hx
    have h0 : 0 < ‖x‖ := lt_of_le_of_lt hρ hx'
    refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx'⟩, ?_⟩
    · simp [norm_smul, h0.ne']
    · simp [smul_smul, h0.ne']
  · rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩
    have hq' : ‖q‖ = 1 := by simpa using hq
    have hr' : ρ < r := hr
    have h0 : 0 < r := lt_of_le_of_lt hρ hr'
    simpa [norm_smul, hq', abs_of_pos h0] using hr'

theorem rigid_closure_exterior {ρ : ℝ} (hρ : 0 < ρ) :
    {x : E3 | ρ ≤ ‖x‖} ⊆ closure {x : E3 | ρ < ‖x‖} := by
  have h1 : {x : E3 | ρ < ‖x‖} = (Metric.closedBall (0 : E3) ρ)ᶜ := by
    ext x; simp
  rw [h1, closure_compl, interior_closedBall _ hρ.ne']
  intro x hx
  simpa using hx

theorem rigid_topology {M : Type*} [TopologicalSpace M] {Φ : M → E3} (hc : Continuous Φ)
    (hinj : Function.Injective Φ) {ρ : ℝ} (hρ : 0 < ρ) {I : Set M} (hI : I.Nonempty)
    (hopen : IsOpen (Φ '' I)) (hle : ∀ p, ρ ≤ ‖Φ p‖) (hlt : ∀ p, p ∈ I ↔ ρ < ‖Φ p‖)
    (hcpt : ∀ L : ℝ, IsCompact {p | ‖Φ p‖ ≤ L}) :
    Topology.IsEmbedding Φ ∧ range Φ = {x | ρ ≤ ‖x‖} ∧ IsConnected Iᶜ := by
  have hproper : IsProperMap Φ := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
    obtain ⟨L, hL⟩ := hK.isBounded.exists_norm_le
    exact (hcpt L).of_isClosed_subset (hK.isClosed.preimage hc) fun p hp => hL _ hp
  have hemb : Topology.IsClosedEmbedding Φ :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc hinj hproper.isClosedMap
  have hsub : {x : E3 | ρ < ‖x‖} ⊆ Φ '' I := by
    refine (rigid_isPreconnected_exterior hρ.le).subset_left_of_subset_union hopen
      hemb.isClosed_range.isOpen_compl ?_ ?_ ?_
    · refine disjoint_left.mpr ?_
      rintro _ ⟨p, _, rfl⟩ h
      exact h (mem_range_self p)
    · intro x hx
      by_cases h : x ∈ range Φ
      · obtain ⟨p, rfl⟩ := h
        exact Or.inl ⟨p, (hlt p).mpr hx, rfl⟩
      · exact Or.inr h
    · obtain ⟨p, hp⟩ := hI
      exact ⟨Φ p, (hlt p).mp hp, p, hp, rfl⟩
  have hrange : range Φ = {x | ρ ≤ ‖x‖} := by
    apply Subset.antisymm
    · rintro _ ⟨p, rfl⟩; exact hle p
    · refine (rigid_closure_exterior hρ).trans ?_
      exact closure_minimal (hsub.trans (image_subset_range _ _)) hemb.isClosed_range
  refine ⟨hemb.isEmbedding, hrange, ?_⟩
  have himg : Φ '' Iᶜ = Metric.sphere (0 : E3) ρ := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : ¬ ρ < ‖Φ p‖ := fun h => hp ((hlt p).mpr h)
      simpa using le_antisymm (not_lt.mp h1) (hle p)
    · intro hx
      have hx' : ‖x‖ = ρ := by simpa using hx
      have : x ∈ range Φ := by rw [hrange]; exact hx'.ge
      obtain ⟨p, rfl⟩ := this
      exact ⟨p, fun h => ((hlt p).mp h).ne' hx', rfl⟩
  have hcon : IsConnected (Φ '' Iᶜ) := by
    rw [himg]; exact isConnected_sphere rigid_rank 0 hρ.le
  exact ⟨hcon.nonempty.of_image, hemb.isEmbedding.isInducing.isPreconnected_image.mp
    hcon.isPreconnected⟩

end StaticUniqueness
