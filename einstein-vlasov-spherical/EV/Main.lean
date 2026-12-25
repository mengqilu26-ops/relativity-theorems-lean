/-
The Rein–Rendall theorem (1992, erratum 1996) for the spherically symmetric
Einstein–Vlasov system.
-/
import EV.Continue
import EV.SmallData
import EV.Geodesic

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-- bounds for initial data -/
theorem IsInitialData.bounds {g : E3 → E3 → ℝ} (h : IsInitialData g) :
    ∃ F R P δ G : ℝ, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P ∧ 0 < δ ∧ 0 ≤ G ∧ Slice F R P g ∧
      (∀ x, δ ≤ DD g x) ∧ ∀ z, ‖fderiv ℝ (unc g) z‖ ≤ G := by
  obtain ⟨F, hF⟩ := h.compact.exists_bound_of_continuous h.contDiff.continuous
  obtain ⟨G, hG⟩ := (h.compact.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (h.contDiff.continuous_fderiv one_ne_zero)
  obtain ⟨R, hR⟩ := h.compact.isCompact.isBounded.subset_closedBall (0 : E3 × E3)
  have hS : Slice (max F 0) (max R 0) (max R 0) g := by
    refine ⟨h.contDiff.continuous, h.nonneg, fun x v => ?_, h.symm, fun x v hxv => ?_⟩
    · exact (le_abs_self _).trans ((hF (x, v)).trans (le_max_left _ _))
    · have := hR (subset_tsupport _ (show (x, v) ∈ Function.support _ from hxv))
      rw [mem_closedBall_zero_iff, Prod.norm_def] at this
      exact ⟨(le_max_left _ _).trans (this.trans (le_max_left _ _)),
        (le_max_right _ _).trans (this.trans (le_max_left _ _))⟩
  have hD : ∀ x, 0 < DD g x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [DD]
    · have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
      have h1 := h.noTrapped _ hr
      rw [hS.massIn_eq _ hr, ← radial_eq (mm g) hS.mm_symm x] at h1
      have h2 : 2 * ‖x‖ ^ 2 * mm g x * ‖x‖ < 1 * ‖x‖ := by nlinarith
      have := lt_of_mul_lt_mul_right h2 hr.le
      simp only [DD]; linarith
  obtain ⟨δ, hδ, hδ'⟩ := hS.exists_le_DD hD
  exact ⟨_, _, _, δ, max G 0, le_max_right _ _, le_max_right _ _, le_max_right _ _, hδ,
    le_max_right _ _, hS, hδ', fun z => (hG z).trans (le_max_left _ _)⟩

/-- **Local existence**. -/
theorem local_existence (g : E3 → E3 → ℝ) (h : IsInitialData g) :
    ∃ T > 0, ∃ f lam mu, IsSolution (Ico 0 T) f lam mu ∧ f 0 = g := by
  obtain ⟨F, R, P, δ, G, hF, hR, hP, hδ, hG, hS, hD, hb⟩ := h.bounds
  obtain ⟨T, hT, H⟩ := red_local F R P δ G hF hR hP hδ hG
  obtain ⟨f, hf, h0⟩ := H g hS h.contDiff hD hb
  exact ⟨T, hT, f, _, _, hf.isSolution (timeInt_Ico hT), h0⟩

/-- **Uniqueness**: two solutions with the same initial distribution function coincide on the
common part of their intervals of existence. -/
theorem uniqueness {I I' : Set ℝ} (hI : TimeInt I) (hI' : TimeInt I')
    {f f' lam mu lam' mu'} (h : IsSolution I f lam mu) (h' : IsSolution I' f' lam' mu')
    (h0 : f 0 = f' 0) : ∀ t ∈ I ∩ I', f t = f' t ∧
      ∀ r, 0 ≤ r → lam t r = lam' t r ∧ mu t r = mu' t r := by
  intro t ht
  obtain ⟨r1, e1⟩ := h.isRed hI
  obtain ⟨r2, e2⟩ := h'.isRed hI'
  have := red_unique hI hI' r1 r2 h0 t ht
  refine ⟨this, fun r hr => ?_⟩
  rw [(e1 t ht.1 r hr).1, (e1 t ht.1 r hr).2, (e2 t ht.2 r hr).1, (e2 t ht.2 r hr).2, this]
  exact ⟨rfl, rfl⟩

/-- **Continuation criterion**: a solution on `[0,T)`, `T < ∞`, whose momentum support stays
bounded extends beyond `T`. -/
theorem continuation {T : ℝ} (hT : 0 < T) {f lam mu} (h : IsSolution (Ico 0 T) f lam mu)
    (P : ℝ) (hP : ∀ t ∈ Ico 0 T, ∀ x v, f t x v ≠ 0 → ‖v‖ ≤ P) :
    ∃ T' > T, ∃ f' lam' mu', IsSolution (Ico 0 T') f' lam' mu' ∧
      ∀ t ∈ Ico 0 T, f' t = f t ∧ ∀ r, 0 ≤ r → lam' t r = lam t r ∧ mu' t r = mu t r := by
  obtain ⟨r1, e1⟩ := h.isRed (timeInt_Ico hT)
  obtain ⟨T', hT', f', hf', hff⟩ := red_extend hT r1 P hP
  refine ⟨T', hT', f', _, _, hf'.isSolution (timeInt_Ico (hT.trans hT')), fun t ht => ?_⟩
  refine ⟨hff t ht, fun r hr => ?_⟩
  rw [(e1 t ht r hr).1, (e1 t ht r hr).2, hff t ht]
  exact ⟨rfl, rfl⟩

/-- reduced solutions exist up to the first time where the momentum support becomes unbounded -/
theorem red_maximal (g : E3 → E3 → ℝ) (h : IsInitialData g) :
    (∃ f, IsRed (Ici 0) f ∧ f 0 = g) ∨
    ∃ T > 0, ∃ f, IsRed (Ico 0 T) f ∧ f 0 = g ∧
      ∀ P, ∃ t ∈ Ico 0 T, ∃ x v, f t x v ≠ 0 ∧ P < ‖v‖ := by
  classical
  obtain ⟨F, R, P, δ, G, hF, hR, hP, hδ, hG, hS, hD, hb⟩ := h.bounds
  obtain ⟨T1, hT1, H⟩ := red_local F R P δ G hF hR hP hδ hG
  obtain ⟨f1, hf1, h01⟩ := H g hS h.contDiff hD hb
  let S : Set ℝ := {T | 0 < T ∧ ∃ f, IsRed (Ico 0 T) f ∧ f 0 = g}
  have hS1 : T1 ∈ S := ⟨hT1, f1, hf1, h01⟩
  have down : ∀ T ∈ S, ∀ T', 0 < T' → T' ≤ T → T' ∈ S := fun T hT T' h0 hle =>
    ⟨h0, hT.2.choose, hT.2.choose_spec.1.mono (timeInt_Ico h0) (Ico_subset_Ico_right hle),
      hT.2.choose_spec.2⟩
  by_cases hB : BddAbove S
  · right
    have hpos : 0 < sSup S := hT1.trans_le (le_csSup hB hS1)
    obtain ⟨f, hf, hf0⟩ := red_union (g0 := g) hpos (fun T h0 hT => by
      obtain ⟨T', hT', hlt⟩ := exists_lt_of_lt_csSup ⟨T1, hS1⟩ hT
      exact (down T' hT' T h0 hlt.le).2)
    refine ⟨_, hpos, f, hf, hf0, fun P => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨T', hT', f', hf', hff⟩ := red_extend hpos hf P hcon
    have : T' ∈ S := ⟨hpos.trans hT', f', hf', by rw [hff 0 ⟨le_rfl, hpos⟩, hf0]⟩
    exact absurd (le_csSup hB this) (not_le.2 hT')
  · left
    refine red_union_top (fun T h0 => ?_)
    rw [not_bddAbove_iff] at hB
    obtain ⟨T', hT', hlt⟩ := hB T
    exact (down T' hT' T h0 hlt.le).2

/-- **Maximal solution**: either the solution is global, or it lives on a finite interval `[0,T)`
on which the momentum support is unbounded. -/
theorem maximal_solution (g : E3 → E3 → ℝ) (h : IsInitialData g) :
    (∃ f lam mu, IsSolution (Ici 0) f lam mu ∧ f 0 = g) ∨
    ∃ T > 0, ∃ f lam mu, IsSolution (Ico 0 T) f lam mu ∧ f 0 = g ∧
      ∀ P, ∃ t ∈ Ico 0 T, ∃ x v, f t x v ≠ 0 ∧ P < ‖v‖ := by
  rcases red_maximal g h with ⟨f, hf, h0⟩ | ⟨T, hT, f, hf, h0, hP⟩
  · exact Or.inl ⟨f, _, _, hf.isSolution timeInt_Ici, h0⟩
  · exact Or.inr ⟨T, hT, f, _, _, hf.isSolution (timeInt_Ico hT), h0, hP⟩

/-- **Small data**: for fixed bounds `R, P` on the support there is `ε > 0` such that initial data
with `0 ≤ g ≤ ε` launch a global solution; the matter disperses, `ρ, p ≤ C (1+t)⁻³` with `C`
depending only on `R, P`, the momentum support stays bounded, and the spacetime is future geodesically complete. -/
theorem small_data_global (R P : ℝ) : ∃ ε > 0, ∃ C, ∀ g : E3 → E3 → ℝ, IsInitialData g →
    (∀ x v, g x v ≠ 0 → ‖x‖ ≤ R ∧ ‖v‖ ≤ P) → (∀ x v, g x v ≤ ε) →
    ∃ f lam mu, IsSolution (Ici 0) f lam mu ∧ f 0 = g ∧
      (∀ t, 0 ≤ t → ∀ x, rho (f t) x ≤ C / (1 + t) ^ 3 ∧ prs (f t) x ≤ C / (1 + t) ^ 3) ∧
      (∀ t, 0 ≤ t → ∀ x v, f t x v ≠ 0 → ‖x‖ ≤ R + t ∧ ‖v‖ ≤ P + 1) ∧
      FutureGeodesicallyComplete lam mu := by
  obtain ⟨ε0, hε0, C, hC, H⟩ := small_data (max R 0) (max P 0) (le_max_right _ _) (le_max_right _ _)
  refine ⟨ε0, hε0, C * ε0, fun g hg hsupp hle => ?_⟩
  have key : ∀ (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ), TimeInt I → IsRed I f → f 0 = g → ∀ t ∈ I,
      (∀ x v, f t x v ≠ 0 → ‖x‖ ≤ max R 0 + t ∧ ‖v‖ ≤ max P 0 + 1) ∧
      (∀ x, rho (f t) x ≤ C * ε0 / (1 + t) ^ 3) ∧ ∀ x, 1 / 2 ≤ DD (f t) x := by
    intro I f hI hf h0
    refine H I f hI hf (fun x v hxv => ?_) ε0 hε0.le le_rfl (fun x v => by rw [h0]; exact hle x v)
    rw [h0] at hxv
    exact ⟨(hsupp x v hxv).1.trans (le_max_left _ _), (hsupp x v hxv).2.trans (le_max_left _ _)⟩
  rcases red_maximal g hg with ⟨f, hf, h0⟩ | ⟨T, hT, f, hf, h0, hP⟩
  · have K := key _ f timeInt_Ici hf h0
    refine ⟨f, _, _, hf.isSolution timeInt_Ici, h0, fun t ht x => ?_, fun t ht x v hxv => ?_,
      geodesic_complete hf (max R 0) (C * ε0) (fun t ht x v hxv => ((K t ht).1 x v hxv).1)
        (fun t ht => (K t ht).2.1) (fun t ht => (K t ht).2.2)⟩
    · obtain ⟨-, F, R', P', -, -, -, hS⟩ := hf.toFam.slice timeInt_Ici ht
      exact ⟨(K t ht).2.1 x, (hS.prs_le_rho x).trans ((K t ht).2.1 x)⟩
    · -- nonzero data force `R, P ≥ 0`
      obtain ⟨c, hc, -, -, hc2⟩ := red_char timeInt_Ici hf ht (x, v)
      have h1 := hc2 0 ⟨le_rfl, ht⟩
      have h2 : g (c 0).1 (c 0).2 ≠ 0 := by rw [← h0, ← h1.1]; exact hxv
      have h3 := hsupp _ _ h2
      have h4 := (K t ht).1 x v hxv
      rwa [max_eq_left ((norm_nonneg _).trans h3.1), max_eq_left ((norm_nonneg _).trans h3.2)] at h4
  · exfalso
    obtain ⟨t, ht, x, v, hxv, hv⟩ := hP (max P 0 + 1)
    exact absurd ((key _ f (timeInt_Ico hT) hf h0 t ht).1 x v hxv).2 (not_le.2 hv)

end EV
