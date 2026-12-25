/- The good unknown for the variational equation along characteristics: the terms containing derivatives of j and p form a total derivative and cancel. -/
import EV.Fields
import EV.Equiv
import EV.TrickCore

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

open TrickAux in
theorem trick : ∃ C, 1 ≤ C ∧ ∀ (I : Set ℝ) (f : ℝ → E3 → E3 → ℝ), TimeInt I → IsRed I f →
    ∀ t ∈ I, 0 < t → ∀ Θ S κ : ℝ, 0 ≤ Θ → 0 ≤ S → 1 ≤ κ →
    (∀ x, rho (f t) x ≤ Θ) → (∀ x v, f t x v ≠ 0 → ‖x‖ ≤ S) → (∀ x, 1 / κ ≤ DD (f t) x) →
    ∀ c w : ℝ → E3 × E3, HasDerivAt c (Kt (f t) (c t)) t →
      HasDerivAt w (fderiv ℝ (Kt (f t)) (c t) (w t)) t →
    ∃ ηd e : E3,
      HasDerivAt (fun s => good (f s) (c s).1 (c s).2 (w s).1 (w s).2) ηd t ∧
      (fderiv ℝ (Kt (f t)) (c t) (w t)).1
        = (AA (f t) (c t).1 * DD (f t) (c t).1) •
            velD (c t).2 (good (f t) (c t).1 (c t).2 (w t).1 (w t).2) + e ∧
      ‖e‖ ≤ C * κ * en (c t).2 * (Θ * S) * ‖(w t).1‖ ∧
      ‖ηd‖ ≤ C * κ ^ 2 * en (c t).2 ^ 2 * (Θ + Θ ^ 2 * S ^ 2) * ‖(w t).1‖
        + C * κ * en (c t).2 * (Θ * S) * ‖good (f t) (c t).1 (c t).2 (w t).1 (w t).2‖ := by
  refine ⟨10000, by norm_num, ?_⟩
  intro I f hI hf t ht h0 Θ S κ hΘ0 hS hκ hΘ hsupp hDκ c w hcd hwd
  obtain ⟨hc, F, R, P, -, -, -, hs⟩ := hf.toFam.slice hI ht
  have h : Slice F S P (f t) :=
    { hs with supp := fun x v hv => ⟨hsupp x v hv, (hs.supp x v hv).2⟩ }
  have hκ0 : 0 < κ := by linarith
  have hD : ∀ x, 0 < DD (f t) x := hf.dpos t ht
  have hfd : fderiv ℝ (Kt (f t)) (c t) (w t)
      = (dK1 (f t) (c t).1 (c t).2 (w t).1 (w t).2, dK2 (f t) (c t).1 (c t).2 (w t).1 (w t).2) :=
    fderiv_Kt h hc hD (c t).1 (c t).2 (w t).1 (w t).2
  rw [hfd] at hwd ⊢
  have hX : HasDerivAt (fun s => (c s).1) (Kt (f t) (c t)).1 t :=
    (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hcd
  have hV : HasDerivAt (fun s => (c s).2) (Kt (f t) (c t)).2 t :=
    (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hcd
  have hY : HasDerivAt (fun s => (w s).1) (dK1 (f t) (c t).1 (c t).2 (w t).1 (w t).2) t :=
    (ContinuousLinearMap.fst ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hwd
  have hU : HasDerivAt (fun s => (w s).2) (dK2 (f t) (c t).1 (c t).2 (w t).1 (w t).2) t :=
    (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt.comp_hasDerivAt t hwd
  have hcore := trick_core hI hf ht h0 hΘ0 hS hκ hΘ h hc hDκ (fun s => (c s).1) (fun s => (c s).2)
    (fun s => (w s).1) (fun s => (w s).2)
  beta_reduce at hcore
  rw [Prod.mk.eta] at hcore
  obtain ⟨ηd, h1, h2⟩ := hcore hX hV hY hU
  have e1 : (dK1 (f t) (c t).1 (c t).2 (w t).1 (w t).2, dK2 (f t) (c t).1 (c t).2 (w t).1 (w t).2).1
      = (AA (f t) (c t).1 * DD (f t) (c t).1) •
          velD (c t).2 (good (f t) (c t).1 (c t).2 (w t).1 (w t).2)
        + (dK1 (f t) (c t).1 (c t).2 (w t).1 (w t).2 - (AA (f t) (c t).1 * DD (f t) (c t).1) •
          velD (c t).2 (good (f t) (c t).1 (c t).2 (w t).1 (w t).2)) := (add_sub_cancel _ _).symm
  refine ⟨ηd, _, h1, e1, ?_, ?_⟩
  · refine (first_le h hS hΘ0 hΘ hD (c t).1 (c t).2 (w t).1 (w t).2).trans ?_
    have hE := en_pos (c t).2
    calc 75 * en (c t).2 * (Θ * S) * ‖(w t).1‖ = 75 * 1 * en (c t).2 * (Θ * S) * ‖(w t).1‖ := by ring
      _ ≤ 10000 * κ * en (c t).2 * (Θ * S) * ‖(w t).1‖ := by gcongr; norm_num
  · rw [mul_pow] at h2
    exact h2

end EV
