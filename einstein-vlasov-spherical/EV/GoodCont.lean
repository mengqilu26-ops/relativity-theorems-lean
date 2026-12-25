/- Continuity of the good unknown along a curve. -/
import EV.Fields

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

theorem gc_cont_en : Continuous en := (contDiff_en (n := 0)).continuous

theorem gc_good_cont_aux {c1 c2 w1 w2 J : ℝ → E3} {D : ℝ → ℝ} {A : Set ℝ}
    (hc1 : ContinuousOn c1 A) (hc2 : ContinuousOn c2 A) (hw1 : ContinuousOn w1 A)
    (hw2 : ContinuousOn w2 A) (hJ : ContinuousOn J A) (hD : ContinuousOn D A)
    (h0 : ∀ s ∈ A, D s ≠ 0) :
    ContinuousOn (fun s => w2 s - (4 * π * en (c2 s) / D s * ⟪c1 s, w1 s⟫) • J s) A := by
  have hE : ContinuousOn (fun s => en (c2 s)) A := gc_cont_en.comp_continuousOn hc2
  have k1 : ContinuousOn (fun s => 4 * π * en (c2 s) / D s) A :=
    (continuousOn_const.mul hE).div hD h0
  have k2 : ContinuousOn (fun s => ⟪c1 s, w1 s⟫) A := ContinuousOn.inner (𝕜 := ℝ) hc1 hw1
  exact hw2.sub ((k1.mul k2).smul hJ)

theorem gc_comp_cont {F : Type*} [TopologicalSpace F] {I : Set ℝ} (hI : TimeInt I) {t : ℝ} (ht : t ∈ I)
    {G : ℝ × E3 → F} (hG : ContinuousOn G (I ×ˢ univ)) {c : ℝ → E3} (hc : ContinuousOn c (Icc 0 t)) :
    ContinuousOn (fun s => G (s, c s)) (Icc 0 t) :=
  hG.comp (continuousOn_id.prodMk hc) (fun _ hs => ⟨hI.icc t ht hs, mem_univ _⟩)

theorem good_cont {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I) (h : IsRed I f) {t : ℝ}
    (ht : t ∈ I) {c w : ℝ → E3 × E3} (hc : ContinuousOn c (Icc 0 t))
    (hw : ContinuousOn w (Icc 0 t)) :
    ContinuousOn (fun s => good (f s) (c s).1 (c s).2 (w s).1 (w s).2) (Icc 0 t) := by
  have hc1 : ContinuousOn (fun s => (c s).1) (Icc 0 t) := continuous_fst.comp_continuousOn hc
  have hJ := gc_comp_cont hI ht (Fam.JJ_c1 hI h.toFam).continuousOn hc1
  have hD := gc_comp_cont hI ht (Fam.DD_c1 hI h.toFam).continuousOn hc1
  exact gc_good_cont_aux hc1 (continuous_snd.comp_continuousOn hc)
    (continuous_fst.comp_continuousOn hw) (continuous_snd.comp_continuousOn hw) hJ hD
    (fun s hs => (h.dpos s (hI.icc t ht hs) _).ne')
end EV
