/- Regularity of the metric functionals mm, DD, AA and of the characteristic field Kt. -/
import EV.Moments
import EV.FieldsAux5

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

section slice
variable {F R P : ℝ} {g : E3 → E3 → ℝ}

theorem Slice.mm_nonneg (h : Slice F R P g) (x : E3) : 0 ≤ mm g x :=
  Fld.mm_nonneg h x
/-- `|x|^k m/r³ ≤ (4π/3) Θ R^k` for `k ≤ 3` -/
theorem Slice.mm_le (h : Slice F R P g) (hR : 0 ≤ R) (Θ : ℝ) (hΘ : ∀ x, rho g x ≤ Θ) (k : ℕ)
    (hk : k ≤ 3) (x : E3) : ‖x‖ ^ k * mm g x ≤ 4 * π / 3 * Θ * R ^ k :=
  Fld.mm_le h hR Θ hΘ k hk x
/-- `r³ mm = 4π ∫₀^r s² ρ ds` -/
theorem Slice.mm_eq (h : Slice F R P g) (r : ℝ) (hr : 0 ≤ r) :
    r ^ 3 * mm g (r • e0) = 4 * π * ∫ s in (0:ℝ)..r, s ^ 2 * rho g (s • e0) :=
  Fld.mm_eq r
theorem Slice.massIn_eq (h : Slice F R P g) (r : ℝ) (hr : 0 < r) :
    massIn g r = r ^ 3 * mm g (r • e0) :=
  Fld.massIn_eq h r hr
theorem Slice.mm_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) : ContDiff ℝ 1 (mm g) :=
  Fld.mm_c1 h hc
theorem Slice.fderiv_mm (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x y : E3) :
    fderiv ℝ (mm g) x y = 4 * π * ∫ s in (0:ℝ)..1, s ^ 3 * fderiv ℝ (rho g) (s • x) y :=
  Fld.fderiv_mm h hc x y
/-- radial form of the derivative of `m/r³` -/
theorem Slice.fderiv_mm_radial (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x y : E3) (hx : x ≠ 0) :
    fderiv ℝ (mm g) x y = (4 * π * rho g x - 3 * mm g x) * ⟪x, y⟫ / ‖x‖ ^ 2 :=
  Fld.fderiv_mm_radial h x y hx
theorem Slice.mm_cont (h : Slice F R P g) : Continuous (mm g) :=
  Fld.mm_cont h
theorem Slice.hasFDerivAt_DD (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (x : E3) :
    HasFDerivAt (DD g) ((2 * mm g x - 8 * π * rho g x) • innerSL ℝ x) x :=
  Fld.hasFDerivAt_DD h hc x
theorem Slice.DD_le_one (h : Slice F R P g) (x : E3) : DD g x ≤ 1 :=
  Fld.DD_le_one h x
/-- positivity of `DD` is uniform -/
theorem Slice.exists_le_DD (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) : ∃ δ > 0, ∀ x, δ ≤ DD g x :=
  Fld.exists_le_DD h hD
theorem Slice.AA_pos (x : E3) : 0 < AA g x :=
  Fld.AA_pos x
theorem Slice.AA_le_one (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (x : E3) : AA g x ≤ 1 :=
  Fld.AA_le_one h hD x
/-- lower bound of `AA` -/
theorem Slice.AA_ge (h : Slice F R P g) (hR : 0 ≤ R) (δ : ℝ) (hδ : 0 < δ) (hD : ∀ x, δ ≤ DD g x)
    (Θ : ℝ) (hΘ : ∀ x, rho g x ≤ Θ) (x : E3) : exp (-(4 * π * Θ * R ^ 2 / δ)) ≤ AA g x :=
  Fld.AA_ge h hR δ hδ hD Θ hΘ x
theorem Slice.AA_eq_one (h : Slice F R P g) (x : E3) (hx : R ≤ ‖x‖) : AA g x = 1 :=
  Fld.AA_eq_one h x hx
theorem Slice.hasFDerivAt_AA (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (x : E3) :
    HasFDerivAt (AA g)
      ((4 * π * AA g x / DD g x) • (rho g x • innerSL ℝ x + innerSL ℝ (PP g x))) x :=
  Fld.hasFDerivAt_AA h hD x
theorem Slice.Kt_c1 (h : Slice F R P g) (hc : ContDiff ℝ 1 (unc g)) (hD : ∀ x, 0 < DD g x) :
    ContDiff ℝ 1 (Kt g) :=
  Fld.Kt_c1 h hc hD
theorem Slice.Kt_symm (h : Slice F R P g) (A : E3 ≃ₗᵢ[ℝ] E3) (z : E3 × E3) :
    Kt g (A z.1, A z.2) = (A (Kt g z).1, A (Kt g z).2) :=
  Fld.Kt_symm h A z
/-- `|ẋ| ≤ 1` -/
theorem Slice.norm_Kt_fst_le (h : Slice F R P g) (hD : ∀ x, 0 < DD g x) (z : E3 × E3) :
    ‖(Kt g z).1‖ ≤ 1 :=
  Fld.norm_Kt_fst_le h hD z
/-- `|v̇| ≤ C √(1+|v|²) Θ R` -/
theorem exists_norm_Kt_snd_le : ∃ C, 0 ≤ C ∧ ∀ F R P g, Slice F R P g → 0 ≤ R → (∀ x, 0 < DD g x) →
    ∀ Θ, (∀ x, rho g x ≤ Θ) → ∀ z : E3 × E3, ‖(Kt g z).2‖ ≤ C * en z.2 * Θ * R :=
  ⟨12 * π, by positivity, fun _ _ _ _ h hR hD Θ hΘ z => Fld.norm_Kt_snd_le h hR hD Θ hΘ z⟩
end slice

/-! ### Families -/

theorem SliceFam.Kt_cont {F R P : ℝ} {f : ℝ → E3 → E3 → ℝ} (h : SliceFam F R P f)
    (hD : ∀ t x, 0 < DD (f t) x) :
    Continuous (fun q : ℝ × E3 × E3 => Kt (f q.1) q.2) :=
  (Fld.JC_Kt h hD).cont
theorem SliceFam.Kt_dcont {F R P : ℝ} {f : ℝ → E3 → E3 → ℝ} (h : SliceFam F R P f)
    (hD : ∀ t x, 0 < DD (f t) x) :
    Continuous (fun q : ℝ × E3 × E3 => fderiv ℝ (Kt (f q.1)) q.2) :=
  (Fld.JC_Kt h hD).dcont

section fam
variable {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ}

theorem clamp_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clamp T t ∈ Icc 0 T :=
  Fld.clamp_mem hT t
theorem clamp_of_mem {T t : ℝ} (ht : t ∈ Icc 0 T) : clamp T t = t :=
  Fld.clamp_of_mem ht
theorem Fam.sliceFam (hI : TimeInt I) (h : Fam I f) {T : ℝ} (hT : T ∈ I) :
    ∃ F R P, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P ∧ SliceFam F R P (fun t => f (clamp T t)) :=
  Fld.sliceFam hI h hT
theorem Fam.slice (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (unc (f t)) ∧ ∃ F R P, 0 ≤ F ∧ 0 ≤ R ∧ 0 ≤ P ∧ Slice F R P (f t) :=
  Fld.slice hI h ht
theorem Fam.rho_c1 (hI : TimeInt I) (h : Fam I f) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => rho (f q.1) q.2) (I ×ˢ univ) :=
  Fld.fam_rho_c1 hI h
theorem Fam.JJ_c1 (hI : TimeInt I) (h : Fam I f) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => JJ (f q.1) q.2) (I ×ˢ univ) :=
  Fld.fam_JJ_c1 hI h
theorem Fam.mm_c1 (hI : TimeInt I) (h : Fam I f) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => mm (f q.1) q.2) (I ×ˢ univ) :=
  Fld.fam_mm_c1 hI h
theorem Fam.DD_c1 (hI : TimeInt I) (h : Fam I f) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => DD (f q.1) q.2) (I ×ˢ univ) :=
  Fld.DD_c1_of (Fld.fam_mm_c1 hI h)
theorem Fam.AA_c1 (hI : TimeInt I) (h : Fam I f) (hD : ∀ t ∈ I, ∀ x, 0 < DD (f t) x) :
    ContDiffOn ℝ 1 (fun q : ℝ × E3 => AA (f q.1) q.2) (I ×ˢ univ) :=
  Fld.fam_AA_c1 hI h hD
/-- time derivatives of moments -/
theorem Fam.hasDerivAt_rho (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => rho (f s) x) (∫ v, en v * deriv (fun s => f s x v) t) t :=
  Fld.hasDerivAt_rho hI h ht h0 x
theorem Fam.hasDerivAt_JJ (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => JJ (f s) x) (∫ v, deriv (fun s => f s x v) t • v) t :=
  Fld.hasDerivAt_JJ hI h ht h0 x
theorem Fam.hasDerivAt_mm (hI : TimeInt I) (h : Fam I f) {t : ℝ} (ht : t ∈ I) (h0 : 0 < t) (x : E3) :
    HasDerivAt (fun s => mm (f s) x)
      (4 * π * ∫ s in (0:ℝ)..1, s ^ 2 * deriv (fun τ => rho (f τ) (s • x)) t) t :=
  Fld.hasDerivAt_mm hI h ht h0 x
end fam

end EV
