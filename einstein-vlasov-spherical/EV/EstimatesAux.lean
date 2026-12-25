/- The two-point calculus: functionals `Φ g z` that are bounded and Lipschitz in `(g,z)` with respect to an abstract
closeness relation `𝓡 g g' ε N`; stability under all the operations needed for the characteristic field. -/
import EV.Fields

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Est

/-- two-point estimate: `Φ` is bounded and `‖Φ g z - Φ g' z'‖ ≤ C (ε + (N+1)‖z-z'‖)` whenever `𝓡 g g' ε N` -/
def TP {ι X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]
    (S : ι → Prop) (𝓡 : ι → ι → ℝ → ℝ → Prop) (B : Set X) (Φ : ι → X → E) : Prop :=
  ∃ C, 0 ≤ C ∧ (∀ g, S g → ∀ z ∈ B, ‖Φ g z‖ ≤ C) ∧
    ∀ g g' ε N, S g → S g' → 0 ≤ ε → 0 ≤ N → 𝓡 g g' ε N →
      ∀ z ∈ B, ∀ z' ∈ B, ‖Φ g z - Φ g' z'‖ ≤ C * (ε + (N + 1) * ‖z - z'‖)

/-- `Φ` is differentiable, `Φ` satisfies the estimate for `𝓡` and its derivative the one for `𝓡'` -/
def TP1 {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ι → Prop) (𝓡 𝓡' : ι → ι → ℝ → ℝ → Prop) (B : Set X) (Φ : ι → X → E) : Prop :=
  ∃ Φ' : ι → X → X →L[ℝ] E, (∀ g, S g → ∀ z, HasFDerivAt (Φ g) (Φ' g z) z) ∧ TP S 𝓡 B Φ ∧ TP S 𝓡' B Φ'

theorem mod_nonneg {ε N d : ℝ} (hε : 0 ≤ ε) (hN : 0 ≤ N) (hd : 0 ≤ d) : 0 ≤ ε + (N + 1) * d := by positivity

theorem le_mod {ε N d : ℝ} (hε : 0 ≤ ε) (hN : 0 ≤ N) (hd : 0 ≤ d) : d ≤ ε + (N + 1) * d := by
  nlinarith [mul_nonneg hN hd]

set_option linter.unusedSectionVars false

section calc1
variable {ι X Y E F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : ι → Prop} {𝓡 𝓡' : ι → ι → ℝ → ℝ → Prop} {B : Set X}

theorem TP.congr {Φ Ψ : ι → X → E} (h : TP S 𝓡 B Φ) (he : ∀ g, S g → ∀ z ∈ B, Ψ g z = Φ g z) : TP S 𝓡 B Ψ := by
  obtain ⟨C, hC, h1, h2⟩ := h
  refine ⟨C, hC, fun g hg z hz => by rw [he g hg z hz]; exact h1 g hg z hz, ?_⟩
  intro g g' ε N hg hg' hε hN hp z hz z' hz'
  rw [he g hg z hz, he g' hg' z' hz']
  exact h2 g g' ε N hg hg' hε hN hp z hz z' hz'

theorem TP.mono {Φ : ι → X → E} (h : TP S 𝓡 B Φ) (hp : ∀ g g' ε N, 𝓡' g g' ε N → 𝓡 g g' ε N) : TP S 𝓡' B Φ := by
  obtain ⟨C, hC, h1, h2⟩ := h
  exact ⟨C, hC, h1, fun g g' ε N hg hg' hε hN hq => h2 g g' ε N hg hg' hε hN (hp _ _ _ _ hq)⟩

theorem TP.add {Φ Ψ : ι → X → E} (h : TP S 𝓡 B Φ) (k : TP S 𝓡 B Ψ) : TP S 𝓡 B (fun g z => Φ g z + Ψ g z) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  obtain ⟨D, hD, k1, k2⟩ := k
  refine ⟨C + D, by positivity, fun g hg z hz => ?_, ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (h1 g hg z hz) (k1 g hg z hz))
  intro g g' ε N hg hg' hε hN hp z hz z' hz'
  have a := h2 g g' ε N hg hg' hε hN hp z hz z' hz'
  have b := k2 g g' ε N hg hg' hε hN hp z hz z' hz'
  calc ‖Φ g z + Ψ g z - (Φ g' z' + Ψ g' z')‖ = ‖(Φ g z - Φ g' z') + (Ψ g z - Ψ g' z')‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add a b)
    _ = _ := by ring

theorem TP.clm {Φ : ι → X → E} (h : TP S 𝓡 B Φ) (L : E →L[ℝ] F) : TP S 𝓡 B (fun g z => L (Φ g z)) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  refine ⟨‖L‖ * C, by positivity, fun g hg z hz => ?_, ?_⟩
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h1 g hg z hz) (norm_nonneg _))
  intro g g' ε N hg hg' hε hN hp z hz z' hz'
  have a := h2 g g' ε N hg hg' hε hN hp z hz z' hz'
  rw [← map_sub, mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left a (norm_nonneg _))

theorem TP.neg {Φ : ι → X → E} (h : TP S 𝓡 B Φ) : TP S 𝓡 B (fun g z => -Φ g z) :=
  (h.clm (-ContinuousLinearMap.id ℝ E)).congr fun g _ z _ => by simp

theorem TP.sub {Φ Ψ : ι → X → E} (h : TP S 𝓡 B Φ) (k : TP S 𝓡 B Ψ) : TP S 𝓡 B (fun g z => Φ g z - Ψ g z) :=
  (h.add k.neg).congr fun g _ z _ => by simp [sub_eq_add_neg]

theorem TP.bilin {Φ : ι → X → E} {Ψ : ι → X → F} (h : TP S 𝓡 B Φ) (k : TP S 𝓡 B Ψ) (b : E →L[ℝ] F →L[ℝ] G) :
    TP S 𝓡 B (fun g z => b (Φ g z) (Ψ g z)) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  obtain ⟨D, hD, k1, k2⟩ := k
  have hb : ∀ u w (c d : ℝ), ‖u‖ ≤ c → ‖w‖ ≤ d → 0 ≤ c → ‖b u w‖ ≤ ‖b‖ * (c * d) := by
    intro u w c d hu hw hc
    calc ‖b u w‖ ≤ ‖b‖ * ‖u‖ * ‖w‖ := b.le_opNorm₂ u w
      _ ≤ ‖b‖ * c * d := by gcongr
      _ = _ := by ring
  refine ⟨‖b‖ * (C * D) + ‖b‖ * (C * D), by positivity, fun g hg z hz => ?_, ?_⟩
  · have := hb _ _ _ _ (h1 g hg z hz) (k1 g hg z hz) hC
    have h0 : 0 ≤ ‖b‖ * (C * D) := by positivity
    linarith
  intro g g' ε N hg hg' hε hN hp z hz z' hz'
  have a := h2 g g' ε N hg hg' hε hN hp z hz z' hz'
  have c := k2 g g' ε N hg hg' hε hN hp z hz z' hz'
  have hm := mod_nonneg hε hN (norm_nonneg (z - z'))
  set m := ε + (N + 1) * ‖z - z'‖
  have e : b (Φ g z) (Ψ g z) - b (Φ g' z') (Ψ g' z')
      = b (Φ g z - Φ g' z') (Ψ g z) + b (Φ g' z') (Ψ g z - Ψ g' z') := by simp
  have x1 := hb _ _ _ _ a (k1 g hg z hz) (by positivity)
  have x2 := hb _ _ _ _ (h1 g' hg' z' hz') c hC
  rw [e]
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add x1 x2
    _ = _ := by ring

theorem TP.smul {Φ : ι → X → ℝ} {Ψ : ι → X → F} (h : TP S 𝓡 B Φ) (k : TP S 𝓡 B Ψ) :
    TP S 𝓡 B (fun g z => Φ g z • Ψ g z) :=
  (h.bilin k (ContinuousLinearMap.lsmul ℝ ℝ)).congr fun g _ z _ => by simp

theorem TP.mul {Φ : ι → X → ℝ} {Ψ : ι → X → ℝ} (h : TP S 𝓡 B Φ) (k : TP S 𝓡 B Ψ) :
    TP S 𝓡 B (fun g z => Φ g z * Ψ g z) := h.smul k

theorem TP.inv {Φ : ι → X → ℝ} (h : TP S 𝓡 B Φ) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ g, S g → ∀ z ∈ B, δ ≤ Φ g z) :
    TP S 𝓡 B (fun g z => (Φ g z)⁻¹) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  have hi : ∀ g, S g → ∀ z ∈ B, ‖(Φ g z)⁻¹‖ ≤ δ⁻¹ := by
    intro g hg z hz
    have := hd g hg z hz
    rw [norm_inv, Real.norm_of_nonneg (hδ.le.trans this)]
    gcongr
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  refine ⟨δ⁻¹ + δ⁻¹ * C * δ⁻¹, by positivity, fun g hg z hz => ?_, ?_⟩
  · have h0 : 0 ≤ δ⁻¹ * C * δ⁻¹ := by positivity
    linarith [hi g hg z hz]
  intro g g' ε N hg hg' hε hN hp z hz z' hz'
  have a := h2 g g' ε N hg hg' hε hN hp z hz z' hz'
  have hm := mod_nonneg hε hN (norm_nonneg (z - z'))
  set m := ε + (N + 1) * ‖z - z'‖
  have n1 : Φ g z ≠ 0 := (hδ.trans_le (hd g hg z hz)).ne'
  have n2 : Φ g' z' ≠ 0 := (hδ.trans_le (hd g' hg' z' hz')).ne'
  have e : (Φ g z)⁻¹ - (Φ g' z')⁻¹ = -((Φ g z)⁻¹ * (Φ g z - Φ g' z') * (Φ g' z')⁻¹) := by
    field_simp
    ring
  rw [e, norm_neg, norm_mul, norm_mul]
  calc ‖(Φ g z)⁻¹‖ * ‖Φ g z - Φ g' z'‖ * ‖(Φ g' z')⁻¹‖ ≤ δ⁻¹ * (C * m) * δ⁻¹ := by
        gcongr
        · exact hi g hg z hz
        · exact hi g' hg' z' hz'
    _ ≤ (δ⁻¹ + δ⁻¹ * C * δ⁻¹) * m := by nlinarith [mul_nonneg hδ'.le hm]

theorem TP.comp {Φ : ι → X → E} (h : TP S 𝓡 B Φ) {A : Set Y} (pr : Y → X) (hm : MapsTo pr A B) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ y ∈ A, ∀ y' ∈ A, ‖pr y - pr y'‖ ≤ L * ‖y - y'‖) : TP S 𝓡 A (fun g y => Φ g (pr y)) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  refine ⟨C * (1 + L), by positivity, fun g hg z hz => ?_, ?_⟩
  · nlinarith [h1 g hg _ (hm hz), mul_nonneg hC hL]
  intro g g' ε N hg hg' hε hN hp z hz z' hz'
  have a := h2 g g' ε N hg hg' hε hN hp _ (hm hz) _ (hm hz')
  refine a.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have b := mul_le_mul_of_nonneg_left (hl z hz z' hz') (by positivity : 0 ≤ N + 1)
  have c := norm_nonneg (z - z')
  nlinarith [mul_nonneg hL hε, mul_nonneg (by positivity : 0 ≤ N + 1) c]

/-- Lipschitz in `z` plus closeness at equal points -/
theorem TP.of_lip {Φ : ι → X → E} {C : ℝ} (hC : 0 ≤ C) (h0 : ∀ g, S g → ∀ z ∈ B, ‖Φ g z‖ ≤ C)
    (h1 : ∀ g, S g → ∀ z ∈ B, ∀ z' ∈ B, ‖Φ g z - Φ g z'‖ ≤ C * ‖z - z'‖)
    (h2 : ∀ g g' ε N, S g → S g' → 0 ≤ ε → 0 ≤ N → 𝓡 g g' ε N → ∀ z ∈ B, ‖Φ g z - Φ g' z‖ ≤ C * ε) :
    TP S 𝓡 B Φ := by
  refine ⟨C, hC, h0, ?_⟩
  intro g g' ε N hg hg' hε hN hp z hz z' hz'
  have a := h1 g hg z hz z' hz'
  have b := h2 g g' ε N hg hg' hε hN hp z' hz'
  have c := norm_nonneg (z - z')
  calc ‖Φ g z - Φ g' z'‖ = ‖(Φ g z - Φ g z') + (Φ g z' - Φ g' z')‖ := by congr 1; abel
    _ ≤ C * ‖z - z'‖ + C * ε := (norm_add_le _ _).trans (add_le_add a b)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC hN) c]

/-- a `C¹` function is bounded and Lipschitz on compact convex sets -/
theorem lip_of_contDiff {φ : X → E} (hφ : ContDiff ℝ 1 φ) (hB : IsCompact B) (hc : Convex ℝ B) :
    ∃ C, 0 ≤ C ∧ (∀ z ∈ B, ‖φ z‖ ≤ C) ∧ ∀ z ∈ B, ∀ z' ∈ B, ‖φ z - φ z'‖ ≤ C * ‖z - z'‖ := by
  obtain ⟨C1, h1⟩ := hB.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨C2, h2⟩ := hB.exists_bound_of_continuousOn (hφ.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max 0 (max C1 C2), le_max_left _ _, fun z hz => (h1 z hz).trans (by simp), fun z hz z' hz' => ?_⟩
  exact hc.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hφ.differentiable one_ne_zero x)
    (fun x hx => (h2 x hx).trans (by simp)) hz' hz

theorem TP.const {φ : X → E} (hφ : ContDiff ℝ 1 φ) (hB : IsCompact B) (hc : Convex ℝ B) :
    TP S 𝓡 B (fun _ => φ) := by
  obtain ⟨C, hC, h1, h2⟩ := lip_of_contDiff hφ hB hc
  exact TP.of_lip hC (fun _ _ => h1) (fun _ _ => h2) (fun g g' ε N _ _ hε _ _ z _ => by simp; positivity)

theorem TP.integral [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν] {K : Set Y} (hK : ∀ᵐ y ∂ν, y ∈ K)
    {H : ι → X × Y → E} (h : TP S 𝓡 (B ×ˢ K) H)
    (hm : ∀ g, S g → ∀ x ∈ B, AEStronglyMeasurable (fun y => H g (x, y)) ν) :
    TP S 𝓡 B (fun g x => ∫ y, H g (x, y) ∂ν) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  have hi : ∀ g, S g → ∀ x ∈ B, Integrable (fun y => H g (x, y)) ν := fun g hg x hx =>
    Integrable.of_bound (hm g hg x hx) C (hK.mono fun y hy => h1 g hg _ ⟨hx, hy⟩)
  refine ⟨C * ν.real univ, by positivity, fun g hg x hx => ?_, ?_⟩
  · exact norm_integral_le_of_norm_le_const (hK.mono fun y hy => h1 g hg _ ⟨hx, hy⟩)
  intro g g' ε N hg hg' hε hN hp x hx x' hx'
  rw [← integral_sub (hi g hg x hx) (hi g' hg' x' hx')]
  refine (norm_integral_le_of_norm_le_const (C := C * (ε + (N + 1) * ‖x - x'‖))
    (hK.mono fun y hy => ?_)).trans (le_of_eq (by ring))
  have := h2 g g' ε N hg hg' hε hN hp (x, y) ⟨hx, hy⟩ (x', y) ⟨hx', hy⟩
  simpa [Prod.norm_def] using this

/-- extension by zero -/
theorem TP.extend {Φ : ι → X → E} {r : ℝ} (h : TP S 𝓡 (Metric.closedBall 0 (r + 1)) Φ)
    (h0 : ∀ g, S g → ∀ z, r ≤ ‖z‖ → Φ g z = 0) : TP S 𝓡 univ Φ := by
  obtain ⟨C, hC, h1, h2⟩ := h
  have hb : ∀ g, S g → ∀ z, ‖Φ g z‖ ≤ C := by
    intro g hg z
    by_cases hz : ‖z‖ ≤ r + 1
    · exact h1 g hg z (by simpa using hz)
    · rw [h0 g hg z (by linarith), norm_zero]; exact hC
  -- one point inside, one outside
  have key : ∀ g g' ε N, S g → S g' → 0 ≤ ε → 0 ≤ N → ∀ z z' : X, ¬ ‖z'‖ ≤ r + 1 →
      ‖Φ g z - Φ g' z'‖ ≤ C * (ε + (N + 1) * ‖z - z'‖) := by
    intro g g' ε N hg hg' hε hN z z' hz'
    have hm := mod_nonneg hε hN (norm_nonneg (z - z'))
    rw [h0 g' hg' z' (by linarith), sub_zero]
    by_cases hz : r ≤ ‖z‖
    · rw [h0 g hg z hz, norm_zero]; positivity
    · have : 1 ≤ ‖z - z'‖ := by
        have := norm_sub_norm_le z' z
        rw [norm_sub_rev] at this
        linarith
      have := le_mod hε hN (norm_nonneg (z - z'))
      calc ‖Φ g z‖ ≤ C * 1 := by simpa using hb g hg z
        _ ≤ _ := by gcongr; linarith
  refine ⟨C, hC, fun g hg z _ => hb g hg z, ?_⟩
  intro g g' ε N hg hg' hε hN hp z _ z' _
  by_cases hz' : ‖z'‖ ≤ r + 1
  · by_cases hz : ‖z‖ ≤ r + 1
    · exact h2 g g' ε N hg hg' hε hN hp z (by simpa using hz) z' (by simpa using hz')
    · have := key g' g ε N hg' hg hε hN z' z hz
      rwa [norm_sub_rev, norm_sub_rev z z']
  · exact key g g' ε N hg hg' hε hN z z' hz'

/-! ### Differentiable version -/

theorem TP1.congr {Φ Ψ : ι → X → E} (h : TP1 S 𝓡 𝓡' B Φ) (he : ∀ g z, Ψ g z = Φ g z) : TP1 S 𝓡 𝓡' B Ψ := by
  have : Ψ = Φ := funext fun g => funext fun z => he g z
  rwa [this]

theorem TP1.add {Φ Ψ : ι → X → E} (h : TP1 S 𝓡 𝓡' B Φ) (k : TP1 S 𝓡 𝓡' B Ψ) :
    TP1 S 𝓡 𝓡' B (fun g z => Φ g z + Ψ g z) := by
  obtain ⟨Φ', d1, a1, b1⟩ := h
  obtain ⟨Ψ', d2, a2, b2⟩ := k
  exact ⟨fun g z => Φ' g z + Ψ' g z, fun g hg z => (d1 g hg z).add (d2 g hg z), a1.add a2, b1.add b2⟩

theorem TP1.sub {Φ Ψ : ι → X → E} (h : TP1 S 𝓡 𝓡' B Φ) (k : TP1 S 𝓡 𝓡' B Ψ) :
    TP1 S 𝓡 𝓡' B (fun g z => Φ g z - Ψ g z) := by
  obtain ⟨Φ', d1, a1, b1⟩ := h
  obtain ⟨Ψ', d2, a2, b2⟩ := k
  exact ⟨fun g z => Φ' g z - Ψ' g z, fun g hg z => (d1 g hg z).sub (d2 g hg z), a1.sub a2, b1.sub b2⟩

theorem TP1.clm {Φ : ι → X → E} (h : TP1 S 𝓡 𝓡' B Φ) (L : E →L[ℝ] F) : TP1 S 𝓡 𝓡' B (fun g z => L (Φ g z)) := by
  obtain ⟨Φ', d1, a1, b1⟩ := h
  exact ⟨fun g z => L.comp (Φ' g z), fun g hg z => L.hasFDerivAt.comp z (d1 g hg z), a1.clm L,
    (b1.clm (ContinuousLinearMap.compL ℝ X E F L)).congr fun g _ z _ => rfl⟩

theorem TP1.bilin {Φ : ι → X → E} {Ψ : ι → X → F} (hp : ∀ g g' ε N, 𝓡' g g' ε N → 𝓡 g g' ε N)
    (h : TP1 S 𝓡 𝓡' B Φ) (k : TP1 S 𝓡 𝓡' B Ψ) (b : E →L[ℝ] F →L[ℝ] G) :
    TP1 S 𝓡 𝓡' B (fun g z => b (Φ g z) (Ψ g z)) := by
  obtain ⟨Φ', d1, a1, b1⟩ := h
  obtain ⟨Ψ', d2, a2, b2⟩ := k
  exact ⟨fun g z => b.precompR X (Φ g z) (Ψ' g z) + b.precompL X (Φ' g z) (Ψ g z),
    fun g hg z => b.hasFDerivAt_of_bilinear (d1 g hg z) (d2 g hg z), a1.bilin a2 b,
    ((a1.mono hp).bilin b2 _).add (b1.bilin (a2.mono hp) _)⟩

theorem TP1.smul {Φ : ι → X → ℝ} {Ψ : ι → X → F} (hp : ∀ g g' ε N, 𝓡' g g' ε N → 𝓡 g g' ε N)
    (h : TP1 S 𝓡 𝓡' B Φ) (k : TP1 S 𝓡 𝓡' B Ψ) : TP1 S 𝓡 𝓡' B (fun g z => Φ g z • Ψ g z) :=
  (h.bilin hp k (ContinuousLinearMap.lsmul ℝ ℝ)).congr fun g z => by simp

theorem TP1.prodMk {Φ : ι → X → E} {Ψ : ι → X → F} (h : TP1 S 𝓡 𝓡' B Φ) (k : TP1 S 𝓡 𝓡' B Ψ) :
    TP1 S 𝓡 𝓡' B (fun g z => (Φ g z, Ψ g z)) :=
  ((h.clm (ContinuousLinearMap.inl ℝ E F)).add (k.clm (ContinuousLinearMap.inr ℝ E F))).congr
    fun g z => by simp

/-- composition with a continuous linear map -/
theorem TP1.comp_clm {Φ : ι → X → E} (h : TP1 S 𝓡 𝓡' B Φ) {A : Set Y} (pr : Y →L[ℝ] X) (hm : MapsTo pr A B) :
    TP1 S 𝓡 𝓡' A (fun g y => Φ g (pr y)) := by
  obtain ⟨Φ', d1, a1, b1⟩ := h
  have hl : ∀ y ∈ A, ∀ y' ∈ A, ‖pr y - pr y'‖ ≤ ‖pr‖ * ‖y - y'‖ := fun y _ y' _ => by
    rw [← map_sub]; exact pr.le_opNorm _
  exact ⟨fun g y => (Φ' g (pr y)).comp pr, fun g hg y => (d1 g hg (pr y)).comp y pr.hasFDerivAt,
    a1.comp pr hm (norm_nonneg _) hl,
    ((b1.comp pr hm (norm_nonneg _) hl).clm ((ContinuousLinearMap.compL ℝ Y X E).flip pr)).congr
      fun g _ z _ => rfl⟩

theorem TP1.const {φ : X → E} (hφ : ContDiff ℝ 2 φ) (hB : IsCompact B) (hc : Convex ℝ B) :
    TP1 S 𝓡 𝓡' B (fun _ => φ) :=
  ⟨fun _ => fderiv ℝ φ, fun _ _ z => (hφ.differentiable two_ne_zero z).hasFDerivAt,
    TP.const (hφ.of_le (by norm_num)) hB hc, TP.const (hφ.fderiv_right (by norm_num)) hB hc⟩

end calc1

end Est
end EV
