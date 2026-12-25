/- Geodesics, part 1: calculus of bounded Lipschitz functions on a set, and global existence for
locally Lipschitz autonomous equations with a priori bounds. -/
import EV.Flow

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Geo

/-! ### Bounded Lipschitz functions on a set -/

/-- `f` is bounded and Lipschitz on `s` -/
def BL {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] (s : Set X) (f : X → V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ s, ‖f x‖ ≤ C) ∧ ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * dist x y

section BL
variable {X V W : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [NormedAddCommGroup W]
  {s : Set X}

theorem BL.congr {f g : X → V} (hf : BL s f) (h : ∀ x ∈ s, g x = f x) : BL s g := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  refine ⟨C, h0, fun x hx => by rw [h x hx]; exact h1 x hx, fun x hx y hy => ?_⟩
  rw [h x hx, h y hy]; exact h2 x hx y hy

theorem BL.const (c : V) : BL s (fun _ => c) :=
  ⟨‖c‖, norm_nonneg _, fun _ _ => le_rfl, fun x _ y _ => by
    simp only [sub_self, norm_zero]; positivity⟩

theorem BL.add {f g : X → V} (hf : BL s f) (hg : BL s g) : BL s (fun x => f x + g x) := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  obtain ⟨D, k0, k1, k2⟩ := hg
  refine ⟨C + D, by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (h1 x hx) (k1 x hx))
  · have : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by abel
    rw [this, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h2 x hx y hy) (k2 x hx y hy))

theorem BL.neg {f : X → V} (hf : BL s f) : BL s (fun x => - f x) := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  refine ⟨C, h0, fun x hx => by rw [norm_neg]; exact h1 x hx, fun x hx y hy => ?_⟩
  have : - f x - - f y = -(f x - f y) := by abel
  rw [this, norm_neg]; exact h2 x hx y hy

theorem BL.sub {f g : X → V} (hf : BL s f) (hg : BL s g) : BL s (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- products with a bilinear estimate -/
theorem BL.bilin {Z : Type*} [NormedAddCommGroup Z] {f : X → V} {g : X → W} (B : V → W → Z)
    (hB : ∀ a b, ‖B a b‖ ≤ ‖a‖ * ‖b‖) (hB' : ∀ a a' b b', B a b - B a' b' = B (a - a') b + B a' (b - b'))
    (hf : BL s f) (hg : BL s g) : BL s (fun x => B (f x) (g x)) := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  obtain ⟨D, k0, k1, k2⟩ := hg
  refine ⟨2 * (C * D), by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · refine (hB _ _).trans ?_
    have := mul_le_mul (h1 x hx) (k1 x hx) (norm_nonneg _) h0
    have : 0 ≤ C * D := by positivity
    linarith
  · rw [hB']
    have d := dist_nonneg (x := x) (y := y)
    have e1 := mul_le_mul (h2 x hx y hy) (k1 x hx) (norm_nonneg _) (by positivity)
    have e2 := mul_le_mul (h1 y hy) (k2 x hx y hy) (norm_nonneg _) (by positivity)
    calc _ ≤ ‖B (f x - f y) (g x)‖ + ‖B (f y) (g x - g y)‖ := norm_add_le _ _
      _ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ := add_le_add (hB _ _) (hB _ _)
      _ ≤ C * dist x y * D + C * (D * dist x y) := add_le_add e1 e2
      _ = _ := by ring

theorem BL.smul [NormedSpace ℝ V] {f : X → ℝ} {g : X → V} (hf : BL s f) (hg : BL s g) :
    BL s (fun x => f x • g x) :=
  BL.bilin (fun (a : ℝ) (b : V) => a • b) (fun a b => (norm_smul_le a b))
    (fun a a' b b' => by simp only [sub_smul, smul_sub]; abel) hf hg

theorem BL.mul {f g : X → ℝ} (hf : BL s f) (hg : BL s g) : BL s (fun x => f x * g x) := hf.smul hg

theorem BL.pow_two {f : X → ℝ} (hf : BL s f) : BL s (fun x => f x ^ 2) := by
  simpa only [sq] using hf.mul hf

theorem BL.inner {f g : X → E3} (hf : BL s f) (hg : BL s g) : BL s (fun x => ⟪f x, g x⟫) :=
  BL.bilin (fun (a b : E3) => ⟪a, b⟫) (fun a b => norm_inner_le_norm a b)
    (fun a a' b b' => by simp only [inner_sub_left, inner_sub_right]; ring) hf hg

/-- post-composition with a function that is Lipschitz on the relevant values -/
theorem BL.comp {f : X → V} (hf : BL s f) (φ : V → W) (K : ℝ) (hK : 0 ≤ K)
    (hφ : ∀ x ∈ s, ∀ y ∈ s, ‖φ (f x) - φ (f y)‖ ≤ K * ‖f x - f y‖) : BL s (fun x => φ (f x)) := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  have key : ∀ x ∈ s, ∀ y ∈ s, ‖φ (f x) - φ (f y)‖ ≤ K * C * dist x y := fun x hx y hy =>
    (hφ x hx y hy).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h2 x hx y hy) hK)
  rcases s.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · exact ⟨0, le_rfl, fun x hx => hx.elim, fun x hx => hx.elim⟩
  refine ⟨‖φ (f x0)‖ + K * (2 * C) + K * C, by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have e : ‖φ (f x)‖ ≤ ‖φ (f x0)‖ + ‖φ (f x) - φ (f x0)‖ := by
      have := norm_add_le (φ (f x0)) (φ (f x) - φ (f x0)); simpa using this
    have e2 := hφ x hx x0 hx0
    have e3 : ‖f x - f x0‖ ≤ 2 * C := (norm_sub_le _ _).trans (by linarith [h1 x hx, h1 x0 hx0])
    have e4 := mul_le_mul_of_nonneg_left e3 hK
    have : 0 ≤ K * C := by positivity
    linarith
  · refine (key x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have := norm_nonneg (φ (f x0))
    have : 0 ≤ K * (2 * C) := by positivity
    linarith

/-- pre-composition with a 1-Lipschitz map -/
theorem BL.precomp {Y : Type*} [PseudoMetricSpace Y] {s' : Set Y} {f : X → V} (hf : BL s f) (φ : Y → X)
    (hs : ∀ y ∈ s', φ y ∈ s) (hφ : ∀ y y', dist (φ y) (φ y') ≤ dist y y') :
    BL s' (fun y => f (φ y)) := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  exact ⟨C, h0, fun x hx => h1 _ (hs x hx), fun x hx y hy =>
    (h2 _ (hs x hx) _ (hs y hy)).trans (mul_le_mul_of_nonneg_left (hφ x y) h0)⟩

theorem BL.inv {f : X → ℝ} (hf : BL s f) (c : ℝ) (hc : 0 < c) (h : ∀ x ∈ s, c ≤ f x) :
    BL s (fun x => (f x)⁻¹) := by
  refine hf.comp (fun a => a⁻¹) (c⁻¹ * c⁻¹) (by positivity) (fun x hx y hy => ?_)
  have hx' := hc.trans_le (h x hx)
  have hy' := hc.trans_le (h y hy)
  have : (f x)⁻¹ - (f y)⁻¹ = (f x)⁻¹ * (f y)⁻¹ * (f y - f x) := by field_simp
  rw [this, norm_mul, norm_sub_rev (f y) (f x)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (inv_anti₀ hc (h x hx)) (inv_anti₀ hc (h y hy)) (by positivity) (by positivity)

theorem BL.div {f g : X → ℝ} (hg : BL s g) (hf : BL s f) (c : ℝ) (hc : 0 < c) (h : ∀ x ∈ s, c ≤ f x) :
    BL s (fun x => g x / f x) := by
  simpa only [div_eq_mul_inv] using hg.mul (hf.inv c hc h)

theorem BL.sqrt {f : X → ℝ} (hf : BL s f) (c : ℝ) (hc : 0 < c) (h : ∀ x ∈ s, c ≤ f x) :
    BL s (fun x => √(f x)) := by
  refine hf.comp (fun a => √a) (√c)⁻¹ (by positivity) (fun x hx y hy => ?_)
  have hx' := hc.trans_le (h x hx)
  have hy' := hc.trans_le (h y hy)
  have e : (√(f x) - √(f y)) * (√(f x) + √(f y)) = f x - f y := by
    have a := Real.sq_sqrt hx'.le
    have b := Real.sq_sqrt hy'.le
    linear_combination a - b
  have c1 : √c ≤ √(f x) + √(f y) := by
    have := Real.sqrt_le_sqrt (h x hx); have := Real.sqrt_nonneg (f y); linarith
  have c0 := Real.sqrt_pos.2 hc
  rw [← e, norm_mul, inv_mul_eq_div, le_div_iff₀ c0]
  refine mul_le_mul_of_nonneg_left (c1.trans (le_abs_self _)) (norm_nonneg _)

/-- `√(k+|f|²)` -/
theorem BL.sqrt_add_sq {f : X → V} (hf : BL s f) (k : ℝ) (hk : 0 ≤ k) :
    BL s (fun x => √(k + ‖f x‖ ^ 2)) := by
  refine hf.comp (fun a => √(k + ‖a‖ ^ 2)) 1 zero_le_one (fun x _ y _ => ?_)
  rw [one_mul]
  set a := f x
  set b := f y
  refine le_trans ?_ (abs_norm_sub_norm_le a b)
  have a0 := norm_nonneg a
  have b0 := norm_nonneg b
  have sa := Real.sqrt_nonneg (k + ‖a‖ ^ 2)
  have sb := Real.sqrt_nonneg (k + ‖b‖ ^ 2)
  have ea : ‖a‖ ≤ √(k + ‖a‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have eb : ‖b‖ ≤ √(k + ‖b‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have e : (√(k + ‖a‖ ^ 2) - √(k + ‖b‖ ^ 2)) * (√(k + ‖a‖ ^ 2) + √(k + ‖b‖ ^ 2))
      = (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by
    have a := Real.sq_sqrt (show 0 ≤ k + ‖a‖ ^ 2 by positivity)
    have b := Real.sq_sqrt (show 0 ≤ k + ‖b‖ ^ 2 by positivity)
    linear_combination a - b
  rw [Real.norm_eq_abs]
  rcases (add_nonneg sa sb).eq_or_lt with h0 | h0
  · have h1 : √(k + ‖a‖ ^ 2) = 0 := by linarith
    have h2 : √(k + ‖b‖ ^ 2) = 0 := by linarith
    rw [h1, h2]; simp
  · refine le_of_mul_le_mul_right ?_ h0
    calc |√(k + ‖a‖ ^ 2) - √(k + ‖b‖ ^ 2)| * (√(k + ‖a‖ ^ 2) + √(k + ‖b‖ ^ 2))
        = |(‖a‖ - ‖b‖) * (‖a‖ + ‖b‖)| := by rw [← e, abs_mul, abs_of_pos h0]
      _ = |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖) := by rw [abs_mul, abs_of_nonneg (add_nonneg a0 b0)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add ea eb) (abs_nonneg _)

theorem BL.prodMk {f : X → V} {g : X → W} (hf : BL s f) (hg : BL s g) :
    BL s (fun x => (f x, g x)) := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  obtain ⟨D, k0, k1, k2⟩ := hg
  refine ⟨C + D, by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · exact max_le ((h1 x hx).trans (by linarith)) ((k1 x hx).trans (by linarith))
  · have d := dist_nonneg (x := x) (y := y)
    have a := h2 x hx y hy
    have b := k2 x hx y hy
    have c1 : 0 ≤ C * dist x y := by positivity
    have c2 : 0 ≤ D * dist x y := by positivity
    rw [Prod.mk_sub_mk, add_mul]
    exact max_le (a.trans (by linarith)) (b.trans (by linarith))

theorem BL.lipschitzOnWith {f : X → V} (hf : BL s f) : ∃ K, LipschitzOnWith K f s := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  refine ⟨⟨C, h0⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm]; exact h2 x hx y hy

end BL

theorem BL.of_contDiffOn {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {s : Set X} {f : X → V} (hf : ContDiffOn ℝ 1 f s) (hs : Convex ℝ s)
    (hc : IsCompact s) : BL s f := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero hs hc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨K + |C|, by positivity, fun x hx => (hC x hx).trans ?_, fun x hx y hy => ?_⟩
  · have := le_abs_self C; have := K.2; have : (0:ℝ) ≤ K := K.2; linarith
  · rw [← dist_eq_norm]
    refine (hK.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    linarith [abs_nonneg C]

/-- the function `(x·P)² x / |x|²`, homogeneous of degree one in `x` -/
def QQ (x P : E3) : E3 := (⟪x, P⟫ ^ 2 / ‖x‖ ^ 2) • x

theorem norm_unit_le (x : E3) : ‖(‖x‖⁻¹) • x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem norm_mul_unit_sub (x y : E3) : ‖x‖ * ‖(‖x‖⁻¹) • x - (‖y‖⁻¹) • y‖ ≤ 2 * ‖x - y‖ := by
  have hx : ‖x‖ • ((‖x‖⁻¹) • x) = x := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  have hy : ‖y‖ • ((‖y‖⁻¹) • y) = y := by
    rcases eq_or_ne y 0 with rfl | h
    · simp
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  have e : ‖x‖ • ((‖x‖⁻¹) • x - (‖y‖⁻¹) • y) = (x - y) + (‖y‖ - ‖x‖) • ((‖y‖⁻¹) • y) := by
    rw [smul_sub, hx, sub_smul, hy]; abel
  have e' : ‖x‖ * ‖(‖x‖⁻¹) • x - (‖y‖⁻¹) • y‖ = ‖‖x‖ • ((‖x‖⁻¹) • x - (‖y‖⁻¹) • y)‖ := by
    rw [norm_smul, norm_norm]
  rw [e', e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have a := norm_unit_le y
  have b : ‖‖y‖ - ‖x‖‖ ≤ ‖x - y‖ := by rw [norm_sub_rev x y]; exact abs_norm_sub_norm_le y x
  have := mul_le_mul b a (norm_nonneg _) (norm_nonneg _)
  linarith

theorem QQ_eq (x P : E3) : QQ x P = ⟪(‖x‖⁻¹) • x, P⟫ ^ 2 • x := by
  rw [QQ, real_inner_smul_left]; congr 1; ring

theorem norm_QQ_le (x P : E3) : ‖QQ x P‖ ≤ ‖P‖ ^ 2 * ‖x‖ := by
  rw [QQ_eq, norm_smul, norm_pow]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have := norm_inner_le_norm (𝕜 := ℝ) ((‖x‖⁻¹) • x) P
  have h := norm_unit_le x
  nlinarith [norm_nonneg P]

theorem QQ_sub_le (x P y R : E3) (C : ℝ) (hP : ‖P‖ ≤ C) (hx : ‖x‖ ≤ C) (hR : ‖R‖ ≤ C) :
    ‖QQ x P - QQ y R‖ ≤ 5 * C ^ 2 * ‖x - y‖ + 2 * C ^ 2 * ‖P - R‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hx
  rw [QQ_eq, QQ_eq]
  have hu := norm_unit_le x
  have hv := norm_unit_le y
  have huv := norm_mul_unit_sub x y
  set u := (‖x‖⁻¹) • x
  set v := (‖y‖⁻¹) • y
  have ha : |⟪u, P⟫| ≤ C := (abs_real_inner_le_norm u P).trans (by nlinarith [norm_nonneg u, norm_nonneg P])
  have hb : |⟪v, R⟫| ≤ C := (abs_real_inner_le_norm v R).trans (by nlinarith [norm_nonneg v, norm_nonneg R])
  have e : ⟪u, P⟫ ^ 2 • x - ⟪v, R⟫ ^ 2 • y
      = ((⟪u, P⟫ + ⟪v, R⟫) * (⟪u, P⟫ - ⟪v, R⟫)) • x + ⟪v, R⟫ ^ 2 • (x - y) := by
    rw [smul_sub]
    have : (⟪u, P⟫ + ⟪v, R⟫) * (⟪u, P⟫ - ⟪v, R⟫) = ⟪u, P⟫ ^ 2 - ⟪v, R⟫ ^ 2 := by ring
    rw [this, sub_smul]; abel
  have d1 : |⟪u, P⟫ - ⟪v, R⟫| * ‖x‖ ≤ 2 * C * ‖x - y‖ + C * ‖P - R‖ := by
    have e1 : ⟪u, P⟫ - ⟪v, R⟫ = ⟪u - v, P⟫ + ⟪v, P - R⟫ := by
      rw [inner_sub_left, inner_sub_right]; ring
    have e2 : |⟪u, P⟫ - ⟪v, R⟫| ≤ ‖u - v‖ * ‖P‖ + ‖v‖ * ‖P - R‖ := by
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    have e3 := mul_le_mul_of_nonneg_right e2 (norm_nonneg x)
    have e4 : ‖x‖ * ‖u - v‖ * ‖P‖ ≤ 2 * ‖x - y‖ * C :=
      mul_le_mul huv hP (norm_nonneg _) (by positivity)
    have e5 : ‖v‖ * ‖P - R‖ * ‖x‖ ≤ 1 * ‖P - R‖ * C :=
      mul_le_mul (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) hx (norm_nonneg _) (by positivity)
    nlinarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  have f1 : |⟪u, P⟫ + ⟪v, R⟫| ≤ 2 * C := (abs_add_le _ _).trans (by linarith)
  have f2 : |⟪v, R⟫| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have g1 := mul_le_mul f1 d1 (by positivity) (by positivity)
  have g2 := mul_le_mul_of_nonneg_right f2 (norm_nonneg (x - y))
  nlinarith

theorem BL.QQ {X : Type*} [PseudoMetricSpace X] {s : Set X} {f g : X → E3} (hf : BL s f) (hg : BL s g) :
    BL s (fun x => QQ (f x) (g x)) := by
  obtain ⟨C, h0, h1, h2⟩ := hf
  obtain ⟨D, k0, k1, k2⟩ := hg
  set M := C + D
  have hM : 0 ≤ M := by positivity
  have p1 : ∀ x ∈ s, ‖f x‖ ≤ M := fun x hx => (h1 x hx).trans (by simp only [M]; linarith)
  have p2 : ∀ x ∈ s, ‖g x‖ ≤ M := fun x hx => (k1 x hx).trans (by simp only [M]; linarith)
  refine ⟨M ^ 2 * M + (5 * M ^ 2 * C + 2 * M ^ 2 * D), by positivity, fun x hx => ?_, fun x hx y hy => ?_⟩
  · refine (norm_QQ_le _ _).trans ?_
    have : ‖g x‖ ^ 2 * ‖f x‖ ≤ M ^ 2 * M :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (p2 x hx) 2) (p1 x hx) (norm_nonneg _) (by positivity)
    have : 0 ≤ 5 * M ^ 2 * C + 2 * M ^ 2 * D := by positivity
    linarith
  · refine (QQ_sub_le _ _ _ _ M (p2 x hx) (p1 x hx) (p2 y hy)).trans ?_
    have a := mul_le_mul_of_nonneg_left (h2 x hx y hy) (show 0 ≤ 5 * M ^ 2 by positivity)
    have b := mul_le_mul_of_nonneg_left (k2 x hx y hy) (show 0 ≤ 2 * M ^ 2 by positivity)
    have c : 0 ≤ M ^ 2 * M * dist x y := by positivity
    linarith [a, b, c, add_mul (M ^ 2 * M) (5 * M ^ 2 * C + 2 * M ^ 2 * D) (dist x y),
      add_mul (5 * M ^ 2 * C) (2 * M ^ 2 * D) (dist x y)]

/-! ### Global existence for locally Lipschitz autonomous equations -/

section ode
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `F` restricted to `S0 ∩ ball` extends to a Lipschitz field whose flow preserves `S0` -/
def LocExt (S0 : Set Y) (F : Y → Y) : Prop :=
  ∀ R : ℝ, ∃ (L : NNReal) (G : Y → Y), LipschitzWith L G ∧ (∀ y ∈ S0, ‖y‖ ≤ R → G y = F y) ∧
    ∀ γ : ℝ → Y, (∀ s, HasDerivAt γ (G (γ s)) s) → γ 0 ∈ S0 → ∀ s, 0 ≤ s → γ s ∈ S0

theorem LocExt.unique {S0 : Set Y} {F : Y → Y} (hF : LocExt S0 F) {a b : ℝ} {γ₁ γ₂ : ℝ → Y}
    (c1 : ContinuousOn γ₁ (Icc a b)) (c2 : ContinuousOn γ₂ (Icc a b))
    (d1 : ∀ t ∈ Ioo a b, γ₁ t ∈ S0 ∧ HasDerivAt γ₁ (F (γ₁ t)) t)
    (d2 : ∀ t ∈ Ioo a b, γ₂ t ∈ S0 ∧ HasDerivAt γ₂ (F (γ₂ t)) t)
    {t0 : ℝ} (ht0 : t0 ∈ Icc a b) (h0 : γ₁ t0 = γ₂ t0) : EqOn γ₁ γ₂ (Icc a b) := by
  obtain ⟨R1, hR1⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  obtain ⟨R2, hR2⟩ := isCompact_Icc.exists_bound_of_continuousOn c2
  obtain ⟨L, G, hL, hG, -⟩ := hF (max R1 R2)
  refine ode_unique (K := fun _ => G) (L := L) (fun _ _ => hL) c1 c2 (fun t ht => ?_) (fun t ht => ?_)
    ht0 h0
  · rw [hG _ (d1 t ht).1 ((hR1 t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))]
    exact (d1 t ht).2
  · rw [hG _ (d2 t ht).1 ((hR2 t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _))]
    exact (d2 t ht).2

theorem LocExt.exists_on [CompleteSpace Y] {S0 : Set Y} {F : Y → Y} (hF : LocExt S0 F) {y0 : Y}
    (hy0 : y0 ∈ S0) (b : ℝ → ℝ) (hb : Monotone b)
    (hap : ∀ T, 0 ≤ T → ∀ γ : ℝ → Y, (∀ s ∈ Icc 0 T, γ s ∈ S0 ∧ HasDerivAt γ (F (γ s)) s) → γ 0 = y0 →
      ‖γ T‖ ≤ b T) (T : ℝ) :
    ∃ γ : ℝ → Y, γ 0 = y0 ∧ ∀ s ∈ Icc 0 T, γ s ∈ S0 ∧ HasDerivAt γ (F (γ s)) s := by
  set R := max (b T) ‖y0‖ + 1 with hR
  obtain ⟨L, G, hL, hG, hinv⟩ := hF R
  obtain ⟨γ, h0, hγ⟩ := exists_global_solution (fun _ => G) L (fun _ => continuous_const) (fun _ => hL) 0 y0
  have hS : ∀ s, 0 ≤ s → γ s ∈ S0 := hinv γ hγ (h0 ▸ hy0)
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  have hlt : ‖γ 0‖ < R := by rw [h0, hR]; linarith [le_max_right (b T) ‖y0‖]
  have key : ∀ s ∈ Icc 0 T, ‖γ s‖ ≤ R := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s1, hs1, hbig⟩ := hcon
    have ivt : ∀ s, 0 ≤ s → R < ‖γ s‖ → ∃ σ ∈ Icc 0 s, ‖γ σ‖ = R := fun s hs h =>
      intermediate_value_Icc hs hc.norm.continuousOn ⟨hlt.le, h.le⟩
    have hZc : IsCompact (Icc 0 s1 ∩ {s | ‖γ s‖ = R}) :=
      isCompact_Icc.inter_right (isClosed_eq hc.norm continuous_const)
    obtain ⟨σ0, h1, h2⟩ := ivt s1 hs1.1 hbig
    obtain ⟨m, ⟨hm1, hm2⟩, hmin⟩ := hZc.exists_isLeast ⟨σ0, h1, h2⟩
    have hle : ∀ s ∈ Icc 0 m, ‖γ s‖ ≤ R := by
      intro s hs
      by_contra hh
      push Not at hh
      obtain ⟨σ, hσ, hσR⟩ := ivt s hs.1 hh
      have hmσ := hmin ⟨⟨hσ.1, hσ.2.trans (hs.2.trans hm1.2)⟩, hσR⟩
      have : s = m := le_antisymm hs.2 (hmσ.trans hσ.2)
      rw [this] at hh
      exact hh.ne' hm2
    have := hap m hm1.1 γ (fun s hs => ⟨hS s hs.1, by
      have := hγ s; simp only [hG _ (hS s hs.1) (hle s hs)] at this; exact this⟩) h0
    rw [hm2] at this
    have h3 := hb (hm1.2.trans hs1.2)
    linarith [le_max_left (b T) ‖y0‖]
  refine ⟨γ, h0, fun s hs => ⟨hS s hs.1, ?_⟩⟩
  have := hγ s
  simp only [hG _ (hS s hs.1) (key s hs)] at this
  exact this

theorem LocExt.exists_global [CompleteSpace Y] {S0 : Set Y} {F : Y → Y} (hF : LocExt S0 F) {y0 : Y}
    (hy0 : y0 ∈ S0) (b : ℝ → ℝ) (hb : Monotone b)
    (hap : ∀ T, 0 ≤ T → ∀ γ : ℝ → Y, (∀ s ∈ Icc 0 T, γ s ∈ S0 ∧ HasDerivAt γ (F (γ s)) s) → γ 0 = y0 →
      ‖γ T‖ ≤ b T) :
    ∃ γ : ℝ → Y, γ 0 = y0 ∧ ∀ s, 0 ≤ s → γ s ∈ S0 ∧ HasDerivWithinAt γ (F (γ s)) (Ici 0) s := by
  choose g hg0 hg using fun n : ℕ => hF.exists_on hy0 b hb hap (n : ℝ)
  have hcont : ∀ n : ℕ, ContinuousOn (g n) (Icc 0 n) := fun n s hs =>
    (hg n s hs).2.continuousAt.continuousWithinAt
  have huniq : ∀ (n m : ℕ), n ≤ m → EqOn (g n) (g m) (Icc 0 n) := by
    intro n m hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    refine hF.unique (hcont n) ((hcont m).mono (Icc_subset_Icc_right hnm'))
      (fun t ht => hg n t (Ioo_subset_Icc_self ht))
      (fun t ht => hg m t ⟨ht.1.le, ht.2.le.trans hnm'⟩) (left_mem_Icc.2 (Nat.cast_nonneg n)) ?_
    rw [hg0, hg0]
  set γ : ℝ → Y := fun s => g (⌈s⌉₊ + 1) s with hγdef
  have hγ : ∀ n : ℕ, EqOn γ (g n) (Icc 0 n) := by
    intro n s hs
    have hs' : s ≤ ((⌈s⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil s).trans (by push_cast; linarith)
    rcases le_total (⌈s⌉₊ + 1) n with h | h
    · exact huniq _ _ h ⟨hs.1, hs'⟩
    · exact (huniq _ _ h hs).symm
  refine ⟨γ, ?_, fun s hs => ?_⟩
  · simp only [hγdef]; exact hg0 _
  · set n := ⌈s⌉₊ + 1 with hn
    have hsn : s < n := (Nat.le_ceil s).trans_lt (by rw [hn]; push_cast; linarith)
    have hs' : s ∈ Icc (0:ℝ) n := ⟨hs, hsn.le⟩
    obtain ⟨h1, h2⟩ := hg n s hs'
    rw [hγ n hs']
    refine ⟨h1, h2.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hγ n hs')⟩
    have : Iio (n:ℝ) ∈ 𝓝[Ici 0] s := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsn)
    filter_upwards [this, self_mem_nhdsWithin] with σ h3 h4
    exact hγ n ⟨h4, h3.le⟩

end ode

end Geo
end EV
