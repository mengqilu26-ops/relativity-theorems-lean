import LP.GlobalODE
import LP.Invariants
/-!
# The supersonic region `q > 1`
-/
open Set Filter Topology
open scoped NNReal
namespace LarsonPenston

/-- bounded and Lipschitz in `x`, uniformly in `t` -/
private def rfBL (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ (∀ t x, |f t x| ≤ B) ∧ ∀ t x y, |f t x - f t y| ≤ L * dist x y

private theorem rfBL_const {c : ℝ → ℝ} {B : ℝ} (h : ∀ t, |c t| ≤ B) : rfBL fun t _ => c t :=
  ⟨B, 0, (abs_nonneg _).trans (h 0), le_rfl, fun t _ => h t, fun t x y => by simp⟩

private theorem rfBL_sub {f g : ℝ → ℝ × ℝ → ℝ} (hf : rfBL f) (hg : rfBL g) :
    rfBL fun t x => f t x - g t x := by
  obtain ⟨B, L, hB, hL, h1, h2⟩ := hf
  obtain ⟨B', L', hB', hL', h1', h2'⟩ := hg
  refine ⟨B + B', L + L', by positivity, by positivity, fun t x => ?_, fun t x y => ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (h1 t x) (h1' t x))
  · have := abs_sub (f t x - f t y) (g t x - g t y)
    rw [show f t x - g t x - (f t y - g t y) = (f t x - f t y) - (g t x - g t y) by ring]
    linarith [h2 t x y, h2' t x y]

private theorem rfBL_mul {f g : ℝ → ℝ × ℝ → ℝ} (hf : rfBL f) (hg : rfBL g) :
    rfBL fun t x => f t x * g t x := by
  obtain ⟨B, L, hB, hL, h1, h2⟩ := hf
  obtain ⟨B', L', hB', hL', h1', h2'⟩ := hg
  refine ⟨B * B', B * L' + L * B', by positivity, by positivity, fun t x => ?_, fun t x y => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (h1 t x) (h1' t x) (abs_nonneg _) hB
  · rw [show f t x * g t x - f t y * g t y
      = f t x * (g t x - g t y) + (f t x - f t y) * g t y by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul (h1 t x) (h2' t x y) (abs_nonneg _) hB
    have a2 := mul_le_mul (h2 t x y) (h1' t y) (abs_nonneg _) (by positivity)
    linarith

private theorem rfBL_inv {f : ℝ → ℝ × ℝ → ℝ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L)
    (h1 : ∀ t x, δ ≤ f t x) (h2 : ∀ t x y, |f t x - f t y| ≤ L * dist x y) :
    rfBL fun t x => (f t x)⁻¹ := by
  have h3 : ∀ t x, |(f t x)⁻¹| ≤ δ⁻¹ := fun t x => by
    have := hδ.trans_le (h1 t x)
    rw [abs_of_pos (inv_pos.2 this)]
    exact inv_anti₀ hδ (h1 t x)
  refine ⟨δ⁻¹, δ⁻¹ * L * δ⁻¹, by positivity, by positivity, h3, fun t x y => ?_⟩
  have ex := (hδ.trans_le (h1 t x)).ne'
  have ey := (hδ.trans_le (h1 t y)).ne'
  rw [show (f t x)⁻¹ - (f t y)⁻¹ = -((f t x)⁻¹ * (f t x - f t y) * (f t y)⁻¹) by
    field_simp; ring]
  rw [abs_neg, abs_mul, abs_mul]
  calc |(f t x)⁻¹| * |f t x - f t y| * |(f t y)⁻¹| ≤ δ⁻¹ * (L * dist x y) * δ⁻¹ := by
        gcongr
        · exact h3 t x
        · exact h2 t x y
        · exact h3 t y
    _ = _ := by ring

private noncomputable def rfC (a x : ℝ) : ℝ := max a (min x 1)

private theorem rfC_eq {a x : ℝ} (h1 : a ≤ x) (h2 : x ≤ 1) : rfC a x = x := by
  unfold rfC; rw [min_eq_left h2, max_eq_right h1]

private theorem rfC_le {a x : ℝ} (h1 : a ≤ 1) : rfC a x ≤ 1 := max_le h1 (min_le_right _ _)

private theorem le_rfC {a x : ℝ} : a ≤ rfC a x := le_max_left _ _

private theorem rfC_lip (a x y : ℝ) : |rfC a x - rfC a y| ≤ |x - y| := by
  unfold rfC
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  refine max_le (by simp) ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  exact max_le le_rfl (by simp)

@[fun_prop]
private theorem rfC_cont (a : ℝ) : Continuous (rfC a) := by unfold rfC; fun_prop

private theorem rfBL_fst {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : rfBL fun _ x => rfC a x.1 :=
  ⟨1, 1, zero_le_one, zero_le_one, fun _ x => by
    rw [abs_of_nonneg (ha.trans le_rfC)]; exact rfC_le ha1, fun _ x y => by
    rw [one_mul]
    exact (rfC_lip _ _ _).trans (by rw [← Real.dist_eq]; exact le_max_left _ _)⟩

private theorem rfBL_snd {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : rfBL fun _ x => rfC a x.2 :=
  ⟨1, 1, zero_le_one, zero_le_one, fun _ x => by
    rw [abs_of_nonneg (ha.trans le_rfC)]; exact rfC_le ha1, fun _ x y => by
    rw [one_mul]
    exact (rfC_lip _ _ _).trans (by rw [← Real.dist_eq]; exact le_max_right _ _)⟩

/-- clamped field, `M` component -/
private noncomputable def rfF1 (lam q1 t : ℝ) (x : ℝ × ℝ) : ℝ :=
  rfC (1 / 3) x.1 * (3 - lam * rfC (1 / 3) x.1) * (2 * max t q1)⁻¹
    - rfC (1 / 3) x.1 * (1 - rfC (1 / 3) x.1 * rfC (1 / 3) x.1 * rfC 0 x.2)
      * (max t q1 - rfC (1 / 3) x.1 * rfC (1 / 3) x.1)⁻¹

/-- clamped field, `G` component -/
private noncomputable def rfF2 (lam q1 t : ℝ) (x : ℝ × ℝ) : ℝ :=
  rfC 0 x.2 * (lam * rfC (1 / 3) x.1 - 3) * (2 * max t q1)⁻¹

private theorem rfC_sq_le {x : ℝ} : rfC (1 / 3) x * rfC (1 / 3) x ≤ 1 := by
  have h1 : (0:ℝ) ≤ rfC (1 / 3) x := le_trans (by norm_num) le_rfC
  have h2 : rfC (1 / 3) x ≤ 1 := rfC_le (by norm_num)
  exact (mul_le_mul_of_nonneg_right h2 h1).trans (by linarith)

private theorem rfBL_two_inv {q1 : ℝ} (h1 : 1 < q1) :
    rfBL fun t _ => (2 * max t q1)⁻¹ :=
  rfBL_const (B := 1) fun t => by
    have : q1 ≤ max t q1 := le_max_right _ _
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)

private theorem rfBL_F1 (lam : ℝ) {q1 : ℝ} (h1 : 1 < q1) : rfBL (rfF1 lam q1) := by
  have hm := rfBL_fst (a := 1 / 3) (by norm_num) (by norm_num)
  have hg := rfBL_snd (a := 0) (by norm_num) (by norm_num)
  have hc : ∀ c : ℝ, rfBL fun _ _ => c := fun c => rfBL_const (c := fun _ => c) fun _ => le_rfl
  refine rfBL_sub (rfBL_mul (rfBL_mul hm (rfBL_sub (hc 3) (rfBL_mul (hc lam) hm)))
    (rfBL_two_inv h1)) (rfBL_mul (rfBL_mul hm (rfBL_sub (hc 1)
      (rfBL_mul (rfBL_mul hm hm) hg))) ?_)
  obtain ⟨B, L, hB, hL, h3, h4⟩ := rfBL_mul hm hm
  refine rfBL_inv (δ := q1 - 1) (by linarith) hL (fun t x => ?_) (fun t x y => ?_)
  · have : q1 ≤ max t q1 := le_max_right _ _
    have := rfC_sq_le (x := x.1)
    linarith
  · have := h4 t x y
    rw [abs_sub_comm] at this
    convert this using 2
    ring

private theorem rfBL_F2 (lam : ℝ) {q1 : ℝ} (h1 : 1 < q1) : rfBL (rfF2 lam q1) := by
  have hm := rfBL_fst (a := 1 / 3) (by norm_num) (by norm_num)
  have hg := rfBL_snd (a := 0) (by norm_num) (by norm_num)
  have hc : ∀ c : ℝ, rfBL fun _ _ => c := fun c => rfBL_const (c := fun _ => c) fun _ => le_rfl
  exact rfBL_mul (rfBL_mul hg (rfBL_sub (rfBL_mul (hc lam) hm) (hc 3))) (rfBL_two_inv h1)

private theorem rfF1_cont (lam : ℝ) {q1 : ℝ} (h1 : 1 < q1) :
    Continuous fun z : ℝ × (ℝ × ℝ) => rfF1 lam q1 z.1 z.2 := by
  have e1 : ∀ z : ℝ × (ℝ × ℝ), 2 * max z.1 q1 ≠ 0 := fun z => by
    have : q1 ≤ max z.1 q1 := le_max_right _ _
    linarith
  have e2 : ∀ z : ℝ × (ℝ × ℝ), max z.1 q1 - rfC (1 / 3) z.2.1 * rfC (1 / 3) z.2.1 ≠ 0 := fun z => by
    have : q1 ≤ max z.1 q1 := le_max_right _ _
    have := rfC_sq_le (x := z.2.1)
    linarith
  have h3 := rfC_cont (1 / 3)
  have h4 := rfC_cont 0
  unfold rfF1
  fun_prop (disch := assumption)

private theorem rfF2_cont (lam : ℝ) {q1 : ℝ} (h1 : 1 < q1) :
    Continuous fun z : ℝ × (ℝ × ℝ) => rfF2 lam q1 z.1 z.2 := by
  have e1 : ∀ z : ℝ × (ℝ × ℝ), 2 * max z.1 q1 ≠ 0 := fun z => by
    have : q1 ≤ max z.1 q1 := le_max_right _ _
    linarith
  have h3 := rfC_cont (1 / 3)
  have h4 := rfC_cont 0
  unfold rfF2
  fun_prop (disch := assumption)

private theorem rf_exists_flow (lam : ℝ) {q1 : ℝ} (h1 : 1 < q1) (m1 g1 : ℝ) :
    ∃ m g : ℝ → ℝ, m q1 = m1 ∧ g q1 = g1 ∧
      (∀ t, HasDerivAt m (rfF1 lam q1 t (m t, g t)) t) ∧
      ∀ t, HasDerivAt g (rfF2 lam q1 t (m t, g t)) t := by
  obtain ⟨B, L, hB, hL, h2, h3⟩ := rfBL_F1 lam h1
  obtain ⟨B', L', hB', hL', h2', h3'⟩ := rfBL_F2 lam h1
  obtain ⟨w, hw0, hw⟩ := exists_global_solution (E := ℝ × ℝ)
    (fun t x => (rfF1 lam q1 t x, rfF2 lam q1 t x)) (Real.toNNReal (max L L')) (max B B')
    (fun t => LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.coe_toNNReal _ (hL.trans (le_max_left _ _)), Prod.dist_eq, Real.dist_eq,
        Real.dist_eq]
      refine max_le ?_ ?_
      · exact (h3 t x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
      · exact (h3' t x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
    (fun x => ((rfF1_cont lam h1).comp (by fun_prop : Continuous fun t : ℝ => (t, x))).prodMk
      ((rfF2_cont lam h1).comp (by fun_prop : Continuous fun t : ℝ => (t, x))))
    (fun t x => by
      rw [Prod.norm_def]
      exact max_le_max (h2 t x) (h2' t x)) q1 (m1, g1)
  refine ⟨fun t => (w t).1, fun t => (w t).2, by simp [hw0], by simp [hw0], fun t => ?_,
    fun t => ?_⟩
  · exact (hw t).fst
  · exact (hw t).snd

/-- the clamped field coincides with the true one inside the box -/
private theorem rfF1_eq {lam q1 t μ g : ℝ} (h1 : 1 < q1) (ht : q1 ≤ t) (hμ : 1 / 3 ≤ μ) (hμ1 : μ ≤ 1)
    (hg : 0 ≤ g) (hg1 : g ≤ 1) : rfF1 lam q1 t (μ, g) = fM lam t μ (t * g) := by
  have hD : t - μ ^ 2 ≠ 0 := by
    have : μ ^ 2 ≤ 1 := pow_le_one₀ (by linarith) hμ1
    linarith
  have hD' : μ ^ 2 - t ≠ 0 := by
    intro h; apply hD; linarith
  have hD'' : t - μ * μ ≠ 0 := by rwa [← pow_two]
  have ht0 : t ≠ 0 := by linarith
  unfold rfF1 fM
  simp only [rfC_eq hμ hμ1, rfC_eq hg hg1, max_eq_left ht]
  field_simp
  ring

private theorem rfF2_eq {lam q1 t μ g : ℝ} (ht : q1 ≤ t) (hμ : 1 / 3 ≤ μ)
    (hμ1 : μ ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1) :
    rfF2 lam q1 t (μ, g) = g * (lam * μ - 3) / (2 * t) := by
  unfold rfF2
  simp only [rfC_eq hμ hμ1, rfC_eq hg hg1, max_eq_left ht]
  rw [div_eq_mul_inv]

private theorem rf_solAt {lam q1 t : ℝ} {m g : ℝ → ℝ} (h1 : 1 < q1) (ht : q1 ≤ t)
    (hm : HasDerivAt m (rfF1 lam q1 t (m t, g t)) t)
    (hg : HasDerivAt g (rfF2 lam q1 t (m t, g t)) t)
    (hμ : 1 / 3 ≤ m t) (hμ1 : m t ≤ 1) (hg0 : 0 ≤ g t) (hg1 : g t ≤ 1) :
    SolAt lam m (fun x => x * g x) t := by
  rw [rfF1_eq h1 ht hμ hμ1 hg0 hg1] at hm
  rw [rfF2_eq ht hμ hμ1 hg0 hg1] at hg
  refine ⟨hm, ?_⟩
  have ht0 : t ≠ 0 := by linarith
  convert (hasDerivAt_id' t).fun_mul hg using 1
  unfold fP
  field_simp
  ring

private theorem rf_left_le {f : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hf : ContinuousAt f c)
    (h : ∀ t, a ≤ t → t < c → f t ≤ b) : f c ≤ b := by
  refine le_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_
  filter_upwards [Ico_mem_nhdsLT hac] with t ht using h t ht.1 ht.2

private theorem rf_left_ge {f : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hf : ContinuousAt f c)
    (h : ∀ t, a ≤ t → t < c → b ≤ f t) : b ≤ f c := by
  refine ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio c))) ?_
  filter_upwards [Ico_mem_nhdsLT hac] with t ht using h t ht.1 ht.2

private theorem rf_deriv_nonneg {f : ℝ → ℝ} {a c d : ℝ} (hac : a < c) (hf : HasDerivAt f d c)
    (h : ∀ t, a ≤ t → t < c → f t ≤ f c) : 0 ≤ d := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.1 hf).1 ?_
  filter_upwards [Ico_mem_nhdsLT hac] with t ht
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [h t ht.1 ht.2]) (by linarith [ht.2])

private theorem rf_anti {f f' : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (h : ∀ t, a ≤ t → t ≤ c → HasDerivAt f (f' t) t) (h' : ∀ t, a ≤ t → t ≤ c → f' t ≤ 0) :
    f c ≤ f a := by
  have : AntitoneOn f (Icc a c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a c)
    · exact fun x hx => (h x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (h x hx.1.le hx.2.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(h x hx.1.le hx.2.le).deriv]
      exact h' x hx.1.le hx.2.le
  exact this (left_mem_Icc.2 hac) (right_mem_Icc.2 hac) hac

private def rfGood (lam q1 : ℝ) (m g : ℝ → ℝ) (t : ℝ) : Prop :=
  rfF1 lam q1 t (m t, g t) < 0 ∧ 1 / lam < m t ∧ m t < 1 ∧ 0 < g t ∧ g t < 1 ∧ 1 < t * g t

private theorem rf_step {lam q1 c : ℝ} {m g : ℝ → ℝ} (hl : lam ∈ Ioo (2:ℝ) 3) (h1 : 1 < q1)
    (hm : ∀ t, HasDerivAt m (rfF1 lam q1 t (m t, g t)) t)
    (hg : ∀ t, HasDerivAt g (rfF2 lam q1 t (m t, g t)) t) (hc : q1 < c)
    (h : ∀ t, q1 ≤ t → t < c → rfGood lam q1 m g t) : rfGood lam q1 m g c := by
  obtain ⟨hl2, hl3⟩ := hl
  have hl0 : 0 < lam := by linarith
  have hl' : 1 / 3 < 1 / lam := one_div_lt_one_div_of_lt hl0 hl3
  have cm : Continuous m := continuous_iff_continuousAt.2 fun t => (hm t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have cF : Continuous fun t => rfF1 lam q1 t (m t, g t) :=
    (rfF1_cont lam h1).comp (by fun_prop : Continuous fun t : ℝ => (t, (m t, g t)))
  -- weak inequalities on the closed interval
  have weak : ∀ t, q1 ≤ t → t ≤ c → rfF1 lam q1 t (m t, g t) ≤ 0 ∧ 1 / lam ≤ m t ∧ m t ≤ 1 ∧
      0 ≤ g t ∧ g t ≤ 1 := by
    intro t ht1 ht2
    rcases ht2.lt_or_eq with ht2 | rfl
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h t ht1 ht2
      exact ⟨a1.le, a2.le, a3.le, a4.le, a5.le⟩
    · refine ⟨rf_left_le (f := fun t => rfF1 lam q1 t (m t, g t)) hc cF.continuousAt fun s h1 h2 => (h s h1 h2).1.le,
        rf_left_ge hc cm.continuousAt fun s h1 h2 => (h s h1 h2).2.1.le,
        rf_left_le hc cm.continuousAt fun s h1 h2 => (h s h1 h2).2.2.1.le,
        rf_left_ge hc cg.continuousAt fun s h1 h2 => (h s h1 h2).2.2.2.1.le,
        rf_left_le hc cg.continuousAt fun s h1 h2 => (h s h1 h2).2.2.2.2.1.le⟩
  have sol : ∀ t, q1 ≤ t → t ≤ c → SolAt lam m (fun x => x * g x) t := by
    intro t ht1 ht2
    obtain ⟨a1, a2, a3, a4, a5⟩ := weak t ht1 ht2
    exact rf_solAt h1 ht1 (hm t) (hg t) (by linarith) a3 a4 a5
  have hF : ∀ t, q1 ≤ t → t ≤ c → rfF1 lam q1 t (m t, g t) = fM lam t (m t) (t * g t) := by
    intro t ht1 ht2
    obtain ⟨a1, a2, a3, a4, a5⟩ := weak t ht1 ht2
    exact rfF1_eq h1 ht1 (by linarith) a3 a4 a5
  have hlm : ∀ t, q1 ≤ t → t ≤ c → 1 ≤ lam * m t := by
    intro t ht1 ht2
    have := (weak t ht1 ht2).2.1
    rw [div_le_iff₀ hl0] at this
    linarith
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h q1 le_rfl hc
  have hc0 : 0 < c := by linarith
  -- strict upper bounds
  have r3 : m c < 1 := lt_of_le_of_lt (rf_anti hc.le (fun t _ _ => hm t)
    (fun t h1 h2 => (weak t h1 h2).1)) b3
  have r5 : g c < 1 := by
    refine lt_of_le_of_lt (rf_anti hc.le (fun t _ _ => hg t) (fun t ht1 ht2 => ?_)) b5
    obtain ⟨a1, a2, a3, a4, a5⟩ := weak t ht1 ht2
    show rfF2 lam q1 t (m t, g t) ≤ 0
    rw [rfF2_eq ht1 (by linarith) a3 a4 a5]
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos a4 ?_) (by linarith)
    nlinarith
  have r6 : 1 < c * g c := by
    have := rf_anti (f := fun t => -(t * g t)) (f' := fun t => -fP lam t (m t) (t * g t)) hc.le
      (fun t h1 h2 => (sol t h1 h2).hP.neg) (fun t ht1 ht2 => by
        obtain ⟨a1, a2, a3, a4, a5⟩ := weak t ht1 ht2
        have ht0 : 0 < t := by linarith
        have := hlm t ht1 ht2
        show -(t * g t * (lam * m t - 1) / (2 * t)) ≤ 0
        rw [neg_nonpos]
        exact div_nonneg (mul_nonneg (mul_nonneg ht0.le a4) (by linarith)) (by linarith))
    linarith
  have r4 : 0 < g c := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hc0.le (not_lt.1 hcon)
    linarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := weak c hc.le le_rfl
  have hm0 : 0 < m c := lt_of_lt_of_le (by positivity) a2
  have hD : m c ^ 2 < c := by nlinarith
  rw [hF c hc.le le_rfl] at a1
  have r2 : 1 / lam < m c := by
    refine lt_of_le_of_ne a2 fun heq => ?_
    have hz : lam * m c = 1 := by rw [← heq]; field_simp
    have : 0 < fM lam c (m c) (c * g c) := by
      unfold fM
      rw [hz, sub_self, mul_zero, zero_add]
      apply div_pos _ (by linarith)
      apply div_pos_of_neg_of_neg _ (by linarith)
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  refine ⟨?_, r2, r3, r4, r5, r6⟩
  rw [hF c hc.le le_rfl]
  refine lt_of_le_of_ne a1 fun h0 => ?_
  have hd := hasDerivAt_fM_of_crit (sol c hc.le le_rfl) hc0 hD.ne h0
  have hneg := crit_neg_right hc0 hm0 hD r6 (by nlinarith) h0
  have hnn := rf_deriv_nonneg hc hd (fun t ht1 ht2 => by
    show fM lam t (m t) (t * g t) ≤ fM lam c (m c) (c * g c)
    rw [h0, ← hF t ht1 ht2.le]
    exact (h t ht1 ht2).1.le)
  linarith

private theorem rf_invariant {lam q1 : ℝ} {m g : ℝ → ℝ} (hl : lam ∈ Ioo (2:ℝ) 3) (h1 : 1 < q1)
    (hm : ∀ t, HasDerivAt m (rfF1 lam q1 t (m t, g t)) t)
    (hg : ∀ t, HasDerivAt g (rfF2 lam q1 t (m t, g t)) t)
    (h : rfGood lam q1 m g q1) : ∀ t, q1 ≤ t → rfGood lam q1 m g t := by
  have cm : Continuous m := continuous_iff_continuousAt.2 fun t => (hm t).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have cF : Continuous fun t => rfF1 lam q1 t (m t, g t) :=
    (rfF1_cont lam h1).comp (by fun_prop : Continuous fun t : ℝ => (t, (m t, g t)))
  have hopen : IsOpen {t | rfGood lam q1 m g t} := by
    unfold rfGood
    exact (isOpen_lt cF continuous_const).inter ((isOpen_lt continuous_const cm).inter
      ((isOpen_lt cm continuous_const).inter ((isOpen_lt continuous_const cg).inter
      ((isOpen_lt cg continuous_const).inter
        (isOpen_lt continuous_const (continuous_id.mul cg))))))
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht0, hbad⟩ := hcon
  set S := Ici q1 ∩ {t | rfGood lam q1 m g t}ᶜ with hS
  have hcl : IsClosed S := isClosed_Ici.inter hopen.isClosed_compl
  have hbdd : BddBelow S := ⟨q1, fun x hx => hx.1⟩
  have hmem : sInf S ∈ S := hcl.csInf_mem ⟨t0, ht0, hbad⟩ hbdd
  have hlt : q1 < sInf S := lt_of_le_of_ne hmem.1 fun heq => hmem.2 (heq ▸ h)
  refine hmem.2 (rf_step hl h1 hm hg hlt fun t ht1 ht2 => ?_)
  by_contra hb
  exact notMem_of_lt_csInf ht2 hbdd ⟨ht1, hb⟩

private theorem rf_hasDerivAt_glue {f g : ℝ → ℝ} {a d : ℝ} (hf : HasDerivAt f d a)
    (hg : HasDerivAt g d a) (he : f a = g a) :
    HasDerivAt (fun x => if x ≤ a then f x else g x) d a := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  refine HasDerivWithinAt.union ?_ ?_
  · exact hf.hasDerivWithinAt.congr (fun x hx => ite_eq_left hx) (ite_eq_left le_rfl)
  · refine hg.hasDerivWithinAt.congr (fun x hx => ?_) (by simp [he])
    rcases (show a ≤ x from hx).eq_or_lt with rfl | hlt
    · simp [he]
    · exact ite_eq_right (not_le.2 hlt)

private theorem rf_solAt_glue {lam a : ℝ} {M P m p : ℝ → ℝ} (h1 : SolAt lam M P a)
    (h2 : SolAt lam m p a) (hm : M a = m a) (hp : P a = p a) :
    SolAt lam (fun x => if x ≤ a then M x else m x) (fun x => if x ≤ a then P x else p x) a := by
  have h3 := h2.hM
  have h4 := h2.hP
  rw [← hm, ← hp] at h3 h4
  refine ⟨?_, ?_⟩
  · simpa using rf_hasDerivAt_glue h1.hM h3 hm
  · simpa using rf_hasDerivAt_glue h1.hP h4 hp

private theorem rf_solAt_congr {lam a : ℝ} {M P m p : ℝ → ℝ} (h1 : SolAt lam M P a)
    (hm : m =ᶠ[𝓝 a] M) (hp : p =ᶠ[𝓝 a] P) : SolAt lam m p a := by
  refine ⟨?_, ?_⟩
  · rw [hm.eq_of_nhds, hp.eq_of_nhds]; exact h1.hM.congr_of_eventuallyEq hm
  · rw [hm.eq_of_nhds, hp.eq_of_nhds]; exact h1.hP.congr_of_eventuallyEq hp

/-- the sonic family just to the right of the sonic point -/
private theorem rf_near {r : ℝ} {M P : ℝ → ℝ → ℝ} (h : SonicFamily r M P) {lam : ℝ}
    (hl : lam ∈ Ioo (2:ℝ) 3) :
    ∃ s ∈ Ioo 0 r, ∀ q, 1 < q → q ≤ 1 + s → SolAt lam (M lam) (P lam) q ∧ 1 / lam < M lam q ∧
      M lam q < 1 ∧ 1 < P lam q ∧ P lam q < q ∧ fM lam q (M lam q) (P lam q) < 0 := by
  have hlI : lam ∈ Icc (2:ℝ) 3 := Ioo_subset_Icc_self hl
  obtain ⟨hl2, hl3⟩ := hl
  have hl0 : 0 < lam := by linarith
  have hr := h.r_pos
  have h1I : (1:ℝ) ∈ Ioo (1 - r) (1 + r) := ⟨by linarith, by linarith⟩
  have aM := h.anM lam hlI 1 h1I
  have aP := h.anP lam hlI 1 h1I
  have dM := (h.dM_one lam hlI).deriv
  have dP := (h.dP_one lam hlI).deriv
  have hev : ∀ᶠ q in 𝓝 (1:ℝ), deriv (M lam) q < 0 ∧ 1 / lam < M lam q ∧ 0 < deriv (P lam) q ∧
      deriv (P lam) q < 1 ∧ q ∈ Ioo (1 - r) (1 + r) := by
    refine (aM.deriv.continuousAt.eventually_lt_const (by rw [dM]; linarith)).and
      ((aM.continuousAt.eventually_const_lt ?_).and
      ((aP.deriv.continuousAt.eventually_const_lt (by rw [dP]; linarith)).and
      ((aP.deriv.continuousAt.eventually_lt_const (by rw [dP]; linarith)).and
        (Ioo_mem_nhds h1I.1 h1I.2))))
    rw [h.M_one lam hlI, div_lt_one hl0]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hb : ∀ q ∈ Icc 1 (1 + ε / 2), deriv (M lam) q < 0 ∧ 1 / lam < M lam q ∧
      0 < deriv (P lam) q ∧ deriv (P lam) q < 1 ∧ q ∈ Ioo (1 - r) (1 + r) := fun q hq =>
    hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hq.1])]; linarith [hq.2])
  have hcvM : ContinuousOn (M lam) (Icc 1 (1 + ε / 2)) := fun q hq =>
    (h.anM lam hlI q (hb q hq).2.2.2.2).continuousAt.continuousWithinAt
  have hcvP : ContinuousOn (P lam) (Icc 1 (1 + ε / 2)) := fun q hq =>
    (h.anP lam hlI q (hb q hq).2.2.2.2).continuousAt.continuousWithinAt
  have sM : StrictAntiOn (M lam) (Icc 1 (1 + ε / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcvM fun q hq => (hb q (interior_subset hq)).1
  have sP : StrictMonoOn (P lam) (Icc 1 (1 + ε / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcvP fun q hq => (hb q (interior_subset hq)).2.2.1
  have sP' : StrictAntiOn (fun q => P lam q - q) (Icc 1 (1 + ε / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hcvP.sub continuousOn_id) fun q hq => by
      have hq' := hb q (interior_subset hq)
      have := ((h.anP lam hlI q hq'.2.2.2.2).differentiableAt.hasDerivAt.fun_sub
        (hasDerivAt_id' q)).deriv
      rw [this]
      linarith [hq'.2.2.2.1]
  have h1m : (1:ℝ) ∈ Icc 1 (1 + ε / 2) := ⟨le_rfl, by linarith⟩
  refine ⟨ε / 2, ⟨by linarith, ?_⟩, fun q hq1 hq2 => ?_⟩
  · linarith [(hb (1 + ε / 2) ⟨by linarith, le_rfl⟩).2.2.2.2.2]
  · have hq : q ∈ Icc 1 (1 + ε / 2) := ⟨hq1.le, hq2⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb q hq
    have hs := h.sol lam hlI q b5 hq1.ne'
    have e1 := sM h1m hq hq1
    have e2 := sP h1m hq hq1
    have e3 := sP' h1m hq hq1
    rw [h.M_one lam hlI] at e1
    simp only [h.P_one lam hlI] at e2 e3
    rw [hs.hM.deriv] at b1
    exact ⟨hs, b2, e1, e2, by linarith, b1⟩

theorem exists_right {r : ℝ} {M P : ℝ → ℝ → ℝ} (h : SonicFamily r M P) {lam : ℝ}
    (hl : lam ∈ Ioo (2:ℝ) 3) :
    ∃ s ∈ Ioo 0 r, ∃ m p : ℝ → ℝ,
      (∀ q ∈ Icc 1 (1 + s), m q = M lam q ∧ p q = P lam q) ∧
      ∀ q, 1 < q → SolAt lam m p q ∧ 1 / lam < m q ∧ m q < 1 ∧ 1 < p q ∧
        fM lam q (m q) (p q) < 0 := by
  obtain ⟨s, hs, hn⟩ := rf_near h hl
  have hs0 : 0 < s := hs.1
  obtain ⟨hl2, hl3⟩ := id hl
  have hl0 : 0 < lam := by linarith
  have hl' : 1 / 3 < 1 / lam := one_div_lt_one_div_of_lt hl0 hl3
  have h1 : 1 < 1 + s := by linarith
  set q1 := 1 + s with hq1
  have hq0 : 0 < q1 := by linarith
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn q1 h1 le_rfl
  obtain ⟨m, g, hm1, hg1, hm, hg⟩ := rf_exists_flow lam h1 (M lam q1) (P lam q1 / q1)
  have hgq : q1 * g q1 = P lam q1 := by rw [hg1]; field_simp
  have g0 : 0 < g q1 := by rw [hg1]; exact div_pos (by linarith) hq0
  have g1 : g q1 < 1 := by rw [hg1, div_lt_one hq0]; exact n5
  have good1 : rfGood lam q1 m g q1 := by
    refine ⟨?_, by rw [hm1]; exact n2, by rw [hm1]; exact n3, g0, g1, by rw [hgq]; exact n4⟩
    rw [rfF1_eq h1 le_rfl (by rw [hm1]; linarith) (by rw [hm1]; exact n3.le) g0.le g1.le, hgq, hm1]
    exact n6
  have good := rf_invariant hl h1 hm hg good1
  have sol : ∀ t, q1 ≤ t → SolAt lam m (fun x => x * g x) t := fun t ht => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := good t ht
    exact rf_solAt h1 ht (hm t) (hg t) (by linarith) a3.le a4.le a5.le
  refine ⟨s, hs, fun q => if q ≤ q1 then M lam q else m q,
    fun q => if q ≤ q1 then P lam q else q * g q, fun q hq => ?_, fun q hq => ?_⟩
  · exact ⟨ite_eq_left hq.2, ite_eq_left hq.2⟩
  · rcases lt_trichotomy q q1 with hlt | rfl | hgt
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hn q hq hlt.le
      refine ⟨rf_solAt_congr a1 ?_ ?_, ?_⟩
      · filter_upwards [Iio_mem_nhds hlt] with x hx using ite_eq_left (le_of_lt hx)
      · filter_upwards [Iio_mem_nhds hlt] with x hx using ite_eq_left (le_of_lt hx)
      · simp only [ite_eq_left hlt.le]
        exact ⟨a2, a3, a4, a6⟩
    · refine ⟨rf_solAt_glue n1 (sol q1 le_rfl) hm1.symm hgq.symm, ?_⟩
      simp only [le_refl, ite_true]
      exact ⟨n2, n3, n4, n6⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := good q hgt.le
      refine ⟨rf_solAt_congr (sol q hgt.le) ?_ ?_, ?_⟩
      · filter_upwards [Ioi_mem_nhds hgt] with x hx using ite_eq_right (not_le.2 hx)
      · filter_upwards [Ioi_mem_nhds hgt] with x hx using ite_eq_right (not_le.2 hx)
      · simp only [ite_eq_right (not_le.2 hgt)]
        rw [rfF1_eq h1 hgt.le (by linarith) a3.le a4.le a5.le] at a1
        exact ⟨a2, a3, a6, a1⟩

end LarsonPenston
