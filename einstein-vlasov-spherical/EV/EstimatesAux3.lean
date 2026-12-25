/- Two-point estimates for `mm`, `DD`, `AA` and the characteristic field `Kt`. -/
import EV.EstimatesAux2

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Est

set_option linter.unusedSectionVars false

theorem abs_exp_sub_exp_le' {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : |exp a - exp b| ≤ |a - b| := by
  have key : ∀ a b : ℝ, a ≤ 0 → b ≤ a → exp a - exp b ≤ a - b := by
    intro a b ha hab
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : exp b = exp a * exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : exp a ≤ 1 := Real.exp_le_one_iff.2 ha
    have h4 := Real.exp_pos a
    nlinarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact key b a hb h

theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]

section metric
variable {F R P δ G : ℝ}

theorem isCompact_cbI (r : ℝ) : IsCompact (cb r ×ˢ Icc (0:ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
theorem convex_cbI (r : ℝ) : Convex ℝ (cb r ×ˢ Icc (0:ℝ) 1) := (convex_closedBall _ _).prod (convex_Icc _ _)

theorem scale_mapsTo (r : ℝ) : MapsTo (fun q : E3 × ℝ => q.2 • q.1) (cb r ×ˢ Icc (0:ℝ) 1) (cb r) := by
  rintro ⟨x, s⟩ ⟨hx, hs⟩
  rw [mem_cb] at hx ⊢
  rw [norm_smul, Real.norm_of_nonneg hs.1]
  nlinarith [norm_nonneg x, hs.1, hs.2]

/-- composition with the scaling `(x,s) ↦ s x` -/
theorem TP.scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝓡 : (E3 × E3 → ℝ) → (E3 × E3 → ℝ) → ℝ → ℝ → Prop} {r : ℝ} {Φ : (E3 × E3 → ℝ) → E3 → E}
    (h : TP (ACls F R P δ G) 𝓡 (cb r) Φ) :
    TP (ACls F R P δ G) 𝓡 (cb r ×ˢ Icc (0:ℝ) 1) (fun g q => Φ g (q.2 • q.1)) := by
  obtain ⟨L, hL, -, h2⟩ := lip_of_contDiff (φ := fun q : E3 × ℝ => q.2 • q.1)
    (contDiff_snd.smul contDiff_fst) (isCompact_cbI r) (convex_cbI r)
  exact h.comp _ (scale_mapsTo r) hL h2

theorem isFin01 : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) := ⟨by simp⟩

theorem tp_mm (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) : TP (ACls F R P δ G) R0 (cb r) (fun g x => mm (cur g) x) := by
  have := isFin01
  have h1 := (TP.const (S := ACls F R P δ G) (𝓡 := R0) (φ := fun q : E3 × ℝ => q.2 ^ 2)
    (contDiff_snd.pow 2) (isCompact_cbI r) (convex_cbI r)).mul (tp_rho hF hG r).scale
  have h2 := (TP.integral (ν := (volume : Measure ℝ).restrict (Ioc 0 1)) (K := Icc 0 1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => Ioc_subset_Icc_self hs) h1 ?_).clm
      ((4 * π) • ContinuousLinearMap.id ℝ ℝ)
  · refine h2.congr fun g hg x _ => ?_
    rw [mm, intervalIntegral.integral_of_le zero_le_one]
    rfl
  · intro g hg x _
    have := hg.slice.rho_cont
    exact Continuous.aestronglyMeasurable (by fun_prop)

theorem tp_dmm (hG : 0 ≤ G) (r : ℝ) :
    TP (ACls F R P δ G) R1 (cb r) (fun g x => fderiv ℝ (mm (cur g)) x) := by
  have := isFin01
  have h1 := (TP.const (S := ACls F R P δ G) (𝓡 := R1) (φ := fun q : E3 × ℝ => q.2 ^ 3)
    (contDiff_snd.pow 3) (isCompact_cbI r) (convex_cbI r)).smul (tp_drho hG r).scale
  have hc : ∀ g, ACls F R P δ G g → ∀ x : E3, Continuous (fun s : ℝ => s ^ 3 • fderiv ℝ (rho (cur g)) (s • x)) := by
    intro g hg x
    have := (hg.slice.rho_c1 hg.cc).continuous_fderiv one_ne_zero
    fun_prop
  have h2 := (TP.integral (ν := (volume : Measure ℝ).restrict (Ioc 0 1)) (K := Icc 0 1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => Ioc_subset_Icc_self hs) h1
    (fun g hg x _ => (hc g hg x).aestronglyMeasurable)).clm ((4 * π) • ContinuousLinearMap.id ℝ _)
  refine h2.congr fun g hg x _ => ?_
  ext1 y
  rw [hg.slice.fderiv_mm hg.cc, intervalIntegral.integral_of_le zero_le_one]
  have hi : Integrable (fun s : ℝ => s ^ 3 • fderiv ℝ (rho (cur g)) (s • x))
      ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    ((hc g hg x).continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioc_subset_Icc_self
  change _ = (4 * π) • (∫ s in Ioc (0:ℝ) 1, s ^ 3 • fderiv ℝ (rho (cur g)) (s • x)) y
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem cd_nsq {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : E3 => 2 * ‖x‖ ^ 2) := contDiff_const.mul (contDiff_norm_sq ℝ)

theorem tp_DD (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) : TP (ACls F R P δ G) R0 (cb r) (fun g x => DD (cur g) x) :=
  (TP.const (φ := fun _ : E3 => (1:ℝ)) contDiff_const (isCompact_closedBall _ _) (convex_closedBall _ _)).sub
    ((TP.const cd_nsq (isCompact_closedBall _ _) (convex_closedBall _ _)).mul (tp_mm hF hG r))

theorem tp_DDi (hF : 0 ≤ F) (hδ : 0 < δ) (hG : 0 ≤ G) (r : ℝ) :
    TP (ACls F R P δ G) R0 (cb r) (fun g x => (DD (cur g) x)⁻¹) :=
  (tp_DD hF hG r).inv hδ fun _ hg x _ => hg.dd x

theorem ACls.DD_cont {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) : Continuous (DD (cur g)) := by
  have := h.slice.mm_cont
  unfold DD
  fun_prop

/-- integrand of the exponent of `AA`, in continuous form -/
def psi (g : E3 → E3 → ℝ) (s : ℝ) : ℝ := (s * rho g (s • e0) + ⟪e0, PP g (s • e0)⟫) * (DD g (s • e0))⁻¹

theorem psi_eq {g : E3 → E3 → ℝ} (h : Slice F R P g) (s : ℝ) :
    s * (rho g (s • e0) + prs g (s • e0)) / DD g (s • e0) = psi g s := by
  rw [psi, h.PP_eq, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_e0]
  ring

theorem psi_cont {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) (hδ : 0 < δ) : Continuous (psi (cur g)) := by
  have h1 := h.slice.rho_cont
  have h2 := h.slice.PP_cont
  have h3 := h.DD_cont
  unfold psi
  refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun s => (h.dpos hδ _).ne')

theorem psi_supp {g : E3 → E3 → ℝ} (h : Slice F R P g) (s : ℝ) (hs : R < |s|) : psi g s = 0 := by
  have : R < ‖s • e0‖ := by rwa [norm_smul, norm_e0, mul_one]
  rw [psi, h.rho_supp _ this, h.PP_supp _ this]
  simp

theorem tp_psi (hF : 0 ≤ F) (hδ : 0 < δ) (hG : 0 ≤ G) :
    TP (ACls F R P δ G) R0 (Icc 0 R) (fun g s => psi (cur g) s) := by
  have hm : MapsTo (fun s : ℝ => s • e0) (Icc 0 R) (cb R) := by
    intro s hs
    rw [mem_cb, norm_smul, norm_e0, mul_one, Real.norm_of_nonneg hs.1]
    exact hs.2
  have hl : ∀ y ∈ Icc (0:ℝ) R, ∀ y' ∈ Icc (0:ℝ) R, ‖y • e0 - y' • e0‖ ≤ 1 * ‖y - y'‖ := by
    intro y _ y' _
    rw [← sub_smul, norm_smul, norm_e0]
    simp
  have a1 := (tp_rho (P := P) (δ := δ) (R := R) hF hG R).comp _ hm zero_le_one hl
  have a2 := (tp_PP (P := P) (δ := δ) (R := R) hF hG R).comp _ hm zero_le_one hl
  have a3 := (tp_DDi (P := P) (R := R) hF hδ hG R).comp _ hm zero_le_one hl
  exact (((TP.const (φ := fun s : ℝ => s) contDiff_id isCompact_Icc (convex_Icc _ _)).mul a1).add
    (a2.clm (innerSL ℝ e0))).mul a3

theorem AA_same (hF : 0 ≤ F) (hR : 0 ≤ R) (hδ : 0 < δ) (hG : 0 ≤ G) : ∃ C, 0 ≤ C ∧
    ∀ g g', ACls F R P δ G g → ACls F R P δ G g' → ∀ ε, 0 ≤ ε → (∀ z, |g z - g' z| ≤ ε) →
      ∀ x, |AA (cur g) x - AA (cur g') x| ≤ C * ε := by
  obtain ⟨C, hC, -, h2⟩ := tp_psi (P := P) (R := R) hF hδ hG
  refine ⟨4 * π * (C * R), by positivity, fun g g' hg hg' ε hε hp x => ?_⟩
  have hi : ∀ g, ACls F R P δ G g → Integrable (psi (cur g)) := by
    intro g hg
    have hK : IsCompact (Icc (-R) R) := isCompact_Icc
    refine (psi_cont hg hδ).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun s hs => ?_)
    rw [mem_Icc, ← abs_le] at hs
    exact psi_supp hg.slice s (not_le.1 hs)
  have e : ∀ g, ACls F R P δ G g → AA (cur g) x = exp (-(4 * π) * ∫ s in Ioi ‖x‖, psi (cur g) s) := by
    intro g hg
    simp only [AA, psi_eq hg.slice]
  have n : ∀ g, ACls F R P δ G g → -(4 * π) * ∫ s in Ioi ‖x‖, psi (cur g) s ≤ 0 := by
    intro g hg
    have := hg.slice.AA_le_one (hg.dpos hδ) x
    rw [e g hg] at this
    exact Real.exp_le_one_iff.1 this
  rw [e g hg, e g' hg']
  refine (abs_exp_sub_exp_le' (n g hg) (n g' hg')).trans ?_
  rw [← mul_sub, ← integral_sub (hi g hg).integrableOn (hi g' hg').integrableOn, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0:ℝ) < 4 * π), mul_assoc (4 * π) (C * R) ε]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hs : ∀ s ∈ Ioi ‖x‖ \ Ioc ‖x‖ R, psi (cur g) s - psi (cur g') s = 0 := by
    intro s hs
    have h1 : ‖x‖ < s := hs.1
    have h3 : R < |s| := by
      by_contra h
      exact hs.2 ⟨h1, (le_abs_self s).trans (not_lt.1 h)⟩
    rw [psi_supp hg.slice s h3, psi_supp hg'.slice s h3, sub_zero]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun s hs => hs.1) hs,
    ← Real.norm_eq_abs]
  have b := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc ‖x‖ R)
    (f := fun s => psi (cur g) s - psi (cur g') s) (C := C * ε) (by simp) (fun s hs => by
      have hm : s ∈ Icc 0 R := ⟨(norm_nonneg x).trans hs.1.le, hs.2⟩
      simpa using h2 g g' ε 0 hg hg' hε le_rfl hp s hm s hm)
  refine b.trans ?_
  have : volume.real (Ioc ‖x‖ R) ≤ R := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith [norm_nonneg x]) hR
  calc C * ε * volume.real (Ioc ‖x‖ R) ≤ C * ε * R := by gcongr
    _ = _ := by ring

/-- derivative of `AA` -/
def dA (g : E3 → E3 → ℝ) (x : E3) : E3 →L[ℝ] ℝ :=
  (4 * π * AA g x / DD g x) • (rho g x • innerSL ℝ x + innerSL ℝ (PP g x))

theorem tp_dA {𝓡 : (E3 × E3 → ℝ) → (E3 × E3 → ℝ) → ℝ → ℝ → Prop} (hF : 0 ≤ F) (hδ : 0 < δ) (hG : 0 ≤ G) {r : ℝ}
    (h𝓡 : ∀ g g' ε N, 𝓡 g g' ε N → R0 g g' ε N)
    (hA : TP (ACls F R P δ G) 𝓡 (cb r) (fun g x => AA (cur g) x)) :
    TP (ACls F R P δ G) 𝓡 (cb r) (fun g x => dA (cur g) x) := by
  have a1 := (hA.clm ((4 * π) • ContinuousLinearMap.id ℝ ℝ)).mul ((tp_DDi hF hδ hG r).mono h𝓡)
  have a2 := ((tp_rho (P := P) (δ := δ) (R := R) hF hG r).mono h𝓡).smul
    (TP.const (φ := fun x : E3 => innerSL ℝ x) (innerSL ℝ).contDiff (isCompact_closedBall _ _)
      (convex_closedBall _ _))
  have a3 := ((tp_PP (P := P) (δ := δ) (R := R) hF hG r).mono h𝓡).clm (innerSL ℝ (E := E3))
  exact (a1.smul (a2.add a3)).congr fun g _ x _ => rfl

theorem tp_AA (hF : 0 ≤ F) (hR : 0 ≤ R) (hδ : 0 < δ) (hG : 0 ≤ G) (r : ℝ) :
    TP (ACls F R P δ G) R0 (cb r) (fun g x => AA (cur g) x) := by
  have hb : ∀ g, ACls F R P δ G g → ∀ x, ‖AA (cur g) x‖ ≤ 1 := by
    intro g hg x
    rw [Real.norm_of_nonneg (Slice.AA_pos x).le]
    exact hg.slice.AA_le_one (hg.dpos hδ) x
  obtain ⟨C1, h1, k1, -⟩ := tp_dA (P := P) (R := R) (𝓡 := Rb) (r := r) hF hδ hG Rb_R0
    ⟨1, zero_le_one, fun g hg x _ => hb g hg x, fun _ _ _ _ _ _ _ _ h => h.elim⟩
  obtain ⟨C2, h2, k2⟩ := AA_same (P := P) hF hR hδ hG
  refine TP.of_lip (C := 1 + C1 + C2) (by positivity) (fun g hg x _ => (hb g hg x).trans (by linarith)) ?_ ?_
  · intro g hg x hx x' hx'
    have := (convex_closedBall (0 : E3) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (fun y _ => (hg.slice.hasFDerivAt_AA (hg.dpos hδ) y).hasFDerivWithinAt) (fun y hy => k1 g hg y hy) hx' hx
    refine this.trans ?_
    gcongr
    linarith
  · intro g g' ε N hg hg' hε hN hp x _
    refine (k2 g g' hg hg' ε hε hp x).trans ?_
    gcongr
    linarith

/-! ### Differentiable versions -/

theorem tp1_mm (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) :
    TP1 (ACls F R P δ G) R0 R1 (cb r) (fun g x => mm (cur g) x) :=
  ⟨_, fun _ hg x => ((hg.slice.mm_c1 hg.cc).differentiable one_ne_zero x).hasFDerivAt, tp_mm hF hG r, tp_dmm hG r⟩

theorem tp1_JJ (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) :
    TP1 (ACls F R P δ G) R0 R1 (cb r) (fun g x => JJ (cur g) x) :=
  ⟨_, fun _ hg x => ((hg.slice.JJ_c1 hg.cc).differentiable one_ne_zero x).hasFDerivAt, tp_JJ hF hG r, tp_dJJ hG r⟩

theorem tp1_PP (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) :
    TP1 (ACls F R P δ G) R0 R1 (cb r) (fun g x => PP (cur g) x) :=
  ⟨_, fun _ hg x => ((hg.slice.PP_c1 hg.cc).differentiable one_ne_zero x).hasFDerivAt, tp_PP hF hG r,
    tp_dPP hF hG r⟩

theorem tp1_DD (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) :
    TP1 (ACls F R P δ G) R0 R1 (cb r) (fun g x => DD (cur g) x) :=
  (TP1.const (φ := fun _ : E3 => (1:ℝ)) contDiff_const (isCompact_closedBall _ _) (convex_closedBall _ _)).sub
    ((TP1.const cd_nsq (isCompact_closedBall _ _) (convex_closedBall _ _)).smul R1_R0 (tp1_mm hF hG r))

theorem tp1_AA (hF : 0 ≤ F) (hR : 0 ≤ R) (hδ : 0 < δ) (hG : 0 ≤ G) (r : ℝ) :
    TP1 (ACls F R P δ G) R0 R1 (cb r) (fun g x => AA (cur g) x) :=
  ⟨fun g x => dA (cur g) x, fun _ hg x => hg.slice.hasFDerivAt_AA (hg.dpos hδ) x, tp_AA hF hR hδ hG r,
    tp_dA hF hδ hG R1_R0 ((tp_AA hF hR hδ hG r).mono R1_R0)⟩

/-- the characteristic field -/
theorem tp1_Kt (hF : 0 ≤ F) (hR : 0 ≤ R) (hδ : 0 < δ) (hG : 0 ≤ G) (r : ℝ) :
    TP1 (ACls F R P δ G) R0 R1 (Metric.closedBall (0 : E3 × E3) r) (fun g z => Kt (cur g) z) := by
  have hm : MapsTo (ContinuousLinearMap.fst ℝ E3 E3) (Metric.closedBall (0 : E3 × E3) r) (cb r) := by
    intro z hz
    rw [mem_cb]
    exact (norm_fst_le z).trans (by simpa using hz)
  have hB := isCompact_closedBall (0 : E3 × E3) r
  have hc := convex_closedBall (0 : E3 × E3) r
  have M := (tp1_mm (P := P) (δ := δ) (R := R) hF hG r).comp_clm _ hm
  have J := (tp1_JJ (P := P) (δ := δ) (R := R) hF hG r).comp_clm _ hm
  have p := (tp1_PP (P := P) (δ := δ) (R := R) hF hG r).comp_clm _ hm
  have D := (tp1_DD (P := P) (δ := δ) (R := R) hF hG r).comp_clm _ hm
  have A := (tp1_AA (P := P) hF hR hδ hG r).comp_clm _ hm
  have cx := TP1.const (S := ACls F R P δ G) (𝓡 := R0) (𝓡' := R1) (φ := fun z : E3 × E3 => z.1) contDiff_fst hB hc
  have cv := TP1.const (S := ACls F R P δ G) (𝓡 := R0) (𝓡' := R1) (φ := fun z : E3 × E3 => z.2) contDiff_snd hB hc
  have ce := TP1.const (S := ACls F R P δ G) (𝓡 := R0) (𝓡' := R1) (φ := fun z : E3 × E3 => en z.2) cd_en2 hB hc
  have cw := TP1.const (S := ACls F R P δ G) (𝓡 := R0) (𝓡' := R1)
    (φ := fun z : E3 × E3 => (1 / en z.2) • z.2) cd_vel2 hB hc
  have k1 := (A.smul R1_R0 D).smul R1_R0 cw
  have Jv := (J.bilin R1_R0 cv (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E3)).toContinuousLinearMap).clm
    ((4 * π) • ContinuousLinearMap.id ℝ ℝ)
  have k2 := A.smul R1_R0 ((Jv.smul R1_R0 cx).sub (ce.smul R1_R0
    ((M.smul R1_R0 cx).add (p.clm ((4 * π) • ContinuousLinearMap.id ℝ E3)))))
  refine (k1.prodMk k2).congr fun g z => ?_
  refine Prod.ext ?_ rfl
  change (AA (cur g) z.1 * DD (cur g) z.1 / en z.2) • z.2
    = (AA (cur g) z.1 * DD (cur g) z.1) • ((1 / en z.2) • z.2)
  rw [smul_smul]
  congr 1
  ring

end metric

end Est
end EV
