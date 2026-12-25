/- Two-point estimates for the moments and the metric functionals. -/
import EV.EstimatesAux

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Est

/-- admissible `C¹` slices with derivative bounded by `G` (flat version of `ACls` in `EV.Estimates`) -/
structure ACls (F R P δ G : ℝ) (h : E3 × E3 → ℝ) : Prop where
  slice : Slice F R P (cur h)
  dd : ∀ x, δ ≤ DD (cur h) x
  c1 : ContDiff ℝ 1 h
  bd : ∀ z, ‖fderiv ℝ h z‖ ≤ G

/-- closeness of functions -/
def R0 (g g' : E3 × E3 → ℝ) (ε _N : ℝ) : Prop := ∀ z, |g z - g' z| ≤ ε
/-- closeness of functions with derivatives -/
def R1 (g g' : E3 × E3 → ℝ) (ε N : ℝ) : Prop :=
  (∀ z, |g z - g' z| ≤ ε) ∧ ∀ z z', ‖fderiv ℝ g z - fderiv ℝ g' z'‖ ≤ ε + N * ‖z - z'‖
/-- the empty relation: only boundedness -/
def Rb (_ _ : E3 × E3 → ℝ) (_ _ : ℝ) : Prop := False

theorem R1_R0 : ∀ g g' ε N, R1 g g' ε N → R0 g g' ε N := fun _ _ _ _ h => h.1
theorem Rb_R0 : ∀ g g' ε N, Rb g g' ε N → R0 g g' ε N := fun _ _ _ _ h => h.elim

abbrev cb (r : ℝ) : Set E3 := Metric.closedBall 0 r

theorem mem_cb {r : ℝ} {x : E3} : x ∈ cb r ↔ ‖x‖ ≤ r := by simp [cb]

theorem isCompact_cb2 (r s : ℝ) : IsCompact (cb r ×ˢ cb s) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
theorem convex_cb2 (r s : ℝ) : Convex ℝ (cb r ×ˢ cb s) :=
  (convex_closedBall _ _).prod (convex_closedBall _ _)

set_option linter.unusedSectionVars false

section base
variable {F R P δ G : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝓡 : (E3 × E3 → ℝ) → (E3 × E3 → ℝ) → ℝ → ℝ → Prop}

theorem ACls.cc {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) : ContDiff ℝ 1 (unc (cur g)) := h.c1

theorem ACls.dpos {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) (hδ : 0 < δ) (x : E3) : 0 < DD (cur g) x :=
  hδ.trans_le (h.dd x)

theorem TP.subset {ι X : Type*} [NormedAddCommGroup X] {S : ι → Prop} {𝓡 : ι → ι → ℝ → ℝ → Prop} {A B : Set X}
    {Φ : ι → X → E} (h : TP S 𝓡 B Φ) (hA : A ⊆ B) : TP S 𝓡 A Φ := by
  obtain ⟨C, hC, h1, h2⟩ := h
  exact ⟨C, hC, fun g hg z hz => h1 g hg z (hA hz),
    fun g g' ε N hg hg' hε hN hp z hz z' hz' => h2 g g' ε N hg hg' hε hN hp z (hA hz) z' (hA hz')⟩

theorem tp_id (hF : 0 ≤ F) (hG : 0 ≤ G) (B : Set (E3 × E3)) : TP (ACls F R P δ G) R0 B (fun g z => g z) := by
  refine TP.of_lip (C := F + G + 1) (by positivity) ?_ ?_ ?_
  · intro g hg z _
    have h1 := hg.slice.nonneg z.1 z.2
    have h2 := hg.slice.le_F z.1 z.2
    change 0 ≤ g z at h1
    change g z ≤ F at h2
    rw [Real.norm_of_nonneg h1]
    linarith
  · intro g hg z _ z' _
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := G)
      (fun x _ => hg.c1.differentiable one_ne_zero x) (fun x _ => hg.bd x) (mem_univ z') (mem_univ z)
    refine this.trans ?_
    gcongr
    linarith
  · intro g g' ε N hg hg' hε hN hp z _
    have := hp z
    rw [Real.norm_eq_abs]
    nlinarith

theorem tp_fd (hG : 0 ≤ G) (B : Set (E3 × E3)) : TP (ACls F R P δ G) R1 B (fun g z => fderiv ℝ g z) := by
  refine ⟨G + 1, by positivity, fun g hg z _ => (hg.bd z).trans (by linarith), ?_⟩
  intro g g' ε N hg hg' hε hN hp z _ z' _
  have a := hp.2 z z'
  have b := mod_nonneg hε hN (norm_nonneg (z - z'))
  nlinarith [norm_nonneg (z - z')]

/-- velocity moments -/
theorem tp_mom {r : ℝ} {H : (E3 × E3 → ℝ) → E3 × E3 → E} (h : TP (ACls F R P δ G) 𝓡 (cb r ×ˢ cb P) H)
    (hc : ∀ g, ACls F R P δ G g → Continuous (H g))
    (h0 : ∀ g, ACls F R P δ G g → ∀ x v, P < ‖v‖ → H g (x, v) = 0) :
    TP (ACls F R P δ G) 𝓡 (cb r) (fun g x => ∫ v, H g (x, v)) := by
  have : IsFiniteMeasure ((volume : Measure E3).restrict (cb P)) :=
    ⟨by simpa using (isCompact_closedBall (0 : E3) P).measure_lt_top (μ := volume)⟩
  refine (TP.integral (ν := (volume : Measure E3).restrict (cb P))
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet) h
    fun g hg x _ => ((hc g hg).comp (Continuous.prodMk_right x)).aestronglyMeasurable).congr ?_
  intro g hg x _
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv =>
    h0 g hg x v (by simpa [mem_cb] using hv)).symm

theorem ACls.supp0 {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) (x v : E3) (hv : P < ‖v‖) : g (x, v) = 0 := by
  by_contra h1
  exact absurd (h.slice.supp x v h1).2 (not_le.2 hv)

theorem ACls.fd0 {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) (x v : E3) (hv : P < ‖v‖) : fderiv ℝ g (x, v) = 0 := by
  have : g =ᶠ[𝓝 (x, v)] fun _ => 0 := by
    have : {z : E3 × E3 | P < ‖z.2‖} ∈ 𝓝 (x, v) := (isOpen_lt continuous_const (by fun_prop)).mem_nhds hv
    filter_upwards [this] with z hz
    exact h.supp0 z.1 z.2 hz
  rw [this.fderiv_eq]
  simp

theorem cd_en2 {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : E3 × E3 => en z.2) := contDiff_en.comp contDiff_snd
theorem cd_vel2 {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : E3 × E3 => (1 / en z.2) • z.2) :=
  (contDiff_const.div cd_en2 fun z => (en_pos z.2).ne').smul contDiff_snd
theorem cd_pp2 {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : E3 × E3 => (⟪z.1, z.2⟫ / en z.2) • z.2) :=
  ((contDiff_fst.inner ℝ contDiff_snd).div cd_en2 fun z => (en_pos z.2).ne').smul contDiff_snd
theorem cd_sr {n : WithTop ℕ∞} : ContDiff ℝ n (fun z : E3 × E3 =>
    ContinuousLinearMap.smulRightL ℝ E3 E3 (innerSL ℝ z.2) ((1 / en z.2) • z.2)) :=
  ((ContinuousLinearMap.smulRightL ℝ E3 E3).contDiff.comp ((innerSL ℝ).contDiff.comp contDiff_snd)).clm_apply
    cd_vel2

theorem tp_c2 {φ : E3 × E3 → E} (hφ : ContDiff ℝ 1 φ) (r s : ℝ) :
    TP (ACls F R P δ G) 𝓡 (cb r ×ˢ cb s) (fun _ => φ) :=
  TP.const hφ (isCompact_cb2 r s) (convex_cb2 r s)

theorem tp_rho (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) : TP (ACls F R P δ G) R0 (cb r) (fun g x => rho (cur g) x) :=
  tp_mom (H := fun g z => en z.2 * g z) ((tp_c2 cd_en2 r P).mul (tp_id hF hG _))
    (fun g hg => (cd_en2.continuous (n := 0)).mul hg.c1.continuous) (fun g hg x v hv => by simp [hg.supp0 x v hv])

theorem tp_JJ (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) : TP (ACls F R P δ G) R0 (cb r) (fun g x => JJ (cur g) x) :=
  tp_mom (H := fun g z => g z • z.2) ((tp_id hF hG _).smul (tp_c2 contDiff_snd r P))
    (fun g hg => hg.c1.continuous.smul continuous_snd) (fun g hg x v hv => by simp [hg.supp0 x v hv])

theorem tp_PP (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) : TP (ACls F R P δ G) R0 (cb r) (fun g x => PP (cur g) x) := by
  refine (tp_mom (H := fun g z => g z • ((⟪z.1, z.2⟫ / en z.2) • z.2))
    ((tp_id hF hG _).smul (tp_c2 cd_pp2 r P))
    (fun g hg => hg.c1.continuous.smul (cd_pp2.continuous (n := 0)))
    (fun g hg x v hv => by simp [hg.supp0 x v hv])).congr ?_
  intro g _ x _
  simp only [PP, smul_smul, mul_div_assoc]

theorem fd_cont {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) : Continuous (fderiv ℝ g) :=
  h.c1.continuous_fderiv one_ne_zero

/-- integrability of continuous integrands vanishing for large velocities -/
theorem integrable_v {H : E3 × E3 → E} (hc : Continuous H) (h0 : ∀ x v, P < ‖v‖ → H (x, v) = 0) (x : E3) :
    Integrable (fun v => H (x, v)) :=
  (hc.comp (Continuous.prodMk_right x)).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : E3) P) fun v hv => h0 x v (by simpa using hv))

/-- the derivative of the slice in the `x`-direction -/
def dx (g : E3 × E3 → ℝ) (z : E3 × E3) : E3 →L[ℝ] ℝ := (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ E3 E3)

theorem dx_apply (g : E3 × E3 → ℝ) (z : E3 × E3) (y : E3) : dx g z y = fderiv ℝ g z (y, 0) := rfl

theorem tp_dx (hG : 0 ≤ G) (B : Set (E3 × E3)) : TP (ACls F R P δ G) R1 B (fun g z => dx g z) :=
  ((tp_fd hG B).clm ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip (ContinuousLinearMap.inl ℝ E3 E3))).congr
    fun _ _ _ _ => rfl

theorem dx_cont {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) : Continuous (dx g) :=
  ((ContinuousLinearMap.compL ℝ E3 (E3 × E3) ℝ).flip (ContinuousLinearMap.inl ℝ E3 E3)).continuous.comp (fd_cont h)

theorem dx0 {g : E3 × E3 → ℝ} (h : ACls F R P δ G g) (x v : E3) (hv : P < ‖v‖) : dx g (x, v) = 0 := by
  rw [dx, h.fd0 x v hv, ContinuousLinearMap.zero_comp]

theorem tp_drho (hG : 0 ≤ G) (r : ℝ) :
    TP (ACls F R P δ G) R1 (cb r) (fun g x => fderiv ℝ (rho (cur g)) x) := by
  have hc : ∀ g, ACls F R P δ G g → Continuous (fun z : E3 × E3 => en z.2 • dx g z) :=
    fun g hg => (cd_en2.continuous (n := 0)).smul (dx_cont hg)
  have h0 : ∀ g, ACls F R P δ G g → ∀ x v, P < ‖v‖ → (fun z : E3 × E3 => en z.2 • dx g z) (x, v) = 0 :=
    fun g hg x v hv => by simp [dx0 hg x v hv]
  refine (tp_mom (H := fun g z => en z.2 • dx g z) ((tp_c2 cd_en2 r P).smul (tp_dx hG _)) hc h0).congr ?_
  intro g hg x _
  ext y
  rw [hg.slice.fderiv_rho hg.cc, ContinuousLinearMap.integral_apply (integrable_v (hc g hg) (h0 g hg) x)]
  rfl

theorem tp_dJJ (hG : 0 ≤ G) (r : ℝ) :
    TP (ACls F R P δ G) R1 (cb r) (fun g x => fderiv ℝ (JJ (cur g)) x) := by
  have hc : ∀ g, ACls F R P δ G g →
      Continuous (fun z : E3 × E3 => ContinuousLinearMap.smulRightL ℝ E3 E3 (dx g z) z.2) :=
    fun g hg => ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp (dx_cont hg)).clm_apply continuous_snd
  have h0 : ∀ g, ACls F R P δ G g → ∀ x v, P < ‖v‖ →
      (fun z : E3 × E3 => ContinuousLinearMap.smulRightL ℝ E3 E3 (dx g z) z.2) (x, v) = 0 :=
    fun g hg x v hv => by simp [dx0 hg x v hv]
  refine (tp_mom (H := fun g z => ContinuousLinearMap.smulRightL ℝ E3 E3 (dx g z) z.2)
    ((tp_dx hG _).bilin (tp_c2 contDiff_snd r P) _) hc h0).congr ?_
  intro g hg x _
  ext1 y
  rw [hg.slice.fderiv_JJ hg.cc, ContinuousLinearMap.integral_apply (integrable_v (hc g hg) (h0 g hg) x)]
  rfl

theorem tp_dPP (hF : 0 ≤ F) (hG : 0 ≤ G) (r : ℝ) :
    TP (ACls F R P δ G) R1 (cb r) (fun g x => fderiv ℝ (PP (cur g)) x) := by
  let H : (E3 × E3 → ℝ) → E3 × E3 → E3 →L[ℝ] E3 := fun g z =>
    ContinuousLinearMap.smulRightL ℝ E3 E3 (dx g z) ((⟪z.1, z.2⟫ / en z.2) • z.2)
      + g z • ContinuousLinearMap.smulRightL ℝ E3 E3 (innerSL ℝ z.2) ((1 / en z.2) • z.2)
  have hc : ∀ g, ACls F R P δ G g → Continuous (H g) :=
    fun g hg => (((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp (dx_cont hg)).clm_apply
      (cd_pp2.continuous (n := 0))).add (hg.c1.continuous.smul (cd_sr.continuous (n := 0)))
  have h0 : ∀ g, ACls F R P δ G g → ∀ x v, P < ‖v‖ → H g (x, v) = 0 :=
    fun g hg x v hv => by
      ext1 y
      change dx g (x, v) y • ((⟪x, v⟫ / en v) • v) + g (x, v) • (⟪v, y⟫ • ((1 / en v) • v)) = 0
      simp [dx0 hg x v hv, hg.supp0 x v hv]
  refine (tp_mom (H := H) (((tp_dx hG _).bilin (tp_c2 cd_pp2 r P) _).add
    (((tp_id hF hG _).mono R1_R0).smul (tp_c2 cd_sr r P))) hc h0).congr ?_
  intro g hg x _
  ext1 y
  rw [hg.slice.fderiv_PP hg.cc, ContinuousLinearMap.integral_apply (integrable_v (hc g hg) (h0 g hg) x)]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change ((fderiv ℝ g (x, v) (y, 0) * ⟪x, v⟫ + g (x, v) * ⟪y, v⟫) / en v) • v
    = fderiv ℝ g (x, v) (y, 0) • ((⟪x, v⟫ / en v) • v) + g (x, v) • (⟪v, y⟫ • ((1 / en v) • v))
  rw [real_inner_comm y v]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

end base

end Est
end EV
