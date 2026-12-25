/- Quantitative estimates for the cut off field Kc Q g, uniform over a class of slices. -/
import EV.Fields
import EV.EstimatesAux3

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

/-- admissible slices (closed under uniform limits) -/
structure Adm (F R P δ : ℝ) (h : E3 × E3 → ℝ) : Prop where
  slice : Slice F R P (cur h)
  dd : ∀ x, δ ≤ DD (cur h) x

/-- admissible `C¹` slices with derivative bounded by `G` -/
structure Cls (F R P δ G : ℝ) (h : E3 × E3 → ℝ) : Prop extends Adm F R P δ h where
  c1 : ContDiff ℝ 1 h
  bd : ∀ z, ‖fderiv ℝ h z‖ ≤ G

theorem chi_contDiff (Q : ℝ) {n : ℕ∞} : ContDiff ℝ n (chi Q) := by
  have h : ContDiff ℝ n (fun x : E3 => smoothTransition (Q ^ 2 + 1 - ‖x‖ ^ 2)) :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  exact (h.comp contDiff_fst).mul (h.comp contDiff_snd)

theorem chi_eq_one {Q : ℝ} {z : E3 × E3} (hz : ‖z‖ ≤ Q) : chi Q z = 1 := by
  have h1 := (norm_fst_le z).trans hz
  have h2 := (norm_snd_le z).trans hz
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [chi, smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith), one_mul]

theorem chi_eq_zero {Q : ℝ} {z : E3 × E3} (hQ : 0 ≤ Q) (hz : Q + 1 ≤ ‖z‖) : chi Q z = 0 := by
  have key : ∀ x : E3, Q + 1 ≤ ‖x‖ → smoothTransition (Q ^ 2 + 1 - ‖x‖ ^ 2) = 0 := by
    intro x hx
    have := pow_le_pow_left₀ (by linarith) hx 2
    exact smoothTransition.zero_of_nonpos (by nlinarith)
  rw [Prod.norm_def, le_max_iff] at hz
  rcases hz with h | h
  · rw [chi, key _ h, zero_mul]
  · rw [chi, key _ h, mul_zero]

theorem chi_mem (Q : ℝ) (z : E3 × E3) : 0 ≤ chi Q z ∧ chi Q z ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_mul (smoothTransition.le_one _) (smoothTransition.le_one _) (smoothTransition.nonneg _) zero_le_one).trans
      (one_mul 1).le⟩

theorem chi_symm (Q : ℝ) (A : E3 ≃ₗᵢ[ℝ] E3) (z : E3 × E3) : chi Q (A z.1, A z.2) = chi Q z := by
  simp [chi]

namespace Est

/-- sup-norm estimate of the energy density -/
theorem abs_rho_sub_le (F R P : ℝ) : ∃ C, 0 ≤ C ∧ ∀ g g', Slice F R P g → Slice F R P g' →
    ∀ ε, 0 ≤ ε → (∀ x v, |g x v - g' x v| ≤ ε) → ∀ x, |rho g x - rho g' x| ≤ C * ε := by
  refine ⟨(1 + |P|) * volume.real (cb P), by positivity, fun g g' hg hg' ε hε h x => ?_⟩
  have e0 : ∀ g, Slice F R P g → ∀ v, v ∉ cb P → en v * g x v = 0 := by
    intro g hg v hv
    have : g x v = 0 := by
      by_contra h1
      exact hv (mem_cb.2 (hg.supp x v h1).2)
    rw [this, mul_zero]
  have hi : ∀ g, Slice F R P g → Integrable (fun v => en v * g x v) := by
    intro g hg
    have hc : Continuous (fun v => en v * g x v) :=
      (contDiff_en.continuous (n := 0)).mul (hg.cont.comp (Continuous.prodMk_right x))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0 : E3) P) (e0 g hg))
  rw [rho, rho, ← integral_sub (hi g hg) (hi g' hg'), ← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := cb P)
      (fun v hv => by rw [e0 g hg v hv, e0 g' hg' v hv, sub_zero])]
  refine (norm_setIntegral_le_of_norm_le_const (C := (1 + |P|) * ε)
    (isCompact_closedBall (0 : E3) P).measure_lt_top fun v hv => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (en_pos v).le, Real.norm_eq_abs]
  have h1 : en v ≤ 1 + |P| := (en_le v).trans (by linarith [mem_cb.1 hv, le_abs_self P])
  exact mul_le_mul h1 (h x v) (abs_nonneg _) (by positivity)

end Est

theorem abs_DD_sub_le (F R P : ℝ) : ∃ C, 0 ≤ C ∧ ∀ g g', Slice F R P g → Slice F R P g' →
    ∀ ε, 0 ≤ ε → (∀ x v, |g x v - g' x v| ≤ ε) → ∀ x, |DD g x - DD g' x| ≤ C * ε := by
  obtain ⟨C, hC, h1⟩ := Est.abs_rho_sub_le F R P
  refine ⟨8 * π * (R ^ 2 * C), by positivity, fun g g' hg hg' ε hε h x => ?_⟩
  have hc := hg.rho_cont
  have hc' := hg'.rho_cont
  have e : DD g x - DD g' x = -(8 * π) * ∫ s in (0:ℝ)..1, ‖x‖ ^ 2 * (s ^ 2 * rho g (s • x) - s ^ 2 * rho g' (s • x)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [DD, mm]
    ring
  have b : ‖∫ s in (0:ℝ)..1, ‖x‖ ^ 2 * (s ^ 2 * rho g (s • x) - s ^ 2 * rho g' (s • x))‖
      ≤ (R ^ 2 * (C * ε)) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hn : ‖s • x‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1.le]
    have e1 : ‖x‖ ^ 2 * (s ^ 2 * rho g (s • x) - s ^ 2 * rho g' (s • x))
        = ‖s • x‖ ^ 2 * (rho g (s • x) - rho g' (s • x)) := by rw [hn]; ring
    rw [e1]
    by_cases hR : ‖s • x‖ ≤ R
    · rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
      have := h1 g g' hg hg' ε hε h (s • x)
      gcongr
    · rw [hg.rho_supp _ (not_le.1 hR), hg'.rho_supp _ (not_le.1 hR)]
      simp only [sub_zero, mul_zero, norm_zero]
      positivity
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 8 * π), ← Real.norm_eq_abs]
  calc _ ≤ 8 * π * ((R ^ 2 * (C * ε)) * |1 - 0|) := by gcongr
    _ = _ := by simp; ring

theorem Adm.lim {F R P δ : ℝ} (hδ : 0 < δ) (u : ℕ → E3 × E3 → ℝ) (g : E3 × E3 → ℝ)
    (hu : ∀ n, Adm F R P δ (u n)) (hlim : TendstoUniformly u g atTop) : Adm F R P δ g := by
  have hp : ∀ z, Tendsto (fun n => u n z) atTop (𝓝 (g z)) := fun z => hlim.tendsto_at z
  have hs : Slice F R P (cur g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hlim.continuous (Frequently.of_forall fun n => (hu n).slice.cont)
    · exact fun x v => ge_of_tendsto' (hp (x, v)) fun n => (hu n).slice.nonneg x v
    · exact fun x v => le_of_tendsto' (hp (x, v)) fun n => (hu n).slice.le_F x v
    · intro A x v
      refine tendsto_nhds_unique (hp (A x, A v)) ((hp (x, v)).congr fun n => ?_)
      exact ((hu n).slice.symm A x v).symm
    · intro x v h
      obtain ⟨n, hn⟩ := ((hp (x, v)).eventually_ne h).exists
      exact (hu n).slice.supp x v hn
  refine ⟨hs, fun x => ?_⟩
  obtain ⟨C, hC, h1⟩ := abs_DD_sub_le F R P
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hε : 0 < η / (C + 1) := by positivity
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hlim _ hε).exists
  have h2 := h1 (cur (u n)) (cur g) (hu n).slice hs _ hε.le (fun x v => by
    have := hn (x, v)
    rw [dist_comm, Real.dist_eq] at this
    exact this.le) x
  have h3 : C * (η / (C + 1)) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  linarith [(hu n).dd x, (abs_le.1 h2).2]

namespace Est

theorem toACls {F R P δ G : ℝ} {g : E3 × E3 → ℝ} (h : Cls F R P δ G g) : ACls F R P δ G g :=
  ⟨h.slice, h.dd, h.c1, h.bd⟩

theorem Kc_contDiff {F R P δ G : ℝ} (Q : ℝ) (hδ : 0 < δ) {g : E3 × E3 → ℝ} (h : Cls F R P δ G g) :
    ContDiff ℝ 1 (Kc Q (cur g)) :=
  (chi_contDiff Q (n := 1)).smul (h.slice.Kt_c1 h.c1 fun x => hδ.trans_le (h.dd x))

theorem Kc_eq_zero {Q : ℝ} (hQ : 0 ≤ Q) (g : E3 → E3 → ℝ) {z : E3 × E3} (hz : Q + 1 ≤ ‖z‖) : Kc Q g z = 0 := by
  rw [Kc, chi_eq_zero hQ hz, zero_smul]

theorem fderiv_Kc_eq_zero {F R P δ G : ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (hδ : 0 < δ) {g : E3 × E3 → ℝ}
    (h : Cls F R P δ G g) {z : E3 × E3} (hz : Q + 1 ≤ ‖z‖) : fderiv ℝ (Kc Q (cur g)) z = 0 := by
  have h1 := ((chi_contDiff Q (n := 1)).differentiable one_ne_zero z).hasFDerivAt
  have h2 := ((h.slice.Kt_c1 h.c1 fun x => hδ.trans_le (h.dd x)).differentiable one_ne_zero z).hasFDerivAt
  have hm : IsLocalMin (chi Q) z := Eventually.of_forall fun y => by
    rw [chi_eq_zero hQ hz]
    exact (chi_mem Q y).1
  have h3 : fderiv ℝ (Kc Q (cur g)) z = _ := (h1.smul h2).fderiv
  rw [h3, hm.fderiv_eq_zero, chi_eq_zero hQ hz]
  ext y <;> simp

theorem estimates_aux (F R P δ G Q : ℝ) (hF : 0 ≤ F) (hR : 0 ≤ R) (hP : 0 ≤ P) (hδ : 0 < δ) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) : ∃ C, 0 ≤ C ∧
    (∀ g, Cls F R P δ G g → ContDiff ℝ 1 (Kc Q (cur g)) ∧
      ∀ z, ‖Kc Q (cur g) z‖ ≤ C ∧ ‖fderiv ℝ (Kc Q (cur g)) z‖ ≤ C) ∧
    (∀ g g', Cls F R P δ G g → Cls F R P δ G g' → ∀ ε, 0 ≤ ε → (∀ z, |g z - g' z| ≤ ε) →
      ∀ z, ‖Kc Q (cur g) z - Kc Q (cur g') z‖ ≤ C * ε) ∧
    (∀ g g', Cls F R P δ G g → Cls F R P δ G g' → ∀ ε N, 0 ≤ ε → 0 ≤ N →
      (∀ z, |g z - g' z| ≤ ε) →
      (∀ z z', ‖fderiv ℝ g z - fderiv ℝ g' z'‖ ≤ ε + N * ‖z - z'‖) →
      ∀ z z', ‖fderiv ℝ (Kc Q (cur g)) z - fderiv ℝ (Kc Q (cur g')) z'‖
        ≤ C * (ε + (N + 1) * ‖z - z'‖)) := by
  have hc := TP1.const (S := ACls F R P δ G) (𝓡 := R0) (𝓡' := R1) (chi_contDiff Q (n := 2))
    (isCompact_closedBall (0 : E3 × E3) (Q + 1 + 1)) (convex_closedBall _ _)
  obtain ⟨Φ', d, a, b⟩ := hc.smul R1_R0 (tp1_Kt (P := P) hF hR hδ hG (Q + 1 + 1))
  have hd : ∀ g, ACls F R P δ G g → ∀ z, fderiv ℝ (Kc Q (cur g)) z = Φ' g z := fun g hg z => (d g hg z).fderiv
  have toC : ∀ {g}, ACls F R P δ G g → Cls F R P δ G g := fun h => ⟨⟨h.slice, h.dd⟩, h.c1, h.bd⟩
  obtain ⟨C1, hC1, a1, a2⟩ := TP.extend (Φ := fun g z => Kc Q (cur g) z) a
    fun g _ z hz => Kc_eq_zero hQ (cur g) hz
  obtain ⟨C2, hC2, b1, b2⟩ := TP.extend (Φ := fun g z => fderiv ℝ (Kc Q (cur g)) z)
    (b.congr fun g hg z _ => hd g hg z) fun g hg z hz => fderiv_Kc_eq_zero hQ hδ (toC hg) hz
  refine ⟨C1 + C2, by positivity, ?_, ?_, ?_⟩
  · intro g hg
    exact ⟨Kc_contDiff Q hδ hg, fun z => ⟨(a1 g (toACls hg) z (mem_univ z)).trans (by linarith),
      (b1 g (toACls hg) z (mem_univ z)).trans (by linarith)⟩⟩
  · intro g g' hg hg' ε hε h z
    refine (a2 g g' ε 0 (toACls hg) (toACls hg') hε le_rfl h z (mem_univ z) z (mem_univ z)).trans ?_
    rw [sub_self, norm_zero, mul_zero, add_zero]
    gcongr
    linarith
  · intro g g' hg hg' ε N hε hN h h' z z'
    refine (b2 g g' ε N (toACls hg) (toACls hg') hε hN ⟨h, h'⟩ z (mem_univ z) z' (mem_univ z')).trans ?_
    have := mod_nonneg hε hN (norm_nonneg (z - z'))
    gcongr
    linarith

end Est

theorem estimates (F R P δ G Q : ℝ) (hF : 0 ≤ F) (hR : 0 ≤ R) (hP : 0 ≤ P) (hδ : 0 < δ) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) : ∃ C, 0 ≤ C ∧
    (∀ g, Cls F R P δ G g → ContDiff ℝ 1 (Kc Q (cur g)) ∧
      ∀ z, ‖Kc Q (cur g) z‖ ≤ C ∧ ‖fderiv ℝ (Kc Q (cur g)) z‖ ≤ C) ∧
    (∀ g g', Cls F R P δ G g → Cls F R P δ G g' → ∀ ε, 0 ≤ ε → (∀ z, |g z - g' z| ≤ ε) →
      ∀ z, ‖Kc Q (cur g) z - Kc Q (cur g') z‖ ≤ C * ε) ∧
    (∀ g g', Cls F R P δ G g → Cls F R P δ G g' → ∀ ε N, 0 ≤ ε → 0 ≤ N →
      (∀ z, |g z - g' z| ≤ ε) →
      (∀ z z', ‖fderiv ℝ g z - fderiv ℝ g' z'‖ ≤ ε + N * ‖z - z'‖) →
      ∀ z z', ‖fderiv ℝ (Kc Q (cur g)) z - fderiv ℝ (Kc Q (cur g')) z'‖
        ≤ C * (ε + (N + 1) * ‖z - z'‖)) :=
  Est.estimates_aux F R P δ G Q hF hR hP hδ hG hQ

end EV
