import EinsteinVlasov.Energy
import EinsteinVlasov.ODE

/-! # Future causal geodesic completeness and the characteristics of the Vlasov equation -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

private def Persists (g : Spacetime → Bil Spacetime) : Prop :=
  ∀ (lam : ℝ → ℝ) (γ P : ℝ → Spacetime) (a b s₀ : ℝ),
    (∀ s ∈ Icc a b, 0 < (P s).1 → 0 < lam s) → IsPregeodesicOn g lam γ P (Icc a b) →
    (∀ s ∈ Icc a b, 0 ≤ (γ s).1) → s₀ ∈ Icc a b → FutureCausal g (γ s₀) (P s₀) →
    ∀ s ∈ Icc a b, FutureCausal g (γ s) (P s)

private def Growth (g : Spacetime → Bil Spacetime) (κ : ℝ) : Prop :=
  ∀ (lam : ℝ → ℝ) (γ P : ℝ → Spacetime) (a b : ℝ), a ≤ b →
      (∀ s ∈ Icc a b, 0 < lam s) → IsPregeodesicOn g lam γ P (Icc a b) →
      (∀ s ∈ Icc a b, 0 ≤ (γ s).1) → (∀ s ∈ Icc a b, FutureCausal g (γ s) (P s)) →
      -(g (γ b) (P b) dt) ≤ Real.exp κ * ((1 + (γ b).1) / (1 + (γ a).1)) ^ κ
          * -(g (γ a) (P a) dt) ∧
      -(g (γ a) (P a) dt) ≤ Real.exp κ * ((1 + (γ b).1) / (1 + (γ a).1)) ^ κ
          * -(g (γ b) (P b) dt)

private lemma hdwa_fst {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {y : ℝ → A × B} {y' : A × B} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt y y' S s) : HasDerivWithinAt (fun σ => (y σ).1) y'.1 S s :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivWithinAt s h

private lemma hdwa_snd {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {y : ℝ → A × B} {y' : A × B} {S : Set ℝ} {s : ℝ}
    (h : HasDerivWithinAt y y' S s) : HasDerivWithinAt (fun σ => (y σ).2) y'.2 S s :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivWithinAt s h

private lemma mono_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (h' : ∀ s ∈ Ioo a b, 0 ≤ f' s) : MonotoneOn f (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc a b)
    (fun s hs => (h s hs).continuousWithinAt) ?_ ?_
  · intro s hs; exact (h s (interior_subset hs)).mono interior_subset
  · intro s hs; rw [interior_Icc] at hs; exact h' s hs

private lemma anti_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (h' : ∀ s ∈ Ioo a b, f' s ≤ 0) : AntitoneOn f (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc a b)
    (fun s hs => (h s hs).continuousWithinAt) ?_ ?_
  · intro s hs; exact (h s (interior_subset hs)).mono interior_subset
  · intro s hs; rw [interior_Icc] at hs; exact h' s hs

private lemma IsPregeodesicOn.mono {g : Spacetime → Bil Spacetime} {lam : ℝ → ℝ}
    {γ P : ℝ → Spacetime} {S S' : Set ℝ} (h : IsPregeodesicOn g lam γ P S) (hS : S' ⊆ S) :
    IsPregeodesicOn g lam γ P S' := fun s hs =>
  ⟨(h s (hS hs)).1.mono hS, (h s (hS hs)).2.mono hS⟩

/-- First failure argument. If `P.1` is continuous and `P.1 > 0` on `[0, c)` implies `P.1 c > 0`,
then `P.1 > 0` everywhere. -/
private lemma pos_of_first_failure {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Icc 0 c))
    (h : ∀ s ∈ Icc 0 c, (∀ σ ∈ Ico 0 s, 0 < f σ) → 0 < f s) : ∀ s ∈ Icc 0 c, 0 < f s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s₁, hs₁, hfs₁⟩ := hcon
  have hcl : IsClosed (Icc 0 c ∩ f ⁻¹' Iic 0) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hcomp : IsCompact (Icc 0 c ∩ f ⁻¹' Iic 0) :=
    isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨m, hm⟩ := hcomp.exists_isLeast ⟨s₁, hs₁, hfs₁⟩
  have h1 := h m hm.1.1 (fun σ hσ => by
    by_contra hneg
    have := hm.2 ⟨⟨hσ.1, hσ.2.le.trans hm.1.1.2⟩, not_lt.mp hneg⟩
    exact absurd hσ.2 (not_lt.mpr this))
  exact absurd hm.1.2 (not_le.mpr h1)

/-- Geodesics starting future causal in `{t ≥ 0}` stay so. -/
private lemma geod_causal {g : Spacetime → Bil Spacetime} (hP : Persists g) {γ P : ℝ → Spacetime}
    {c : ℝ} (hc : 0 ≤ c) (hγ : IsPregeodesicOn g (fun _ => 1) γ P (Icc 0 c)) (h0 : 0 ≤ (γ 0).1)
    (hF : FutureCausal g (γ 0) (P 0)) :
    MonotoneOn (fun s => (γ s).1) (Icc 0 c) ∧ (∀ s ∈ Icc 0 c, 0 ≤ (γ s).1) ∧
      ∀ s ∈ Icc 0 c, FutureCausal g (γ s) (P s) := by
  have hmono : ∀ s ∈ Icc 0 c, (∀ σ ∈ Ico 0 s, 0 < (P σ).1) →
      MonotoneOn (fun s => (γ s).1) (Icc 0 s) := by
    intro s hs hpos
    refine mono_of_deriv (f' := fun s => (P s).1) (fun σ hσ => ?_)
      (fun σ hσ => (hpos σ ⟨hσ.1.le, hσ.2⟩).le)
    have := hdwa_fst ((hγ.mono (Icc_subset_Icc le_rfl hs.2)) σ hσ).1
    simpa using this
  have hnn : ∀ s ∈ Icc 0 c, (∀ σ ∈ Ico 0 s, 0 < (P σ).1) → ∀ σ ∈ Icc 0 s, 0 ≤ (γ σ).1 := by
    intro s hs hpos σ hσ
    exact h0.trans (hmono s hs hpos ⟨le_rfl, hs.1⟩ hσ hσ.1)
  have hcaus : ∀ s ∈ Icc 0 c, (∀ σ ∈ Ico 0 s, 0 < (P σ).1) →
      ∀ σ ∈ Icc 0 s, FutureCausal g (γ σ) (P σ) := by
    intro s hs hpos
    exact hP _ γ P 0 s 0 (fun _ _ _ => one_pos) (hγ.mono (Icc_subset_Icc le_rfl hs.2))
      (hnn s hs hpos) ⟨le_rfl, hs.1⟩ hF
  have hpos : ∀ s ∈ Icc 0 c, 0 < (P s).1 :=
    pos_of_first_failure (fun s hs => (hdwa_fst (hγ s hs).2).continuousWithinAt)
      (fun s hs hpos => (hcaus s hs hpos s ⟨hs.1, le_rfl⟩).2)
  have hcc : c ∈ Icc 0 c := ⟨hc, le_rfl⟩
  have hpos' : ∀ σ ∈ Ico 0 c, 0 < (P σ).1 := fun σ hσ => hpos σ ⟨hσ.1, hσ.2.le⟩
  exact ⟨hmono c hcc hpos', hnn c hcc hpos', hcaus c hcc hpos'⟩

private lemma ratio_rpow_le {a b κ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hκ' : κ ≤ 1) :
    ((1 + b) / (1 + a)) ^ κ ≤ 1 + b := by
  have h1 : 1 ≤ (1 + b) / (1 + a) := by rw [le_div_iff₀ (by linarith)]; linarith
  calc ((1 + b) / (1 + a)) ^ κ ≤ ((1 + b) / (1 + a)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hκ'
    _ = (1 + b) / (1 + a) := Real.rpow_one _
    _ ≤ 1 + b := div_le_self (by linarith) (by linarith)

/-- A priori bound for affine geodesics. -/
private lemma geod_bound {g : Spacetime → Bil Spacetime} {κ : ℝ}
    (hnear : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100) (hG : Growth g κ)
    (hκ' : κ ≤ 1) {γ P : ℝ → Spacetime} {c K : ℝ} (hc : 0 ≤ c)
    (hγ : IsPregeodesicOn g (fun _ => 1) γ P (Icc 0 c))
    (hmono : MonotoneOn (fun s => (γ s).1) (Icc 0 c)) (hnn : ∀ s ∈ Icc 0 c, 0 ≤ (γ s).1)
    (hF : ∀ s ∈ Icc 0 c, FutureCausal g (γ s) (P s))
    (hK : K = 2 * Real.exp 1 * -(g (γ 0) (P 0) dt)) :
    ∀ s ∈ Icc 0 c, ‖P s‖ ≤ 2 * (K * ((1 + (γ 0).1) * Real.exp (K * c))) ∧
      ‖γ s - γ 0‖ ≤ 2 * (K * ((1 + (γ 0).1) * Real.exp (K * c))) * c := by
  have h0 : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc⟩
  have hE0 : 0 ≤ -(g (γ 0) (P 0) dt) :=
    le_trans (by linarith [(hF 0 h0).2]) (le_neg_dt_of_causal (hnear _ (hnn 0 h0)) (hF 0 h0).1 (hF 0 h0).2.le)
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hP1 : ∀ s ∈ Icc 0 c, (P s).1 ≤ K * (1 + (γ s).1) := by
    intro s hs
    have h1 := le_neg_dt_of_causal (hnear _ (hnn s hs)) (hF s hs).1 (hF s hs).2.le
    have hsub : Icc 0 s ⊆ Icc 0 c := Icc_subset_Icc le_rfl hs.2
    have h2 := (hG _ γ P 0 s hs.1 (fun _ _ => one_pos) (hγ.mono hsub)
      (fun σ hσ => hnn σ (hsub hσ)) (fun σ hσ => hF σ (hsub hσ))).1
    have h3 := ratio_rpow_le (hnn 0 h0) (hmono h0 hs hs.1) hκ'
    have h4 : Real.exp κ * ((1 + (γ s).1) / (1 + (γ 0).1)) ^ κ * -(g (γ 0) (P 0) dt) ≤
        Real.exp 1 * (1 + (γ s).1) * -(g (γ 0) (P 0) dt) := by
      refine mul_le_mul_of_nonneg_right ?_ hE0
      refine mul_le_mul (Real.exp_le_exp.mpr hκ') h3 ?_ (Real.exp_pos _).le
      have := hnn s hs; have := hnn 0 h0; positivity
    rw [hK]; linarith
  have hanti : AntitoneOn (fun s => (1 + (γ s).1) * Real.exp (-(K * s))) (Icc 0 c) := by
    refine anti_of_deriv (f' := fun s => (P s).1 * Real.exp (-(K * s)) +
      (1 + (γ s).1) * (Real.exp (-(K * s)) * (-(K * 1)))) (fun s hs => ?_) (fun s hs => ?_)
    · have h1 := hdwa_fst (hγ s hs).1
      simp only [one_smul] at h1
      exact (h1.const_add 1).mul (((hasDerivWithinAt_id s _).const_mul K).neg.exp)
    · have := hP1 s ⟨hs.1.le, hs.2.le⟩
      have h2 : (P s).1 * Real.exp (-(K * s)) + (1 + (γ s).1) * (Real.exp (-(K * s)) * (-(K * 1)))
        = ((P s).1 - K * (1 + (γ s).1)) * Real.exp (-(K * s)) := by ring
      rw [h2]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have ht : ∀ s ∈ Icc 0 c, 1 + (γ s).1 ≤ (1 + (γ 0).1) * Real.exp (K * c) := by
    intro s hs
    have h1 := hanti h0 hs hs.1
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h1
    have h2 : 1 + (γ s).1 = (1 + (γ s).1) * Real.exp (-(K * s)) * Real.exp (K * s) := by
      rw [mul_assoc, ← Real.exp_add]; simp
    rw [h2]
    have := hnn 0 h0
    refine mul_le_mul h1 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK0))
      (Real.exp_pos _).le (by linarith)
  have hP : ∀ s ∈ Icc 0 c, ‖P s‖ ≤ 2 * (K * ((1 + (γ 0).1) * Real.exp (K * c))) := by
    intro s hs
    refine (norm_le_of_causal (hnear _ (hnn s hs)) (hF s hs).1 (hF s hs).2.le).trans ?_
    have := (hP1 s hs).trans (mul_le_mul_of_nonneg_left (ht s hs) hK0)
    linarith
  intro s hs
  refine ⟨hP s hs, ?_⟩
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (f' := P) (a := 0) (b := c)
    (fun σ hσ => by simpa using (hγ σ hσ).1) (fun σ hσ => hP σ ⟨hσ.1, hσ.2.le⟩) s hs
  refine h1.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) ?_)
  exact (norm_nonneg _).trans (hP s hs)

private lemma MetricDecay.near {g : Spacetime → Bil Spacetime} {ε δ : ℝ} (hg : MetricDecay g ε δ)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100) (hδ : δ ≤ 1) :
    ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100 := fun _ hz =>
  (hg.norm_sub_eta_le hε hδ hz).trans hε'

private lemma isCompact_box (R R' m : ℝ) : IsCompact {y : Spacetime × Spacetime |
    0 ≤ y.1.1 ∧ ‖y.1‖ ≤ R ∧ ‖y.2‖ ≤ R' ∧ m ≤ y.2.1} := by
  have hc : IsCompact (Metric.closedBall (0 : Spacetime) R ×ˢ Metric.closedBall (0 : Spacetime) R') :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine hc.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {y : Spacetime × Spacetime | 0 ≤ y.1.1} :=
      isClosed_le continuous_const (by fun_prop)
    have h2 : IsClosed {y : Spacetime × Spacetime | ‖y.1‖ ≤ R} :=
      isClosed_le (by fun_prop) continuous_const
    have h3 : IsClosed {y : Spacetime × Spacetime | ‖y.2‖ ≤ R'} :=
      isClosed_le (by fun_prop) continuous_const
    have h4 : IsClosed {y : Spacetime × Spacetime | m ≤ y.2.1} :=
      isClosed_le continuous_const (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  · rintro y ⟨-, h1, h2, -⟩
    exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Geodesic completeness.** A metric with the decay rates `MetricDecay` and small size is future
causally geodesically complete. -/
theorem futureCausallyGeodesicallyComplete_of_decay : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ (g : Spacetime → Bil Spacetime) (ε δ : ℝ), 0 ≤ ε → ε ≤ ε₀ → 0 ≤ δ → δ ≤ 1 / 8 →
      MetricDecay g ε δ → FutureCausallyGeodesicallyComplete g := by
  obtain ⟨ε₁, C, hε₁, hε₁', hC, hgrow⟩ := energy_growth
  obtain ⟨ε₂, hε₂, hε₂', hpers⟩ := futureCausal_persists
  refine ⟨min (min ε₁ ε₂) (1 / C), by positivity, ?_⟩
  intro g ε δ hε hεle hδ hδ' hg z v hz hv
  have hε1 : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : C * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hεle.trans (min_le_right _ _)) hC.le
    rwa [mul_one_div_cancel hC.ne'] at this
  have hP : Persists g := fun lam γ P a b s₀ => hpers g ε δ lam γ P a b s₀ hε hε2 hδ hδ' hg
  have hG : Growth g (C * ε) := fun lam γ P a b => hgrow g ε δ lam γ P a b hε hε1 hδ hδ' hg
  have hnear := hg.near hε (hε1.trans hε₁') (by linarith)
  set K : ℝ := 2 * Real.exp 1 * -(g z v dt) with hK
  set R : ℝ → ℝ := fun T => 2 * (K * ((1 + z.1) * Real.exp (K * T))) with hR
  have hK0 : 0 ≤ K := by
    have := le_neg_dt_of_causal (hnear z hz) hv.1 hv.2.le
    have h2 := hv.2
    rw [hK]; exact mul_nonneg (by positivity) (by linarith)
  have hRmono : ∀ {c b : ℝ}, c ≤ b → R c ≤ R b := by
    intro c b hcb
    simp only [hR]
    gcongr
  have hR0 : ∀ c, 0 ≤ R c := by intro c; simp only [hR]; positivity
  let F : Spacetime × Spacetime → Spacetime × Spacetime := fun y => (y.2, accel g y.1 y.2)
  -- a priori bound on closed intervals
  have key : ∀ c : ℝ, 0 ≤ c → ∀ y : ℝ → Spacetime × Spacetime, y 0 = (z, v) →
      (∀ s ∈ Icc 0 c, HasDerivWithinAt y (F (y s)) (Icc 0 c) s) →
      ∀ s ∈ Icc 0 c, 0 ≤ (y s).1.1 ∧ ‖(y s).2‖ ≤ R c ∧ ‖(y s).1 - z‖ ≤ R c * c := by
    intro c hc y hy0 hy
    have hγ : IsPregeodesicOn g (fun _ => 1) (fun s => (y s).1) (fun s => (y s).2) (Icc 0 c) := by
      intro s hs
      simp only [one_smul]
      exact ⟨hdwa_fst (hy s hs), hdwa_snd (hy s hs)⟩
    obtain ⟨h1, h2, h3⟩ := geod_causal hP hc hγ (by simpa [hy0] using hz) (by simpa [hy0] using hv)
    have h4 := geod_bound (K := K) hnear hG hε3 hc hγ h1 h2 h3 (by simp [hy0, hK])
    intro s hs
    have h5 := h4 s hs
    simp only [hy0] at h5
    exact ⟨h2 s hs, h5.1, h5.2⟩
  have hex := ode_exists_Ici (F := F) (x₀ := (z, v))
    (C := fun T => {y : Spacetime × Spacetime | 0 ≤ y.1.1 ∧ ‖y.1‖ ≤ ‖z‖ + R T * T ∧
      ‖y.2‖ ≤ ‖v‖ + R T ∧ -(‖v‖ + R T) ≤ y.2.1})
    (fun T _ => isCompact_box _ _ _) ?_ ?_ ?_
  · obtain ⟨y, hy0, hy⟩ := hex
    refine ⟨fun s => (y s).1, fun s => (y s).2, by simp [hy0], by simp [hy0], ?_, ?_⟩
    · intro s hs
      exact ⟨hdwa_fst (hy s hs), hdwa_snd (hy s hs)⟩
    · intro s hs
      exact (key s hs y hy0 (fun σ hσ => (hy σ hσ.1).mono Icc_subset_Ici_self) s
        ⟨hs, le_rfl⟩).1
  · intro T _ x hx
    have h1 := contDiffAt_accel (g := g) (z := x.1) (hnear _ hx.1) (hg.smooth _ hx.1) x.2
    exact contDiffAt_snd.prodMk h1
  · intro T hT
    have h1 := hR0 T
    refine ⟨hz, by simp only [le_add_iff_nonneg_right]; positivity, by simpa using h1, ?_⟩
    have := hv.2
    have h3 := norm_nonneg v
    show -(‖v‖ + R T) ≤ v.1
    linarith
  · intro b hb y hy0 hy s hs
    have h1 := key s hs.1 y hy0 (fun σ hσ => (hy σ ⟨hσ.1, hσ.2.trans_lt hs.2⟩).mono
      (fun τ hτ => ⟨hτ.1, hτ.2.trans_lt hs.2⟩)) s ⟨hs.1, le_rfl⟩
    have h2 := hRmono hs.2.le
    have h3 : ‖(y s).2‖ ≤ ‖v‖ + R b := by linarith [norm_nonneg v, h1.2.1]
    refine ⟨h1.1, ?_, h3, ?_⟩
    · have h4 : R s * s ≤ R b * b := mul_le_mul h2 hs.2.le hs.1 (hR0 b)
      have h5 : ‖(y s).1‖ ≤ ‖z‖ + ‖(y s).1 - z‖ := norm_le_norm_add_norm_sub' _ _
      linarith [h1.2.2]
    · have h4 : |(y s).2.1| ≤ ‖(y s).2‖ := norm_fst_le (y s).2
      linarith [neg_abs_le (y s).2.1]

/-- A characteristic of the Vlasov equation for particles of mass `m`: a future directed geodesic
on the mass shell, parametrised by coordinate time. -/
structure IsCharacteristicOn (m : ℝ) (g : Spacetime → Bil Spacetime) (γ P : ℝ → Spacetime)
    (S : Set ℝ) : Prop where
  pregeodesic : IsPregeodesicOn g (fun s => ((P s).1)⁻¹) γ P S
  time : ∀ s ∈ S, (γ s).1 = s
  future : ∀ s ∈ S, 0 < (P s).1
  shell : ∀ s ∈ S, g (γ s) (P s) (P s) = -m ^ 2

/-- The backward vector field in coordinate time. -/
private def backField (g : Spacetime → Bil Spacetime) (y : Spacetime × Spacetime) :
    Spacetime × Spacetime :=
  (-((y.2.1)⁻¹ • y.2), -((y.2.1)⁻¹ • accel g y.1 y.2))

private lemma hdwa_reflect {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {y : ℝ → A}
    {y' : A} {t s σ : ℝ} (h : HasDerivWithinAt y (-y') (Icc 0 s) (t - σ)) :
    HasDerivWithinAt (fun σ => y (t - σ)) y' (Icc (t - s) t) σ := by
  have h1 : HasDerivWithinAt (fun σ : ℝ => t - σ) (-1) (Icc (t - s) t) σ :=
    (hasDerivWithinAt_id σ _).const_sub t
  have h2 := HasDerivWithinAt.scomp (h := fun σ : ℝ => t - σ) σ h h1
    (fun τ hτ => ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
  simpa [Function.comp_def] using h2

private lemma back_pregeod {g : Spacetime → Bil Spacetime} {y : ℝ → Spacetime × Spacetime}
    {t s : ℝ} (hy : ∀ σ ∈ Icc 0 s, HasDerivWithinAt y (backField g (y σ)) (Icc 0 s) σ) :
    IsPregeodesicOn g (fun σ => ((y (t - σ)).2.1)⁻¹) (fun σ => (y (t - σ)).1)
      (fun σ => (y (t - σ)).2) (Icc (t - s) t) := by
  intro σ hσ
  have h := hy (t - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  exact ⟨hdwa_reflect (y := fun σ => (y σ).1) (hdwa_fst h),
    hdwa_reflect (y := fun σ => (y σ).2) (hdwa_snd h)⟩

/-- Backward solutions stay future causal, and the time component is the coordinate time. -/
private lemma back_causal {g : Spacetime → Bil Spacetime} (hP : Persists g)
    {y : ℝ → Spacetime × Spacetime} {t c : ℝ} (hct : c ≤ t)
    (hy : ∀ s ∈ Icc 0 c, HasDerivWithinAt y (backField g (y s)) (Icc 0 c) s)
    (h0 : (y 0).1.1 = t) (hF : FutureCausal g (y 0).1 (y 0).2) :
    ∀ s ∈ Icc 0 c, (y s).1.1 = t - s ∧ FutureCausal g (y s).1 (y s).2 := by
  have htime : ∀ s ∈ Icc 0 c, (∀ σ ∈ Ico 0 s, 0 < (y σ).2.1) →
      ∀ σ ∈ Icc 0 s, (y σ).1.1 = t - σ := by
    intro s hs hpos σ hσ
    have hsub : Icc 0 s ⊆ Icc 0 c := Icc_subset_Icc le_rfl hs.2
    have hd : ∀ τ ∈ Icc 0 s, HasDerivWithinAt (fun τ => (y τ).1.1 + τ)
        (-(((y τ).2.1)⁻¹ * (y τ).2.1) + 1) (Icc 0 s) τ := fun τ hτ =>
      (hdwa_fst (hdwa_fst ((hy τ (hsub hτ)).mono hsub))).add (hasDerivWithinAt_id τ _)
    have := constant_of_has_deriv_right_zero (f := fun τ => (y τ).1.1 + τ) (a := 0) (b := s)
      (fun τ hτ => (hd τ hτ).continuousWithinAt) (fun τ hτ => by
        have h1 := (hd τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hτ)
        rwa [inv_mul_cancel₀ (hpos τ hτ).ne', neg_add_cancel] at h1) σ hσ
    simp only [add_zero, h0] at this
    linarith
  have hcaus : ∀ s ∈ Icc 0 c, (∀ σ ∈ Ico 0 s, 0 < (y σ).2.1) →
      FutureCausal g (y s).1 (y s).2 := by
    intro s hs hpos
    have hsub : Icc 0 s ⊆ Icc 0 c := Icc_subset_Icc le_rfl hs.2
    have h1 := hP _ _ _ (t - s) t t (fun σ _ hσ => inv_pos.mpr hσ)
      (back_pregeod (t := t) (fun σ hσ => (hy σ (hsub hσ)).mono hsub)) (fun σ hσ => by
        have := htime s hs hpos (t - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
        show 0 ≤ (y (t - σ)).1.1
        rw [this]; linarith [hσ.1, hs.2]) ⟨by linarith [hs.1], le_rfl⟩ (by simpa using hF)
      (t - s) ⟨le_rfl, by linarith [hs.1]⟩
    simpa using h1
  have hpos : ∀ s ∈ Icc 0 c, 0 < (y s).2.1 :=
    pos_of_first_failure (fun s hs => (hdwa_fst (hdwa_snd (hy s hs))).continuousWithinAt)
      (fun s hs hpos => (hcaus s hs hpos).2)
  intro s hs
  have hpos' : ∀ σ ∈ Ico 0 s, 0 < (y σ).2.1 := fun σ hσ => hpos σ ⟨hσ.1, hσ.2.le.trans hs.2⟩
  exact ⟨htime s hs hpos' s ⟨hs.1, le_rfl⟩, hcaus s hs hpos'⟩

private lemma momentum_bounds {g : Spacetime → Bil Spacetime} {z v : Spacetime} {e M : ℝ}
    (hz : ‖g z - eta‖ ≤ 1 / 100) (hv : FutureCausal g z v) (hM : 0 < M)
    (h1 : -(g z v dt) ≤ M * e) (h2 : e ≤ M * -(g z v dt)) :
    ‖v‖ ≤ 4 * M * e ∧ e / (2 * M) ≤ v.1 := by
  have h3 := norm_le_of_causal hz hv.1 hv.2.le
  have h4 := le_neg_dt_of_causal hz hv.1 hv.2.le
  have h5 := neg_dt_le_of_causal hz hv.1 hv.2.le
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h5 hM.le
  linarith

private lemma back_bound {g : Spacetime → Bil Spacetime} {κ : ℝ}
    (hnear : ∀ z : Spacetime, 0 ≤ z.1 → ‖g z - eta‖ ≤ 1 / 100) (hG : Growth g κ)
    (hκ' : κ ≤ 1) {y : ℝ → Spacetime × Spacetime} {t c : ℝ} (hct : c ≤ t)
    (hy : ∀ s ∈ Icc 0 c, HasDerivWithinAt y (backField g (y s)) (Icc 0 c) s)
    (hF : ∀ s ∈ Icc 0 c, (y s).1.1 = t - s ∧ FutureCausal g (y s).1 (y s).2) :
    ∀ s ∈ Icc 0 c, ‖(y s).1 - (y 0).1‖ ≤ 2 * t ∧
      ‖(y s).2‖ ≤ 4 * (Real.exp 1 * (1 + t)) * -(g (y 0).1 (y 0).2 dt) ∧
      -(g (y 0).1 (y 0).2 dt) / (2 * (Real.exp 1 * (1 + t))) ≤ (y s).2.1 := by
  intro s hs
  have hsub : Icc 0 s ⊆ Icc 0 c := Icc_subset_Icc le_rfl hs.2
  have hnn : ∀ s ∈ Icc 0 c, 0 ≤ (y s).1.1 := fun s hs => by
    rw [(hF s hs).1]; linarith [hs.2]
  have ht : 0 ≤ t := hs.1.trans (hs.2.trans hct)
  have hmem : ∀ σ ∈ Icc (t - s) t, t - σ ∈ Icc 0 c := fun σ hσ =>
    ⟨by linarith [hσ.2], by linarith [hσ.1, hs.2]⟩
  constructor
  · have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => (y s).1)
      (f' := fun s => (backField g (y s)).1) (C := 2) (a := 0) (b := c)
      (fun σ hσ => hdwa_fst (hy σ hσ)) (fun σ hσ => by
        have hσ' := Ico_subset_Icc_self hσ
        have h2 := norm_le_of_causal (hnear _ (hnn σ hσ')) (hF σ hσ').2.1 (hF σ hσ').2.2.le
        have h3 := (hF σ hσ').2.2
        simp only [backField]
        rw [norm_neg, norm_smul, norm_inv, Real.norm_of_nonneg h3.le, inv_mul_le_iff₀ h3]
        linarith) s hs
    refine h1.trans ?_
    linarith [hs.2]
  · obtain ⟨h1, h2⟩ := hG _ _ _ (t - s) t (by linarith [hs.1])
      (fun σ hσ => inv_pos.mpr (hF _ (hmem σ hσ)).2.2)
      (back_pregeod (t := t) (fun σ hσ => (hy σ (hsub hσ)).mono hsub))
      (fun σ hσ => hnn _ (hmem σ hσ)) (fun σ hσ => (hF _ (hmem σ hσ)).2)
    simp only [sub_self, sub_sub_cancel] at h1 h2
    have h00 : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hs.1.trans hs.2⟩
    have h3 : ((1 + (y 0).1.1) / (1 + (y s).1.1)) ^ κ ≤ 1 + (y 0).1.1 :=
      ratio_rpow_le (hnn s hs) (by rw [(hF s hs).1, (hF 0 h00).1]; linarith [hs.1]) hκ'
    have h4 : Real.exp κ * ((1 + (y 0).1.1) / (1 + (y s).1.1)) ^ κ ≤ Real.exp 1 * (1 + t) := by
      have h5 : (y 0).1.1 = t := by rw [(hF 0 h00).1]; ring
      rw [h5] at h3 ⊢
      refine mul_le_mul (Real.exp_le_exp.mpr hκ') h3 ?_ (Real.exp_pos _).le
      have := hnn s hs
      positivity
    have hE : ∀ σ ∈ Icc 0 c, 0 ≤ -(g (y σ).1 (y σ).2 dt) := fun σ hσ =>
      le_trans (by linarith [(hF σ hσ).2.2])
        (le_neg_dt_of_causal (hnear _ (hnn σ hσ)) (hF σ hσ).2.1 (hF σ hσ).2.2.le)
    exact momentum_bounds (hnear _ (hnn s hs)) (hF s hs).2 (by positivity)
      (h2.trans (mul_le_mul_of_nonneg_right h4 (hE 0 h00)))
      (h1.trans (mul_le_mul_of_nonneg_right h4 (hE s hs)))

/-- Through every point of the mass shell over `{t ≥ 0}` there is a characteristic which reaches
back to `{t = 0}`. -/
theorem exists_characteristic : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
    ∀ (m : ℝ) (g : Spacetime → Bil Spacetime) (ε δ : ℝ), 0 ≤ m → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ δ →
      δ ≤ 1 / 8 → MetricDecay g ε δ → ∀ (t : ℝ) (x p : Space), 0 ≤ t → (0 < m ∨ p ≠ 0) →
      ∃ γ P : ℝ → Spacetime, IsCharacteristicOn m g γ P (Icc 0 t) ∧ γ t = (t, x) ∧
        P t = mom m g (t, x) p := by
  obtain ⟨ε₁, C, hε₁, hε₁', hC, hgrow⟩ := energy_growth
  obtain ⟨ε₂, hε₂, hε₂', hpers⟩ := futureCausal_persists
  refine ⟨min (min ε₁ ε₂) (1 / C), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hε₁'), ?_⟩
  intro m g ε δ hm hε hεle hδ hδ' hg t x p ht hp
  have hε1 : ε ≤ ε₁ := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ ε₂ := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : C * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hεle.trans (min_le_right _ _)) hC.le
    rwa [mul_one_div_cancel hC.ne'] at this
  have hP : Persists g := fun lam γ P a b s₀ => hpers g ε δ lam γ P a b s₀ hε hε2 hδ hδ' hg
  have hG : Growth g (C * ε) := fun lam γ P a b => hgrow g ε δ lam γ P a b hε hε1 hδ hδ' hg
  have hε4 : ε ≤ 1 / 100 := hε1.trans hε₁'
  have hnear := hg.near hε hε4 (by linarith)
  obtain ⟨hsh, hfut⟩ := mom_spec (g := g) (z := (t, x)) hm (hg.symm _ ht) (hnear _ ht) p hp
  set z : Spacetime := (t, x) with hz
  set v : Spacetime := mom m g z p with hv
  have hF : FutureCausal g z v := ⟨by rw [hsh]; linarith [sq_nonneg m], hfut⟩
  set M : ℝ := Real.exp 1 * (1 + t) with hM
  set e : ℝ := -(g z v dt) with he
  have he0 : 0 < e := lt_of_lt_of_le (by linarith) (le_neg_dt_of_causal (hnear z ht) hF.1 hF.2.le)
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    rw [hM]; nlinarith
  have key : ∀ c : ℝ, 0 ≤ c → c ≤ t → ∀ y : ℝ → Spacetime × Spacetime, y 0 = (z, v) →
      (∀ s ∈ Icc 0 c, HasDerivWithinAt y (backField g (y s)) (Icc 0 c) s) →
      (∀ s ∈ Icc 0 c, (y s).1.1 = t - s ∧ FutureCausal g (y s).1 (y s).2) ∧
      ∀ s ∈ Icc 0 c, ‖(y s).1 - z‖ ≤ 2 * t ∧ ‖(y s).2‖ ≤ 4 * M * e ∧
        e / (2 * M) ≤ (y s).2.1 := by
    intro c hc hct y hy0 hy
    have h1 := back_causal hP hct hy (by simp [hy0, hz]) (by simpa [hy0] using hF)
    have h2 := back_bound hnear hG hε3 hct hy h1
    refine ⟨h1, ?_⟩
    simpa only [hy0] using h2
  have hex := ode_exists_Icc (F := backField g) (x₀ := (z, v)) (T := t) ht
    (isCompact_box (‖z‖ + 2 * t) (4 * M * e) (e / (2 * M))) ?_ ?_ ?_
  · obtain ⟨y, hy0, hy⟩ := hex
    obtain ⟨h1, h2⟩ := key t ht le_rfl y hy0 hy
    have hpre := back_pregeod (t := t) hy
    rw [sub_self] at hpre
    have hmem : ∀ s ∈ Icc 0 t, t - s ∈ Icc 0 t := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    refine ⟨fun σ => (y (t - σ)).1, fun σ => (y (t - σ)).2, ⟨hpre, ?_, ?_, ?_⟩,
      by simp [hy0], by simp [hy0]⟩
    · intro s hs
      show (y (t - s)).1.1 = s
      rw [(h1 _ (hmem s hs)).1]; ring
    · intro s hs
      exact (h1 _ (hmem s hs)).2.2
    · intro s hs
      have h3 := normSq_const hε hε4 (by linarith) hg hpre (fun σ hσ => by
        show 0 ≤ (y (t - σ)).1.1
        rw [(h1 _ (hmem σ hσ)).1]; linarith [hσ.1]) hs ⟨ht, le_rfl⟩
      rw [h3]
      simpa [hy0] using hsh
  · intro y hy
    have h1 := contDiffAt_accel (g := g) (z := y.1) (hnear _ hy.1) (hg.smooth _ hy.1) y.2
    have h2 : y.2.1 ≠ 0 := (lt_of_lt_of_le (by positivity) hy.2.2.2).ne'
    have h3 : ContDiffAt ℝ 1 (fun y : Spacetime × Spacetime => (y.2.1)⁻¹) y :=
      ContDiffAt.inv (contDiffAt_fst.comp y contDiffAt_snd) h2
    exact ((h3.smul contDiffAt_snd).neg).prodMk ((h3.smul h1).neg)
  · obtain ⟨h1, h2⟩ := momentum_bounds (e := e) (M := M) (hnear z ht) hF (by linarith)
      (by nlinarith) (by nlinarith)
    exact ⟨ht, by simp only [le_add_iff_nonneg_right]; positivity, h1, h2⟩
  · intro b hb y hy0 hy s hs
    obtain ⟨h1, h2⟩ := key s hs.1 (hs.2.le.trans hb.2) y hy0
      (fun σ hσ => (hy σ ⟨hσ.1, hσ.2.trans_lt hs.2⟩).mono
        (fun τ hτ => ⟨hτ.1, hτ.2.trans_lt hs.2⟩))
    have hss : s ∈ Icc 0 s := ⟨hs.1, le_rfl⟩
    obtain ⟨h3, h4, h5⟩ := h2 s hss
    refine ⟨?_, ?_, h4, h5⟩
    · rw [(h1 s hss).1]; linarith [hs.2, hb.2]
    · have h5 : ‖(y s).1‖ ≤ ‖z‖ + ‖(y s).1 - z‖ := norm_le_norm_add_norm_sub' _ _
      linarith

/-- Solutions of the Vlasov equation are constant along characteristics. -/
theorem vlasov_const {m : ℝ} (hm : 0 ≤ m) {g : Spacetime → Bil Spacetime} {ε δ : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100) (hδ : δ ≤ 1) (hg : MetricDecay g ε δ)
    {f : Spacetime → Space → ℝ} (hf : IsVlasovSolution m g f) {γ P : ℝ → Spacetime} {t : ℝ}
    (ht : 0 ≤ t) (hγ : IsCharacteristicOn m g γ P (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    f (γ s) (P s).2 = f (γ 0) (P 0).2 := by
  have hnear := hg.near hε hε' hδ
  set φ : Spacetime × Space → ℝ := fun y => f y.1 y.2 with hφ
  have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => f (γ s) (P s).2) 0 (Icc 0 t) s := by
    intro s hs
    have hz : 0 ≤ (γ s).1 := by rw [hγ.time s hs]; exact hs.1
    have hsh := hγ.shell s hs
    have hfut := hγ.future s hs
    have hne : 0 < m ∨ (P s).2 ≠ 0 := by
      simpa [abs_of_nonneg hm] using snd_ne_zero_of_shell (hnear _ hz) hsh hfut
    have hmom : P s = mom m g (γ s) (P s).2 := eq_mom_of_shell (hg.symm _ hz) (hnear _ hz) hsh hfut
    have hφd : HasFDerivAt φ (fderiv ℝ φ (γ s, (P s).2)) (γ s, (P s).2) :=
      ((hf.differentiable _ _ hz hne).differentiableAt one_ne_zero).hasFDerivAt
    obtain ⟨h1, h2⟩ := hγ.pregeodesic s hs
    have h3 := HasFDerivAt.comp_hasDerivWithinAt (f := fun s => (γ s, (P s).2)) s hφd
      (h1.prodMk (hdwa_snd h2))
    have h4 : fderiv ℝ (fun y => f y (P s).2) (γ s) =
        (fderiv ℝ φ (γ s, (P s).2)).comp (ContinuousLinearMap.inl ℝ Spacetime Space) :=
      (HasFDerivAt.comp (f := fun y : Spacetime => (y, (P s).2)) (γ s) hφd
        (hasFDerivAt_prodMk_left (γ s) (P s).2)).fderiv
    have h5 : fderiv ℝ (fun q => f (γ s) q) (P s).2 =
        (fderiv ℝ φ (γ s, (P s).2)).comp (ContinuousLinearMap.inr ℝ Spacetime Space) :=
      (HasFDerivAt.comp (f := fun q : Space => (γ s, q)) (P s).2 hφd
        (hasFDerivAt_prodMk_right (γ s) (P s).2)).fderiv
    have h6 := hf.vlasov (γ s) (P s).2 hz hne
    rw [vlasovOp, ← hmom, h4, h5] at h6
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add] at h6
    have h7 : (fderiv ℝ φ (γ s, (P s).2)) ((((P s).1)⁻¹ • P s),
        (((P s).1)⁻¹ • accel g (γ s) (P s)).2) = 0 := by
      have : ((((P s).1)⁻¹ • P s), (((P s).1)⁻¹ • accel g (γ s) (P s)).2) =
          ((P s).1)⁻¹ • (P s, (accel g (γ s) (P s)).2) := rfl
      rw [this, map_smul, h6, smul_zero]
    rw [h7] at h3
    exact h3
  exact constant_of_has_deriv_right_zero (f := fun s => f (γ s) (P s).2) (a := 0) (b := t)
    (fun s hs => (hd s hs).continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) s hs

end EinsteinVlasov
