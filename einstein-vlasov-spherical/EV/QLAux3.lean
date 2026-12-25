/- EV.QL: convergence of the iteration to a fixed point. -/
import EV.QLAux2

open MeasureTheory Set Filter Topology Real

noncomputable section
namespace EV
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {𝒦 : (E → ℝ) → E → E} {Adm : (E → ℝ) → Prop} {Q C G T0 : ℝ} {g0 : E → ℝ}

theorem exists_two_pow_le (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ n0 : ℕ, ∀ n ≥ n0, c / 2 ^ n ≤ ε := by
  have h : Tendsto (fun n : ℕ => c / (2:ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact eventually_atTop.1 (h.eventually (ge_mem_nhds hε))

/-- the sequence of approximations -/
structure QSeq (𝒦 : (E → ℝ) → E → E) (Adm : (E → ℝ) → Prop) (G T0 : ℝ) (g0 : E → ℝ)
    (f : ℕ → ℝ → E → ℝ) (Φ : ℕ → ℝ → ℝ → E → E) (W : ℕ → ℝ → ℝ → E → E →L[ℝ] E) : Prop where
  fam : ∀ n, QFam Adm G (f n)
  flow : ∀ n, QFlow 𝒦 (f n) (Φ n) (W n)
  zero : f 0 = fun _ => g0
  succ : ∀ n, f (n + 1) = qstep T0 g0 (Φ n)

theorem QLD.exists_seq (h : QLD 𝒦 Adm Q C G) (hT0 : 0 ≤ T0) (hct : C * T0 ≤ 1 / 2)
    (ha0 : Adm g0) (hg0 : ContDiff ℝ 1 g0) (hg0' : ∀ z, ‖fderiv ℝ g0 z‖ ≤ G)
    (hstep : ∀ f Φ W, QFam Adm G f → QFlow 𝒦 f Φ W → ∀ t, Adm (qstep T0 g0 Φ t)) :
    ∃ f Φ W, QSeq 𝒦 Adm G T0 g0 f Φ W := by
  choose Fl Wl H using fun f : {f : ℝ → E → ℝ // QFam Adm G f} => h.exists_flow f.2
  have hz : QFam Adm G (fun _ : ℝ => g0) :=
    ⟨fun _ => ⟨ha0, hg0, fun z => (hg0' z).trans (by linarith [h.hG])⟩,
      hg0.continuous.comp continuous_snd,
      (hg0.continuous_fderiv one_ne_zero).comp continuous_snd⟩
  let S : ℕ → {f : ℝ → E → ℝ // QFam Adm G f} := fun n =>
    Nat.rec ⟨fun _ => g0, hz⟩ (fun _ f => ⟨qstep T0 g0 (Fl f),
      h.qstep_fam f.2 (H f) hT0 hct hg0 hg0' (hstep _ _ _ f.2 (H f))⟩) n
  exact ⟨fun n => (S n).1, fun n => Fl (S n), fun n => Wl (S n),
    ⟨fun n => (S n).2, fun n => H (S n), rfl, fun n => rfl⟩⟩

section
variable {f : ℕ → ℝ → E → ℝ} {Φ : ℕ → ℝ → ℝ → E → E} {W : ℕ → ℝ → ℝ → E → E →L[ℝ] E}

/-- `C⁰` convergence with a geometric rate -/
theorem QSeq.c0 (S : QSeq 𝒦 Adm G T0 g0 f Φ W) (h : QLD 𝒦 Adm Q C G)
    (hT0 : 0 ≤ T0) (hct : C * T0 ≤ 1 / 2) (hGT : 8 * G * T0 * C ≤ 1 / 2)
    (ha0 : Adm g0) (hg0 : ContDiff ℝ 1 g0) (hg0' : ∀ z, ‖fderiv ℝ g0 z‖ ≤ G) :
    ∃ (M : ℝ) (F : ℝ → E → ℝ), 0 ≤ M ∧ ∀ n t z, |f n t z - F t z| ≤ M / 2 ^ n := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨M, hM⟩ := (HasCompactSupport.intro (isCompact_closedBall (0:E) Q)
    (fun z hz => h.h0 g0 ha0 z (by simpa using hz))).exists_bound_of_continuous hg0.continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have key : ∀ n t z, |f n t z - f (n + 1) t z| ≤ 2 * M / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro t z
      rw [S.succ 0, S.zero]
      simp only [qstep, pow_zero, div_one]
      have := abs_sub (g0 z) (g0 (Φ 0 0 (clamp T0 t) z))
      have h1 := hM z
      have h2 := hM (Φ 0 0 (clamp T0 t) z)
      rw [Real.norm_eq_abs] at h1 h2
      linarith
    | succ n ih =>
      intro t z
      have := h.qstep_C0 (S.fam n) (S.fam (n + 1)) (S.flow n) (S.flow (n + 1)) hT0 hct hGT hg0 hg0'
        (e := 2 * M / 2 ^ n) (by positivity) ih t z
      rw [← S.succ, ← S.succ] at this
      refine this.trans (le_of_eq ?_)
      rw [pow_succ]; field_simp
  have key' : ∀ t z n, dist (f n t z) (f (n + 1) t z) ≤ 4 * M / 2 / 2 ^ n := by
    intro t z n
    rw [Real.dist_eq]
    refine (key n t z).trans (le_of_eq ?_)
    ring
  choose F hF using fun t z => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (key' t z))
  refine ⟨4 * M, F, by positivity, fun n t z => ?_⟩
  rw [← Real.dist_eq]
  exact dist_le_of_le_geometric_two_of_tendsto (key' t z) (hF t z) n

/-- approximate modulus of continuity of the derivatives, uniform in `n` and `t` -/
theorem QSeq.modulus (S : QSeq 𝒦 Adm G T0 g0 f Φ W) (h : QLD 𝒦 Adm Q C G)
    (hT0 : 0 ≤ T0) (hct : C * T0 ≤ 1 / 2) (hGT : 8 * G * T0 * C ≤ 1 / 2)
    (ha0 : Adm g0) (hg0 : ContDiff ℝ 1 g0) (hg0' : ∀ z, ‖fderiv ℝ g0 z‖ ≤ G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, 0 ≤ N ∧ ∀ n t z z', ‖fderiv ℝ (f n t) z - fderiv ℝ (f n t) z'‖ ≤ ε + N * ‖z - z'‖ := by
  obtain ⟨N₁, hN₁, H⟩ := h.unif_fderiv ⟨ha0, hg0, fun z => (hg0' z).trans (by linarith [h.hG])⟩
    (show 0 < ε / 4 by positivity)
  refine ⟨8 * N₁ + 1, by positivity, fun n => ?_⟩
  induction n with
  | zero =>
    intro t z z'
    rw [S.zero]
    refine (H z z').trans ?_
    gcongr <;> linarith
  | succ n ih =>
    intro t z z'
    rw [S.succ]
    refine (h.qstep_C1 (S.fam n) (S.fam n) (S.flow n) (S.flow n) hT0 hct hGT hg0 hg0' le_rfl
      hε.le (by positivity : (0:ℝ) ≤ 8 * N₁ + 1) hN₁ H (fun s z => by simp) ih t z z').trans ?_
    have : 0 ≤ ‖z - z'‖ := norm_nonneg _
    linarith

/-- the derivatives are uniformly Cauchy -/
theorem QSeq.c1_cauchy (S : QSeq 𝒦 Adm G T0 g0 f Φ W) (h : QLD 𝒦 Adm Q C G)
    (hT0 : 0 ≤ T0) (hct : C * T0 ≤ 1 / 2) (hGT : 8 * G * T0 * C ≤ 1 / 2)
    (ha0 : Adm g0) (hg0 : ContDiff ℝ 1 g0) (hg0' : ∀ z, ‖fderiv ℝ g0 z‖ ≤ G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n0, ∀ n ≥ n0, ∀ m ≥ n0, ∀ t z, ‖fderiv ℝ (f n t) z - fderiv ℝ (f m t) z‖ ≤ 9 * ε := by
  obtain ⟨M, F, hM, hF⟩ := S.c0 h hT0 hct hGT ha0 hg0 hg0'
  obtain ⟨N, hN, HN⟩ := S.modulus h hT0 hct hGT ha0 hg0 hg0' hε
  obtain ⟨N₁, hN₁, H⟩ := h.unif_fderiv ⟨ha0, hg0, fun z => (hg0' z).trans (by linarith [h.hG])⟩ hε
  have hG := h.hG
  have hff : ∀ k n m, k ≤ n → k ≤ m → ∀ t z, |f n t z - f m t z| ≤ 2 * M / 2 ^ k := by
    intro k n m hn hm t z
    have h1 := hF n t z
    have h2 := hF m t z
    have h3 : M / 2 ^ n ≤ M / 2 ^ k := by gcongr; exact one_le_two
    have h4 : M / 2 ^ m ≤ M / 2 ^ k := by gcongr; exact one_le_two
    have h5 := abs_sub_le (f n t z) (F t z) (f m t z)
    rw [abs_sub_comm (F t z)] at h5
    have h6 : 2 * M / 2 ^ k = M / 2 ^ k + M / 2 ^ k := by ring
    linarith
  obtain ⟨n0, hn0⟩ := exists_two_pow_le ((2 * N₁ + N + 2) * (2 * M)) hε
  have hK := hn0 n0 le_rfl
  rw [mul_div_assoc] at hK
  set e := 2 * M / 2 ^ n0 with he
  have he0 : 0 ≤ e := by positivity
  have key : ∀ k n m, n0 + k ≤ n → n0 + k ≤ m → ∀ t z,
      ‖fderiv ℝ (f n t) z - fderiv ℝ (f m t) z‖ ≤ 8 * ε + (4 * G + 2) / 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro n m _ _ t z
      have := norm_sub_le (fderiv ℝ (f n t) z) (fderiv ℝ (f m t) z)
      have h1 := ((S.fam n).cl t).2.2 z
      have h2 := ((S.fam m).cl t).2.2 z
      rw [pow_zero, div_one]
      linarith
    | succ k ih =>
      intro n m hn hm t z
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have ih' := ih n m (by omega) (by omega)
      set a := 8 * ε + (4 * G + 2) / 2 ^ k with ha
      have ha0' : 0 ≤ a := by positivity
      have h1 := h.qstep_C1 (S.fam n) (S.fam m) (S.flow n) (S.flow m) hT0 hct hGT hg0 hg0' he0
        (show e ≤ a + ε + e by linarith) hN hN₁ H (hff n0 n m (by omega) (by omega))
        (fun s z z' => by
          have h2 := norm_add_le (fderiv ℝ (f n s) z - fderiv ℝ (f m s) z)
            (fderiv ℝ (f m s) z - fderiv ℝ (f m s) z')
          rw [sub_add_sub_cancel] at h2
          linarith [ih' s z, HN m s z z']) t z z
      rw [← S.succ, ← S.succ, sub_self, norm_zero, mul_zero, zero_add] at h1
      have h3 : 8 * ε + (4 * G + 2) / 2 ^ (k + 1) = a / 2 + 4 * ε := by
        rw [ha, pow_succ]; field_simp; ring
      rw [h3]
      nlinarith [mul_nonneg hN he0, mul_nonneg hN₁ he0]
  obtain ⟨k, hk⟩ := exists_two_pow_le (4 * G + 2) hε
  refine ⟨n0 + k, fun n hn m hm t z => (key k n m hn hm t z).trans ?_⟩
  linarith [hk k le_rfl]

/-- the fixed point -/
theorem QSeq.limit (S : QSeq 𝒦 Adm G T0 g0 f Φ W) (h : QLD 𝒦 Adm Q C G)
    (hlim : ∀ (u : ℕ → E → ℝ) (g : E → ℝ), (∀ n, Adm (u n)) → TendstoUniformly u g atTop → Adm g)
    (hT0 : 0 ≤ T0) (hct : C * T0 ≤ 1 / 2) (hGT : 8 * G * T0 * C ≤ 1 / 2)
    (ha0 : Adm g0) (hg0 : ContDiff ℝ 1 g0) (hg0' : ∀ z, ‖fderiv ℝ g0 z‖ ≤ G) :
    ∃ F Ψ V, QFam Adm G F ∧ QFlow 𝒦 F Ψ V ∧ F = qstep T0 g0 Ψ := by
  obtain ⟨M, F, hM, hF⟩ := S.c0 h hT0 hct hGT ha0 hg0 hg0'
  have hunif : TendstoUniformly (fun n (q : ℝ × E) => f n q.1 q.2) (fun q => F q.1 q.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨n0, hn0⟩ := exists_two_pow_le M (half_pos hε)
    filter_upwards [eventually_ge_atTop n0] with n hn q
    rw [dist_comm, Real.dist_eq]
    linarith [hF n q.1 q.2, hn0 n hn]
  have hcau : UniformCauchySeqOn (fun n (q : ℝ × E) => fderiv ℝ (f n q.1) q.2) atTop univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨n0, hn0⟩ := S.c1_cauchy h hT0 hct hGT ha0 hg0 hg0' (show 0 < ε / 10 by positivity)
    refine ⟨n0, fun m hm n hn q _ => ?_⟩
    rw [dist_eq_norm]
    linarith [hn0 m hm n hn q.1 q.2]
  choose F' hF' using fun q : ℝ × E => cauchySeq_tendsto_of_complete (hcau.cauchySeq (mem_univ q))
  have hunif' : TendstoUniformly (fun n (q : ℝ × E) => fderiv ℝ (f n q.1) q.2) F' atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hcau.tendstoUniformlyOn_of_tendsto fun q _ => hF' q
  have hcF : Continuous (fun q : ℝ × E => F q.1 q.2) :=
    hunif.continuous (Eventually.of_forall fun n => (S.fam n).cont).frequently
  have hcF' : Continuous F' :=
    hunif'.continuous (Eventually.of_forall fun n => (S.fam n).dcont).frequently
  have hd : ∀ t z, HasFDerivAt (F t) (F' (t, z)) z := by
    intro t z
    refine hasFDerivAt_of_tendstoUniformly (l := atTop) (f := fun n => f n t)
      (f' := fun n z => fderiv ℝ (f n t) z) (g' := fun z => F' (t, z))
      (hunif'.comp (fun z => (t, z))) (fun n z => ?_) (fun z => ?_) z
    · exact ((((S.fam n).cl t).2.1.differentiable one_ne_zero) z).hasFDerivAt
    · exact hunif.tendsto_at (t, z)
  have hfam : QFam Adm G F := by
    refine ⟨fun t => ⟨hlim (fun n => f n t) (F t) (fun n => ((S.fam n).cl t).1)
      (hunif.comp (fun z => (t, z))), ?_, fun z => ?_⟩, hcF, ?_⟩
    · rw [contDiff_one_iff_fderiv]
      refine ⟨fun z => (hd t z).differentiableAt, ?_⟩
      have : fderiv ℝ (F t) = fun z => F' (t, z) := funext fun z => (hd t z).fderiv
      rw [this]
      exact hcF'.comp (continuous_const.prodMk continuous_id)
    · rw [(hd t z).fderiv]
      exact le_of_tendsto (hF' (t, z)).norm
        (Eventually.of_forall fun n => ((S.fam n).cl t).2.2 z)
    · have : (fun q : ℝ × E => fderiv ℝ (F q.1) q.2) = F' := funext fun q => (hd q.1 q.2).fderiv
      rw [this]; exact hcF'
  obtain ⟨Ψ, V, hΨ⟩ := h.exists_flow hfam
  refine ⟨F, Ψ, V, hfam, hΨ, ?_⟩
  funext t z
  have h1 : Tendsto (fun n => f (n + 1) t z) atTop (𝓝 (F t z)) :=
    (hunif.tendsto_at (t, z)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => f (n + 1) t z) atTop (𝓝 (qstep T0 g0 Ψ t z)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n0, hn0⟩ := exists_two_pow_le M hε
    refine ⟨n0, fun n hn => ?_⟩
    have h3 := h.qstep_C0 (S.fam n) hfam (S.flow n) hΨ hT0 hct hGT hg0 hg0'
      (by positivity) (hF n) t z
    rw [S.succ, Real.dist_eq]
    have h4 := hn0 n hn
    have h5 : 0 ≤ M / 2 ^ n := by positivity
    linarith
  exact tendsto_nhds_unique h1 h2

end

theorem QLD.fixed_point (h : QLD 𝒦 Adm Q C G)
    (hlim : ∀ (u : ℕ → E → ℝ) (g : E → ℝ), (∀ n, Adm (u n)) → TendstoUniformly u g atTop → Adm g)
    (hT0 : 0 ≤ T0) (hct : C * T0 ≤ 1 / 2) (hGT : 8 * G * T0 * C ≤ 1 / 2)
    (ha0 : Adm g0) (hg0 : ContDiff ℝ 1 g0) (hg0' : ∀ z, ‖fderiv ℝ g0 z‖ ≤ G)
    (hstep : ∀ f Φ W, QFam Adm G f → QFlow 𝒦 f Φ W → ∀ t, Adm (qstep T0 g0 Φ t)) :
    ∃ F Ψ V, QFam Adm G F ∧ QFlow 𝒦 F Ψ V ∧ F = qstep T0 g0 Ψ := by
  obtain ⟨f, Φ, W, S⟩ := h.exists_seq hT0 hct ha0 hg0 hg0' hstep
  exact S.limit h hlim hT0 hct hGT ha0 hg0 hg0'

end EV
