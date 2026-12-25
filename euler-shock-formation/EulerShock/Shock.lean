import EulerShock.ShockProfile
import EulerShock.ShockCutoff
import EulerShock.ShockPlane
import EulerShock.Uniqueness

/-!
# An explicit shock inside a compactly supported three-dimensional flow

A plane simple wave whose characteristics focus at time `1/16` is cut off outside the ball of
radius `1/2`.  By uniqueness in light cones every `C¹` solution with the cut-off data coincides with
the plane wave where `|x| + t < 1/2`, so the shock forms there.
-/

open MeasureTheory Set Filter Topology ContDiff

namespace RelEuler

theorem shockC_restrict {eos : EOS} {T S : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}
    (sol : IsC1Solution eos T n U) (hST : S ≤ T) : IsC1Solution eos S n U := by
  have hsub : slab S ⊆ slab T := fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_le hST⟩, hz.2⟩
  exact
    { pos := fun z hz => sol.pos z (hsub hz)
      contDiffOn_n := sol.contDiffOn_n.mono hsub
      contDiffOn_U := sol.contDiffOn_U.mono hsub
      energy_momentum := fun z hz => sol.energy_momentum z ⟨hz.1, hz.2.trans_le hST⟩
      particle := fun z hz => sol.particle z ⟨hz.1, hz.2.trans_le hST⟩ }

/-- Solutions whose data agree on the ball of radius `1/2` agree where `|x| + t < 1/2`. -/
theorem shockC_agree {eos : EOS} {S : ℝ} {n₁ n₂ : ℝ × E3 → ℝ} {U₁ U₂ : ℝ × E3 → E3}
    (sol₁ : IsC1Solution eos S n₁ U₁) (sol₂ : IsC1Solution eos S n₂ U₂)
    (hdata : ∀ x, ‖x‖ < 1 / 2 → n₁ (0, x) = n₂ (0, x) ∧ U₁ (0, x) = U₂ (0, x)) :
    ∀ t ∈ Ico 0 S, ∀ x : E3, ‖x‖ + t < 1 / 2 →
      n₁ (t, x) = n₂ (t, x) ∧ U₁ (t, x) = U₂ (t, x) := by
  intro t ht x hx
  refine lightcone_uniqueness sol₁ sol₂ ht x (fun y hy => hdata y ?_) t ⟨ht.1, le_rfl⟩ x (by simp)
  have h : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  linarith

theorem shockC_isOpen : IsOpen {z : ℝ × E3 | ‖z.2‖ + z.1 < 1 / 2} :=
  isOpen_lt (continuous_snd.norm.add continuous_fst) continuous_const

/-- `FormsShock` only depends on the solution in the region `|x| + t < 1/2`. -/
theorem shockC_transfer {eos : EOS} {nb δ ε Ts : ℝ} (hTs : 0 < Ts) (hδ : δ ≤ ε) {γ : ℝ → E3}
    {u : ℝ × E3 → ℝ} {n₁ n₂ : ℝ × E3 → ℝ} {U₁ U₂ : ℝ × E3 → E3}
    (hγ : ∀ t ∈ Icc (0 : ℝ) Ts, ‖γ t‖ + t < 1 / 2)
    (heq : ∀ t ∈ Ico 0 Ts, ∀ x : E3, ‖x‖ + t < 1 / 2 →
      n₁ (t, x) = n₂ (t, x) ∧ U₁ (t, x) = U₂ (t, x))
    (H : FormsShock eos nb δ Ts γ u n₂ U₂) : FormsShock eos nb ε Ts γ u n₁ U₁ := by
  have hev : ∀ᶠ z in 𝓝[slab Ts] (Ts, γ Ts), n₂ z = n₁ z ∧ U₂ z = U₁ z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (shockC_isOpen.mem_nhds (hγ Ts ⟨hTs.le, le_rfl⟩))] with z hz hz'
    have h := heq z.1 hz.1 z.2 hz'
    exact ⟨h.1.symm, h.2.symm⟩
  have hIoo : ∀ᶠ t in 𝓝[<] Ts, t ∈ Ioo 0 Ts := Ioo_mem_nhdsLT hTs
  have hden : ∀ t ∈ Ioo 0 Ts, ∀ x : E3, ‖x‖ + t < 1 / 2 →
      inverseDensity eos n₁ U₁ u (t, x) = inverseDensity eos n₂ U₂ u (t, x) := by
    intro t ht x hx
    have h := heq t (Ioo_subset_Ico_self ht) x hx
    simp only [inverseDensity, h.1, h.2]
  refine
    { bounded := fun t ht x hx => ?_
      continuous_n := ?_
      continuous_U := ?_
      eikonal := fun t ht x hx => ?_
      density_pos := fun t ht x hx => ?_
      density_zero := ?_
      blowup := ?_ }
  · have h := heq t ht x hx
    have h' := H.bounded t ht x hx
    rw [h.1, h.2]
    exact ⟨h'.1.trans hδ, h'.2.trans hδ⟩
  · obtain ⟨nS, h⟩ := H.continuous_n
    exact ⟨nS, h.congr' (hev.mono fun z hz => hz.1)⟩
  · obtain ⟨US, h⟩ := H.continuous_U
    exact ⟨US, h.congr' (hev.mono fun z hz => hz.2)⟩
  · have h := heq t (Ioo_subset_Ico_self ht) x hx
    have h' := H.eikonal t ht x hx
    simp only [IsEikonalAt] at h' ⊢
    rw [h.1, h.2]
    exact h'
  · rw [hden t ht x hx]
    exact H.density_pos t ht x hx
  · refine H.density_zero.congr' (hIoo.mono fun t ht => ?_)
    exact (hden t ht _ (hγ t (Ioo_subset_Icc_self ht))).symm
  · refine H.blowup.congr' (hIoo.mono fun t ht => ?_)
    have hz : n₂ =ᶠ[𝓝 (t, γ t)] n₁ := by
      filter_upwards [shockC_isOpen.mem_nhds (hγ t (Ioo_subset_Icc_self ht)),
        prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) univ_mem] with z hz hz'
      exact (heq z.1 (Ioo_subset_Ico_self hz'.1) z.2 hz).1.symm
    simp only [pd, hz.fderiv_eq]

/-- A `C¹` solution on a longer slab has no blow-up of `∂₁ n` along a continuous curve. -/
theorem shockC_no_blowup {eos : EOS} {T Ts : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}
    (sol : IsC1Solution eos T n U) (hTs : 0 < Ts) (hT : Ts < T) {γ : ℝ → E3} (hγ : Continuous γ)
    (h : Tendsto (fun t => |pd 1 n (t, γ t)|) (𝓝[<] Ts) atTop) : False := by
  have hs : slab T ∈ 𝓝 ((Ts, γ Ts) : ℝ × E3) :=
    prod_mem_nhds (Ico_mem_nhds hTs hT) univ_mem
  have hc : ContinuousAt (fderiv ℝ n) (Ts, γ Ts) :=
    (sol.contDiffOn_n.contDiffAt hs).continuousAt_fderiv (by norm_num)
  have hcurve : ContinuousAt (fun t : ℝ => ((t, γ t) : ℝ × E3)) Ts :=
    (continuous_id.prodMk hγ).continuousAt
  have hc' : ContinuousAt (fun t => |pd 1 n (t, γ t)|) Ts := by
    have h1 : ContinuousAt (fun t => fderiv ℝ n (t, γ t)) Ts :=
      ContinuousAt.comp (f := fun t : ℝ => ((t, γ t) : ℝ × E3)) hc hcurve
    exact (h1.clm_apply continuousAt_const).abs
  exact not_tendsto_nhds_of_tendsto_atTop h _ (hc'.tendsto.mono_left nhdsWithin_le_nhds)

/-- **Theorem C (an explicit shock from compactly supported data).**
Let the equation of state be smooth with nonzero genuine nonlinearity coefficient at `nb`.  For every `ε > 0`
there are smooth, isentropic, irrotational data, equal to the constant state outside the unit ball and within
`ε` of it everywhere, such that

* no `C¹` solution with these data exists on `[0,T) × ℝ³` for `T > 1/16`;
* if a `C¹` solution exists up to `1/16`, it forms a shock at time `1/16` in the sense of `FormsShock`:
  the fluid variables stay bounded and continuous up to the singular point, `μ → 0`, and `∂₁ n` blows up;
* there is a `C¹` solution on `[0,1/16) × ℝ³` with the same data on the ball of radius `1/2` which
  does so (so the scenario is realised on the domain of dependence of that ball).

The amplitude of the data is arbitrarily small, but their first derivatives are not. -/
theorem exists_data_forming_shock (eos : EOS) (hsm : ContDiffOn ℝ ∞ eos.rho (Ioi 0)) {nb : ℝ}
    (hnb : 0 < nb) (hH : deriv eos.acousticalH nb ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n₀ : E3 → ℝ) (U₀ : E3 → E3) (Φ₀ : E3 → ℝ) (γ : ℝ → E3) (u : ℝ × E3 → ℝ),
      (ContDiff ℝ ∞ n₀ ∧ ContDiff ℝ ∞ U₀ ∧ ContDiff ℝ ∞ Φ₀) ∧
      (∀ x, ∀ i : Fin 3, eos.h (n₀ x) * U₀ x i = -fderiv ℝ Φ₀ x (EuclideanSpace.single i 1)) ∧
      ConstantOutsideUnitBall nb n₀ U₀ ∧
      (∀ x, 0 < n₀ x ∧ |n₀ x - nb| ≤ ε ∧ ‖U₀ x‖ ≤ ε) ∧
      (∀ (T : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), IsC1Solution eos T n U →
        (∀ x, n (0, x) = n₀ x ∧ U (0, x) = U₀ x) →
        T ≤ 1 / 16 ∧ (T = 1 / 16 → FormsShock eos nb ε (1 / 16) γ u n U)) ∧
      (∃ (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), IsC1Solution eos (1 / 16) n U ∧
        (∀ x, ‖x‖ < 1 / 2 → n (0, x) = n₀ x ∧ U (0, x) = U₀ x) ∧
        FormsShock eos nb ε (1 / 16) γ u n U) := by
  obtain ⟨δ, hδ, hδε, hcut⟩ := exists_cutoff_data eos hsm hnb hε
  obtain ⟨N, hN, hNb, -, h16, h16', hN0⟩ := exists_profile eos hsm hnb hH hδ
  obtain ⟨n₀, U₀, Φ₀, hn₀, hU₀, hΦ₀, hirr, hconst, hbd, hloc⟩ := hcut N hN hNb
  obtain ⟨γ, u, nP, UP, hγc, hγ, solP, HP, hdataP⟩ :=
    plane_formsShock eos hnb (hN.of_le (by exact_mod_cast le_top)) hNb h16 h16' hN0
  have hTs : (0 : ℝ) < 1 / 16 := by norm_num
  have hP : ∀ x, ‖x‖ < 1 / 2 → nP (0, x) = n₀ x ∧ UP (0, x) = U₀ x := fun x hx =>
    ⟨(hdataP x).1.trans (hloc x hx).1.symm, (hdataP x).2.trans (hloc x hx).2.symm⟩
  refine ⟨n₀, U₀, Φ₀, γ, u, ⟨hn₀, hU₀, hΦ₀⟩, hirr, hconst, hbd, ?_, nP, UP, solP, hP,
    shockC_transfer hTs hδε hγ (fun _ _ _ _ => ⟨rfl, rfl⟩) HP⟩
  intro T n U sol hdata
  have key : 1 / 16 ≤ T → FormsShock eos nb ε (1 / 16) γ u n U := fun hT =>
    shockC_transfer hTs hδε hγ
      (shockC_agree (shockC_restrict sol hT) solP fun x hx =>
        ⟨(hdata x).1.trans (hP x hx).1.symm, (hdata x).2.trans (hP x hx).2.symm⟩) HP
  refine ⟨?_, fun hT => key hT.ge⟩
  by_contra hT
  have hT' : 1 / 16 < T := not_le.1 hT
  exact shockC_no_blowup sol hTs hT' hγc (key hT'.le).blowup

end RelEuler
