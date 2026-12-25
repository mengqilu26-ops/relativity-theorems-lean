import LP.Sonic
import LP.Shooting
import LP.RightFlow
import LP.RightAsymptotics
import LP.Center
import LP.AnalyticODE
/-!
# The global analytic solution of the reduced system
-/
open Set Filter Topology
namespace LarsonPenston

/-- The cleared form of the reduced system, in terms of `M` and `G = P / q`. -/
private theorem core_eqs {lam q : ℝ} {M P G : ℝ → ℝ} (hq : 0 < q) (hne : M q ^ 2 ≠ q)
    (h : SolAt lam M P q) (hG : G =ᶠ[𝓝 q] fun x => P x / x) :
    2 * q * (M q ^ 2 - q) * deriv M q =
        M q * (1 - lam * M q) * (M q ^ 2 - q) + 2 * M q ^ 3 * (1 - q * G q) ∧
      2 * q * deriv G q = G q * (lam * M q - 3) := by
  have hD : M q ^ 2 - q ≠ 0 := sub_ne_zero.mpr hne
  have hGq : G q = P q / q := hG.self_of_nhds
  constructor
  · rw [h.hM.deriv, hGq]
    unfold fM
    field_simp
  · have h1 : HasDerivAt G ((fP lam q (M q) (P q) * q - P q * 1) / q ^ 2) q :=
      (h.hP.fun_div (hasDerivAt_id' q) hq.ne').congr_of_eventuallyEq hG
    rw [h1.deriv, hGq]
    unfold fP
    field_simp
    ring

theorem exists_reduced_solution :
    ∃ lam ∈ Ioo (2:ℝ) 3, ∃ M G : ℝ → ℝ,
      AnalyticOnNhd ℝ M (Ici 0) ∧ AnalyticOnNhd ℝ G (Ici 0) ∧
      (∀ q, 0 ≤ q → 0 < M q ∧ 0 < G q) ∧
      M 1 = 1 ∧ HasDerivAt M (1 - lam / 2) 1 ∧
      (∀ q ∈ Ico (0:ℝ) 1, q < M q ^ 2) ∧ (∀ q, 1 < q → M q ^ 2 < q) ∧
      (∀ q, 0 < q → 2 * q * (M q ^ 2 - q) * deriv M q =
        M q * (1 - lam * M q) * (M q ^ 2 - q) + 2 * M q ^ 3 * (1 - q * G q)) ∧
      (∀ q, 0 < q → 2 * q * deriv G q = G q * (lam * M q - 3)) ∧
      (∃ a > (0:ℝ), Tendsto (fun q => q * G q) atTop (𝓝 a)) ∧
      ∃ b > (0:ℝ), Tendsto (fun q => Real.sqrt q * (lam - 1 / M q)) atTop (𝓝 b) := by
  obtain ⟨r, Ms, Ps, hS⟩ := exists_sonicFamily
  obtain ⟨lam, hl, s, hs, m, p, hmp, hsol, hanti⟩ := exists_critical hS
  obtain ⟨s', hs', mR, pR, hmpR, hsolR⟩ := exists_right hS hl
  obtain ⟨⟨a, ha, hla⟩, b, hb, hlb⟩ := right_asymptotics hl hsolR
  obtain ⟨ε, hε, mh, gh, amh, agh, hmh0, hgh0, hh⟩ := center_regular hl hsol hanti
  have hl' : lam ∈ Icc (2:ℝ) 3 := ⟨hl.1.le, hl.2.le⟩
  have hlpos : 0 < lam := by linarith [hl.1]
  obtain ⟨hε0, hε1⟩ := hε
  obtain ⟨hs0, hsr⟩ := hs
  obtain ⟨hs0', hsr'⟩ := hs'
  have hr0 := hS.r_pos
  have hr1 := hS.r_le
  let M : ℝ → ℝ := fun q => if q < ε then mh q else if q < 1 then m q else mR q
  let G : ℝ → ℝ := fun q => if q < ε then gh q else if q < 1 then p q / q else pR q / q
  -- values
  have MC : ∀ q, q < ε → M q = mh q ∧ G q = gh q := fun q hq => by simp [M, G, hq]
  have ML : ∀ q ∈ Ioo (0:ℝ) 1, M q = m q ∧ G q = p q / q := by
    intro q hq
    by_cases h : q < ε
    · have := hh q ⟨hq.1, h⟩
      have hq0 := hq.1.ne'
      refine ⟨by rw [(MC q h).1, this.1], ?_⟩
      rw [(MC q h).2, this.2]
      field_simp
    · simp [M, G, h, hq.2]
  have MR : ∀ q, 1 ≤ q → M q = mR q ∧ G q = pR q / q := by
    intro q hq
    have h1 : ¬ q < ε := by linarith
    have h2 : ¬ q < 1 := by linarith
    simp [M, G, h1, h2]
  have MS : ∀ᶠ q in 𝓝 (1:ℝ), M q = Ms lam q ∧ G q = Ps lam q / q := by
    have : Ioo (1 - s) (1 + s') ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [this] with q hq
    rcases lt_or_ge q 1 with h | h
    · have h1 := ML q ⟨by linarith [hq.1], h⟩
      have h2 := hmp q ⟨hq.1.le, h.le⟩
      rw [h1.1, h1.2, h2.1, h2.2]; exact ⟨rfl, rfl⟩
    · have h1 := MR q h
      have h2 := hmpR q ⟨h, hq.2.le⟩
      rw [h1.1, h1.2, h2.1, h2.2]; exact ⟨rfl, rfl⟩
  have one_mem : (1:ℝ) ∈ Ioo (1 - r) (1 + r) := ⟨by linarith, by linarith⟩
  -- eventual equalities
  have eC : M =ᶠ[𝓝 0] mh ∧ G =ᶠ[𝓝 0] gh := by
    have : ∀ᶠ q in 𝓝 (0:ℝ), q < ε := Iio_mem_nhds hε0
    exact ⟨this.mono fun q hq => (MC q hq).1, this.mono fun q hq => (MC q hq).2⟩
  have eL : ∀ q ∈ Ioo (0:ℝ) 1, M =ᶠ[𝓝 q] m ∧ G =ᶠ[𝓝 q] fun x => p x / x := by
    intro q hq
    have : ∀ᶠ x in 𝓝 q, x ∈ Ioo (0:ℝ) 1 := isOpen_Ioo.mem_nhds hq
    exact ⟨this.mono fun x hx => (ML x hx).1, this.mono fun x hx => (ML x hx).2⟩
  have eR : ∀ q, 1 < q → M =ᶠ[𝓝 q] mR ∧ G =ᶠ[𝓝 q] fun x => pR x / x := by
    intro q hq
    have : ∀ᶠ x in 𝓝 q, 1 < x := Ioi_mem_nhds hq
    exact ⟨this.mono fun x hx => (MR x hx.le).1, this.mono fun x hx => (MR x hx.le).2⟩
  -- sides of the sonic line
  have sL : ∀ q ∈ Ioo (0:ℝ) 1, q < m q ^ 2 := by
    intro q hq
    have := (hsol q hq).2.1
    nlinarith [hq.2]
  have posR : ∀ q, 1 < q → 0 < mR q := fun q hq =>
    lt_trans (by positivity) (hsolR q hq).2.1
  have sR : ∀ q, 1 < q → mR q ^ 2 < q := by
    intro q hq
    have h1 := (hsolR q hq).2.2.1
    have h0 := posR q hq
    nlinarith
  -- analyticity of `m`, `p` in the interior
  have aL : ∀ q ∈ Ioo (0:ℝ) 1, AnalyticAt ℝ m q ∧ AnalyticAt ℝ p q := by
    intro q hq
    refine analyticAt_of_solAt (lam := lam) hq.1 (sL q hq).ne' ?_
    filter_upwards [isOpen_Ioo.mem_nhds hq] with x hx using (hsol x hx).1
  have aR : ∀ q, 1 < q → AnalyticAt ℝ mR q ∧ AnalyticAt ℝ pR q := by
    intro q hq
    refine analyticAt_of_solAt (lam := lam) (by linarith) (sR q hq).ne ?_
    filter_upwards [Ioi_mem_nhds hq] with x hx using (hsolR x hx).1
  have M1 : M 1 = 1 := by rw [MS.self_of_nhds.1, hS.M_one lam hl']
  have G1 : G 1 = 1 := by rw [MS.self_of_nhds.2, hS.P_one lam hl']; simp
  have dM1 : HasDerivAt M (1 - lam / 2) 1 :=
    (hS.dM_one lam hl').congr_of_eventuallyEq (MS.mono fun x hx => hx.1)
  refine ⟨lam, hl, M, G, ?_, ?_, ?_, M1, dM1, ?_, ?_, ?_, ?_, ⟨a, ha, ?_⟩, b, hb, ?_⟩
  · intro q hq
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ q from hq) with h | h
    · subst h; exact amh.congr eC.1.symm
    · rcases lt_trichotomy q 1 with h1 | h1 | h1
      · exact (aL q ⟨h, h1⟩).1.congr (eL q ⟨h, h1⟩).1.symm
      · subst h1
        exact (hS.anM lam hl' 1 one_mem).congr (MS.mono fun x hx => hx.1.symm)
      · exact (aR q h1).1.congr (eR q h1).1.symm
  · intro q hq
    rcases eq_or_lt_of_le (show (0:ℝ) ≤ q from hq) with h | h
    · subst h; exact agh.congr eC.2.symm
    · rcases lt_trichotomy q 1 with h1 | h1 | h1
      · exact ((aL q ⟨h, h1⟩).2.fun_div analyticAt_id h.ne').congr (eL q ⟨h, h1⟩).2.symm
      · subst h1
        exact ((hS.anP lam hl' 1 one_mem).fun_div analyticAt_id h.ne').congr
          (MS.mono fun x hx => hx.2.symm)
      · exact ((aR q h1).2.fun_div analyticAt_id h.ne').congr (eR q h1).2.symm
  · intro q hq
    rcases eq_or_lt_of_le hq with h | h
    · subst h
      rw [(MC 0 hε0).1, (MC 0 hε0).2, hmh0]
      exact ⟨by positivity, hgh0⟩
    · rcases lt_trichotomy q 1 with h1 | h1 | h1
      · rw [(ML q ⟨h, h1⟩).1, (ML q ⟨h, h1⟩).2]
        obtain ⟨-, h2, -, h3, -⟩ := hsol q ⟨h, h1⟩
        exact ⟨by linarith, by positivity⟩
      · subst h1; rw [M1, G1]; simp
      · rw [(MR q h1.le).1, (MR q h1.le).2]
        have h3 : 0 < pR q := by linarith [(hsolR q h1).2.2.2.1]
        exact ⟨posR q h1, by positivity⟩
  · intro q hq
    rcases eq_or_lt_of_le hq.1 with h | h
    · subst h
      rw [(MC 0 hε0).1, hmh0]; positivity
    · rw [(ML q ⟨h, hq.2⟩).1]; exact sL q ⟨h, hq.2⟩
  · intro q hq
    rw [(MR q hq.le).1]; exact sR q hq
  · intro q h
    rcases lt_trichotomy q 1 with h1 | h1 | h1
    · have hq : q ∈ Ioo (0:ℝ) 1 := ⟨h, h1⟩
      rw [(eL q hq).1.deriv_eq, (ML q hq).1]
      exact (core_eqs h (sL q hq).ne' (hsol q hq).1 (eL q hq).2).1
    · subst h1; rw [M1, G1]; ring
    · rw [(eR q h1).1.deriv_eq, (MR q h1.le).1]
      exact (core_eqs h (sR q h1).ne (hsolR q h1).1 (eR q h1).2).1
  · intro q h
    rcases lt_trichotomy q 1 with h1 | h1 | h1
    · have hq : q ∈ Ioo (0:ℝ) 1 := ⟨h, h1⟩
      rw [(ML q hq).1]
      exact (core_eqs h (sL q hq).ne' (hsol q hq).1 (eL q hq).2).2
    · subst h1
      have h2 : HasDerivAt G (((lam - 1) / 2 * 1 - Ps lam 1 * 1) / 1 ^ 2) 1 :=
        ((hS.dP_one lam hl').fun_div (hasDerivAt_id' 1) one_ne_zero).congr_of_eventuallyEq
          (MS.mono fun x hx => hx.2)
      rw [h2.deriv, M1, G1, hS.P_one lam hl']; ring
    · rw [(MR q h1.le).1]
      exact (core_eqs h (sR q h1).ne (hsolR q h1).1 (eR q h1).2).2
  · refine hla.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with q hq
    rw [(MR q hq.le).2]
    have : q ≠ 0 := by linarith
    field_simp
  · refine hlb.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with q hq
    rw [(MR q hq.le).1]

end LarsonPenston
