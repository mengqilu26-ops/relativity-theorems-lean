import Mathlib

/-! # Flows of compactly supported fields in the plane, and two facts on limits of orbits -/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace BDNK.Shock.E1

private theorem contDiff_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} {D : ℝ × ℝ → E} (hΩ : IsOpen Ω)
    (hκ : ContDiff ℝ ∞ κ) (hs : tsupport κ ⊆ Ω) (hD : ContDiffOn ℝ ∞ D Ω) :
    ContDiff ℝ ∞ (fun z => κ z • D z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport κ
  · exact hκ.contDiffAt.smul (hD.contDiffAt (hΩ.mem_nhds (hs hz)))
  · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    simp [hw]

/-- Truncate a positive function outside a compact subset of an open set. -/
theorem exists_trunc {Ω K : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hκ : ContDiffOn ℝ ∞ κ Ω) (hpos : ∀ z ∈ Ω, 0 < κ z) :
    ∃ κ' : ℝ × ℝ → ℝ, ContDiff ℝ ∞ κ' ∧ HasCompactSupport κ' ∧ tsupport κ' ⊆ Ω ∧ (∀ z, 0 ≤ κ' z) ∧
      ∀ z ∈ K, κ' z = κ z := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨χ, hχ, hr, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior
    hK.isClosed hKL
  have htL : tsupport χ ⊆ L := by
    rw [tsupport, hs]; exact closure_minimal interior_subset hL.isClosed
  have hsub : tsupport (fun z => χ z • κ z) ⊆ tsupport χ := tsupport_smul_subset_left χ κ
  refine ⟨fun z => χ z • κ z, contDiff_smul_aux hΩ hχ (htL.trans hLΩ) hκ,
    hL.of_isClosed_subset (isClosed_tsupport _) (hsub.trans htL), (hsub.trans htL).trans hLΩ, ?_, ?_⟩
  · intro z
    have h0 : 0 ≤ χ z := (hr (mem_range_self z)).1
    by_cases hz : z ∈ Ω
    · exact mul_nonneg h0 (hpos z hz).le
    · have : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hLΩ (htL h))
      simp [this]
  · intro z hz
    simp [(h1 z).1 hz]

theorem contDiff_smul_of_tsupport {Ω : Set (ℝ × ℝ)} {κ : ℝ × ℝ → ℝ} {D : ℝ × ℝ → ℝ × ℝ} (hΩ : IsOpen Ω)
    (hκ : ContDiff ℝ ∞ κ) (hs : tsupport κ ⊆ Ω) (hD : ContDiffOn ℝ ∞ D Ω) :
    ContDiff ℝ ∞ (fun z => κ z • D z) := by
  exact contDiff_smul_aux hΩ hκ hs hD

private theorem ode_local_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E → E) (K : NNReal) (C : ℝ)
    (hK : ∀ t, LipschitzWith K (F t)) (hc : ∀ x, Continuous fun t => F t x)
    (hC : ∀ t x, ‖F t x‖ ≤ C) (t₀ : ℝ) (x₀ : E) (n : ℕ) :
    ∃ w : ℝ → E, w t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - (n + 1)) (t₀ + (n + 1)), HasDerivAt w (F t (w t)) t := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ x₀)
  have hn : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
  have hmem : t₀ ∈ Icc (t₀ - ((n:ℝ) + 1)) (t₀ + ((n:ℝ) + 1)) := by
    constructor <;> linarith
  have hPL : IsPicardLindelof F (tmin := t₀ - ((n:ℝ) + 1)) (tmax := t₀ + ((n:ℝ) + 1))
      ⟨t₀, hmem⟩ x₀ (⟨C, hC0⟩ * ⟨(n:ℝ) + 1, hn⟩) 0 ⟨C, hC0⟩ K := by
    refine ⟨fun t _ => (hK t).lipschitzOnWith, fun x _ => (hc x).continuousOn,
      fun t _ x _ => hC t x, ?_⟩
    have h1 : max (t₀ + ((n:ℝ) + 1) - t₀) (t₀ - (t₀ - ((n:ℝ) + 1))) = (n:ℝ) + 1 := by simp
    have h2 : ((⟨C, hC0⟩ * ⟨(n:ℝ) + 1, hn⟩ : NNReal) : ℝ) = C * ((n:ℝ) + 1) := rfl
    simp only [h1, h2, NNReal.coe_zero, sub_zero]
    exact le_rfl
  obtain ⟨w, hw0, hw⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨w, hw0, fun t ht => (hw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem exists_global_solution_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E → E) (K : NNReal) (C : ℝ)
    (hK : ∀ t, LipschitzWith K (F t)) (hc : ∀ x, Continuous fun t => F t x)
    (hC : ∀ t x, ‖F t x‖ ≤ C) (t₀ : ℝ) (x₀ : E) :
    ∃ w : ℝ → E, w t₀ = x₀ ∧ ∀ t, HasDerivAt w (F t (w t)) t := by
  choose α hα0 hα using ode_local_aux F K C hK hc hC t₀ x₀
  have huniq : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Ioo (t₀ - (n + 1)) (t₀ + (n + 1))) := by
    intro n m hnm
    have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    refine ODE_solution_unique_of_mem_Ioo (v := F) (s := fun _ => univ) (K := K) (t₀ := t₀)
      (fun t _ => (hK t).lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hα n t ht, trivial⟩)
      (fun t ht => ⟨hα m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩) ?_
    rw [hα0, hα0]
  refine ⟨fun t => α ⌈|t - t₀|⌉₊ t, hα0 _, fun t => ?_⟩
  set N := ⌈|t - t₀|⌉₊ with hN
  have key : ∀ s, |s - t₀| < N + 1 → α ⌈|s - t₀|⌉₊ s = α (N + 1) s := by
    intro s hs
    apply huniq
    · apply Nat.ceil_le.mpr; push_cast; exact hs.le
    · have := abs_lt.mp ((Nat.le_ceil |s - t₀|).trans_lt (lt_add_one _))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have ht : |t - t₀| < N + 1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
  have h1 := hα (N + 1) t (by
    have := abs_lt.mp ht
    push_cast
    exact ⟨by linarith [this.1], by linarith [this.2]⟩)
  rw [← key t ht] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hopen : IsOpen {s : ℝ | |s - t₀| < N + 1} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds ht] with s hs using key s hs

private theorem ode_global_aux (F : ℝ × ℝ → ℝ × ℝ) (K : NNReal) (C : ℝ) (hK : LipschitzWith K F)
    (hC : ∀ x, ‖F x‖ ≤ C) (x₀ : ℝ × ℝ) :
    ∃ w : ℝ → ℝ × ℝ, w 0 = x₀ ∧ ∀ t, HasDerivAt w (F (w t)) t :=
  exists_global_solution_aux (fun _ => F) K C (fun _ => hK) (fun _ => continuous_const)
    (fun _ => hC) 0 x₀

private theorem ode_dist_fwd (F : ℝ × ℝ → ℝ × ℝ) (K : NNReal) (hK : LipschitzWith K F)
    {v w : ℝ → ℝ × ℝ} (hv : ∀ t, HasDerivAt v (F (v t)) t) (hw : ∀ t, HasDerivAt w (F (w t)) t)
    (t : ℝ) (ht : 0 ≤ t) : dist (v t) (w t) ≤ dist (v 0) (w 0) * Real.exp (K * t) := by
  have h := dist_le_of_trajectories_ODE (v := fun _ => F) (K := K) (a := 0) (b := t) (fun _ => hK)
    (fun s _ => (hv s).continuousAt.continuousWithinAt) (fun s _ => (hv s).hasDerivWithinAt)
    (fun s _ => (hw s).continuousAt.continuousWithinAt) (fun s _ => (hw s).hasDerivWithinAt)
    le_rfl t ⟨ht, le_rfl⟩
  simpa using h

private theorem ode_dist_aux (F : ℝ × ℝ → ℝ × ℝ) (K : NNReal) (hK : LipschitzWith K F)
    {v w : ℝ → ℝ × ℝ} (hv : ∀ t, HasDerivAt v (F (v t)) t) (hw : ∀ t, HasDerivAt w (F (w t)) t)
    (t : ℝ) : dist (v t) (w t) ≤ dist (v 0) (w 0) * Real.exp (K * |t|) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact ode_dist_fwd F K hK hv hw t ht
  · have hr : ∀ {u : ℝ → ℝ × ℝ}, (∀ t, HasDerivAt u (F (u t)) t) →
        ∀ t, HasDerivAt (fun t => u (-t)) (-F (u (-t))) t := fun hu t => by
      simpa [Function.comp_def] using (hu (-t)).scomp t (hasDerivAt_neg t)
    have h := ode_dist_fwd (fun x => -F x) K hK.neg (hr hv) (hr hw) (-t) (by linarith)
    rw [abs_of_nonpos ht]
    simpa using h

/-- The global flow of a C¹ field with compact support. -/
theorem exists_flow {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    ∃ φ : ℝ → ℝ × ℝ → ℝ × ℝ, Continuous (fun y : ℝ × (ℝ × ℝ) => φ y.1 y.2) ∧ (∀ x, φ 0 x = x) ∧
      (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧ ∀ x t, HasDerivAt (fun t => φ t x) (F (φ t x)) t := by
  obtain ⟨K, hK⟩ := hF.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hF.continuous
  choose w hw0 hw using fun x => ode_global_aux F K C hK hC x
  refine ⟨fun t x => w x t, ?_, hw0, ?_, hw⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    have hwc : Continuous (w x) := continuous_iff_continuousAt.2 fun s => (hw x s).continuousAt
    have hb : ∀ q : ℝ × (ℝ × ℝ), dist (w q.2 q.1) (w x t) ≤
        dist q.2 x * Real.exp (K * |q.1|) + dist (w x q.1) (w x t) := by
      rintro ⟨s, y⟩
      have h := ode_dist_aux F K hK (hw y) (hw x) s
      rw [hw0, hw0] at h
      exact (dist_triangle _ (w x s) _).trans (by gcongr)
    have hlim : Tendsto (fun q : ℝ × (ℝ × ℝ) =>
        dist q.2 x * Real.exp (K * |q.1|) + dist (w x q.1) (w x t)) (𝓝 (t, x)) (𝓝 0) := by
      have : Continuous (fun q : ℝ × (ℝ × ℝ) =>
        dist q.2 x * Real.exp (K * |q.1|) + dist (w x q.1) (w x t)) := by fun_prop
      simpa using this.tendsto (t, x)
    exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) hb hlim)
  · intro s t x
    have h := ODE_solution_unique_univ (v := fun _ => F) (s := fun _ => univ) (K := K) (t₀ := 0)
      (f := fun s => w x (s + t)) (g := w (w x t)) (fun _ => hK.lipschitzOnWith)
      (fun s => ⟨(hw x (s + t)).comp_add_const s t, trivial⟩)
      (fun s => ⟨hw _ s, trivial⟩) (by simp [hw0])
    exact congrFun h s

/-- An integral curve of a smooth field is smooth. -/
theorem contDiff_of_ode {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ ∞ F) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t, HasDerivAt z (F (z t)) t) : ContDiff ℝ ∞ z := by
  have hd : deriv z = fun t => F (z t) := funext fun t => (hz t).deriv
  refine contDiff_infty.2 fun n => ?_
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hz t).continuousAt)
  | succ n ih =>
    push_cast
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (hz t).differentiableAt, by simp, ?_⟩
    rw [hd]
    exact (contDiff_infty.1 hF n).comp ih

/-- LaSalle's principle: if every point of `K` along whose forward orbit `W` is constant is `P`, then
an orbit in `K` along which `W` decreases tends to `P`. -/
theorem lasalle {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : Continuous (fun y : ℝ × (ℝ × ℝ) => φ y.1 y.2))
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x)) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {W : ℝ × ℝ → ℝ} (hW : ContinuousOn W K) {x P : ℝ × ℝ} (hx : ∀ t, 0 ≤ t → φ t x ∈ K)
    (hanti : AntitoneOn (fun t => W (φ t x)) (Ici 0))
    (hP : ∀ z ∈ K, (∀ t, 0 ≤ t → φ t z ∈ K) → (∀ t, 0 ≤ t → W (φ t z) = W z) → z = P) :
    Tendsto (fun t => φ t x) atTop (𝓝 P) := by
  have hmem : ∀ᶠ t in atTop, φ t x ∈ K := (eventually_ge_atTop 0).mono hx
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun t => W (φ t x)) atTop (𝓝 L) := by
    have ha : Antitone (fun t : ℝ => W (φ (max t 0) x)) := fun a b hab =>
      hanti (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    have hbd : BddBelow (range fun t : ℝ => W (φ (max t 0) x)) := by
      refine (hK.image_of_continuousOn hW).bddBelow.mono ?_
      rintro _ ⟨t, rfl⟩
      exact mem_image_of_mem W (hx _ (le_max_right t 0))
    refine ⟨_, (tendsto_atTop_ciInf ha hbd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [max_eq_left ht]
  refine hK.tendsto_nhds_of_unique_mapClusterPt hmem fun z hz hcl => ?_
  obtain ⟨U, hU, hUz⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have key : ∀ p : ℝ × ℝ, ∀ s : ℝ, 0 ≤ s → Tendsto (fun t => φ (s + t) x) U (𝓝 p) →
      p ∈ K ∧ W p = L := by
    intro p s hs hp
    have hsK : ∀ᶠ t in (U : Filter ℝ), φ (s + t) x ∈ K :=
      hU ((eventually_ge_atTop 0).mono fun t ht => hx _ (add_nonneg hs ht))
    have hpK : p ∈ K := hK.isClosed.mem_of_tendsto hp hsK
    refine ⟨hpK, tendsto_nhds_unique
      ((hW p hpK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, hsK⟩)) ?_⟩
    exact (hL.comp (tendsto_atTop_add_const_left atTop s tendsto_id)).mono_left hU
  have hz0 := key z 0 le_rfl (by simpa using hUz)
  have hzs : ∀ s, 0 ≤ s → φ s z ∈ K ∧ W (φ s z) = L := by
    intro s hs
    refine key _ s hs ?_
    have hc : Continuous (φ s) := hφ.comp (Continuous.prodMk_right s)
    simp only [hadd]
    exact (hc.tendsto z).comp hUz
  exact hP z hz (fun t ht => (hzs t ht).1) fun t ht => (hzs t ht).2.trans hz0.2.symm

/-- The first time at which a path leaves an open set. -/
theorem first_exit {y : ℝ → ℝ × ℝ} (hy : Continuous y) {O : Set (ℝ × ℝ)} (hO : IsOpen O) {t₀ t₁ : ℝ}
    (h01 : t₀ ≤ t₁) (h0 : y t₀ ∈ O) (h1 : y t₁ ∉ O) :
    ∃ T, t₀ < T ∧ T ≤ t₁ ∧ y T ∉ O ∧ ∀ s, t₀ ≤ s → s < T → y s ∈ O := by
  have hc : IsCompact (Icc t₀ t₁ ∩ y ⁻¹' Oᶜ) :=
    isCompact_Icc.inter_right (hO.isClosed_compl.preimage hy)
  obtain ⟨T, ⟨⟨hT0, hT1⟩, hTO⟩, hmin⟩ := hc.exists_isLeast ⟨t₁, ⟨h01, le_rfl⟩, h1⟩
  refine ⟨T, lt_of_le_of_ne hT0 ?_, hT1, hTO, fun s hs hsT => ?_⟩
  · rintro rfl; exact hTO h0
  · by_contra h
    exact absurd (hmin ⟨⟨hs, hsT.le.trans hT1⟩, h⟩) (not_le.2 hsT)

/-- A function that is nonnegative just before a zero has nonpositive derivative there. -/
theorem deriv_nonpos_of_left {h : ℝ → ℝ} {d t₀ T : ℝ} (h0 : t₀ < T) (hd : HasDerivAt h d T) (hT : h T = 0)
    (hpos : ∀ s, t₀ ≤ s → s < T → 0 ≤ h s) : d ≤ 0 := by
  have h := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio T) (by simp)).1 hd.hasDerivWithinAt
  refine le_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with s hs
  rw [slope_def_field, hT, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hpos s hs.1.le hs.2) (by linarith [hs.2])

/-- Two integral curves that meet are translates, if one of them stays in the region where the field is
`C¹`. The other only has to satisfy the equation where it is in that region. -/
theorem ode_translate {Ω : Set (ℝ × ℝ)} {F : ℝ × ℝ → ℝ × ℝ} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {P y : ℝ → ℝ × ℝ} (hP : ∀ t, HasDerivAt P (F (P t)) t) (hPΩ : ∀ t, P t ∈ Ω) (hy : Continuous y)
    (hyF : ∀ t, y t ∈ Ω → HasDerivAt y (F (y t)) t) {s₀ t₀ : ℝ} (h0 : y t₀ = P s₀) :
    ∀ t, y t = P (t - t₀ + s₀) := by
  have hQ : ∀ t, HasDerivAt (fun t => P (t - t₀ + s₀)) (F (P (t - t₀ + s₀))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => t - t₀ + s₀) 1 t :=
      ((hasDerivAt_id t).sub_const t₀).add_const s₀
    simpa [Function.comp_def] using (hP (t - t₀ + s₀)).scomp t h1
  have hQc : Continuous (fun t => P (t - t₀ + s₀)) :=
    continuous_iff_continuousAt.2 fun t => (hQ t).continuousAt
  have hcl : IsClopen {t | y t = P (t - t₀ + s₀)} := by
    refine ⟨isClosed_eq hy hQc, isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    have ht' : y t = P (t - t₀ + s₀) := ht
    have hyt : y t ∈ Ω := ht' ▸ hPΩ _
    obtain ⟨K, S, hS, hKS⟩ := (hF.contDiffAt (hΩ.mem_nhds hyt)).exists_lipschitzOnWith
    have hS' : S ∈ 𝓝 (P (t - t₀ + s₀)) := ht' ▸ hS
    refine ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => S) (K := K)
      (Eventually.of_forall fun _ => hKS) ?_ ?_ ht'
    · filter_upwards [hy.continuousAt.preimage_mem_nhds hS,
        hy.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hyt)] with s h1 h2
      exact ⟨hyF s h2, h1⟩
    · filter_upwards [hQc.continuousAt.preimage_mem_nhds hS'] with s h1
      exact ⟨hQ s, h1⟩
  have hu := hcl.eq_univ ⟨t₀, by simp [h0]⟩
  exact fun t => (hu ▸ mem_univ t : t ∈ {t | y t = P (t - t₀ + s₀)})

end BDNK.Shock.E1
