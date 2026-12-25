import StaticUniqueness.MaxPBasic

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- The Gaussian barrier. -/
def maxpW (α : ℝ) (y : E3) (z : E3) : ℝ := Real.exp (-α * ‖z - y‖ ^ 2)

theorem maxp_W_contDiff (α : ℝ) (y : E3) : ContDiff ℝ 2 (maxpW α y) := by
  unfold maxpW
  exact Real.contDiff_exp.comp
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))

theorem maxp_W_L (a : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (α : ℝ) (y x : E3) :
    maxpL a b (maxpW α y) x = maxpW α y x *
      (4 * α ^ 2 * (∑ i, ∑ j, a i j * ((x i - y i) * (x j - y j)))
        - 2 * α * (∑ i, a i i + ∑ k, b k * (x k - y k))) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s => Real.exp (-α * s)) (-α * Real.exp (-α * s)) s :=
    fun s => by
      have := ((hasDerivAt_id s).const_mul (-α)).exp
      simpa [mul_comm] using this
  have h2 : ∀ s : ℝ, HasDerivAt (fun s => -α * Real.exp (-α * s))
      (α ^ 2 * Real.exp (-α * s)) s := fun s => by
    have := (h1 s).const_mul (-α)
    convert this using 1
    ring
  have p1 : ∀ k, pd univ k (maxpW α y) x
      = 2 * (x k - y k) * (-α * Real.exp (-α * ‖x - y‖ ^ 2)) := fun k =>
    maxp_radial_pd (φ := fun s => Real.exp (-α * s)) (h1 _) k
  have p2 : ∀ i j, pd univ i (pd univ j (maxpW α y)) x
      = 4 * ((x i - y i) * (x j - y j)) * (α ^ 2 * Real.exp (-α * ‖x - y‖ ^ 2))
        + 2 * (if i = j then 1 else 0) * (-α * Real.exp (-α * ‖x - y‖ ^ 2)) := fun i j =>
    maxp_radial_pd2 (φ := fun s => Real.exp (-α * s))
      (φ' := fun s => -α * Real.exp (-α * s)) (Eventually.of_forall fun _ => h1 _) (h2 _) i j
  unfold maxpL
  simp only [p1, p2]
  unfold maxpW
  generalize Real.exp (-α * ‖x - y‖ ^ 2) = e
  simp [Fin.sum_univ_three]
  ring

/-- Two balls touching from inside. -/
theorem maxp_inner_ball {y x₁ z : E3} {ρ : ℝ} (h1 : ‖x₁ - y‖ = ρ)
    (hz : ‖z - midpoint ℝ y x₁‖ ≤ ρ / 2) (hne : z ≠ x₁) : ‖z - y‖ < ρ := by
  set m := midpoint ℝ y x₁ with hm
  have hm2 : m = (1 / 2 : ℝ) • (y + x₁) := by
    rw [hm, midpoint_eq_smul_add]; simp
  have e1 : z - y = (z - m) + (x₁ - m) := by
    rw [hm2]; module
  have e2 : z - x₁ = (z - m) - (x₁ - m) := by abel
  have e3 : x₁ - m = (1 / 2 : ℝ) • (x₁ - y) := by
    rw [hm2]; module
  have h3 : ‖x₁ - m‖ = ρ / 2 := by
    rw [e3, norm_smul, h1]; norm_num; ring
  have hp := parallelogram_law_with_norm ℝ (z - m) (x₁ - m)
  rw [← e1, ← e2, h3] at hp
  have hpos : 0 < ‖z - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hρ : 0 ≤ ρ := h1 ▸ norm_nonneg _
  have h4 : ‖z - m‖ * ‖z - m‖ ≤ (ρ / 2) * (ρ / 2) :=
    mul_self_le_mul_self (norm_nonneg _) hz
  by_contra hcon
  push Not at hcon
  have h5 := mul_self_le_mul_self hρ hcon
  nlinarith [mul_pos hpos hpos]

/-- Choice of the touching ball. -/
theorem maxp_touch {Ω : Set E3} (hΩ : IsOpen Ω) {u : E3 → ℝ} (hu : ContinuousOn u Ω)
    {A : ℝ} (hA : ∀ x ∈ Ω, u x ≤ A) {x₀ : E3} (hx₀ : x₀ ∈ Ω) (hmax : u x₀ = A)
    (hne : ¬ ∀ᶠ y in 𝓝 x₀, u y = A) :
    ∃ (y x₁ : E3) (ρ : ℝ), 0 < ρ ∧ x₁ ∈ Ω ∧ u x₁ = A ∧ ‖x₁ - y‖ = ρ ∧
      ∀ z, ‖z - y‖ ≤ ρ → z ≠ x₁ → z ∈ Ω ∧ u z < A := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx₀)
  have hfr : ∃ᶠ y in 𝓝 x₀, u y ≠ A := Filter.not_eventually.mp hne
  obtain ⟨y, hyA, hyr⟩ := (hfr.and_eventually (Metric.ball_mem_nhds x₀ (half_pos hr))).exists
  replace hyr : dist y x₀ < r / 2 := hyr
  rw [dist_eq_norm] at hyr
  let Z : Set E3 := Metric.closedBall x₀ r ∩ u ⁻¹' {A}
  have hZc : IsClosed Z :=
    (hu.mono hball).preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_singleton
  have hZ : IsCompact Z :=
    (isCompact_closedBall x₀ r).of_isClosed_subset hZc inter_subset_left
  have hx₀Z : x₀ ∈ Z := ⟨Metric.mem_closedBall_self hr.le, hmax⟩
  obtain ⟨x₁, hx₁, hmin⟩ := hZ.exists_isMinOn ⟨x₀, hx₀Z⟩
    (f := fun z => ‖z - y‖) (by fun_prop)
  have hle : ∀ z ∈ Z, ‖x₁ - y‖ ≤ ‖z - y‖ := fun z hz => hmin hz
  have h0 : ‖x₁ - y‖ < r / 2 := lt_of_le_of_lt (hle x₀ hx₀Z) (by rwa [norm_sub_rev])
  have hx₁y : x₁ ≠ y := fun h => hyA (h ▸ hx₁.2)
  have hpos : 0 < ‖x₁ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁y)
  refine ⟨midpoint ℝ y x₁, x₁, ‖x₁ - y‖ / 2, half_pos hpos, hball hx₁.1, hx₁.2, ?_, ?_⟩
  · have e3 : x₁ - midpoint ℝ y x₁ = (1 / 2 : ℝ) • (x₁ - y) := by
      rw [midpoint_eq_smul_add]
      simp only [invOf_eq_inv]
      module
    rw [e3, norm_smul]; norm_num; ring
  · intro z hz hzne
    have h2 := maxp_inner_ball rfl hz hzne
    have h3 : z ∈ Metric.closedBall x₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖z - x₀‖ = ‖(z - y) + (y - x₀)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖y - x₀‖ := norm_add_le _ _
        _ ≤ r := by linarith
    refine ⟨hball h3, lt_of_le_of_ne (hA z (hball h3)) fun h => ?_⟩
    exact absurd (hle z ⟨h3, h⟩) (not_le.mpr h2)

/-- A continuous positive function on a compact set is bounded below. -/
theorem maxp_lower {K : Set E3} (hK : IsCompact K) {q : E3 → ℝ} (hq : ContinuousOn q K)
    (hpos : ∀ x ∈ K, 0 < q x) : ∃ m, 0 < m ∧ ∀ x ∈ K, m ≤ q x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hq
    exact ⟨q x, hpos x hx, fun z hz => hmin hz⟩

theorem maxp_quad_pos {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : a.PosDef) {x y : E3} (h : x ≠ y) :
    0 < ∑ i, ∑ j, a i j * ((x i - y i) * (x j - y j)) := by
  have h1 : (fun i => x i - y i) ≠ 0 := fun h0 => h <| by
    ext i
    exact sub_eq_zero.mp (congrFun h0 i)
  have h2 := ha.dotProduct_mulVec_pos h1
  convert h2 using 1
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- For large `α` the barrier is a strict subsolution on compact sets away from its centre. -/
theorem maxp_W_pos {K : Set E3} (hK : IsCompact K) {a : MetricField} {b : Fin 3 → E3 → ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) K) (hb : ∀ k, ContinuousOn (b k) K)
    (hpos : ∀ x ∈ K, (a x).PosDef) {y : E3} (hy : y ∉ K) :
    ∃ α : ℝ, 0 < α ∧ ∀ x ∈ K, 0 < maxpL (a x) (fun k => b k x) (maxpW α y) x := by
  have hc : ∀ i : Fin 3, Continuous fun x : E3 => x i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
  obtain ⟨m, hm, hmq⟩ := maxp_lower hK
    (q := fun x => ∑ i, ∑ j, a x i j * ((x i - y i) * (x j - y j)))
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (ha i j).mul (((hc i).sub continuous_const).mul ((hc j).sub continuous_const)).continuousOn)
    (fun x hx => maxp_quad_pos (hpos x hx) fun h => hy (h ▸ hx))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => ∑ i, a x i i + ∑ k, b k x * (x k - y k))
    ((continuousOn_finsetSum _ fun i _ => ha i i).add (continuousOn_finsetSum _ fun k _ =>
      (hb k).mul ((hc k).sub continuous_const).continuousOn))
  have hα : 0 < (|M| + 1) / m := by positivity
  refine ⟨(|M| + 1) / m, hα, fun x hx => ?_⟩
  rw [maxp_W_L]
  refine mul_pos (Real.exp_pos _) ?_
  have h1 := hmq x hx
  have h2 := (le_abs_self _).trans ((hM x hx).trans (le_abs_self M))
  simp only at h1
  set α := (|M| + 1) / m with hαdef
  have h3 : α * m = |M| + 1 := by rw [hαdef]; field_simp
  set q := ∑ i, ∑ j, a x i j * ((x i - y i) * (x j - y j))
  set t := ∑ i, a x i i + ∑ k, b k x * (x k - y k)
  have h4 : α * m ≤ α * q := mul_le_mul_of_nonneg_left h1 hα.le
  have h5 : 0 < 2 * (α * q) - t := by linarith [abs_nonneg M]
  have h6 : 4 * α ^ 2 * q - 2 * α * t = 2 * α * (2 * (α * q) - t) := by ring
  rw [h6]
  positivity

/-- The Hopf argument at the touching point. -/
theorem maxp_hopf {Ω : Set E3} (hΩ : IsOpen Ω) {a : MetricField} {b : Fin 3 → E3 → ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) Ω) (hb : ∀ k, ContinuousOn (b k) Ω)
    (hpos : ∀ x ∈ Ω, (a x).PosDef) {u : E3 → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hL : ∀ x ∈ Ω, maxpL (a x) (fun k => b k x) u x = 0)
    {A : ℝ} (hA : ∀ x ∈ Ω, u x ≤ A) {y x₁ : E3} {ρ : ℝ} (hρ : 0 < ρ) (hx₁ : x₁ ∈ Ω)
    (hu₁ : u x₁ = A) (hd : ‖x₁ - y‖ = ρ)
    (hlt : ∀ z, ‖z - y‖ ≤ ρ → z ≠ x₁ → z ∈ Ω ∧ u z < A) : False := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hx₁)
  set δ := min r (ρ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hr (half_pos hρ)
  have hKΩ : Metric.closedBall x₁ δ ⊆ Ω :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball
  have hyK : y ∉ Metric.closedBall x₁ δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, hd, not_le]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
  obtain ⟨α, hα, hW⟩ := maxp_W_pos (isCompact_closedBall x₁ δ)
    (fun i j => (ha i j).mono hKΩ) (fun k => (hb k).mono hKΩ) (fun x hx => hpos x (hKΩ hx)) hyK
  have huc : ContinuousOn u Ω := hu.continuousOn
  have hWc : Continuous (maxpW α y) := (maxp_W_contDiff α y).continuous
  -- gap on the part of the sphere inside the ball
  have hS : IsCompact (Metric.sphere x₁ δ ∩ Metric.closedBall y ρ) :=
    (isCompact_sphere x₁ δ).inter (isCompact_closedBall y ρ)
  obtain ⟨η, hη, hgap⟩ := maxp_lower hS (q := fun x => A - u x)
    (continuousOn_const.sub (huc.mono fun x hx => hKΩ (Metric.sphere_subset_closedBall hx.1)))
    (by
      rintro x ⟨hx1, hx2⟩
      rw [Metric.mem_closedBall, dist_eq_norm] at hx2
      have hne : x ≠ x₁ := by
        rintro rfl
        rw [Metric.mem_sphere, dist_self] at hx1
        exact hδ0.ne hx1
      exact sub_pos.mpr (hlt x hx2 hne).2)
  set ε := η / 2 with hε
  have hε0 : 0 < ε := half_pos hη
  let h : E3 → ℝ := fun x => 1 * u x + ε * maxpW α y x
  have hhc : ContinuousOn h Ω :=
    (continuousOn_const.mul huc).add (continuous_const.mul hWc).continuousOn
  have hWρ : maxpW α y x₁ = Real.exp (-α * ρ ^ 2) := by rw [maxpW, hd]
  have hbd : ∀ x ∈ Metric.sphere x₁ δ, h x < h x₁ := by
    intro x hx
    simp only [h, hu₁, hWρ, one_mul]
    by_cases hc : ‖x - y‖ ≤ ρ
    · have h1 : η ≤ A - u x := hgap x ⟨hx, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩
      have h2 : maxpW α y x ≤ 1 := by
        rw [maxpW, Real.exp_le_one_iff]
        nlinarith [sq_nonneg ‖x - y‖]
      have h3 := Real.exp_pos (-α * ρ ^ 2)
      nlinarith [mul_pos hε0 h3, mul_le_mul_of_nonneg_left h2 hε0.le]
    · push Not at hc
      have h1 : u x ≤ A := hA x (hKΩ (Metric.sphere_subset_closedBall hx))
      have h2 : maxpW α y x < Real.exp (-α * ρ ^ 2) := by
        rw [maxpW, Real.exp_lt_exp]
        have : ρ ^ 2 < ‖x - y‖ ^ 2 := pow_lt_pow_left₀ hc hρ.le (by norm_num)
        nlinarith
      linarith [mul_lt_mul_of_pos_left h2 hε0]
  obtain ⟨p, hpK, hpmax⟩ := (isCompact_closedBall x₁ δ).exists_isMaxOn
    ⟨x₁, Metric.mem_closedBall_self hδ0.le⟩ (hhc.mono hKΩ)
  have hp1 : h x₁ ≤ h p := hpmax (Metric.mem_closedBall_self hδ0.le)
  have hpb : p ∈ Metric.ball x₁ δ := by
    rw [Metric.mem_ball]
    refine lt_of_le_of_ne hpK fun he => ?_
    exact absurd (hbd p he) (not_lt.mpr hp1)
  have hloc : IsLocalMax h p :=
    hpmax.isLocalMax (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpb)
      Metric.ball_subset_closedBall)
  have hpΩ : p ∈ Ω := hKΩ hpK
  have hup : ContDiffAt ℝ 2 u p := hu.contDiffAt (hΩ.mem_nhds hpΩ)
  have hWp : ContDiffAt ℝ 2 (maxpW α y) p := (maxp_W_contDiff α y).contDiffAt
  have hhp : ContDiffAt ℝ 2 h p := (contDiffAt_const.mul hup).add (contDiffAt_const.mul hWp)
  have hfin := maxp_basic (hpos p hpΩ) (fun k => b k p) hhp hloc
  have hlin : maxpL (a p) (fun k => b k p) h p = _ :=
    maxp_L_lin hup hWp (a p) (fun k => b k p) 1 ε
  rw [hlin, hL p hpΩ] at hfin
  have := mul_pos hε0 (hW p hpK)
  linarith

theorem maxp_strong {Ω : Set E3} (hΩ : IsOpen Ω) {a : MetricField} {b : Fin 3 → E3 → ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) Ω) (hb : ∀ k, ContinuousOn (b k) Ω)
    (hpos : ∀ x ∈ Ω, (a x).PosDef) {u : E3 → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hL : ∀ x ∈ Ω, maxpL (a x) (fun k => b k x) u x = 0)
    {A : ℝ} (hA : ∀ x ∈ Ω, u x ≤ A) {x₀ : E3} (hx₀ : x₀ ∈ Ω) (hmax : u x₀ = A) :
    ∀ᶠ y in 𝓝 x₀, u y = A := by
  by_contra hne
  obtain ⟨y, x₁, ρ, hρ, hx₁, hu₁, hd, hlt⟩ := maxp_touch hΩ hu.continuousOn hA hx₀ hmax hne
  exact maxp_hopf hΩ ha hb hpos hu hL hA hρ hx₁ hu₁ hd hlt

end StaticUniqueness
