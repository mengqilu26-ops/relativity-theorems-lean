import EulerShock.FiniteSpeed
import EulerShock.VolumeRiccati

/-! # The breakdown argument, given the pointwise inequality -/

open MeasureTheory Set

namespace RelEuler

/-! ### The weight `max (x·ω - q - σ t) 0 ^ 2` -/

theorem bkd_hasDerivAt_sq_max (y : ℝ) :
    HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max y 0) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · have h1 : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [max_eq_right (le_of_lt hx)]; norm_num
    rw [max_eq_right h.le, mul_zero]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq h1
  · subst h
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, mul_zero, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have h1 : (fun y : ℝ => (max y 0) ^ 2) =O[nhds 0] fun y : ℝ => y ^ 2 := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right x 0)]
      exact max_le (le_abs_self x) (abs_nonneg x)
    refine h1.trans_isLittleO ?_
    exact Asymptotics.isLittleO_pow_id (by norm_num)
  · have h1 : (fun y : ℝ => (max y 0) ^ 2) =ᶠ[nhds y] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [max_eq_left (le_of_lt hx)]
    rw [max_eq_left h.le]
    have h2 := (hasDerivAt_pow 2 y).congr_of_eventuallyEq h1
    simpa using h2

theorem bkd_contDiff_sq_max : ContDiff ℝ 1 (fun y : ℝ => (max y 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (bkd_hasDerivAt_sq_max y).differentiableAt, ?_⟩
  have : deriv (fun y : ℝ => (max y 0) ^ 2) = fun y => 2 * max y 0 :=
    funext fun y => (bkd_hasDerivAt_sq_max y).deriv
  rw [this]
  fun_prop

/-- The weight. -/
noncomputable def bkdWeight (ω : E3) (q σ : ℝ) (z : ℝ × E3) : ℝ :=
  (max (inner ℝ z.2 ω - q - σ * z.1) 0) ^ 2

/-- The linear part of the phase. -/
noncomputable def bkdL (ω : E3) (σ : ℝ) : ℝ × E3 →L[ℝ] ℝ :=
  (innerSL ℝ ω).comp (ContinuousLinearMap.snd ℝ ℝ E3) - σ • ContinuousLinearMap.fst ℝ ℝ E3

theorem bkdL_apply (ω : E3) (σ : ℝ) (z : ℝ × E3) :
    bkdL ω σ z = inner ℝ z.2 ω - σ * z.1 := by
  simp [bkdL, real_inner_comm]

theorem bkd_phase_hasFDerivAt (ω : E3) (q σ : ℝ) (z : ℝ × E3) :
    HasFDerivAt (fun z : ℝ × E3 => inner ℝ z.2 ω - q - σ * z.1) (bkdL ω σ) z := by
  have h : (fun z : ℝ × E3 => inner ℝ z.2 ω - q - σ * z.1) = fun z => bkdL ω σ z - q := by
    funext z; rw [bkdL_apply]; ring
  rw [h]
  exact (bkdL ω σ).hasFDerivAt.sub_const q

theorem bkdWeight_contDiff (ω : E3) (q σ : ℝ) : ContDiff ℝ 1 (bkdWeight ω q σ) := by
  have h : bkdWeight ω q σ = (fun y : ℝ => (max y 0) ^ 2) ∘ fun z => bkdL ω σ z - q := by
    funext z
    simp only [bkdWeight, Function.comp, bkdL_apply]
    congr 2; ring
  rw [h]
  exact bkd_contDiff_sq_max.comp ((bkdL ω σ).contDiff.sub contDiff_const)

theorem bkdWeight_pd (ω : E3) (q σ : ℝ) (z : ℝ × E3) (μ : Fin 4) :
    pd μ (bkdWeight ω q σ) z
      = 2 * max (inner ℝ z.2 ω - q - σ * z.1) 0 * bkdL ω σ (e4 μ) := by
  have h := (bkd_hasDerivAt_sq_max (inner ℝ z.2 ω - q - σ * z.1)).comp_hasFDerivAt z
    (bkd_phase_hasFDerivAt ω q σ z)
  have h' : HasFDerivAt (bkdWeight ω q σ)
      ((2 * max (inner ℝ z.2 ω - q - σ * z.1) 0) • bkdL ω σ) z := h
  rw [pd, h'.fderiv]; rfl

theorem bkdWeight_pd_zero (ω : E3) (q σ : ℝ) (z : ℝ × E3) :
    pd 0 (bkdWeight ω q σ) z = -(2 * max (inner ℝ z.2 ω - q - σ * z.1) 0 * σ) := by
  rw [bkdWeight_pd, bkdL_apply]
  simp [e4]

theorem bkdWeight_pd_succ (ω : E3) (q σ : ℝ) (z : ℝ × E3) (i : Fin 3) :
    pd i.succ (bkdWeight ω q σ) z = 2 * max (inner ℝ z.2 ω - q - σ * z.1) 0 * ω i := by
  rw [bkdWeight_pd, bkdL_apply]
  simp [e4, EuclideanSpace.inner_single_left]

/-! ### Consequences of finite propagation speed -/

section
variable {eos : EOS} {T nb : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}

theorem bkd_spatiallyCompact (hnb : 0 < nb) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    (φ : ℝ × E3 → ℝ) (f : ℝ → E3 → ℝ) (hf : f nb 0 = 0) :
    SpatiallyCompact T (fun z => φ z * f (n z) (U z)) := by
  intro τ hτ
  refine ⟨1 + eos.cs nb * τ, fun t ht x hx => ?_⟩
  have hσ := eos.cs_pos hnb
  have h := finite_speed hnb sol hdata t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩ x
    (le_trans (by nlinarith [ht.2, mul_le_mul_of_nonneg_left ht.2 hσ.le]) hx)
  simp only [h.1, h.2, hf, mul_zero]

theorem bkd_relEnergy_eq (eos : EOS) (nb n : ℝ) (ω U : E3) :
    chargeDens eos nb ω 0 (-1) n U = relEnergy eos nb n U := by
  simp [chargeDens]

theorem bkd_integrable (hnb : 0 < nb) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    {φ : ℝ × E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (s K : ℝ) (ω : E3) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Integrable (fun x : E3 => φ (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x))) :=
  integrable_slice (T := T) (ψ := fun z => φ z * chargeDens eos nb ω s K (n z) (U z))
    ((hφ.continuous.continuousOn).mul (sol.contDiffOn_chargeDens nb s K ω).continuousOn)
    (bkd_spatiallyCompact hnb sol hdata φ (fun a b => chargeDens eos nb ω s K a b)
      (chargeDens_const eos nb s K ω)) ht

theorem bkd_integrable_relEnergy (hnb : 0 < nb) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    {φ : ℝ × E3 → ℝ} (hφ : ContDiff ℝ 1 φ) {t : ℝ} (ht : t ∈ Ico 0 T) :
    Integrable (fun x : E3 => φ (t, x) * relEnergy eos nb (n (t, x)) (U (t, x))) := by
  have h := bkd_integrable hnb sol hdata hφ 0 (-1) 0 ht
  simpa only [bkd_relEnergy_eq] using h

theorem bkd_integrable_relEnergy' (hnb : 0 < nb) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    Integrable (fun x : E3 => relEnergy eos nb (n (t, x)) (U (t, x))) := by
  have h := bkd_integrable_relEnergy hnb sol hdata (φ := fun _ => 1) contDiff_const ht
  simpa only [one_mul] using h

/-- Balance law for a weighted charge. -/
theorem bkd_balance (hnb : 0 < nb) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    {φ : ℝ × E3 → ℝ} (hφ : ContDiff ℝ 1 φ) (s K : ℝ) (ω : E3) :
    ContinuousOn (fun t => ∫ x : E3, φ (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x)))
        (Ico 0 T) ∧
      ∀ t ∈ Ioo 0 T,
        Integrable (fun x : E3 => pd 0 φ (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x))
          + ∑ i : Fin 3, pd i.succ φ (t, x) * chargeFlux eos nb ω s K (n (t, x)) (U (t, x)) i) ∧
        HasDerivAt
          (fun t => ∫ x : E3, φ (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x)))
          (∫ x : E3, (pd 0 φ (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x))
          + ∑ i : Fin 3, pd i.succ φ (t, x) * chargeFlux eos nb ω s K (n (t, x)) (U (t, x)) i))
          t := by
  have h := balance (T := T) (φ := φ) (a := fun z => chargeDens eos nb ω s K (n z) (U z))
    (F := fun i z => chargeFlux eos nb ω s K (n z) (U z) i) hφ.contDiffOn
    (sol.contDiffOn_chargeDens nb s K ω) (fun i => sol.contDiffOn_chargeFlux nb s K ω i)
    (bkd_spatiallyCompact hnb sol hdata φ (fun a b => chargeDens eos nb ω s K a b)
      (chargeDens_const eos nb s K ω))
    (fun i => bkd_spatiallyCompact hnb sol hdata φ (fun a b => chargeFlux eos nb ω s K a b i)
      (chargeFlux_const eos nb s K ω i))
  refine ⟨h.1, fun t ht => ?_⟩
  have h2 := h.2 t ht
  have h3 : ∀ x : E3, pd 0 (fun z => chargeDens eos nb ω s K (n z) (U z)) (t, x)
      + ∑ i : Fin 3, pd i.succ (fun z => chargeFlux eos nb ω s K (n z) (U z) i) (t, x) = 0 :=
    fun x => sol.charge_conservation nb s K ω (z := (t, x)) ht
  simp only [h3, mul_zero, add_zero] at h2
  exact h2

/-- The relative energy is conserved. -/
theorem bkd_energy_const (hnb : 0 < nb) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ x : E3, relEnergy eos nb (n (t, x)) (U (t, x))
      = totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x)) := by
  have h := bkd_balance hnb sol hdata (φ := fun _ => (1 : ℝ)) contDiff_const 0 (-1) 0
  have hpd : ∀ (μ : Fin 4) (z : ℝ × E3), pd μ (fun _ : ℝ × E3 => (1 : ℝ)) z = 0 := by
    intro μ z; simp [pd]
  simp only [hpd, one_mul, zero_mul, Finset.sum_const_zero, add_zero, integral_zero,
    bkd_relEnergy_eq] at h
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope
    (fun t => ∫ x : E3, relEnergy eos nb (n (t, x)) (U (t, x))) (fun _ => 0) ht.1
    (h.1.mono (Icc_subset_Ico_right ht.2)) (fun x hx => (h.2 x ⟨hx.1, hx.2.trans ht.2⟩).2)
  have h0 : t - 0 ≠ 0 := by rw [sub_zero]; exact ht.1.ne'
  have h1 := (div_eq_zero_iff.mp hc'.symm).resolve_right h0
  simp only [totalEnergy]
  linarith

end

/-! ### The pointwise lower bound for the production -/

/-- Purely algebraic step. -/
theorem bkd_alg {ζ m C k E D D' Q : ℝ} (hζ : ζ ≤ 2) (hζ0 : 0 ≤ ζ) (hm : 0 ≤ m) (hC : 0 < C)
    (hk : 0 ≤ k) (hE : 0 ≤ E) (hD : D' = D - k * E) (hQ : 0 ≤ Q) (hkey : m * D' ≤ Q + C * m ^ 2) :
    m * (ζ ^ 2 * D) - 4 * m * k * E - 4 * C * m ^ 2 ≤ 2 * ζ * Q := by
  have h1 : ζ ^ 2 ≤ 2 * ζ := by nlinarith
  have h2 : ζ ^ 2 ≤ 4 := by nlinarith
  have h3 : ζ ^ 2 * Q ≤ 2 * ζ * Q := mul_le_mul_of_nonneg_right h1 hQ
  have h4 : ζ ^ 2 * (m * D') ≤ ζ ^ 2 * (Q + C * m ^ 2) :=
    mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
  have h5 : ζ ^ 2 * (C * m ^ 2) ≤ 4 * (C * m ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h6 : ζ ^ 2 * (m * (k * E)) ≤ 4 * (m * (k * E)) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  subst hD
  nlinarith

section
variable {eos : EOS} {T nb : ℝ} {n : ℝ × E3 → ℝ} {U : ℝ × E3 → E3}

/-- The cap which contains the support of the weighted production. -/
def bkdCap (ω : E3) (q r : ℝ) : Set E3 := {x : E3 | ‖x‖ ≤ 1 + r ∧ q + r ≤ inner ℝ x ω}

theorem bkdCap_measurable (ω : E3) (q r : ℝ) : MeasurableSet (bkdCap ω q r) := by
  have h1 : IsClosed {x : E3 | ‖x‖ ≤ 1 + r} := isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {x : E3 | q + r ≤ inner ℝ x ω} :=
    isClosed_le continuous_const (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem bkdCap_finite (ω : E3) (q r : ℝ) : volume (bkdCap ω q r) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (t := Metric.closedBall 0 (1 + r)) ?_)
    measure_closedBall_lt_top
  intro x hx
  simpa using hx.1

theorem bkd_pointwise (hnb : 0 < nb) {s K K' C : ℝ} (hKK' : K ≤ K') (hC : 0 < C)
    {P : ℝ → ℝ → Prop} (key : KeyIneq eos nb s K K' C P) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    (hP : ∀ z ∈ slab T, P (n z) (lorentz (U z))) {ω : E3} (hω : ‖ω‖ = 1) {q : ℝ}
    (hq : -1 ≤ q) {t : ℝ} (ht : t ∈ Ioo 0 T) {m : ℝ} (hm : 0 ≤ m) (x : E3) :
    m * (bkdWeight ω q (eos.cs nb) (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x)))
        - 4 * m * (K' - K) * relEnergy eos nb (n (t, x)) (U (t, x))
        - (bkdCap ω q (eos.cs nb * t)).indicator (fun _ => 4 * C * m ^ 2) x
      ≤ pd 0 (bkdWeight ω q (eos.cs nb)) (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x))
          + ∑ i : Fin 3, pd i.succ (bkdWeight ω q (eos.cs nb)) (t, x)
              * chargeFlux eos nb ω s K (n (t, x)) (U (t, x)) i := by
  have hz : (t, x) ∈ slab T := ⟨⟨ht.1.le, ht.2⟩, mem_univ _⟩
  have hn := sol.pos _ hz
  have hE := relEnergy_nonneg eos hnb hn (U (t, x))
  have hprod := prod_eq eos hnb s K (n (t, x)) hω (U (t, x))
  have hR : pd 0 (bkdWeight ω q (eos.cs nb)) (t, x) * chargeDens eos nb ω s K (n (t, x)) (U (t, x))
          + ∑ i : Fin 3, pd i.succ (bkdWeight ω q (eos.cs nb)) (t, x)
              * chargeFlux eos nb ω s K (n (t, x)) (U (t, x)) i
        = 2 * max (inner ℝ x ω - q - eos.cs nb * t) 0
          * prodS eos nb s K (n (t, x)) (inner ℝ (U (t, x)) ω) (lorentz (U (t, x))) := by
    rw [← hprod]
    simp only [bkdWeight_pd_zero, bkdWeight_pd_succ, Fin.sum_univ_three]
    ring
  rw [hR]
  have hk : 0 ≤ K' - K := sub_nonneg.mpr hKK'
  have hmk : 0 ≤ 4 * m * (K' - K) * relEnergy eos nb (n (t, x)) (U (t, x)) := by positivity
  have hind : 0 ≤ (bkdCap ω q (eos.cs nb * t)).indicator (fun _ => 4 * C * m ^ 2) x :=
    indicator_nonneg (fun _ _ => by positivity) x
  by_cases hball : ‖x‖ ≤ 1 + eos.cs nb * t
  · by_cases hph : q + eos.cs nb * t ≤ inner ℝ x ω
    · have hmem : x ∈ bkdCap ω q (eos.cs nb * t) := ⟨hball, hph⟩
      rw [indicator_of_mem hmem]
      have hin : inner ℝ x ω ≤ ‖x‖ := by
        have := real_inner_le_norm x ω
        rwa [hω, mul_one] at this
      have hg : 0 < lorentz (U (t, x)) := lt_of_lt_of_le one_pos (one_le_lorentz _)
      have hkey := key (n (t, x)) (inner ℝ (U (t, x)) ω) (lorentz (U (t, x))) hn hg
        (inner_sq_add_one_le hω _) (hP _ hz)
      have h0 := hkey 0 le_rfl
      refine bkd_alg (D' := densS eos nb s K' (n (t, x)) (inner ℝ (U (t, x)) ω)
        (lorentz (U (t, x)))) ?_ (le_max_right _ _) hm hC hk hE ?_ ?_ (hkey m hm)
      · exact max_le (by linarith) (by norm_num)
      · rw [← chargeDens_eq]; simp only [chargeDens]; ring
      · simpa using h0
    · have hmax : max (inner ℝ x ω - q - eos.cs nb * t) 0 = 0 :=
        max_eq_right (by linarith [not_le.mp hph])
      simp only [bkdWeight, hmax]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
      linarith
  · have h := finite_speed hnb sol hdata t ⟨ht.1.le, ht.2⟩ x (not_le.mp hball).le
    have hd0 := chargeDens_const eos nb s K ω
    have hp0 : prodS eos nb s K (n (t, x)) (inner ℝ (U (t, x)) ω) (lorentz (U (t, x))) = 0 := by
      rw [← hprod, h.1, h.2, hd0]
      simp [chargeFlux_const]
    rw [hp0]
    rw [h.1, h.2] at hmk ⊢
    rw [hd0]
    linarith

/-- The differential inequality for the weighted charge. -/
theorem bkd_integral_ineq (hnb : 0 < nb) {s K K' C : ℝ} (hKK' : K ≤ K') (hC : 0 < C)
    {P : ℝ → ℝ → Prop} (key : KeyIneq eos nb s K K' C P) (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    (hP : ∀ z ∈ slab T, P (n z) (lorentz (U z))) {ω : E3} (hω : ‖ω‖ = 1) {q : ℝ}
    (hq : -1 ≤ q) (hq1 : q < 1) {t : ℝ} (ht : t ∈ Ioo 0 T) {m : ℝ} (hm : 0 ≤ m) :
    m * (∫ x : E3, bkdWeight ω q (eos.cs nb) (t, x)
          * chargeDens eos nb ω s K (n (t, x)) (U (t, x)))
        - 4 * m * (K' - K) * totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x))
        - 256 * C * m ^ 2 * (1 + eos.cs nb * t)
      ≤ ∫ x : E3, (pd 0 (bkdWeight ω q (eos.cs nb)) (t, x)
            * chargeDens eos nb ω s K (n (t, x)) (U (t, x))
          + ∑ i : Fin 3, pd i.succ (bkdWeight ω q (eos.cs nb)) (t, x)
              * chargeFlux eos nb ω s K (n (t, x)) (U (t, x)) i) := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hσ := eos.cs_pos hnb
  have hI1 := (bkd_integrable hnb sol hdata (bkdWeight_contDiff ω q (eos.cs nb)) s K ω
    ht').const_mul m
  have hI2 := (bkd_integrable_relEnergy' hnb sol hdata ht').const_mul (4 * m * (K' - K))
  have hI3 : Integrable ((bkdCap ω q (eos.cs nb * t)).indicator fun _ : E3 => 4 * C * m ^ 2) :=
    (integrable_indicator_iff (bkdCap_measurable _ _ _)).mpr
      (integrableOn_const (bkdCap_finite _ _ _).ne)
  have hI4 := ((bkd_balance hnb sol hdata (bkdWeight_contDiff ω q (eos.cs nb)) s K ω).2 t ht).1
  have hmono := integral_mono ((hI1.sub hI2).sub hI3) hI4
    (fun x => bkd_pointwise hnb hKK' hC key sol hdata hP hω hq ht hm x)
  rw [integral_sub' (hI1.sub hI2) hI3, integral_sub' hI1 hI2, integral_const_mul,
    integral_const_mul, bkd_energy_const hnb sol hdata ht,
    integral_indicator (bkdCap_measurable _ _ _), setIntegral_const, smul_eq_mul] at hmono
  have hvol : volume.real (bkdCap ω q (eos.cs nb * t)) ≤ 64 * (1 + eos.cs nb * t) :=
    cap_volume hω hq hq1 (mul_nonneg hσ.le ht.1.le)
  have h5 : volume.real (bkdCap ω q (eos.cs nb * t)) * (4 * C * m ^ 2)
      ≤ 64 * (1 + eos.cs nb * t) * (4 * C * m ^ 2) :=
    mul_le_mul_of_nonneg_right hvol (by positivity)
  linarith

/-- The initial value of the weighted charge. -/
theorem bkd_initial (hnb : 0 < nb) (hT : 0 < T) (s : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (sol : IsC1Solution eos T n U)
    (hdata : ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)))
    {ω : E3} (hω : ‖ω‖ = 1) {q : ℝ} (hq : -1 ≤ q) :
    s * shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x))
        - 4 * K * totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x))
      ≤ ∫ x : E3, bkdWeight ω q (eos.cs nb) (0, x)
          * chargeDens eos nb ω s K (n (0, x)) (U (0, x)) := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hφ := bkdWeight_contDiff ω q (eos.cs nb)
  have hI1 := (bkd_integrable hnb sol hdata hφ 1 0 ω h0).const_mul s
  have hI2 := (bkd_integrable_relEnergy' hnb sol hdata h0).const_mul (4 * K)
  have hI3 := bkd_integrable hnb sol hdata hφ s K ω h0
  have hmono := integral_mono (hI1.sub hI2) hI3 (fun x => by
    have hz : ((0 : ℝ), x) ∈ slab T := ⟨h0, mem_univ _⟩
    have hE := relEnergy_nonneg eos hnb (sol.pos _ hz) (U (0, x))
    show s * (bkdWeight ω q (eos.cs nb) (0, x) * chargeDens eos nb ω 1 0 (n (0, x)) (U (0, x)))
        - 4 * K * relEnergy eos nb (n (0, x)) (U (0, x))
      ≤ bkdWeight ω q (eos.cs nb) (0, x) * chargeDens eos nb ω s K (n (0, x)) (U (0, x))
    by_cases hx : ‖x‖ ≤ 1
    · have hin : inner ℝ x ω ≤ ‖x‖ := by
        have := real_inner_le_norm x ω
        rwa [hω, mul_one] at this
      have hw : bkdWeight ω q (eos.cs nb) (0, x) ≤ 4 := by
        have h1 : max (inner ℝ x ω - q - eos.cs nb * 0) 0 ≤ 2 :=
          max_le (by linarith) (by norm_num)
        have h2 : 0 ≤ max (inner ℝ x ω - q - eos.cs nb * 0) 0 := le_max_right _ _
        simp only [bkdWeight]
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right hw (mul_nonneg hK hE)
      simp only [chargeDens]
      linarith
    · have h := hdata x (not_le.mp hx).le
      simp only at h
      rw [h.1, h.2] at hE ⊢
      rw [chargeDens_const, chargeDens_const]
      have := mul_nonneg hK hE
      linarith)
  rw [integral_sub' hI1 hI2, integral_const_mul, integral_const_mul] at hmono
  have hsh : shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x))
      = ∫ x : E3, bkdWeight ω q (eos.cs nb) (0, x)
          * chargeDens eos nb ω 1 0 (n (0, x)) (U (0, x)) := by
    simp only [shockFunctional, bkdWeight, chargeDens, mul_zero, sub_zero, one_mul, zero_mul]
  rw [hsh, totalEnergy]
  exact hmono

end

theorem breakdown_of_keyIneq (eos : EOS) {nb : ℝ} (hnb : 0 < nb) {s K K' C : ℝ}
    (hs : s = 1 ∨ s = -1) (hK : 0 ≤ K) (hKK' : K ≤ K') (hC : 0 < C) {P : ℝ → ℝ → Prop}
    (key : KeyIneq eos nb s K K' C P) :
    ∃ Λ C' : ℝ, 0 < Λ ∧ 0 < C' ∧
      ∀ (T : ℝ) (n : ℝ × E3 → ℝ) (U : ℝ × E3 → E3), 0 < T → IsC1Solution eos T n U →
        ConstantOutsideUnitBall nb (fun x => n (0, x)) (fun x => U (0, x)) →
        (∀ z ∈ slab T, P (n z) (lorentz (U z))) →
        ∀ ω : E3, ‖ω‖ = 1 → ∀ q ∈ Ico (-1 : ℝ) 1,
          Λ * totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x))
            < s * shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x)) →
          Real.log (1 + eos.cs nb * T)
            ≤ C' / (s * shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x))) := by
  have hσ := eos.cs_pos hnb
  have hk : 0 ≤ K' - K := sub_nonneg.mpr hKK'
  refine ⟨8 * K + 16 * (K' - K) + 1, 8192 * C * eos.cs nb, by positivity, by positivity, ?_⟩
  intro T n U hT sol hdata hP ω hω q hq hlt
  have hinit := bkd_initial hnb hT s hK sol hdata hω hq.1
  have hE : 0 ≤ totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x)) :=
    integral_nonneg fun x => relEnergy_nonneg eos hnb (sol.pos _ ⟨⟨le_rfl, hT⟩, mem_univ _⟩) _
  have hbal := bkd_balance hnb sol hdata (bkdWeight_contDiff ω q (eos.cs nb)) s K ω
  have hineq := fun t (ht : t ∈ Ioo 0 T) m (hm : (0 : ℝ) ≤ m) =>
    bkd_integral_ineq hnb hKK' hC key sol hdata hP hω hq.1 hq.2 ht hm
  set E := totalEnergy eos nb (fun x => n (0, x)) (fun x => U (0, x)) with hEdef
  set S := s * shockFunctional eos nb ω q (fun x => n (0, x)) (fun x => U (0, x)) with hSdef
  have hKE : 0 ≤ K * E := mul_nonneg hK hE
  have hkE : 0 ≤ (K' - K) * E := mul_nonneg hk hE
  have hlt' : 8 * (K * E) + 16 * ((K' - K) * E) + E < S := by linarith
  have hS : 0 < S := by linarith
  have hZ0 : S / 2 ≤ ∫ x : E3, bkdWeight ω q (eos.cs nb) (0, x)
          * chargeDens eos nb ω s K (n (0, x)) (U (0, x)) := by linarith
  have hric := riccati (T := T) (σ := eos.cs nb) (A := 256 * C) hT hσ (by positivity) hbal.1
    (fun t ht => (hbal.2 t ht).2) (by linarith) (fun t ht m hm => by
      refine le_trans ?_ (hineq t ht m hm)
      have h1 : m * (4 * ((K' - K) * E)) ≤ m * ((∫ x : E3, bkdWeight ω q (eos.cs nb) (0, x)
          * chargeDens eos nb ω s K (n (0, x)) (U (0, x))) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
      linarith)
  refine hric.trans ?_
  calc 16 * (256 * C) * eos.cs nb / (∫ x : E3, bkdWeight ω q (eos.cs nb) (0, x)
          * chargeDens eos nb ω s K (n (0, x)) (U (0, x)))
      ≤ 16 * (256 * C) * eos.cs nb / (S / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) hZ0
    _ = 8192 * C * eos.cs nb / S := by field_simp; ring

end RelEuler
