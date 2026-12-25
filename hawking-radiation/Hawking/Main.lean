import Hawking.Schwarzschild
import Hawking.Cutoff
import Hawking.Planck
import Hawking.Remainder
import Hawking.Goursat
import Hawking.State

/-!
# Hawking radiation: the late-time flux of a collapsing star

Main results: `hawking_flux` (every frequency profile), `hawking_radiation` (narrow bands: the
formula `Γ/(e^{2πω/κ} - 1)`), and `hawking_radiation_incoming` (what changes when the state does
contain incoming radiation).
-/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

variable {V : ℝ → ℝ} {c : ℝ → ℂ} {vs u₁ v₁ : ℝ}
  {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The outgoing wave packet as an element of the solution space. -/
def packetMode (hV : ShortRange V) (hc : IsPacket c) (vs u₀ : ℝ) : modeSpace V vs :=
  ⟨outPacket V c u₀, _, _, isModeSolution_outPacket hV hc vs u₀⟩

/-- Occupation of a mode localised at the horizon, from the Hadamard form and the commutation
relations. -/
theorem number_localized {F : ModeFieldState V vs u₁ v₁ A} {κ : ℝ} (hκ : 0 < κ)
    {w : ℝ → ℝ → ℂ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hsub : Icc (kruskalU κ u₁) 0 ×ˢ Icc (kruskalU κ u₁) 0 ⊆ O)
    (hw : ContDiffOn ℝ 2 (Function.uncurry w) O)
    (hH : ∀ h : modeSpace V vs, HorizonLocalized u₁ v₁ h.1 →
      F.φ (star (F.a h) * F.a h + F.a h * star (F.a h)) =
        ∫ u, ∫ u', deriv (fun s => h.1 s v₁) u * starRingEnd ℂ (deriv (fun s => h.1 s v₁) u') *
          (8 * (((-(1 / (4 * Real.pi)) * Real.log |kruskalU κ u - kruskalU κ u'| : ℝ) : ℂ)
            + w (kruskalU κ u) (kruskalU κ u'))))
    {h : modeSpace V vs} (hl : HorizonLocalized u₁ v₁ h.1) {g : ℝ → ℂ}
    (hg : ∀ u, h.1 u v₁ = g u) (h1 : ContDiff ℝ 1 g) (h2 : HasCompactSupport g)
    (h3 : ∀ u ≤ u₁, g u = 0) :
    F.number h = 4 * Real.pi * (∫ ω, planckWeight κ ω * ‖ft g ω‖ ^ 2)
      + 4 * (∫ u, ∫ u', deriv g u * starRingEnd ℂ (deriv g u') *
          w (kruskalU κ u) (kruskalU κ u')).re := by
  have hgf : (fun s => h.1 s v₁) = g := funext hg
  have e1 := hH h hl
  have e2 := congrArg F.φ (F.ccr h h hl hl)
  rw [hgf] at e1 e2
  rw [Algebra.algebraMap_eq_smul_one, map_smul, F.normalized, map_sub, smul_eq_mul, mul_one] at e2
  rw [map_add] at e1
  have hp := (planck_identity hκ h1 h2).2
  set L : ℝ → ℝ → ℂ := fun u u' => deriv g u * starRingEnd ℂ (deriv g u') *
    ((-(2 / Real.pi) * Real.log |kruskalU κ u - kruskalU κ u'| : ℝ) : ℂ) with hL
  set W : ℝ → ℝ → ℂ := fun u u' => deriv g u * starRingEnd ℂ (deriv g u') *
    w (kruskalU κ u) (kruskalU κ u') with hW
  have iL : Integrable (Function.uncurry L) := by
    refine ((integrable_log_kernel hκ h1 h2).const_mul (-(2 / Real.pi : ℝ) : ℂ)).congr ?_
    refine Eventually.of_forall fun z => ?_
    simp only [hL, Function.uncurry]; push_cast; ring
  have iW : Integrable (Function.uncurry W) := integrable_remainder hκ hO hsub hw h1 h2 h3
  have split : (∫ u, ∫ u', deriv g u * starRingEnd ℂ (deriv g u') *
      (8 * (((-(1 / (4 * Real.pi)) * Real.log |kruskalU κ u - kruskalU κ u'| : ℝ) : ℂ)
        + w (kruskalU κ u) (kruskalU κ u')))) = (∫ u, ∫ u', L u u') + 8 * ∫ u, ∫ u', W u u' := by
    have hsum : (∫ u, ∫ u', (L u u' + 8 * W u u')) =
        (∫ u, ∫ u', L u u') + 8 * ∫ u, ∫ u', W u u' := by
      rw [integral_integral iL, integral_integral iW, ← integral_const_mul,
        integral_integral (f := fun u u' => L u u' + 8 * W u u') (iL.add (iW.const_mul 8))]
      exact integral_add iL (iW.const_mul 8)
    rw [← hsum]
    refine integral_congr_ae (Eventually.of_forall fun u => integral_congr_ae
      (Eventually.of_forall fun u' => ?_))
    simp only [hL, hW]; push_cast; field_simp; ring
  rw [split] at e1
  have e3 : 2 * F.φ (star (F.a h) * F.a h) =
      ((2 * (4 * Real.pi * ∫ ω, planckWeight κ ω * ‖ft g ω‖ ^ 2) : ℝ) : ℂ)
        + 8 * ∫ u, ∫ u', W u u' := by
    rw [← hp]; linear_combination e1 - e2
  have e4 := congrArg Complex.re e3
  have h8 : ∀ z : ℂ, (8 * z).re = 8 * z.re := fun z => by simp
  have h2' : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  rw [Complex.add_re, h8, h2', Complex.ofReal_re] at e4
  simp only [ModeFieldState.number]
  linarith

/-- The late packet splits into a part localised at the horizon, whose occupation tends to the
thermal one weighted by the greybody factor, and a late incoming part carrying the reflected
packet. -/
theorem packet_split (hV : ShortRange V) (hc : IsPacket c)
    (F : ModeFieldState V vs u₁ v₁ A) {κ : ℝ} (hκ : 0 < κ) (hH : F.HadamardAtHorizon κ) :
    ∃ g k : ℝ → modeSpace V vs, (∀ u₀, packetMode hV hc vs u₀ = g u₀ + k u₀) ∧
      (∀ u₀, HorizonLocalized u₁ v₁ (g u₀).1) ∧
      LateIncoming u₁ v₁ (fun ω => c ω * reflR V ω) k ∧
      Tendsto (fun u₀ => F.number (g u₀)) atTop
        (𝓝 (4 * Real.pi * ∫ ω, greybody V ω * planckWeight κ ω * ‖c ω‖ ^ 2)) := by
  obtain ⟨w, ⟨O, hO, hsub, hw⟩, hH⟩ := hH
  have hb : ∃ C, ∀ x, |V x| ≤ C := by
    obtain ⟨C, hC⟩ := hV.bdd
    exact ⟨C, fun x => by rw [abs_of_nonneg (hV.nonneg x)]; exact hC x⟩
  choose h p q hs hd hz using fun u₀ : ℝ => exists_goursat hV.cont hb vs u₁ v₁
    (horizonData_contDiff hV hc u₁ v₁ u₀) (horizonData_compact u₁ v₁ u₀)
    (fun u hu => horizonData_zero hu)
  let g : ℝ → modeSpace V vs := fun u₀ => ⟨h u₀, p u₀, q u₀, hs u₀⟩
  have hg : ∀ u₀ u, (g u₀).1 u v₁ = horizonData V c u₁ v₁ u₀ u := fun u₀ u => hd u₀ u
  have hl : ∀ u₀, HorizonLocalized u₁ v₁ (g u₀).1 := fun u₀ =>
    ⟨fun u v hu _ => hz u₀ u v hu, by
      rw [show (fun u => (g u₀).1 u v₁) = horizonData V c u₁ v₁ u₀ from funext (hg u₀)]
      exact horizonData_compact u₁ v₁ u₀⟩
  refine ⟨g, fun u₀ => packetMode hV hc vs u₀ - g u₀, fun u₀ => by rw [add_sub_cancel], hl, ?_, ?_⟩
  · have hk : ∀ u₀ u, (packetMode hV hc vs u₀ - g u₀).1 u v₁ =
        outPacket V c u₀ u v₁ - horizonData V c u₁ v₁ u₀ u := fun u₀ u => by
      rw [← hg u₀ u]; rfl
    refine ⟨fun u₀ v _ => ?_, ?_, ?_, ?_, ?_⟩
    · refine (outPacket_scri_minus hV hc u₀ v).congr' ?_
      filter_upwards [eventually_le_atBot u₁] with u hu
      change _ = outPacket V c u₀ u v - h u₀ u v
      rw [hz u₀ u v hu, sub_zero]
    · intro u₀; simp only [hk]; exact (farData_tendsto hV hc u₁ v₁).1 u₀
    · intro u₀; simp only [hk]; exact (farData_deriv_tendsto hV hc u₁ v₁).1 u₀
    · simp only [hk]; exact (farData_tendsto hV hc u₁ v₁).2
    · simp only [hk]; exact (farData_deriv_tendsto hV hc u₁ v₁).2
  · have hT := hc.mul_transT hV
    have t1 := (thermal_tendsto hκ hT.cont hT.compact
      (fun u₀ => horizonData_contDiff hV hc u₁ v₁ u₀) (fun u₀ => horizonData_compact u₁ v₁ u₀)
      (horizonData_tendsto hV hc u₁ v₁) (horizonData_deriv_tendsto hV hc u₁ v₁)).const_mul
        (4 * Real.pi)
    have t2 := remainder_tendsto hκ hO hsub hw
      (b := fun ω => -(I * ω) * (c ω * transT V ω))
      (by have := hT.cont; fun_prop) (HasCompactSupport.mul_left hT.compact)
      (fun u₀ => horizonData_contDiff hV hc u₁ v₁ u₀) (fun u₀ => horizonData_compact u₁ v₁ u₀)
      (fun u₀ u hu => horizonData_zero hu) (horizonData_deriv_tendsto hV hc u₁ v₁)
    have t3 := ((Complex.continuous_re.tendsto 0).comp t2).const_mul 4
    have t4 := t1.add t3
    rw [Complex.zero_re, mul_zero, add_zero] at t4
    have e : (∫ ω, planckWeight κ ω * ‖c ω * transT V ω‖ ^ 2)
        = ∫ ω, greybody V ω * planckWeight κ ω * ‖c ω‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun ω => by
        simp only [greybody, norm_mul, mul_pow]; ring)
    rw [e] at t4
    refine t4.congr fun u₀ => ?_
    simp only [Function.comp]
    exact (number_localized hκ hO hsub hw hH (hl u₀) (hg u₀)
      (horizonData_contDiff hV hc u₁ v₁ u₀) (horizonData_compact u₁ v₁ u₀)
      (fun u hu => horizonData_zero hu)).symm

/-- **Late-time flux for an arbitrary frequency profile.** -/
theorem hawking_flux (hV : ShortRange V) (hc : IsPacket c)
    (F : ModeFieldState V vs u₁ v₁ A) {κ : ℝ} (hκ : 0 < κ) (hH : F.HadamardAtHorizon κ)
    (hI : F.NoIncomingRadiation) :
    Tendsto (fun u₀ => F.number (packetMode hV hc vs u₀)) atTop
      (𝓝 (4 * Real.pi * ∫ ω, greybody V ω * planckWeight κ ω * ‖c ω‖ ^ 2)) := by
  obtain ⟨g, k, hsplit, -, hk, hg⟩ := packet_split hV hc F hκ hH
  simp only [hsplit]
  exact number_add_tendsto F hg (hI _ (hc.mul_reflR hV) k hk)

/-- **Late-time flux with incoming radiation**: the reflected part adds `(1-Γ) n(ω)`. -/
theorem hawking_flux_incoming (hV : ShortRange V) (hc : IsPacket c)
    (F : ModeFieldState V vs u₁ v₁ A) {κ : ℝ} (hκ : 0 < κ) (hH : F.HadamardAtHorizon κ)
    {n : ℝ → ℝ} (hI : F.IncomingOccupation n) (hU : F.IncomingUncorrelated) :
    Tendsto (fun u₀ => F.number (packetMode hV hc vs u₀)) atTop
      (𝓝 (4 * Real.pi * (∫ ω, greybody V ω * planckWeight κ ω * ‖c ω‖ ^ 2) +
        4 * Real.pi * ∫ ω, (1 - greybody V ω) * (ω * n ω) * ‖c ω‖ ^ 2)) := by
  obtain ⟨g, k, hsplit, hl, hk, hg⟩ := packet_split hV hc F hκ hH
  simp only [hsplit]
  have hR := hc.mul_reflR hV
  have h1 := hI _ hR k hk
  have e : (∫ ω, ω * n ω * ‖c ω * reflR V ω‖ ^ 2)
      = ∫ ω, (1 - greybody V ω) * (ω * n ω) * ‖c ω‖ ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h0 : c ω = 0
    · simp [h0]
    · have hω : 0 < ω := hc.pos (subset_tsupport _ h0)
      have := greybody_add_reflection hV hω
      simp only [norm_mul, mul_pow]
      rw [show 1 - greybody V ω = ‖reflR V ω‖ ^ 2 by linarith]; ring
  rw [e] at h1
  refine number_add_tendsto' F hg h1 (hU _ hR k g hk hl ?_)
  exact ⟨_, hg.eventually_le_const (lt_add_one _)⟩

/-- Narrow-band limit. -/
theorem narrow_band {f : ℝ → ℝ} {ω₀ : ℝ} (hω₀ : 0 < ω₀) (hf : ContinuousOn f (Ioi 0))
    (c : ℕ → ℝ → ℂ) (hc : ∀ n, IsPacket (c n))
    (hnorm : ∀ n, 4 * Real.pi * ∫ ω, ω * ‖c n ω‖ ^ 2 = 1)
    (hband : ∀ ε > 0, ∀ᶠ n in atTop, tsupport (c n) ⊆ Metric.ball ω₀ ε) :
    Tendsto (fun n => 4 * Real.pi * ∫ ω, f ω * (ω * ‖c n ω‖ ^ 2)) atTop (𝓝 (f ω₀)) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (Ioi_mem_nhds hω₀)) (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hband δ hδ)
  refine ⟨N, fun n hn => ?_⟩
  have hs := hN n hn.le
  have hcn := hc n
  have i1 : Integrable (fun ω => ω * ‖c n ω‖ ^ 2) := by
    refine Continuous.integrable_of_hasCompactSupport (by have := hcn.cont; fun_prop) ?_
    exact hcn.compact.mono fun ω hω => by
      simp only [Function.mem_support, ne_eq] at hω ⊢
      intro h; exact hω (by simp [h])
  have i2 : Integrable (fun ω => f ω * (ω * ‖c n ω‖ ^ 2)) := by
    have hcont : ContinuousOn (fun ω => f ω * (ω * ‖c n ω‖ ^ 2)) (tsupport (c n)) :=
      (hf.mono hcn.pos).mul (by have := hcn.cont; fun_prop)
    have := hcont.integrableOn_compact (μ := volume) hcn.compact
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 this
    intro ω hω
    by_contra h
    exact hω (by simp [image_eq_zero_of_notMem_tsupport h])
  have hpt : ∀ ω, ‖(f ω - f ω₀) * (ω * ‖c n ω‖ ^ 2)‖ ≤ ε / 2 * (ω * ‖c n ω‖ ^ 2) := by
    intro ω
    by_cases h0 : c n ω = 0
    · simp [h0]
    · have hω := subset_tsupport _ h0
      have hpos : 0 < ω := hcn.pos hω
      have h1 := hδf (Metric.mem_ball.1 (hs hω))
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ ω * ‖c n ω‖ ^ 2 by positivity)]
      rw [Real.dist_eq] at h1
      exact mul_le_mul_of_nonneg_right h1.le (by positivity)
  have key : 4 * Real.pi * (∫ ω, f ω * (ω * ‖c n ω‖ ^ 2)) - f ω₀
      = 4 * Real.pi * ∫ ω, (f ω - f ω₀) * (ω * ‖c n ω‖ ^ 2) := by
    simp only [sub_mul]
    rw [integral_sub i2 (i1.const_mul _), integral_const_mul, mul_sub]
    linear_combination (f ω₀) * hnorm n
  rw [Real.dist_eq, key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  calc 4 * Real.pi * |∫ ω, (f ω - f ω₀) * (ω * ‖c n ω‖ ^ 2)|
      ≤ 4 * Real.pi * ∫ ω, ε / 2 * (ω * ‖c n ω‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact norm_integral_le_of_norm_le (i1.const_mul _) (Eventually.of_forall hpt)
    _ = ε / 2 := by rw [integral_const_mul]; linear_combination (ε / 2) * hnorm n
    _ < ε := half_lt_self hε

theorem greybody_continuousOn (hV : ShortRange V) : ContinuousOn (greybody V) (Ioi 0) := by
  unfold greybody transT
  exact ((continuousOn_const.div (continuousOn_alpha hV)
    fun ω hω => alpha_ne_zero hV hω).norm).pow 2

theorem surfaceGravity_pos {M : ℝ} (hM : 0 < M) : 0 < surfaceGravity M := by
  rw [surfaceGravity_eq hM]; positivity

/-- The Planck occupation number `1/(e^{2πω/κ} - 1)`. -/
def planck (κ ω : ℝ) : ℝ := 1 / (Real.exp (2 * Real.pi * ω / κ) - 1)

theorem planck_continuousOn {κ : ℝ} (hκ : 0 < κ) : ContinuousOn (planck κ) (Ioi 0) := by
  unfold planck
  refine continuousOn_const.div (by fun_prop) fun ω hω => ?_
  have : 0 < 2 * Real.pi * ω / κ := by have := mem_Ioi.1 hω; positivity
  have := Real.one_lt_exp_iff.2 this
  linarith

/-- The Hawking temperature `T_H = κ/2π`. -/
def hawkingTemperature (M : ℝ) : ℝ := surfaceGravity M / (2 * Real.pi)

theorem hawkingTemperature_eq {M : ℝ} (hM : 0 < M) :
    hawkingTemperature M = 1 / (8 * Real.pi * M) := by
  rw [hawkingTemperature, surfaceGravity_eq hM]; field_simp; ring

/-- **Hawking radiation (Hawking 1975, Fredenhagen–Haag 1990), mode by mode.**

Setting: a star collapses to a Schwarzschild black hole of mass `M`; `vs` is the advanced time at
which its surface crosses `r = 2M`, so that `{v > vs}` lies outside the star, and `v₁ > vs`.
`F` is the `(ℓ,m)` mode of the free massless scalar field on `{v > vs}`, in some state.

If the state has the Hadamard short-distance form at the horizon and contains no incoming radiation
at late times, then the number of quanta in the normalised outgoing wave packet with frequency
profile `c n`, translated to retarded time `u₀`, has a limit `N n` as `u₀ → ∞`, and in the limit of
narrow frequency bands around `ω₀`
`N n → Γ_ℓ(ω₀) / (e^{2πω₀/κ} - 1)`, with `κ = 1/4M`. -/
theorem hawking_radiation {M : ℝ} (hM : 0 < M) (l : ℕ) (_hv : vs < v₁)
    (F : ModeFieldState (potential M l) vs u₁ v₁ A)
    (hH : F.HadamardAtHorizon (surfaceGravity M)) (hI : F.NoIncomingRadiation)
    {ω₀ : ℝ} (hω₀ : 0 < ω₀) (c : ℕ → ℝ → ℂ) (hc : ∀ n, IsPacket (c n))
    (hnorm : ∀ n, 4 * Real.pi * ∫ ω, ω * ‖c n ω‖ ^ 2 = 1)
    (hband : ∀ ε > 0, ∀ᶠ n in atTop, tsupport (c n) ⊆ Metric.ball ω₀ ε) :
    ∃ N : ℕ → ℝ,
      (∀ n, Tendsto (fun u₀ => F.number (packetMode (shortRange_potential hM l) (hc n) vs u₀))
        atTop (𝓝 (N n))) ∧
      Tendsto N atTop (𝓝 (greybody (potential M l) ω₀
        / (Real.exp (2 * Real.pi * ω₀ / surfaceGravity M) - 1))) := by
  have hV := shortRange_potential hM l
  have hκ := surfaceGravity_pos hM
  refine ⟨_, fun n => hawking_flux hV (hc n) F hκ hH hI, ?_⟩
  have := narrow_band hω₀ ((greybody_continuousOn hV).mul (planck_continuousOn hκ)) c hc hnorm hband
  convert this using 2 with n
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [planckWeight, planck, Pi.mul_apply]; ring
  · simp only [planck, Pi.mul_apply]; ring

/-- **The hypothesis on incoming radiation cannot be dropped.**  If the state has the same Hadamard
form at the horizon but `n ω` quanta per incoming mode (uncorrelated with the horizon modes), the
same limit equals `Γ/(e^{2πω₀/κ} - 1) + (1 - Γ) n(ω₀)`. -/
theorem hawking_radiation_incoming {M : ℝ} (hM : 0 < M) (l : ℕ) (_hv : vs < v₁)
    (F : ModeFieldState (potential M l) vs u₁ v₁ A)
    (hH : F.HadamardAtHorizon (surfaceGravity M)) {n : ℝ → ℝ} (hn : ContinuousOn n (Ioi 0))
    (hI : F.IncomingOccupation n) (hU : F.IncomingUncorrelated)
    {ω₀ : ℝ} (hω₀ : 0 < ω₀) (c : ℕ → ℝ → ℂ) (hc : ∀ n, IsPacket (c n))
    (hnorm : ∀ n, 4 * Real.pi * ∫ ω, ω * ‖c n ω‖ ^ 2 = 1)
    (hband : ∀ ε > 0, ∀ᶠ n in atTop, tsupport (c n) ⊆ Metric.ball ω₀ ε) :
    ∃ N : ℕ → ℝ,
      (∀ n, Tendsto (fun u₀ => F.number (packetMode (shortRange_potential hM l) (hc n) vs u₀))
        atTop (𝓝 (N n))) ∧
      Tendsto N atTop (𝓝 (greybody (potential M l) ω₀
        / (Real.exp (2 * Real.pi * ω₀ / surfaceGravity M) - 1)
        + (1 - greybody (potential M l) ω₀) * n ω₀)) := by
  have hV := shortRange_potential hM l
  have hκ := surfaceGravity_pos hM
  refine ⟨_, fun n => hawking_flux_incoming hV (hc n) F hκ hH hI hU, ?_⟩
  have h1 := narrow_band hω₀ ((greybody_continuousOn hV).mul (planck_continuousOn hκ)) c hc hnorm
    hband
  have h2 := narrow_band hω₀ ((continuousOn_const (c := (1 : ℝ)).sub
    (greybody_continuousOn hV)).mul hn) c hc hnorm hband
  convert h1.add h2 using 2 with n
  · congr 2
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [planckWeight, planck, Pi.mul_apply]; ring
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply, Pi.sub_apply]; ring
  · simp only [planck, Pi.mul_apply, Pi.sub_apply]; ring

end Hawking
