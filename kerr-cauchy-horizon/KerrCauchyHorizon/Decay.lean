import KerrCauchyHorizon.Tortoise

/-! # Integrable decay beats the blue-shift at the level of C⁰: the continuous extension -/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

/-! ### The weight -/

private theorem decay_wcont (s : ℝ) : Continuous fun v : ℝ ↦ (1 + |v|) ^ s :=
  (continuous_const.add continuous_abs).rpow_const fun v ↦
    Or.inl (by have := abs_nonneg v; change (1 : ℝ) + |v| ≠ 0; positivity)

private theorem decay_tail {δ : ℝ} (hδ : 0 < δ) {V W : ℝ} (hV : 0 ≤ V) (hVW : V ≤ W) :
    ∫ v in V..W, (1 + |v|) ^ (-(1 + 2 * δ)) ≤ (1 + V) ^ (-(2 * δ)) / (2 * δ) := by
  have h1 : ∀ x ∈ uIcc V W, HasDerivAt (fun v : ℝ ↦ -((1 + v) ^ (-(2 * δ)) / (2 * δ)))
      ((1 + |x|) ^ (-(1 + 2 * δ))) x := by
    intro x hx
    rw [uIcc_of_le hVW] at hx
    have hx0 : 0 ≤ x := hV.trans hx.1
    have h2 : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 x := (hasDerivAt_id x).const_add 1
    have h3 := ((h2.rpow_const (p := -(2 * δ)) (Or.inl (by positivity))).div_const (2 * δ)).neg
    convert h3 using 1
    rw [abs_of_nonneg hx0, show -(2 * δ) - 1 = -(1 + 2 * δ) by ring]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((decay_wcont _).intervalIntegrable _ _)]
  have : 0 ≤ (1 + W) ^ (-(2 * δ)) / (2 * δ) := by
    have : 0 ≤ W := hV.trans hVW
    positivity
  linarith

private theorem decay_total {δ : ℝ} (hδ : 0 < δ) {V W : ℝ} (hVW : V ≤ W) :
    ∫ v in V..W, (1 + |v|) ^ (-(1 + 2 * δ)) ≤ 1 / δ := by
  have hI : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ ↦ (1 + |v|) ^ (-(1 + 2 * δ)))
      MeasureTheory.volume a b := fun a b ↦ (decay_wcont _).intervalIntegrable _ _
  have hpos : ∀ A B : ℝ, 0 ≤ A → A ≤ B →
      ∫ v in A..B, (1 + |v|) ^ (-(1 + 2 * δ)) ≤ 1 / (2 * δ) := by
    intro A B hA hAB
    refine (decay_tail hδ hA hAB).trans ?_
    gcongr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hneg : ∀ A B : ℝ, B ≤ 0 → A ≤ B →
      ∫ v in A..B, (1 + |v|) ^ (-(1 + 2 * δ)) ≤ 1 / (2 * δ) := by
    intro A B hB hAB
    have := intervalIntegral.integral_comp_neg (a := A) (b := B)
      (fun v : ℝ ↦ (1 + |v|) ^ (-(1 + 2 * δ)))
    simp only [abs_neg] at this
    rw [this]
    exact hpos _ _ (by linarith) (by linarith)
  have hh : 1 / δ = 1 / (2 * δ) + 1 / (2 * δ) := by field_simp; norm_num
  have h0 : 0 ≤ 1 / (2 * δ) := by positivity
  rcases le_total W 0 with hW | hW
  · linarith [hneg V W hW hVW]
  rcases le_total 0 V with hV | hV
  · linarith [hpos V W hV hVW]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI V 0) (hI 0 W)]
    linarith [hneg V 0 le_rfl hV, hpos 0 W le_rfl hW]

private theorem decay_opt {X E T : ℝ} (hE : 0 ≤ E) (hT : 0 < T)
    (h : ∀ s > 0, X ≤ s / 2 * E ^ 2 + 1 / (2 * s) * T) : X ≤ E * √T := by
  rcases hE.eq_or_lt with rfl | hE
  · rw [zero_mul]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have := h (T / (2 * η)) (by positivity)
    have h2 : 1 / (2 * (T / (2 * η))) * T = η := by field_simp
    rw [h2] at this
    linarith
  · have hs : 0 < √T := Real.sqrt_pos.2 hT
    have := h (√T / E) (by positivity)
    have h2 : √T / E / 2 * E ^ 2 + 1 / (2 * (√T / E)) * T = E * √T := by
      have h3 : T = √T ^ 2 := (Real.sq_sqrt hT.le).symm
      rw [show 1 / (2 * (√T / E)) * T = 1 / (2 * (√T / E)) * √T ^ 2 by rw [← h3]]
      field_simp
      ring
    linarith

/-- Weighted `L²` bounds on the derivative control oscillations. -/
private theorem decay_osc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {δ E T v₁ v₂ : ℝ} (hE : 0 ≤ E) (hT : 0 < T) (hv : v₁ ≤ v₂) {H H' : ℝ → F}
    (hc : ContinuousOn H' (Icc v₁ v₂)) (hd : ∀ v ∈ Icc v₁ v₂, HasDerivAt H (H' v) v)
    (hi : ∫ v in v₁..v₂, (1 + |v|) ^ (1 + 2 * δ) * ‖H' v‖ ^ 2 ≤ E ^ 2)
    (hw : ∫ v in v₁..v₂, (1 + |v|) ^ (-(1 + 2 * δ)) ≤ T) :
    ‖H v₂ - H v₁‖ ≤ E * √T := by
  have hu : uIcc v₁ v₂ = Icc v₁ v₂ := uIcc_of_le hv
  have hint : IntervalIntegrable H' MeasureTheory.volume v₁ v₂ :=
    ContinuousOn.intervalIntegrable (by rwa [hu])
  have hintw : IntervalIntegrable (fun v ↦ (1 + |v|) ^ (1 + 2 * δ) * ‖H' v‖ ^ 2)
      MeasureTheory.volume v₁ v₂ :=
    ContinuousOn.intervalIntegrable (by
      rw [hu]; exact (decay_wcont _).continuousOn.mul (hc.norm.pow 2))
  have hintw' : IntervalIntegrable (fun v : ℝ ↦ (1 + |v|) ^ (-(1 + 2 * δ)))
      MeasureTheory.volume v₁ v₂ := (decay_wcont _).intervalIntegrable _ _
  have hftc : ∫ v in v₁..v₂, H' v = H v₂ - H v₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ hd x (by rwa [hu] at hx)) hint
  refine decay_opt hE hT fun s hs ↦ ?_
  rw [← hftc]
  calc ‖∫ v in v₁..v₂, H' v‖ ≤ ∫ v in v₁..v₂, ‖H' v‖ :=
        intervalIntegral.norm_integral_le_integral_norm hv
    _ ≤ ∫ v in v₁..v₂, (s / 2 * ((1 + |v|) ^ (1 + 2 * δ) * ‖H' v‖ ^ 2)
          + 1 / (2 * s) * (1 + |v|) ^ (-(1 + 2 * δ))) := by
        refine intervalIntegral.integral_mono_on hv hint.norm
          ((hintw.const_mul _).add (hintw'.const_mul _)) fun v _ ↦ ?_
        have hp : 0 < (1 + |v|) ^ (1 + 2 * δ) := by positivity
        rw [Real.rpow_neg (by positivity)]
        set w := (1 + |v|) ^ (1 + 2 * δ)
        have : s / 2 * (w * ‖H' v‖ ^ 2) + 1 / (2 * s) * w⁻¹ - ‖H' v‖
            = (s * w * ‖H' v‖ - 1) ^ 2 / (2 * s * w) := by
          field_simp
          ring
        have h2 : 0 ≤ (s * w * ‖H' v‖ - 1) ^ 2 / (2 * s * w) := by positivity
        linarith
    _ = s / 2 * (∫ v in v₁..v₂, (1 + |v|) ^ (1 + 2 * δ) * ‖H' v‖ ^ 2)
          + 1 / (2 * s) * ∫ v in v₁..v₂, (1 + |v|) ^ (-(1 + 2 * δ)) := by
        rw [intervalIntegral.integral_add (hintw.const_mul _) (hintw'.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ s / 2 * E ^ 2 + 1 / (2 * s) * T := by gcongr

/-! ### Rays -/

private theorem decay_ray_kerrR {a u r : ℝ} (hr : 0 < r) (n : S2) : kerrR a (ray a u r n) = r :=
  kerrR_ksPt (by norm_num) hr (sphere_sq n)

private theorem decay_ray_u {a u r : ℝ} (hr : 0 < r) (n : S2) : retardedU a (ray a u r n) = u := by
  rw [retardedU, decay_ray_kerrR hr n]
  simp [ray, ksPt]

private theorem decay_ray_self {a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    ray a (retardedU a p) (kerrR a p) (kerrN (-1) a p) = p := by
  have := ksPt_kerrN (σ := -1) (a := a) (p := p) (by norm_num) hr
  rw [ray, retardedU, sub_sub_cancel]
  exact this

private theorem decay_rayV_eq {M a u r : ℝ} (ha : 0 < |a|) (haM : |a| < M)
    (hr : r ∈ Ioo (rMinus M a) (rPlus M a)) (n : E3) :
    rayV M a u (2 * tortoise M a r - u) n = ray a u r n := by
  rw [rayV, show u + (2 * tortoise M a r - u) = 2 * tortoise M a r by ring,
    radiusOf_tortoise ha haM hr]

/-- `AprioriDecay` for fields with values in any Banach space. -/
private structure DecayAux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M a δ r₀ uf ε : ℝ) (h : E4 → F) : Prop where
  initial : ∃ r₁ ∈ Ioo (rMinus M a) r₀, ∀ u < uf, ∀ n : S2, ‖h (ray a u r₁ n)‖ ≤ ε
  decay : ∀ u < uf, ∀ n : S2, ∃ h' : ℝ → F,
    ContinuousOn h' (Ioi (2 * tortoise M a r₀ - u)) ∧
    (∀ v > 2 * tortoise M a r₀ - u, HasDerivAt (fun v ↦ h (rayV M a u v n)) (h' v) v) ∧
    ∀ v₁ v₂, 2 * tortoise M a r₀ - u < v₁ → v₁ ≤ v₂ →
      ∫ v in v₁..v₂, (1 + |v|) ^ (1 + 2 * δ) * ‖h' v‖ ^ 2 ≤ ε ^ 2

section Banach

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem decay_osc_ray {M a δ r₀ uf ε T u r r' : ℝ} (ha : 0 < |a|) (haM : |a| < M)
    (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (hε : 0 ≤ ε) {h : E4 → F}
    (hdec : DecayAux M a δ r₀ uf ε h) (hu : u < uf) (n : S2) (hT : 0 < T)
    (hr' : rMinus M a < r') (hrr : r' ≤ r) (hr : r < r₀)
    (hw : ∫ v in (2 * tortoise M a r - u)..(2 * tortoise M a r' - u),
      (1 + |v|) ^ (-(1 + 2 * δ)) ≤ T) :
    ‖h (ray a u r' n) - h (ray a u r n)‖ ≤ ε * √T := by
  have hrI : r ∈ Ioo (rMinus M a) (rPlus M a) := ⟨hr'.trans_le hrr, hr.trans hr₀.2⟩
  have hrI' : r' ∈ Ioo (rMinus M a) (rPlus M a) := ⟨hr', hrr.trans_lt hrI.2⟩
  have hanti := strictAntiOn_tortoise ha haM
  have h0 : tortoise M a r₀ < tortoise M a r := hanti hrI hr₀ hr
  have h1 : tortoise M a r ≤ tortoise M a r' := hanti.antitoneOn hrI' hrI hrr
  obtain ⟨h', hc, hd, hi⟩ := hdec.decay u hu n
  have key := decay_osc (δ := δ) (v₁ := 2 * tortoise M a r - u) (v₂ := 2 * tortoise M a r' - u)
    (H := fun v ↦ h (rayV M a u v n)) (H' := h') hε hT (by linarith)
    (hc.mono fun v hv ↦ by have := hv.1; simp only [mem_Ioi]; linarith)
    (fun v hv ↦ hd v (by have := hv.1; linarith)) (hi _ _ (by linarith) (by linarith)) hw
  simpa only [decay_rayV_eq ha haM hrI, decay_rayV_eq ha haM hrI'] using key

private theorem decay_osc_all {M a δ r₀ uf ε u r r' : ℝ} (ha : 0 < |a|) (haM : |a| < M)
    (hδ : 0 < δ) (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (hε : 0 ≤ ε) {h : E4 → F}
    (hdec : DecayAux M a δ r₀ uf ε h) (hu : u < uf) (n : S2)
    (hr : r ∈ Ioo (rMinus M a) r₀) (hr' : r' ∈ Ioo (rMinus M a) r₀) :
    ‖h (ray a u r' n) - h (ray a u r n)‖ ≤ ε * √(1 / δ) := by
  wlog hrr : r' ≤ r generalizing r r'
  · rw [norm_sub_rev]
    exact this hr' hr (le_of_not_ge hrr)
  refine decay_osc_ray ha haM hr₀ hε hdec hu n (by positivity) hr'.1 hrr hr.2 ?_
  have h1 := (strictAntiOn_tortoise ha haM).antitoneOn (a := r') (b := r)
    ⟨hr'.1, hr'.2.trans hr₀.2⟩ ⟨hr.1, hr.2.trans hr₀.2⟩ hrr
  exact decay_total hδ (by linarith)

private theorem decay_osc_small {M a δ r₀ uf ε η : ℝ} (ha : 0 < |a|) (haM : |a| < M)
    (hδ : 0 < δ) (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (hε : 0 ≤ ε) {h : E4 → F}
    (hdec : DecayAux M a δ r₀ uf ε h) (hη : 0 < η) :
    ∃ ρ ∈ Ioo (rMinus M a) r₀, ∀ u < uf, ∀ n : S2, ∀ r ∈ Ioo (rMinus M a) ρ,
      ∀ r' ∈ Ioo (rMinus M a) ρ, ‖h (ray a u r' n) - h (ray a u r n)‖ < η := by
  have hlim : Tendsto (fun V : ℝ ↦ ε * √((1 + V) ^ (-(2 * δ)) / (2 * δ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun V : ℝ ↦ (1 + V) ^ (-(2 * δ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * δ)).comp
        (tendsto_atTop_add_const_left _ _ tendsto_id)
    have h2 := ((Real.continuous_sqrt.tendsto _).comp (h1.div_const (2 * δ))).const_mul ε
    simpa using h2
  obtain ⟨V, hVη, hV⟩ := ((hlim.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop 0)).exists
  have hev := (tendsto_tortoise_rMinus ha haM).eventually (eventually_ge_atTop ((V + uf) / 2))
  obtain ⟨ρ', hρ', hρsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  have hρ'' : rMinus M a < min ρ' r₀ := lt_min hρ' hr₀.1
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between hρ''
  have hρr₀ : ρ < r₀ := hρ2.trans_le (min_le_right _ _)
  refine ⟨ρ, ⟨hρ1, hρr₀⟩, fun u hu n r hr r' hr' ↦ ?_⟩
  wlog hrr : r' ≤ r generalizing r r'
  · rw [norm_sub_rev]
    exact this r' hr' r hr (le_of_not_ge hrr)
  have hVr : (V + uf) / 2 ≤ tortoise M a r :=
    hρsub ⟨hr.1, hr.2.trans (hρ2.trans_le (min_le_left _ _))⟩
  have hVr' : V ≤ 2 * tortoise M a r - u := by linarith
  refine lt_of_le_of_lt (decay_osc_ray (T := (1 + V) ^ (-(2 * δ)) / (2 * δ)) ha haM hr₀ hε hdec hu n
    (by positivity) hr'.1 hrr (hr.2.trans hρr₀) ?_) hVη
  have h1 := (strictAntiOn_tortoise ha haM).antitoneOn (a := r') (b := r)
    ⟨hr'.1, (hr'.2.trans hρr₀).trans hr₀.2⟩ ⟨hr.1, (hr.2.trans hρr₀).trans hr₀.2⟩ hrr
  refine (decay_tail hδ (hV.trans hVr') (by linarith)).trans ?_
  gcongr ?_ / _
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-! ### The extension -/

/-- The point on the ray through `p` with radius `max (r p) ρ`. -/
private def decayPush (a ρ : ℝ) (p : E4) : E4 :=
  ray a (retardedU a p) (max (kerrR a p) ρ) (kerrN (-1) a p)

private theorem continuousOn_decayPush {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) (r₀ uf ρ : ℝ) :
    ContinuousOn (decayPush a ρ) (extRegion M a r₀ uf) := by
  have hsub := extRegion_subset_kerrDomain ha haM r₀ uf
  have hN : ContinuousOn (kerrN (-1) a) (extRegion M a r₀ uf) := by
    have h1 : ContinuousOn (fun p ↦ fun i ↦ kerrN (-1) a p i) (extRegion M a r₀ uf) :=
      continuousOn_pi.2 fun i ↦ (contDiffOn_kerrN (-1) a i).continuousOn.mono hsub
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn h1
  have hR := (continuous_kerrR a).continuousOn (s := extRegion M a r₀ uf)
  have hm : ContinuousOn (fun p ↦ max (kerrR a p) ρ) (extRegion M a r₀ uf) :=
    fun p hp ↦ (hR p hp).max continuousWithinAt_const
  have hu : ContinuousOn (fun p ↦ retardedU a p) (extRegion M a r₀ uf) := by
    unfold retardedU
    exact hR.sub (by fun_prop)
  exact (continuous_ksPt (-1) a).comp_continuousOn ((hm.sub hu).prodMk (hm.prodMk hN))

private theorem decay_extension {M a δ r₀ uf ε : ℝ} (ha : 0 < |a|) (haM : |a| < M) (hδ : 0 < δ)
    (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (hε : 0 ≤ ε) {h : E4 → F}
    (hcont : ContinuousOn h (devRegion M a r₀ uf)) (hdec : DecayAux M a δ r₀ uf ε h) :
    ∃ h' : E4 → F, ContinuousOn h' (extRegion M a r₀ uf) ∧
      EqOn h' h (devRegion M a r₀ uf) ∧
      (∀ p ∈ extRegion M a r₀ uf, ‖h' p‖ ≤ (1 + 1 / √δ) * ε) ∧
      (∀ S : Set F, IsClosed S → (∀ p ∈ devRegion M a r₀ uf, h p ∈ S) →
        ∀ p ∈ extRegion M a r₀ uf, h' p ∈ S) := by
  have hrm : 0 < rMinus M a := rMinus_pos ha haM
  have hpos : ∀ p ∈ extRegion M a r₀ uf, 0 < kerrR a p := fun p hp ↦
    extRegion_subset_kerrDomain ha haM r₀ uf hp
  -- the angular position as a point of the sphere
  have hsph : ∀ p ∈ extRegion M a r₀ uf, ∃ n : S2, (n : E3) = kerrN (-1) a p := fun p hp ↦
    ⟨⟨kerrN (-1) a p, mem_sphere_of_sq (kerrN_norm (by norm_num) (hpos p hp))⟩, rfl⟩
  have hmem : ∀ p ∈ extRegion M a r₀ uf, ∀ ρ ∈ Ioo (rMinus M a) r₀,
      decayPush a ρ p ∈ devRegion M a r₀ uf := by
    intro p hp ρ hρ
    obtain ⟨n, hn⟩ := hsph p hp
    have hmax : 0 < max (kerrR a p) ρ := lt_max_of_lt_left (hpos p hp)
    unfold decayPush
    rw [← hn]
    refine ⟨?_, ?_, ?_⟩
    · rw [decay_ray_kerrR hmax]; exact lt_max_of_lt_right hρ.1
    · rw [decay_ray_kerrR hmax]; exact max_lt hp.2.1 hρ.2
    · rw [decay_ray_u hmax]; exact hp.2.2
  have hIoo : Ioo (rMinus M a) r₀ ∈ 𝓝[>] (rMinus M a) := Ioo_mem_nhdsGT hr₀.1
  -- uniform Cauchy property
  have hUC : UniformCauchySeqOn (fun ρ p ↦ h (decayPush a ρ p)) (𝓝[>] (rMinus M a))
      (extRegion M a r₀ uf) := by
    intro U hU
    obtain ⟨η, hη, hηU⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨ρ₀, hρ₀, hosc⟩ := decay_osc_small ha haM hδ hr₀ hε hdec hη
    have hev : ∀ᶠ ρ in 𝓝[>] (rMinus M a), ρ ∈ Ioo (rMinus M a) ρ₀ := Ioo_mem_nhdsGT hρ₀.1
    filter_upwards [hev.prod_mk hev] with m hm p hp
    refine hηU ?_
    obtain ⟨n, hn⟩ := hsph p hp
    rcases lt_or_ge (kerrR a p) ρ₀ with hlt | hge
    · rw [dist_eq_norm, decayPush, decayPush, ← hn]
      exact hosc _ hp.2.2 n _ ⟨lt_max_of_lt_right hm.2.1, max_lt hlt hm.2.2⟩ _
        ⟨lt_max_of_lt_right hm.1.1, max_lt hlt hm.1.2⟩
    · rw [decayPush, decayPush, max_eq_left (hm.1.2.le.trans hge),
        max_eq_left (hm.2.2.le.trans hge), dist_self]
      exact hη
  have hpt : ∀ p ∈ extRegion M a r₀ uf, ∃ L : F,
      Tendsto (fun ρ ↦ h (decayPush a ρ p)) (𝓝[>] (rMinus M a)) (𝓝 L) := fun p hp ↦
    cauchy_map_iff_exists_tendsto.1 (hUC.cauchy_map hp)
  choose! h' hh' using hpt
  refine ⟨h', ?_, ?_, ?_, ?_⟩
  · refine (hUC.tendstoUniformlyOn_of_tendsto hh').continuousOn (Eventually.frequently ?_)
    filter_upwards [hIoo] with ρ hρ
    exact hcont.comp (continuousOn_decayPush ha haM r₀ uf ρ) fun p hp ↦ hmem p hp ρ hρ
  · intro p hp
    have hpe := devRegion_subset_extRegion ha haM r₀ uf hp
    refine tendsto_nhds_unique (hh' p hpe) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hp.1] with ρ hρ
    rw [decayPush, max_eq_left hρ.2.le, decay_ray_self (hpos p hpe)]
  · intro p hp
    refine le_of_tendsto (hh' p hp).norm ?_
    filter_upwards [hIoo] with ρ hρ
    obtain ⟨n, hn⟩ := hsph p hp
    obtain ⟨r₁, hr₁, hb⟩ := hdec.initial
    have h1 := hb _ hp.2.2 n
    have h2 := decay_osc_all ha haM hδ hr₀ hε hdec hp.2.2 n hr₁
      (r' := max (kerrR a p) ρ) ⟨lt_max_of_lt_right hρ.1, max_lt hp.2.1 hρ.2⟩
    rw [decayPush, ← hn]
    have h3 := norm_le_norm_add_norm_sub' (h (ray a (retardedU a p) (max (kerrR a p) ρ) n))
      (h (ray a (retardedU a p) r₁ n))
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h2
    linarith
  · intro S hS hmemS p hp
    refine hS.mem_of_tendsto (hh' p hp) ?_
    filter_upwards [hIoo] with ρ hρ
    exact hmemS _ (hmem p hp ρ hρ)

end Banach

set_option synthInstance.maxHeartbeats 400000 in
/-- A field of forms on the region before the Cauchy horizon that satisfies the a priori decay
hypothesis extends continuously across the Cauchy horizon, and stays `(1 + 1/√δ) ε`-small. -/
theorem exists_continuous_extension {M a δ r₀ uf ε : ℝ} (ha : 0 < |a|) (haM : |a| < M) (hδ : 0 < δ)
    (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (hε : 0 ≤ ε) {h : E4 → Form}
    (hcont : ContinuousOn h (devRegion M a r₀ uf)) (hdec : AprioriDecay M a δ r₀ uf ε h) :
    ∃ h' : E4 → Form, ContinuousOn h' (extRegion M a r₀ uf) ∧
      EqOn h' h (devRegion M a r₀ uf) ∧
      (∀ p ∈ extRegion M a r₀ uf, ‖h' p‖ ≤ (1 + 1 / √δ) * ε) ∧
      ((∀ p ∈ devRegion M a r₀ uf, ∀ v w, h p v w = h p w v) →
        ∀ p ∈ extRegion M a r₀ uf, ∀ v w, h' p v w = h' p w v) := by
  have haux : DecayAux (F := Form) M a δ r₀ uf ε h := ⟨hdec.initial, hdec.decay⟩
  obtain ⟨h', h1, h2, h3, h4⟩ := decay_extension (F := Form) ha haM hδ hr₀ hε hcont haux
  refine ⟨h', h1, h2, h3, fun hsymm p hp v w ↦ ?_⟩
  have hcl : IsClosed {B : Form | ∀ v w, B v w = B w v} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
      isClosed_eq (by fun_prop) (by fun_prop)
  exact h4 _ hcl hsymm p hp v w

end KerrCH
