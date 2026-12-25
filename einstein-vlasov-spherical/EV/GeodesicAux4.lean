/- Geodesics, part 4: the first order system is equivalent to the geodesic equation for future causal
geodesics; completeness for the abstract background. -/
import EV.GeodesicAux3

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Geo

theorem exists_riesz (φ : E3 →L[ℝ] ℝ) : ∃ P : E3, ∀ w, φ w = ⟪P, w⟫ :=
  ⟨(InnerProductSpace.toDual ℝ E3).symm φ, fun w => by simp⟩

theorem hasDerivWithinAt_of_inner {P : ℝ → E3} {P' : E3} {J : Set ℝ} {s : ℝ}
    (h : ∀ w, HasDerivWithinAt (fun σ => ⟪P σ, w⟫) ⟪P', w⟫ J s) : HasDerivWithinAt P P' J s := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have := (h (EuclideanSpace.single i 1)).hasFDerivWithinAt
  simp only [EuclideanSpace.inner_single_right] at this
  simp only [one_mul, conj_trivial] at this
  refine this.congr_fderiv ?_
  ext; simp

namespace Bg
variable {lam mu : ℝ → ℝ → ℝ} (B : Bg lam mu)

/-- the metric in terms of momenta -/
theorem metric_mom {p : ℝ × E3} (hp : p ∈ region) (u w : ℝ × E3) :
    metric lam mu p u w = -(B.A p ^ 2 * B.D p) * u.1 * w.1 + ⟪B.mom p u, w.2⟫ := by
  rw [B.metric_eq p hp, mom, inner_add_left, real_inner_smul_left]; ring

theorem mom_XX' {y : Ph} (hy : pt y ∈ region) (a : ℝ) : B.mom (pt y) (a, B.XX y) = y.2.2 := B.mom_XX hy

/-- if the energy vanishes the point is an equilibrium -/
theorem rest {k : ℝ} (hk : 0 ≤ k) {y : Ph} (hy : y ∈ S0) (h : B.VV k y = 0) :
    y.2.2 = 0 ∧ B.FF k y = 0 := by
  have hP : y.2.2 = 0 := by
    have := B.P_sq_le hk hy
    rw [h] at this
    have h2 : ‖y.2.2‖ ^ 2 = 0 := le_antisymm (by simpa using this) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  refine ⟨hP, ?_⟩
  have h1 : B.XX y = 0 := by rw [XX, hP]; simp
  have h2 : B.GG k y = 0 := by rw [GG, hP, h]; simp [QQ]
  rw [FF, h1, h2, h]; simp

/-- the energy does not vanish later (or earlier) if it does not vanish at the beginning -/
theorem VV_ne {k : ℝ} (hk : 0 ≤ k) {b : ℝ} (hb : 0 ≤ b) {y : ℝ → Ph} (hc : ContinuousOn y (Icc 0 b))
    (hy : ∀ s ∈ Ioo 0 b, y s ∈ S0 ∧ HasDerivAt y (B.FF k (y s)) s) (hyb : y b ∈ S0)
    (h0 : B.VV k (y 0) ≠ 0) : B.VV k (y b) ≠ 0 := by
  intro h
  have hr := B.rest hk hyb h
  have := (B.locExt hk).unique (γ₂ := fun _ => y b) hc continuousOn_const hy
    (fun t _ => ⟨hyb, by rw [hr.2]; exact hasDerivAt_const _ _⟩) (right_mem_Icc.2 hb) rfl
    (left_mem_Icc.2 hb)
  rw [this] at h0
  exact h0 h

theorem sys_VV_pos {k : ℝ} (hk : 0 ≤ k) {y : ℝ → Ph}
    (hy : ∀ s, 0 ≤ s → y s ∈ S0 ∧ HasDerivWithinAt y (B.FF k (y s)) (Ici 0) s)
    (h0 : 0 < B.VV k (y 0)) {s : ℝ} (hs : 0 ≤ s) : 0 < B.VV k (y s) := by
  refine (B.VV_nonneg _ _).lt_of_ne' (B.VV_ne hk hs (fun t ht => ?_) (fun t ht => ?_) (hy s hs).1 h0.ne')
  · exact (hy t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  · exact ⟨(hy t ht.1.le).1, (hy t ht.1.le).2.hasDerivAt (Ici_mem_nhds ht.1)⟩

theorem FF_fst_sq {k : ℝ} {y : Ph} (hy : y ∈ S0) :
    B.VV k y ^ 2 = B.A (pt y) ^ 2 * B.D (pt y) * (B.FF k y).1 ^ 2 := by
  have hA := B.A_pos (pt_mem hy)
  have hD := B.D_pos (pt_mem hy)
  have hs := Real.sqrt_pos.2 hD
  rw [FF, div_pow, mul_pow, Real.sq_sqrt hD.le]
  field_simp

/-- components of the first order system -/
theorem sys_pt {k : ℝ} {y : ℝ → Ph} {J : Set ℝ} {s : ℝ} (h : HasDerivWithinAt y (B.FF k (y s)) J s) :
    HasDerivWithinAt (fun s => pt (y s)) ((B.FF k (y s)).1, B.XX (y s)) J s ∧
    HasDerivWithinAt (fun s => (y s).2.2) (B.GG k (y s)) J s := by
  have h1 : HasDerivWithinAt (fun s => (y s).1) (B.FF k (y s)).1 J s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E3 × E3) (p := y s)).comp_hasDerivWithinAt s h
  have h2 : HasDerivWithinAt (fun s => (y s).2) (B.FF k (y s)).2 J s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E3 × E3) (p := y s)).comp_hasDerivWithinAt s h
  exact ⟨h1.prodMk (HasFDerivAt.comp_hasDerivWithinAt (f := fun s => (y s).2) (f' := (B.FF k (y s)).2) s
      (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3) (p := (y s).2)) h2),
    HasFDerivAt.comp_hasDerivWithinAt (f := fun s => (y s).2) (f' := (B.FF k (y s)).2) s
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := E3) (p := (y s).2)) h2⟩

/-- a solution of the first order system is a geodesic -/
theorem sys_geodesic {k : ℝ} (hk : 0 ≤ k) {y : ℝ → Ph}
    (hy : ∀ s, 0 ≤ s → y s ∈ S0 ∧ HasDerivWithinAt y (B.FF k (y s)) (Ici 0) s)
    (h0 : 0 < B.VV k (y 0)) :
    IsGeodesicOn lam mu (Ici 0) (fun s => pt (y s)) (fun s => ((B.FF k (y s)).1, B.XX (y s))) := by
  have hreg : ∀ s ∈ Ici (0:ℝ), pt (y s) ∈ region := fun s hs => pt_mem (hy s hs).1
  refine ⟨hreg, fun s hs => (B.sys_pt (hy s hs).2).1, fun s hs w => ?_⟩
  obtain ⟨d1, d2⟩ := B.sys_pt (hy s hs).2
  have hS := (hy s hs).1
  set u : ℝ × E3 := ((B.FF k (y s)).1, B.XX (y s)) with hu
  have hV := B.sys_VV_pos hk hy h0 hs
  have hAp := B.A_pos (hreg s hs)
  have hDp := B.D_pos (hreg s hs)
  have hsD := Real.sqrt_pos.2 hDp
  have hu1 : 0 < u.1 := div_pos hV (mul_pos hAp hsD)
  -- the energy
  set p0 : ℝ → ℝ := fun σ => -(B.A (pt (y σ)) ^ 2 * B.D (pt (y σ))) * (B.FF k (y σ)).1 with hp0
  have hp0e : ∀ σ ∈ Ici (0:ℝ), p0 σ = -(√(B.A (pt (y σ)) ^ 2 * B.D (pt (y σ)) *
      (k + (‖(y σ).2.2‖ ^ 2 - 2 * B.M (pt (y σ)) * ⟪(pt (y σ)).2, (y σ).2.2⟫ ^ 2)))) := by
    intro σ hσ
    have a1 := B.A_pos (hreg σ hσ)
    have a2 := B.D_pos (hreg σ hσ)
    have a3 := B.FF_fst_nonneg k (hy σ hσ).1
    have e := B.VV_sq hk (hreg σ hσ)
    change _ = k + (‖(y σ).2.2‖ ^ 2 - 2 * B.M (pt (y σ)) * ⟪(pt (y σ)).2, (y σ).2.2⟫ ^ 2) at e
    rw [← e, B.FF_fst_sq (hy σ hσ).1, hp0]
    have : B.A (pt (y σ)) ^ 2 * B.D (pt (y σ)) * (B.A (pt (y σ)) ^ 2 * B.D (pt (y σ)) * (B.FF k (y σ)).1 ^ 2)
      = (B.A (pt (y σ)) ^ 2 * B.D (pt (y σ)) * (B.FF k (y σ)).1) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
    ring
  have hdiff : DifferentiableWithinAt ℝ p0 (Ici 0) s := by
    have dM := ((B.hM (hreg s hs)).comp_hasDerivWithinAt s d1 hreg).differentiableWithinAt
    have dD := ((B.hD (hreg s hs)).comp_hasDerivWithinAt s d1 hreg).differentiableWithinAt
    have dA := ((B.hA (hreg s hs)).comp_hasDerivWithinAt s d1 hreg).differentiableWithinAt
    have dP := d2.differentiableWithinAt
    have dx : DifferentiableWithinAt ℝ (fun σ => (pt (y σ)).2) (Ici 0) s :=
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E3) (p := pt (y s))).comp_hasDerivWithinAt s
        d1).differentiableWithinAt
    refine DifferentiableWithinAt.congr ?_ hp0e (hp0e s hs)
    refine DifferentiableWithinAt.neg (DifferentiableWithinAt.sqrt ?_ ?_)
    · exact ((dA.pow 2).mul dD).mul ((((dP.norm_sq ℝ)).sub
        ((dM.const_mul 2).mul ((dx.inner ℝ dP).pow 2))).const_add k)
    · have e := B.VV_sq hk (hreg s hs)
      change _ = k + (‖(y s).2.2‖ ^ 2 - 2 * B.M (pt (y s)) * ⟪(pt (y s)).2, (y s).2.2⟫ ^ 2) at e
      rw [← e]; positivity
  obtain ⟨p0', hp0'⟩ : ∃ p0', HasDerivWithinAt p0 p0' (Ici 0) s := ⟨_, hdiff.hasDerivWithinAt⟩
  have hham := B.ham_deriv (γ := fun σ => pt (y σ)) (P := fun σ => (y σ).2.2) (u := u) hs hreg d1 d2 hp0'
    rfl rfl
  have hconst : ∀ σ ∈ Ici (0:ℝ), -(p0 σ ^ 2 / (B.A (pt (y σ)) ^ 2 * B.D (pt (y σ))))
      + (‖(y σ).2.2‖ ^ 2 - 2 * B.M (pt (y σ)) * ⟪(pt (y σ)).2, (y σ).2.2⟫ ^ 2) = -k := by
    intro σ hσ
    have a1 := B.A_pos (hreg σ hσ)
    have a2 := B.D_pos (hreg σ hσ)
    have e := B.VV_sq hk (hreg σ hσ)
    change _ = k + (‖(y σ).2.2‖ ^ 2 - 2 * B.M (pt (y σ)) * ⟪(pt (y σ)).2, (y σ).2.2⟫ ^ 2) at e
    rw [B.FF_fst_sq (hy σ hσ).1] at e
    have : p0 σ ^ 2 / (B.A (pt (y σ)) ^ 2 * B.D (pt (y σ)))
        = B.A (pt (y σ)) ^ 2 * B.D (pt (y σ)) * (B.FF k (y σ)).1 ^ 2 := by
      rw [hp0]; field_simp
    rw [this]; linarith
  have hzero := ((hasDerivWithinAt_const s (Ici (0:ℝ)) (-k)).congr hconst (hconst s hs))
  have hun := (uniqueDiffOn_Ici (0:ℝ) s hs).eq_deriv _ hham hzero
  have hVs : B.VV k (y s) ^ 2 = B.A (pt (y s)) ^ 2 * B.D (pt (y s)) * u.1 ^ 2 := B.FF_fst_sq hS
  have hsp : ∀ w : E3, dG lam mu (pt (y s)) u (0, w) = 2 * ⟪B.GG k (y s), w⟫ := fun w =>
    B.dG_space (hreg s hs) rfl hVs w
  have hlin := dG_lin (lam := lam) (mu := mu) (pt (y s)) u u
  have hu2 := hsp u.2
  have hp0v : p0' = 1 / 2 * dG lam mu (pt (y s)) u (1, 0) := by
    have : u.1 * (2 * p0' - dG lam mu (pt (y s)) u (1, 0)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hu1.ne'
    · linarith
  have hmet : ∀ σ ∈ Ici (0:ℝ), metric lam mu (pt (y σ)) ((B.FF k (y σ)).1, B.XX (y σ)) w
      = p0 σ * w.1 + ⟪(y σ).2.2, w.2⟫ := by
    intro σ hσ
    rw [B.metric_mom (hreg σ hσ), B.mom_XX' (hreg σ hσ)]
  refine ((((hp0'.mul_const w.1).add (d2.inner ℝ (hasDerivWithinAt_const s (Ici (0:ℝ)) w.2))).congr
    hmet (hmet s hs))).congr_deriv ?_
  change _ = 1 / 2 * dG lam mu (pt (y s)) u w
  rw [dG_lin, hsp w.2, hp0v, inner_zero_right]
  ring

include B in
theorem exists_complete {p : ℝ × E3} (hp : p ∈ region) {u : ℝ × E3} (hu : FutureCausal lam mu p u) :
    ∃ γ γ', IsGeodesicOn lam mu (Ici 0) γ γ' ∧ γ 0 = p ∧ γ' 0 = u := by
  obtain ⟨hu1, hu2⟩ := hu
  set k := -metric lam mu p u u with hk
  have hk0 : 0 ≤ k := by linarith
  have hy0 : ((p.1, p.2, B.mom p u) : Ph) ∈ S0 := hp.1
  obtain ⟨y, h0, hy⟩ := B.exists_sys hk0 hy0
  have hA := B.A_pos hp
  have hsD := Real.sqrt_pos.2 (B.D_pos hp)
  have hV := B.VV_mom' hp hk0 (by linarith) hu2.le
  have hVp : 0 < B.VV k (y 0) := by rw [h0, hV]; positivity
  refine ⟨_, _, B.sys_geodesic hk0 hy hVp, ?_, ?_⟩
  · simp only [h0]; rfl
  · simp only [h0]
    rw [B.XX_mom hp, FF, hV]
    ext1
    · change B.A p * √(B.D p) * u.1 / (B.A p * √(B.D p)) = u.1
      field_simp
    · rfl

/-- a future causal geodesic satisfies the first order system -/
theorem geodesic_sys {b : ℝ} {γ γ' : ℝ → ℝ × E3} (hb : 0 < b)
    (h : IsGeodesicOn lam mu (Ico 0 b) γ γ') (hu : FutureCausal lam mu (γ 0) (γ' 0)) :
    ∀ s ∈ Ico 0 b, 0 < (γ' s).1 ∧ metric lam mu (γ s) (γ' s) (γ' s) = metric lam mu (γ 0) (γ' 0) (γ' 0) ∧
      HasDerivWithinAt (fun s => ((γ s).1, (γ s).2, B.mom (γ s) (γ' s)))
        (B.FF (-metric lam mu (γ 0) (γ' 0) (γ' 0)) ((γ s).1, (γ s).2, B.mom (γ s) (γ' s))) (Ico 0 b) s := by
  have h0b : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl, hb⟩
  set k := -metric lam mu (γ 0) (γ' 0) (γ' 0) with hk
  have hk0 : 0 ≤ k := by linarith [hu.1]
  set P : ℝ → E3 := fun s => B.mom (γ s) (γ' s) with hP
  set p0 : ℝ → ℝ := fun s => -(B.A (γ s) ^ 2 * B.D (γ s)) * (γ' s).1 with hp0
  have hmet : ∀ w : ℝ × E3, ∀ s ∈ Ico 0 b, metric lam mu (γ s) (γ' s) w = p0 s * w.1 + ⟪P s, w.2⟫ :=
    fun w s hs => B.metric_mom (h.mem s hs) _ _
  have hud : UniqueDiffOn ℝ (Ico 0 b) := uniqueDiffOn_Ico 0 b
  have dp0 : ∀ s ∈ Ico 0 b, HasDerivWithinAt p0 (1 / 2 * dG lam mu (γ s) (γ' s) (1, 0)) (Ico 0 b) s := by
    intro s hs
    refine (h.eq s hs (1, 0)).congr (fun σ hσ => ?_) ?_
    · rw [hmet _ σ hσ]; simp
    · rw [hmet _ s hs]; simp
  have dP : ∀ s ∈ Ico 0 b, ∃ P', HasDerivWithinAt P P' (Ico 0 b) s ∧
      ∀ w : E3, 2 * ⟪P', w⟫ = dG lam mu (γ s) (γ' s) (0, w) := by
    intro s hs
    obtain ⟨P', hP'⟩ := exists_riesz ((1 / 2 : ℝ) • (fderivWithin ℝ (fun p => metric lam mu p (γ' s) (γ' s))
      region (γ s)).comp (ContinuousLinearMap.inr ℝ ℝ E3))
    have hP2 : ∀ w : E3, ⟪P', w⟫ = 1 / 2 * dG lam mu (γ s) (γ' s) (0, w) := fun w => by
      rw [← hP' w]; rfl
    refine ⟨P', hasDerivWithinAt_of_inner fun w => ?_, fun w => by rw [hP2]; ring⟩
    rw [hP2]
    refine (h.eq s hs (0, w)).congr (fun σ hσ => ?_) ?_
    · rw [hmet _ σ hσ]; simp
    · rw [hmet _ s hs]; simp
  -- the momentum gives the velocity
  have hXX : ∀ s ∈ Ico 0 b, (γ' s).2 = B.XX ((γ s).1, (γ s).2, P s) := fun s hs =>
    (B.XX_mom (h.mem s hs)).symm
  -- conservation
  have hH : ∀ s ∈ Ico 0 b, -(p0 s ^ 2 / (B.A (γ s) ^ 2 * B.D (γ s)))
        + (‖P s‖ ^ 2 - 2 * B.M (γ s) * ⟪(γ s).2, P s⟫ ^ 2) = metric lam mu (γ s) (γ' s) (γ' s) := by
    intro s hs
    have hr := h.mem s hs
    have a1 := B.A_pos hr
    have a2 := B.D_pos hr
    have e := B.XX_sq (y := ((γ s).1, (γ s).2, P s)) hr
    rw [← hXX s hs] at e
    change _ = ‖P s‖ ^ 2 - 2 * B.M (γ s) * ⟪(γ s).2, P s⟫ ^ 2 at e
    change ‖(γ' s).2‖ ^ 2 + 2 * B.M (γ s) / B.D (γ s) * ⟪(γ s).2, (γ' s).2⟫ ^ 2 = _ at e
    rw [← e, B.metric_self hr, hp0]
    field_simp
    ring
  have hcons : ∀ s ∈ Ico 0 b, metric lam mu (γ s) (γ' s) (γ' s) = -k := by
    have hd : ∀ s ∈ Ico 0 b, HasDerivWithinAt (fun s => metric lam mu (γ s) (γ' s) (γ' s)) 0 (Ico 0 b) s := by
      intro s hs
      obtain ⟨P', d1, d2⟩ := dP s hs
      have a := B.ham_deriv hs h.mem (h.vel s hs) d1 (dp0 s hs) rfl (hXX s hs)
      refine (a.congr (fun σ hσ => (hH σ hσ).symm) (hH s hs).symm).congr_deriv ?_
      rw [dG_lin _ _ (γ' s), ← d2]; ring
    intro s hs
    have := (convex_Ico 0 b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun s hs => (hd s hs).differentiableWithinAt)
      (fun s hs => by
        have := (hd s hs).hasFDerivWithinAt.fderivWithin (hud s hs)
        rw [this]; ext; simp) hs h0b
    rw [this, hk]; ring
  set z : ℝ → Ph := fun s => ((γ s).1, (γ s).2, P s) with hz
  have hzS : ∀ s ∈ Ico 0 b, z s ∈ S0 := fun s hs => (h.mem s hs).1
  have hsq : ∀ s ∈ Ico 0 b, B.VV k (z s) ^ 2 = B.A (γ s) ^ 2 * B.D (γ s) * (γ' s).1 ^ 2 := fun s hs =>
    B.VV_mom (h.mem s hs) hk0 (hcons s hs)
  have hzd : ∀ s ∈ Ico 0 b, 0 ≤ (γ' s).1 → HasDerivWithinAt z (B.FF k (z s)) (Ico 0 b) s := by
    intro s hs hpos
    have hr := h.mem s hs
    have hA := B.A_pos hr
    have hsD := Real.sqrt_pos.2 (B.D_pos hr)
    obtain ⟨P', d1, d2⟩ := dP s hs
    have e1 : (B.FF k (z s)).1 = (γ' s).1 := by
      have := B.VV_mom' hr hk0 (hcons s hs) hpos
      change B.VV k (z s) / (B.A (γ s) * √(B.D (γ s))) = _
      change B.VV k (z s) = _ at this
      rw [this]; field_simp
    have e2 : P' = B.GG k (z s) := by
      refine ext_inner_right ℝ fun w => ?_
      have a := B.dG_space (k := k) (y := z s) hr (hXX s hs) (hsq s hs) w
      change dG lam mu (γ s) (γ' s) (0, w) = _ at a
      rw [← d2 w] at a; linarith
    have g1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E3) (p := γ s)).comp_hasDerivWithinAt s (h.vel s hs)
    have g2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E3) (p := γ s)).comp_hasDerivWithinAt s (h.vel s hs)
    refine (g1.prodMk (g2.prodMk d1)).congr_deriv ?_
    change ((γ' s).1, (γ' s).2, P') = _
    rw [FF, e2, hXX s hs, ← e1, FF]
  -- continuity of the time component
  have hcont : ContinuousOn (fun s => (γ' s).1) (Ico 0 b) := by
    have cγ : ContinuousOn γ (Ico 0 b) := fun s hs => (h.vel s hs).continuousWithinAt
    have cA := B.A_c1.continuousOn.comp cγ h.mem
    have cD := B.D_c1.continuousOn.comp cγ h.mem
    have cp : ContinuousOn p0 (Ico 0 b) := fun s hs => (dp0 s hs).continuousWithinAt
    have hne : ∀ s ∈ Ico 0 b, B.A (γ s) ^ 2 * B.D (γ s) ≠ 0 := fun s hs => by
      have a1 := B.A_pos (h.mem s hs)
      have a2 := B.D_pos (h.mem s hs)
      positivity
    refine ((cp.neg).div ((cA.pow 2).mul cD) hne).congr fun s hs => ?_
    have a1 := (B.A_pos (h.mem s hs)).ne'
    have a2 := (B.D_pos (h.mem s hs)).ne'
    change (γ' s).1 = -(-(B.A (γ s) ^ 2 * B.D (γ s)) * (γ' s).1) / (B.A (γ s) ^ 2 * B.D (γ s))
    field_simp
  have hpos : ∀ s ∈ Ico 0 b, 0 < (γ' s).1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s1, hs1, hneg⟩ := hcon
    have hsub : ∀ s ∈ Ico 0 b, Icc 0 s ⊆ Ico 0 b := fun s hs x hx => ⟨hx.1, hx.2.trans_lt hs.2⟩
    have ivt : ∀ s ∈ Ico 0 b, (γ' s).1 ≤ 0 → ∃ σ ∈ Icc 0 s, (γ' σ).1 = 0 := fun s hs h =>
      intermediate_value_Icc' hs.1 (hcont.mono (hsub s hs)) ⟨h, hu.2.le⟩
    have hZc : IsCompact (Icc 0 s1 ∩ (fun s => (γ' s).1) ⁻¹' {0}) :=
      isCompact_Icc.of_isClosed_subset
        ((hcont.mono (hsub s1 hs1)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
    obtain ⟨σ0, h1, h2⟩ := ivt s1 hs1 hneg
    obtain ⟨m, ⟨hm1, hm2⟩, hmin⟩ := hZc.exists_isLeast ⟨σ0, h1, h2⟩
    have hmb := hsub s1 hs1 hm1
    have hm2 : (γ' m).1 = 0 := hm2
    have hlt : ∀ s ∈ Ico 0 m, 0 < (γ' s).1 := by
      intro s hs
      by_contra hh
      push Not at hh
      have hsb := hsub m hmb (Ico_subset_Icc_self hs)
      obtain ⟨σ, hσ, hσR⟩ := ivt s hsb hh
      have := hmin ⟨⟨hσ.1, hσ.2.trans (hs.2.le.trans hm1.2)⟩, hσR⟩
      linarith [hσ.2, hs.2]
    have hle : ∀ s ∈ Icc 0 m, 0 ≤ (γ' s).1 := by
      intro s hs
      rcases hs.2.eq_or_lt with e | e
      · rw [e, hm2]
      · exact (hlt s ⟨hs.1, e⟩).le
    have hz0 : B.VV k (z 0) ≠ 0 := by
      have e := hsq 0 h0b
      have a1 := B.A_pos (h.mem 0 h0b)
      have a2 := B.D_pos (h.mem 0 h0b)
      have a3 := hu.2
      intro h0
      rw [h0] at e
      have : 0 < B.A (γ 0) ^ 2 * B.D (γ 0) * (γ' 0).1 ^ 2 := by positivity
      linarith [this, e]
    refine B.VV_ne hk0 hm1.1 (y := z) (fun t ht => ?_) (fun t ht => ?_) (hzS m hmb) hz0 ?_
    · exact (hzd t (hsub m hmb ht) (hle t ht)).continuousWithinAt.mono (hsub m hmb)
    · have ht' := hsub m hmb (Ioo_subset_Icc_self ht)
      exact ⟨hzS t ht', (hzd t ht' (hle t (Ioo_subset_Icc_self ht))).hasDerivAt (Ico_mem_nhds ht.1 ht'.2)⟩
    · have e := hsq m hmb
      rw [hm2] at e
      exact pow_eq_zero_iff two_ne_zero |>.1 (by rw [e]; ring)
  intro s hs
  refine ⟨hpos s hs, by rw [hcons s hs, hk]; ring, hzd s hs (hpos s hs).le⟩

include B in
theorem extend {b : ℝ} (hb : 0 < b) {γ γ' : ℝ → ℝ × E3}
    (h : IsGeodesicOn lam mu (Ico 0 b) γ γ') (hu : FutureCausal lam mu (γ 0) (γ' 0)) :
    ∃ Γ Γ', IsGeodesicOn lam mu (Ici 0) Γ Γ' ∧ ∀ s ∈ Ico 0 b, Γ s = γ s ∧ Γ' s = γ' s := by
  have hsys := B.geodesic_sys hb h hu
  have h0b : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl, hb⟩
  have hp := h.mem 0 h0b
  set k := -metric lam mu (γ 0) (γ' 0) (γ' 0) with hk
  have hk0 : 0 ≤ k := by linarith [hu.1]
  set z : ℝ → Ph := fun s => ((γ s).1, (γ s).2, B.mom (γ s) (γ' s)) with hz
  have hzS : ∀ s ∈ Ico 0 b, z s ∈ S0 := fun s hs => (h.mem s hs).1
  obtain ⟨y, h0, hy⟩ := B.exists_sys hk0 (hzS 0 h0b)
  have hVV : ∀ s ∈ Ico 0 b, B.VV k (z s) = B.A (γ s) * √(B.D (γ s)) * (γ' s).1 := fun s hs =>
    B.VV_mom' (h.mem s hs) hk0 (by rw [(hsys s hs).2.1]; linarith) (hsys s hs).1.le
  have hVp : 0 < B.VV k (y 0) := by
    have hA := B.A_pos hp
    have hsD := Real.sqrt_pos.2 (B.D_pos hp)
    have := hu.2
    rw [h0, hVV 0 h0b]; positivity
  refine ⟨_, _, B.sys_geodesic hk0 hy hVp, fun s hs => ?_⟩
  have hys : y s = z s := by
    refine (B.locExt hk0).unique (a := 0) (b := s) (γ₁ := y) (γ₂ := z) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => ?_) (fun t ht => ?_) (left_mem_Icc.2 hs.1) h0 (right_mem_Icc.2 hs.1)
    · exact (hy t ht.1).2.continuousWithinAt.mono Icc_subset_Ici_self
    · exact (hsys t ⟨ht.1, ht.2.trans_lt hs.2⟩).2.2.continuousWithinAt.mono
        (fun x hx => ⟨hx.1, hx.2.trans_lt hs.2⟩)
    · exact ⟨(hy t ht.1.le).1, (hy t ht.1.le).2.hasDerivAt (Ici_mem_nhds ht.1)⟩
    · have ht' : t ∈ Ico 0 b := ⟨ht.1.le, ht.2.trans hs.2⟩
      exact ⟨hzS t ht', (hsys t ht').2.2.hasDerivAt (Ico_mem_nhds ht.1 ht'.2)⟩
  have hps := h.mem s hs
  have hA := B.A_pos hps
  have hsD := Real.sqrt_pos.2 (B.D_pos hps)
  simp only [hys]
  refine ⟨rfl, ?_⟩
  rw [B.XX_mom hps, FF, hVV s hs]
  ext1
  · change B.A (γ s) * √(B.D (γ s)) * (γ' s).1 / (B.A (γ s) * √(B.D (γ s))) = (γ' s).1
    field_simp
  · rfl

include B in
theorem complete : FutureGeodesicallyComplete lam mu :=
  ⟨B.metric_c1, fun _ hp _ hu => B.exists_complete hp hu, fun _ hb _ _ h hu => B.extend hb h hu⟩

end Bg
end Geo
end EV
