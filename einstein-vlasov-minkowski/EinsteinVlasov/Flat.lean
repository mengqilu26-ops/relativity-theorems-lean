import EinsteinVlasov.Massive
import EinsteinVlasov.Massless

/-! # The Minkowski background: unconditional results -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

/-- The Minkowski metric field. -/
def minkowski : Spacetime → Bil Spacetime := fun _ => eta

theorem flat_eta_symm (u v : Spacetime) : eta u v = eta v u := by
  rw [eta_apply, eta_apply, real_inner_comm, mul_comm]

theorem fderiv_minkowski : fderiv ℝ minkowski = fun _ => 0 := by
  unfold minkowski
  exact fderiv_fun_const _

theorem metricDecay_minkowski (δ : ℝ) : MetricDecay minkowski 0 δ := by
  constructor
  · intro z _ u v
    exact flat_eta_symm u v
  · intro z _
    exact contDiffAt_const
  · intro t x _
    simp [minkowski]
  · intro t x _
    simp [fderiv_minkowski]
  · intro t x _
    simp [fderiv_minkowski]
  · intro t x _ _ w T U _
    simp [fderiv_minkowski]
  · intro t x _
    simp [fderiv_minkowski]
  · intro t x _ a b
    simp [fderiv_minkowski]

section const
variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem flat_christoffel_const (b : ι → V) (B : Bil V) (μ α β : ι) :
    Coord.christoffel b (fun _ => B) μ α β = fun _ => 0 := by
  funext z
  simp [Coord.christoffel, Coord.pd, Coord.gDown]

theorem flat_ricci_const (b : ι → V) (B : Bil V) (α β : ι) (z : V) :
    Coord.ricci b (fun _ => B) α β z = 0 := by
  simp [Coord.ricci, flat_christoffel_const, Coord.pd]

theorem flat_scalar_const (b : ι → V) (B : Bil V) (z : V) :
    Coord.scalar b (fun _ => B) z = 0 := by
  simp [Coord.scalar, flat_ricci_const]

end const

theorem einstein_minkowski (μ ν : Fin 4) (z : Spacetime) :
    Coord.einstein stBasis minkowski μ ν z = 0 := by
  unfold minkowski
  simp [Coord.einstein, flat_ricci_const, flat_scalar_const]

theorem accel_minkowski (z v : Spacetime) : accel minkowski z v = 0 := by
  unfold minkowski
  simp [accel, flat_christoffel_const]

theorem norm_minkowski_sub_eta (z : Spacetime) : ‖minkowski z - eta‖ ≤ 1 / 100 := by
  simp [minkowski]

/-- Minkowski space with no matter solves the Einstein–Vlasov system. -/
theorem minkowski_isSolution (m : ℝ) : IsEinsteinVlasovSolution m minkowski (fun _ _ => 0) := by
  refine { differentiable := ?_, vlasov := ?_, smooth := ?_, lorentz := ?_, nonneg := ?_, einstein := ?_ }
  · intro z p _ _
    exact contDiffAt_const
  · intro z p _ _
    simp [vlasovOp]
  · intro z _
    exact contDiffAt_const
  · intro z _
    exact isLorentzAt_of_near (fun u v => flat_eta_symm u v) (norm_minkowski_sub_eta z)
  · intro z p _
    exact le_rfl
  · intro z _ μ ν
    rw [einstein_minkowski]
    simp [energyMomentum]

theorem minkowski_complete : FutureCausallyGeodesicallyComplete minkowski := by
  intro z v hz hv
  refine ⟨fun s => z + s • v, fun _ => v, by simp, rfl, ?_, ?_⟩
  · intro s _
    constructor
    · have := ((hasDerivAt_id s).smul_const v).const_add z
      simpa using this.hasDerivWithinAt
    · rw [accel_minkowski]
      exact hasDerivWithinAt_const _ _ _
  · intro s hs
    have h1 := hv.2
    have h2 : (0:ℝ) ≤ s := hs
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    positivity

/-- The trivial data `(δ, 0, 0)`. -/
def trivialData : InitialData := ⟨fun _ => euclid, fun _ => 0, fun _ _ => 0⟩

theorem flat_euclid_apply (u v : Space) : euclid u v = ⟪u, v⟫ := by
  unfold euclid
  rw [innerSL_apply_apply]

theorem trivialData_isAdmissible (m : ℝ) : trivialData.IsAdmissible m := by
  constructor
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · intro x u v
    simp only [trivialData, flat_euclid_apply]
    exact real_inner_comm _ _
  · intro x v hv
    simp only [trivialData, flat_euclid_apply]
    exact real_inner_self_pos.2 hv
  · intro x u v
    simp [trivialData]
  · intro x p
    exact le_rfl
  · intro x
    simp [trivialData, flat_scalar_const, Coord.trace, Coord.normSq, InitialData.rho]
  · intro x j
    have h : Coord.trace spaceBasis trivialData.gbar trivialData.k = fun _ => 0 := by
      funext y
      simp [Coord.trace, trivialData]
    rw [h]
    simp [trivialData, Coord.div, Coord.covDeriv, Coord.pd, InitialData.current]

theorem trivialData_h1 : trivialData.h1 0 = 0 := by
  funext x
  simp only [InitialData.h1, trivialData, mul_zero, zero_div, add_zero, one_smul]
  exact sub_self euclid

theorem trivialData_smallAF (N : ℕ) {γ ε : ℝ} (hε : 0 ≤ ε) : trivialData.SmallAF N γ ε := by
  refine ⟨0, le_rfl, ?_, ?_, ?_⟩
  · rw [show (fun x => trivialData.h1 0 x) = fun _ => 0 by rw [trivialData_h1]; rfl]
    exact Asymptotics.isLittleO_zero (E' := Bil Space) _ _
  · exact Asymptotics.isLittleO_zero (E' := Bil Space) _ _
  · rw [trivialData_h1]
    have h1 : trivialData.k = 0 := rfl
    have h2 : (fun y : Space × Space => trivialData.f0 y.1 y.2) = 0 := rfl
    rw [h1, h2]
    have h3 : ∀ j : ℕ, eLpNorm (iteratedFDeriv ℝ j (0 : Space × Space → ℝ)) 2
        (volume.prod volume) = 0 := fun j => by
      rw [iteratedFDeriv_zero]
      exact eLpNorm_zero (ε := ContinuousMultilinearMap ℝ (fun _ : Fin j => Space × Space) ℝ)
    have h4 : ∀ j : ℕ, iteratedFDeriv ℝ j (0 : Space → Bil Space) = 0 := fun j =>
      iteratedFDeriv_zero
    refine (add_le_add (Finset.sum_eq_zero fun j _ => ?_).le le_rfl).trans (by simp)
    rw [h3, h4, h4]
    simp

theorem trivialData_attains : Attains trivialData minkowski (fun _ _ => 0) := by
  constructor
  · intro x u
    simp [minkowski, eta_apply, dt]
  · intro x u v
    simp [minkowski, eta_apply, trivialData, flat_euclid_apply]
  · intro x u v
    simp [minkowski, trivialData]
  · intro x p
    rfl

/-- Free streaming: the solution `f(t,x,p) = f₀(x - t p/p⁰, p)`, `p⁰ = √(m² + |p|²)`. -/
def freeStream (m : ℝ) (f₀ : Space → Space → ℝ) (z : Spacetime) (p : Space) : ℝ :=
  f₀ (z.2 - (z.1 / √(m ^ 2 + ‖p‖ ^ 2)) • p) p

theorem energy_minkowski (m : ℝ) (z : Spacetime) (p : Space) :
    energy m minkowski z p = √(m ^ 2 + ‖p‖ ^ 2) := by
  simp [energy, minkowski, eta_apply, dt, add_comm]

theorem mom_minkowski (m : ℝ) (z : Spacetime) (p : Space) :
    mom m minkowski z p = (√(m ^ 2 + ‖p‖ ^ 2), p) := by
  rw [mom, energy_minkowski]

theorem flat_shell_pos {m : ℝ} (hm : 0 ≤ m) {p : Space} (hp : 0 < m ∨ p ≠ 0) :
    0 < m ^ 2 + ‖p‖ ^ 2 := by
  rcases hp with h | h
  · positivity
  · have := norm_pos_iff.2 h
    positivity

theorem vlasovOp_minkowski (m : ℝ) (f : Spacetime → Space → ℝ) (z : Spacetime) (p : Space) :
    vlasovOp m minkowski f z p = fderiv ℝ (fun y => f y p) z (√(m ^ 2 + ‖p‖ ^ 2), p) := by
  rw [vlasovOp, accel_minkowski, mom_minkowski]
  simp

theorem IsVlasovSolution.flat_differentiableAt {m : ℝ} {g : Spacetime → Bil Spacetime}
    {f : Spacetime → Space → ℝ} (hf : IsVlasovSolution m g f) (z : Spacetime) (p : Space)
    (hz : 0 ≤ z.1) (hp : 0 < m ∨ p ≠ 0) : DifferentiableAt ℝ (fun y => f y p) z := by
  have h1 := (hf.differentiable z p hz hp).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun y : Spacetime => (y, p)) z := by fun_prop
  exact h1.comp (f := fun y : Spacetime => (y, p)) z h2

/-- Global existence for the Vlasov equation on Minkowski space. -/
theorem freeStream_isVlasovSolution {m : ℝ} (hm : 0 ≤ m) {f₀ : Space → Space → ℝ}
    (hf₀ : ContDiff ℝ 1 fun y : Space × Space => f₀ y.1 y.2) :
    IsVlasovSolution m minkowski (freeStream m f₀) ∧ ∀ x p, freeStream m f₀ (0, x) p = f₀ x p := by
  have hd : ∀ z p, 0 ≤ z.1 → (0 < m ∨ p ≠ 0) →
      ContDiffAt ℝ 1 (fun y : Spacetime × Space => freeStream m f₀ y.1 y.2) (z, p) := by
    intro z p _ hp
    have hpos := flat_shell_pos hm hp
    have h1 : ContDiffAt ℝ 1 (fun y : Spacetime × Space => m ^ 2 + ‖y.2‖ ^ 2) (z, p) :=
      contDiffAt_const.add (contDiffAt_snd.norm_sq ℝ)
    have h2 : ContDiffAt ℝ 1 (fun y : Spacetime × Space => √(m ^ 2 + ‖y.2‖ ^ 2)) (z, p) :=
      h1.sqrt hpos.ne'
    have h3 : ContDiffAt ℝ 1 (fun y : Spacetime × Space =>
        (y.1.2 - (y.1.1 / √(m ^ 2 + ‖y.2‖ ^ 2)) • y.2, y.2)) (z, p) := by
      refine ContDiffAt.prodMk (ContDiffAt.sub ?_ (ContDiffAt.smul (ContDiffAt.div ?_ h2 ?_) ?_)) ?_
      · exact (contDiff_snd.comp contDiff_fst).contDiffAt
      · exact (contDiff_fst.comp contDiff_fst).contDiffAt
      · exact (Real.sqrt_pos.2 hpos).ne'
      · exact contDiffAt_snd
      · exact contDiffAt_snd
    exact (hf₀.contDiffAt (x := (z.2 - (z.1 / √(m ^ 2 + ‖p‖ ^ 2)) • p, p))).comp
      (f := fun y : Spacetime × Space =>
        (y.1.2 - (y.1.1 / √(m ^ 2 + ‖y.2‖ ^ 2)) • y.2, y.2)) (z, p) h3
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · intro z p hz hp
    have hE := Real.sqrt_pos.2 (flat_shell_pos hm hp)
    have h1 := (hd z p hz hp).differentiableAt one_ne_zero
    have h2 : DifferentiableAt ℝ (fun y : Spacetime => (y, p)) z := by fun_prop
    have h3 : DifferentiableAt ℝ (fun y => freeStream m f₀ y p) z :=
      h1.comp (f := fun y : Spacetime => (y, p)) z h2
    rw [vlasovOp_minkowski, ← h3.lineDeriv_eq_fderiv, lineDeriv]
    have h4 : (fun s : ℝ => freeStream m f₀ (z + s • ((√(m ^ 2 + ‖p‖ ^ 2), p) : Spacetime)) p)
        = fun _ => freeStream m f₀ z p := by
      funext s
      simp only [freeStream, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul]
      congr 1
      rw [add_div, mul_div_assoc, div_self hE.ne']
      module
    rw [h4]
    exact deriv_const _ _
  · intro x p
    simp [freeStream]

/-- Uniqueness for the Vlasov equation on Minkowski space. -/
theorem eq_freeStream {m : ℝ} (hm : 0 ≤ m) {f : Spacetime → Space → ℝ}
    (hf : IsVlasovSolution m minkowski f) (t : ℝ) (x p : Space) (ht : 0 ≤ t)
    (hp : 0 < m ∨ p ≠ 0) : f (t, x) p = freeStream m (fun x p => f (0, x) p) (t, x) p := by
  have hE := Real.sqrt_pos.2 (flat_shell_pos hm hp)
  set E := √(m ^ 2 + ‖p‖ ^ 2) with hEdef
  let c : ℝ → Spacetime := fun s => (s, x - ((t - s) / E) • p)
  have hc : ∀ s, HasDerivAt c (1, E⁻¹ • p) s := by
    intro s
    refine (hasDerivAt_id s).prodMk ?_
    have h1 : HasDerivAt (fun s : ℝ => (t - s) / E) (-1 / E) s :=
      ((hasDerivAt_id s).const_sub t).div_const E
    have h2 := (h1.smul_const p).const_sub x
    convert h2 using 1
    rw [neg_div, neg_smul, neg_neg, one_div]
  have hφ : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun s => f (c s) p) 0 (Icc 0 t) s := by
    intro s hs
    have h1 := (hf.flat_differentiableAt (c s) p hs.1 hp).hasFDerivAt.comp_hasDerivAt s (hc s)
    have h2 := hf.vlasov (c s) p hs.1 hp
    rw [vlasovOp_minkowski] at h2
    have h3 : ((1, E⁻¹ • p) : Spacetime) = E⁻¹ • ((E, p) : Spacetime) := by
      rw [Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ hE.ne']
    rw [h3, map_smul, h2, smul_zero] at h1
    exact h1.hasDerivWithinAt
  have h' : f (c t) p = f (c 0) p := by
   rcases ht.eq_or_lt with h0 | h0
   · rw [← h0]
   exact (convex_Icc (0:ℝ) t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun s => f (c s) p)
    (fun s hs => (hφ s hs).differentiableWithinAt) (fun s hs => by
      have hu := uniqueDiffOn_Icc h0 s hs
      have := (hφ s hs).hasFDerivWithinAt.fderivWithin hu
      rw [this]
      ext
      simp) (right_mem_Icc.2 ht) (left_mem_Icc.2 ht)
  have e1 : c t = (t, x) := by simp [c]
  have e2 : c 0 = (0, x - (t / E) • p) := by simp [c]
  rw [e1, e2] at h'
  exact h'

/-- Massive particles on Minkowski space: `T = O(t⁻³)`, for data of any size. -/
theorem minkowski_massive_decay {m K K' : ℝ} (hm : 0 < m) (hK : 0 < K) (hK' : 0 < K') :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Spacetime → Space → ℝ) (F₀ : ℝ), IsVlasovSolution m minkowski f →
      (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
      ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
        |energyMomentum m minkowski f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ (-3 : ℝ) := by
  obtain ⟨ε₀, C, c, hε₀, hC, _, _, h⟩ :=
    massive_dispersal hm hK hK' (le_refl (0:ℝ)) (by norm_num : (0:ℝ) ≤ 1 / 8)
  exact ⟨C, hC, fun f F₀ hf hs hb =>
    (h minkowski f 0 F₀ le_rfl hε₀.le (metricDecay_minkowski 0) hf hs hb).2⟩

theorem flat_massless_support {K K' : ℝ} {f : Spacetime → Space → ℝ}
    (hf : IsVlasovSolution 0 minkowski f)
    (hs : ∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') {t : ℝ} {x p : Space} (ht : 0 ≤ t)
    (hp : p ≠ 0) (h : f (t, x) p ≠ 0) :
    ‖p‖ ≤ K' ∧ ∃ y : Space, ‖y‖ ≤ K ∧ x = y + (t / ‖p‖) • p := by
  rw [eq_freeStream le_rfl hf t x p ht (Or.inr hp)] at h
  have h1 := hs _ _ h
  have h2 : √((0:ℝ) ^ 2 + ‖p‖ ^ 2) = ‖p‖ := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg p)]
  simp only [h2] at h1
  exact ⟨h1.2, _, h1.1, by abel⟩

theorem flat_norm_sub_proj_le (x y : Space) : ‖y - (⟪x, y⟫ / ‖x‖ ^ 2) • x‖ ≤ ‖y‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' := norm_pos_iff.2 hx
  refine le_of_sq_le_sq ?_ (norm_nonneg y)
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm x y]
  have : ‖y‖ ^ 2 - 2 * (⟪x, y⟫ / ‖x‖ ^ 2 * ⟪x, y⟫) + (⟪x, y⟫ / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2
      = ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 / ‖x‖ ^ 2 := by
    field_simp
    ring
  rw [this]
  have : 0 ≤ ⟪x, y⟫ ^ 2 / ‖x‖ ^ 2 := by positivity
  linarith

theorem flat_massless_axis {K K' : ℝ} {t : ℝ} {x y p : Space} (ht : 0 < t) (hK' : 0 ≤ K')
    (hp : p ≠ 0) (hx : x ≠ 0) (hpK : ‖p‖ ≤ K') (hy : ‖y‖ ≤ K) (h : x = y + (t / ‖p‖) • p) :
    ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ K' * K / t := by
  have hp' := norm_pos_iff.2 hp
  have hx' := norm_pos_iff.2 hx
  have h1 : p = (‖p‖ / t) • (x - y) := by
    rw [h, add_sub_cancel_left, smul_smul]
    rw [div_mul_div_comm, mul_comm, div_self (by positivity), one_smul]
  have h2 : p - (⟪x, p⟫ / ‖x‖ ^ 2) • x = -((‖p‖ / t) • (y - (⟪x, y⟫ / ‖x‖ ^ 2) • x)) := by
    have h3 : ⟪x, p⟫ = ‖p‖ / t * (‖x‖ ^ 2 - ⟪x, y⟫) := by
      conv_lhs => rw [h1]
      rw [inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
    have h4 : ⟪x, p⟫ / ‖x‖ ^ 2 = ‖p‖ / t - ‖p‖ / t * (⟪x, y⟫ / ‖x‖ ^ 2) := by
      rw [h3]
      field_simp
    rw [h4]
    nth_rewrite 1 [h1]
    module
  rw [h2, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc ‖p‖ / t * ‖y - (⟪x, y⟫ / ‖x‖ ^ 2) • x‖ ≤ K' / t * K := by
        gcongr
        exact (flat_norm_sub_proj_le x y).trans hy
    _ = K' * K / t := by ring

theorem flat_abs_eta_stBasis_le (p : Space) (μ : Fin 4) :
    |eta (‖p‖, p) (stBasis μ)| ≤ ‖p‖ := by
  rw [eta_apply]
  refine Fin.cases ?_ (fun i => ?_) μ
  · simp [stBasis]
  · simp only [stBasis, Fin.cons_succ, mul_zero, neg_zero, zero_add, spaceBasis]
    refine (abs_real_inner_le_norm _ _).trans ?_
    simp

theorem flat_massless_integrand_le {f : Spacetime → Space → ℝ} {F₀ K' : ℝ} {z : Spacetime} {p : Space}
    (hp : p ≠ 0) (hf : |f z p| ≤ F₀) (hpK : ‖p‖ ≤ K') (μ ν : Fin 4) :
    |f z p * minkowski z (mom 0 minkowski z p) (stBasis μ)
      * minkowski z (mom 0 minkowski z p) (stBasis ν)
      * (√|(Coord.gDown stBasis minkowski z).det| / (-(minkowski z (mom 0 minkowski z p) dt)))|
      ≤ 10 * F₀ * K' := by
  have hp' := norm_pos_iff.2 hp
  have h2 : √((0:ℝ) ^ 2 + ‖p‖ ^ 2) = ‖p‖ := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg p)]
  have h3 : √|(Coord.gDown stBasis minkowski z).det| ≤ 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    exact (abs_det_gDown_le (norm_minkowski_sub_eta z)).trans (by norm_num)
  have h4 : -(eta (‖p‖, p) dt) = ‖p‖ := by simp [eta_apply, dt]
  have h5 : 0 ≤ F₀ := (abs_nonneg _).trans hf
  rw [mom_minkowski, h2]
  change |f z p * eta (‖p‖, p) (stBasis μ) * eta (‖p‖, p) (stBasis ν) *
    (√|(Coord.gDown stBasis minkowski z).det| / (-(eta (‖p‖, p) dt)))| ≤ _
  rw [h4, abs_mul, abs_mul, abs_mul, abs_div, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc |f z p| * |eta (‖p‖, p) (stBasis μ)| * |eta (‖p‖, p) (stBasis ν)| *
        (√|(Coord.gDown stBasis minkowski z).det| / ‖p‖)
      ≤ F₀ * ‖p‖ * ‖p‖ * (10 / ‖p‖) := by
        gcongr
        · exact flat_abs_eta_stBasis_le p μ
        · exact flat_abs_eta_stBasis_le p ν
    _ = 10 * F₀ * ‖p‖ := by field_simp
    _ ≤ 10 * F₀ * K' := by gcongr

theorem flat_abs_integral_le_of_support {h : Space → ℝ} {S : Set Space} {M V : ℝ}
    (hS : MeasurableSet S) (hM : 0 ≤ M) (hV : 0 ≤ V) (hvol : volume S ≤ ENNReal.ofReal V)
    (hh : ∀ p, p ≠ 0 → h p ≠ 0 → p ∈ S ∧ |h p| ≤ M) : |∫ p, h p| ≤ M * V := by
  have hfin : volume S < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have h1 : Integrable (S.indicator fun _ => M) volume :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfin.ne)
  have h2 : ∀ᵐ p ∂(volume : Measure Space), ‖h p‖ ≤ S.indicator (fun _ => M) p := by
    have h0 : ∀ᵐ p ∂(volume : Measure Space), p ≠ 0 := by
      simp [ae_iff]
    filter_upwards [h0] with p hp
    by_cases h3 : h p = 0
    · rw [h3, norm_zero]
      exact indicator_nonneg (fun _ _ => hM) p
    · obtain ⟨h4, h5⟩ := hh p hp h3
      rw [indicator_of_mem h4]
      exact h5
  have h3 := norm_integral_le_of_norm_le h1 h2
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul] at h3
  refine h3.trans ?_
  rw [mul_comm]
  gcongr
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal hV hvol

/-- Massless particles on Minkowski space: the matter stays in `|t - |x|| ≤ K`, and
`T = O(t⁻²)` without loss, for data of any size. -/
theorem minkowski_massless_decay {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K') :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Spacetime → Space → ℝ) (F₀ : ℝ), IsVlasovSolution 0 minkowski f →
      (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
      (∀ (t : ℝ) (x p : Space), 0 ≤ t → p ≠ 0 → f (t, x) p ≠ 0 → |t - ‖x‖| ≤ K) ∧
      ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
        |energyMomentum 0 minkowski f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ (-2 : ℝ) := by
  set B : ℝ := (volume (Metric.closedBall (0 : Space) K')).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨10 * K' * B * (2 + K) ^ 2 + 320 * K' ^ 4 * K ^ 2, by positivity, ?_⟩
  intro f F₀ hf hs hb
  have hF₀ : 0 ≤ F₀ := (abs_nonneg _).trans (hb 0 0)
  have hcone : ∀ (t : ℝ) (x p : Space), 0 ≤ t → p ≠ 0 → f (t, x) p ≠ 0 → |t - ‖x‖| ≤ K := by
    intro t x p ht hp h
    obtain ⟨_, y, hy, hxy⟩ := flat_massless_support hf hs ht hp h
    have hp' := norm_pos_iff.2 hp
    have h1 : ‖(t / ‖p‖) • p‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hp'.ne']
    have h2 := abs_norm_sub_norm_le ((t / ‖p‖) • p) x
    rw [h1] at h2
    refine h2.trans ?_
    rw [hxy, sub_add_cancel_right, norm_neg]
    exact hy
  refine ⟨hcone, ?_⟩
  intro t x ht μ ν
  have hbd : ∀ p, p ≠ 0 → |f (t, x) p| ≤ F₀ := by
    intro p hp
    rw [eq_freeStream le_rfl hf t x p ht (Or.inr hp)]
    exact hb _ _
  have hpow : (1 + t) ^ (-2 : ℝ) = ((1 + t) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]
    norm_cast
  rw [hpow]
  have hC1 : 0 ≤ 10 * K' * B * (2 + K) ^ 2 := by positivity
  have hC2 : 0 ≤ 320 * K' ^ 4 * K ^ 2 := by positivity
  rcases le_or_gt t (1 + K) with htK | htK
  · have h1 : |energyMomentum 0 minkowski f μ ν (t, x)| ≤ 10 * F₀ * K' * B := by
      refine flat_abs_integral_le_of_support (S := Metric.closedBall 0 K') Metric.isClosed_closedBall.measurableSet
        (by positivity) hB0 ?_ ?_
      · rw [hB, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
      · intro p hp h
        have h2 : f (t, x) p ≠ 0 := by
          intro h3
          simp [h3] at h
        have h3 := (flat_massless_support hf hs ht hp h2).1
        exact ⟨mem_closedBall_zero_iff.2 h3, flat_massless_integrand_le hp (hbd p hp) h3 μ ν⟩
    refine h1.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h2 : (1 + t) ^ 2 ≤ (2 + K) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc 10 * F₀ * K' * B * (1 + t) ^ 2 ≤ 10 * F₀ * K' * B * (2 + K) ^ 2 := by
          gcongr
      _ = (10 * K' * B * (2 + K) ^ 2) * F₀ := by ring
      _ ≤ _ := by gcongr; linarith
  · have ht0 : 0 < t := by linarith
    have h1 : |energyMomentum 0 minkowski f μ ν (t, x)|
        ≤ 10 * F₀ * K' * (8 * K' * (K' * K / t) ^ 2) := by
      rcases eq_or_ne x 0 with rfl | hx
      · refine flat_abs_integral_le_of_support (S := ∅) MeasurableSet.empty
          (by positivity) (by positivity) (by simp) ?_
        intro p hp h
        have h2 : f (t, 0) p ≠ 0 := by
          intro h3
          simp [h3] at h
        have h3 := hcone t 0 p ht hp h2
        rw [norm_zero, sub_zero, abs_of_pos ht0] at h3
        linarith
      · refine flat_abs_integral_le_of_support
          (S := {p : Space | ‖p‖ ≤ K' ∧ ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ K' * K / t}) ?_
          (by positivity) (by positivity)
          (volume_momentum_cylinder_le hx hK'.le (by positivity)) ?_
        · have hc1 : IsClosed {p : Space | ‖p‖ ≤ K'} := isClosed_le (by fun_prop) (by fun_prop)
          have hc2 : IsClosed {p : Space | ‖p - (⟪x, p⟫ / ‖x‖ ^ 2) • x‖ ≤ K' * K / t} :=
            isClosed_le (by fun_prop) (by fun_prop)
          exact (hc1.inter hc2).measurableSet
        · intro p hp h
          have h2 : f (t, x) p ≠ 0 := by
            intro h3
            simp [h3] at h
          obtain ⟨h3, y, hy, hxy⟩ := flat_massless_support hf hs ht hp h2
          exact ⟨⟨h3, flat_massless_axis ht0 hK'.le hp hx h3 hy hxy⟩,
            flat_massless_integrand_le hp (hbd p hp) h3 μ ν⟩
    refine h1.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h2 : (1 + t) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    calc 10 * F₀ * K' * (8 * K' * (K' * K / t) ^ 2) * (1 + t) ^ 2
        ≤ 10 * F₀ * K' * (8 * K' * (K' * K / t) ^ 2) * (4 * t ^ 2) := by gcongr
      _ = (320 * K' ^ 4 * K ^ 2) * F₀ := by field_simp; ring
      _ ≤ _ := by gcongr; linarith

end EinsteinVlasov
