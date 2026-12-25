import StaticUniqueness.Conformal
import StaticUniqueness.DecayCalc

/-!
# Asymptotics of the conformal metrics `((1 ± V)/2)⁴ γ`
-/

open Set Filter Bundle MeasureTheory Asymptotics
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

variable {G : MetricField} {v : E3 → ℝ} {R m : ℝ}

/-! ### The hypotheses in terms of `DecayD` -/

theorem decay_metric (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (i j : Fin 3) :
    DecayD (-1) (fun x => G x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  refine decay_of_decayO2 (a := 1) (-1) (by norm_num) ?_ ?_
  · simpa only [one_mul] using hAF i j
  · filter_upwards [decay_eventually_iff.2 ⟨R, hG⟩] with x hx
    exact (hx.smooth i j).sub contDiffAt_const

theorem decay_lapse (hv : ∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ v x)
    (hV : DecayO2 2 (fun x => v x - (1 - m / ‖x‖))) :
    DecayD (-2) (fun x => v x - (1 - m / ‖x‖)) := by
  refine decay_of_decayO2 (a := 2) (-2) (by norm_num) hV ?_
  filter_upwards [decay_eventually_iff.2 ⟨R, hv⟩, DecayD.inv_norm.smooth] with x hx hx'
  simp only [div_eq_mul_inv]
  exact hx.sub (contDiffAt_const.sub (contDiffAt_const.mul hx'))

theorem decay_lapse_sub_one (hv : ∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ v x)
    (hV : DecayO2 2 (fun x => v x - (1 - m / ‖x‖))) : DecayD (-1) (fun x => v x - 1) :=
  (((decay_lapse hv hV).mono (by norm_num)).add (DecayD.inv_norm.const_mul (-m))).congr
    (Eventually.of_forall fun x => by ring)

theorem asymptotic_plus (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x)
    (hv : ∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ v x) (hAF : AsymptoticTo 1 G)
    (hV : DecayO2 2 (fun x => v x - (1 - m / ‖x‖))) :
    AsymptoticTo 1 (confM (fun x => (1 + v x) / 2) G) := by
  intro i j
  refine DecayD.decayO2 (n := -1) ?_ (by norm_num)
  have hw : DecayD (-1) (fun x => (1 + v x) / 2 - 1) :=
    ((decay_lapse_sub_one hv hV).const_mul (1 / 2)).congr
      (Eventually.of_forall fun x => by ring)
  refine (hw.pow_four_mul (decay_metric hG hAF i j)).congr (Eventually.of_forall fun x => ?_)
  simp only [confM, Matrix.smul_apply, smul_eq_mul, one_pow]

theorem asymptotic_minus (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x)
    (hv : ∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ v x) (hAF : AsymptoticTo 1 G)
    (hV : DecayO2 2 (fun x => v x - (1 - m / ‖x‖))) :
    AsymptoticTo ((m / 2) ^ 4) (fun x => ‖x‖ ^ 4 • confM (fun x => (1 - v x) / 2) G x) := by
  intro i j
  refine DecayD.decayO2 (n := -1) ?_ (by norm_num)
  have hw : DecayD (-1) (fun x => ‖x‖ * ((1 - v x) / 2) - m / 2) := by
    refine (((DecayD.norm.mul (decay_lapse hv hV)).const_mul (-1 / 2)).mono
      (by norm_num)).congr ?_
    filter_upwards [decay_eventually_ne] with x hx
    field_simp
    ring
  refine (hw.pow_four_mul (decay_metric hG hAF i j)).congr (Eventually.of_forall fun x => ?_)
  simp only [confM, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### Limits at infinity -/

theorem decay_isBigO_sum {f : Fin 3 → E3 → ℝ} {n : ℤ}
    (h : ∀ i, f i =O[decayL] fun x => ‖x‖ ^ n) :
    (fun x => ∑ i, f i x) =O[decayL] fun x => ‖x‖ ^ n := by
  have := IsBigO.sum (s := Finset.univ) fun i _ => h i
  rwa [Finset.sum_fn] at this

theorem decay_tendsto_zero {f : E3 → ℝ} (h : f =O[decayL] fun x => ‖x‖ ^ (-1 : ℤ)) :
    Tendsto f decayL (𝓝 0) := by
  refine h.trans_tendsto ?_
  simp only [zpow_neg_one]
  exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop

theorem decay_isBigO_of_tendsto {f : E3 → ℝ} {c : ℝ} (h : Tendsto f decayL (𝓝 c)) :
    f =O[decayL] fun x => ‖x‖ ^ (0 : ℤ) := by
  simpa only [zpow_zero] using h.isBigO_one ℝ

theorem decay_metric_inv (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (i j : Fin 3) : (fun x => (G x)⁻¹ i j) =O[decayL] fun x => ‖x‖ ^ (0 : ℤ) := by
  have h1 : Tendsto G decayL (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have := (decay_tendsto_zero (decay_metric hG hAF i j).zero).add_const
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    simpa using this
  have h2 : ContinuousAt Inv.inv (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine continuousAt_matrix_inv 1 ?_
    rw [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  have h3 : Tendsto (fun x => (G x)⁻¹) decayL (𝓝 (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) :=
    h2.tendsto.comp h1
  exact decay_isBigO_of_tendsto (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h3 i) j)

/-! ### Decay of the Christoffel symbols and of the Hessian -/

theorem decay_pd_sub_const (f : E3 → ℝ) (c : ℝ) (i : Fin 3) :
    pd univ i (fun y => f y - c) = pd univ i f := by
  funext x
  rw [pd, pd, fderivWithin_univ, fderivWithin_univ, fderiv_sub_const]

theorem decay_pd_metric (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (k i j : Fin 3) :
    (fun x => pd univ k (fun y => G y i j) x) =O[decayL] fun x => ‖x‖ ^ (-2 : ℤ) := by
  have h := (decay_metric hG hAF i j).one k
  rwa [decay_pd_sub_const (fun y => G y i j)] at h

theorem decay_christoffel (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (k i j : Fin 3) :
    (fun x => christoffel univ G k i j x) =O[decayL] fun x => ‖x‖ ^ (-2 : ℤ) := by
  unfold christoffel
  refine IsBigO.const_mul_left (decay_isBigO_sum fun l => ?_) _
  exact decay_pow_mul (a := 0) (decay_metric_inv hG hAF k l)
    (((decay_pd_metric hG hAF i l j).add (decay_pd_metric hG hAF j l i)).sub
      (decay_pd_metric hG hAF l i j))

theorem decay_pd_lapse (h : DecayD (-1) (fun x => v x - 1)) (i : Fin 3) :
    (fun x => pd univ i v x) =O[decayL] fun x => ‖x‖ ^ (-2 : ℤ) := by
  have h := h.one i
  rwa [decay_pd_sub_const v] at h

theorem decay_pd_pd_lapse (h : DecayD (-1) (fun x => v x - 1)) (i j : Fin 3) :
    (fun x => pd univ i (pd univ j v) x) =O[decayL] fun x => ‖x‖ ^ (-3 : ℤ) := by
  have h := h.two i j
  rwa [decay_pd_sub_const v] at h

theorem decay_hessian (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (h : DecayD (-1) (fun x => v x - 1)) (i j : Fin 3) :
    (fun x => hessian univ G v i j x) =O[decayL] fun x => ‖x‖ ^ (-3 : ℤ) := by
  unfold hessian
  refine (decay_pd_pd_lapse h i j).sub (decay_isBigO_sum fun k => ?_)
  exact decay_pow_mono (decay_pow_mul (decay_christoffel hG hAF k i j) (decay_pd_lapse h k))
    (by norm_num)

theorem decay_gradSq (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x) (hAF : AsymptoticTo 1 G)
    (h : DecayD (-1) (fun x => v x - 1)) :
    (fun x => gradSq univ G v x) =O[decayL] fun x => ‖x‖ ^ (-4 : ℤ) := by
  unfold gradSq
  refine decay_isBigO_sum fun i => decay_isBigO_sum fun j => ?_
  exact decay_pow_mul (decay_pow_mul (decay_metric_inv hG hAF i j) (decay_pd_lapse h i))
    (decay_pd_lapse h j)

/-! ### The conformal factor `(1 + v)/2` -/

theorem decay_pd_half {x : E3} (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    pd univ i (fun y => (1 + v y) / 2) x = 1 / 2 * pd univ i v x := by
  have h : HasFDerivAt (fun y => (1 + v y) / 2) ((1 / 2 : ℝ) • fderiv ℝ v x) x := by
    refine ((hv.hasFDerivAt.const_add 1).const_mul (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [decay_pd_eq h, decay_pd_eq hv.hasFDerivAt]
  rfl

theorem decay_hessian_half {x : E3} (hv : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) (i j : Fin 3) :
    hessian univ G (fun y => (1 + v y) / 2) i j x = 1 / 2 * hessian univ G v i j x := by
  have h1 : pd univ j (fun y => (1 + v y) / 2) =ᶠ[𝓝 x] fun y => 1 / 2 * pd univ j v y :=
    hv.mono fun y hy => decay_pd_half (decay_differentiableAt hy) j
  have hx := hv.self_of_nhds
  unfold hessian
  rw [decay_pd_congr h1, decay_pd_mul (differentiableAt_const _)
    (decay_differentiableAt (decay_pd_contDiffAt hx j)), decay_pd_const, mul_sub, Finset.mul_sum]
  simp only [decay_pd_half (decay_differentiableAt hx)]
  rw [zero_mul, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

theorem decay_laplacian_half {x : E3} (hv : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) :
    laplacian univ G (fun y => (1 + v y) / 2) x = 1 / 2 * laplacian univ G v x := by
  unfold laplacian
  simp only [decay_hessian_half hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem decay_gradSq_half {x : E3} (hv : DifferentiableAt ℝ v x) :
    gradSq univ G (fun y => (1 + v y) / 2) x = 1 / 4 * gradSq univ G v x := by
  unfold gradSq
  simp only [decay_pd_half hv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- the exact formula in which the `O(|x|⁻³)` terms have cancelled -/
theorem decay_ricci_formula {x : E3} (hG : SmoothMetricAt G x)
    (hv : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) (hpos : 0 < v x)
    (hharm : laplacian univ G v x = 0) (i j : Fin 3)
    (hstat : ricci univ G i j x = (v x)⁻¹ * hessian univ G v i j x) :
    ricci univ (confM (fun x => (1 + v x) / 2) G) i j x
      = (-(v x - 1)) * (v x * (1 + v x))⁻¹ * hessian univ G v i j x
        + 6 * ((1 + v x) ^ 2)⁻¹ * (pd univ i v x * pd univ j v x)
        - 2 * ((1 + v x) ^ 2)⁻¹ * gradSq univ G v x * G x i j := by
  have hx := hv.self_of_nhds
  have hu : ContDiffAt ℝ ∞ (fun y => (1 + v y) / 2) x :=
    (contDiffAt_const.add hx).div_const 2
  have hu0 : 0 < (1 + v x) / 2 := by linarith
  have h1 : 1 + v x ≠ 0 := by linarith
  rw [ricci_conformal hG hu hu0, hstat, decay_hessian_half hv, decay_laplacian_half hv,
    decay_gradSq_half (decay_differentiableAt hx), decay_pd_half (decay_differentiableAt hx),
    decay_pd_half (decay_differentiableAt hx), hharm]
  field_simp
  ring

/-- For a static vacuum end the Ricci tensor of `((1+V)/2)⁴ γ` is `O(|x|⁻⁴)`: the leading
`O(|x|⁻³)` terms cancel. This is where the mass of the conformal metric drops out. -/
theorem ricci_plus_decay (hG : ∀ x, R < ‖x‖ → SmoothMetricAt G x)
    (hv : ∀ x, R < ‖x‖ → ContDiffAt ℝ ∞ v x) (hAF : AsymptoticTo 1 G)
    (hV : DecayO2 2 (fun x => v x - (1 - m / ‖x‖)))
    (hharm : ∀ x, R < ‖x‖ → laplacian univ G v x = 0)
    (hstat : ∀ x, R < ‖x‖ → ∀ i j, ricci univ G i j x = (v x)⁻¹ * hessian univ G v i j x) :
    ∃ C R' : ℝ, ∀ x, R' < ‖x‖ → ∀ i j,
      |ricci univ (confM (fun x => (1 + v x) / 2) G) i j x| ≤ C / ‖x‖ ^ 4 := by
  have hv1 := decay_lapse_sub_one hv hV
  have hlim : Tendsto v decayL (𝓝 1) := by
    simpa using (decay_tendsto_zero hv1.zero).add_const 1
  have hpos : ∀ᶠ x in decayL, 0 < v x := hlim.eventually (lt_mem_nhds one_pos)
  have hp : (fun x => (v x * (1 + v x))⁻¹) =O[decayL] fun x => ‖x‖ ^ (0 : ℤ) :=
    decay_isBigO_of_tendsto ((hlim.mul (hlim.const_add 1)).inv₀ (by norm_num))
  have hq : (fun x => ((1 + v x) ^ 2)⁻¹) =O[decayL] fun x => ‖x‖ ^ (0 : ℤ) :=
    decay_isBigO_of_tendsto (((hlim.const_add 1).pow 2).inv₀ (by norm_num))
  have hGb : ∀ i j, (fun x => G x i j) =O[decayL] fun x => ‖x‖ ^ (0 : ℤ) := fun i j => by
    have := (decay_tendsto_zero (decay_metric hG hAF i j).zero).add_const
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    refine decay_isBigO_of_tendsto (c := 0 + (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ?_
    simpa using this
  have key : ∀ p : Fin 3 × Fin 3,
      (fun x => ricci univ (confM (fun x => (1 + v x) / 2) G) p.1 p.2 x)
        =O[decayL] fun x => ‖x‖ ^ (-4 : ℤ) := by
    rintro ⟨i, j⟩
    have e1 := decay_pow_mul (decay_pow_mul hv1.zero.neg_left hp) (decay_hessian hG hAF hv1 i j)
    have e2 := decay_pow_mul (hq.const_mul_left 6)
      (decay_pow_mul (decay_pd_lapse hv1 i) (decay_pd_lapse hv1 j))
    have e3 := decay_pow_mul (decay_pow_mul (hq.const_mul_left 2) (decay_gradSq hG hAF hv1))
      (hGb i j)
    refine ((e1.add e2).sub e3).congr' ?_ EventuallyEq.rfl
    filter_upwards [decay_eventually_iff.2 ⟨R, hG⟩,
      decay_eventually_nhds (decay_eventually_iff.2 ⟨R, hv⟩), hpos,
      decay_eventually_iff.2 ⟨R, hharm⟩, decay_eventually_iff.2 ⟨R, hstat⟩] with x h1 h2 h3 h4 h5
    exact (decay_ricci_formula h1 h2 h3 h4 i j (h5 i j)).symm
  obtain ⟨C, -, hC⟩ := decay_bound_finite (a := 4) (by norm_num) key
  obtain ⟨R', hR'⟩ := decay_eventually_iff.1 hC
  exact ⟨C, R', fun x hx i j => hR' x hx (i, j)⟩

end StaticUniqueness
