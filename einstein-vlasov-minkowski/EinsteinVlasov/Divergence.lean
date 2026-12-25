import EinsteinVlasov.Kinematics

/-! # The divergence identity `∇^μ T_{μν} = 0` for solutions of the Vlasov equation -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

/-! ### Integration in momentum space -/

private theorem dv_integral_fderiv_eq_zero {u : Space → ℝ} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (v : Space) :
    Integrable (fun p => fderiv ℝ u p v) ∧ ∫ p, fderiv ℝ u p v = 0 := by
  have h1 : Integrable (fun p => fderiv ℝ u p v) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
    · exact hc.fderiv_apply ℝ v
  refine ⟨h1, ?_⟩
  have h2 : Integrable u := hu.continuous.integrable_of_hasCompactSupport hc
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Space))
    (f := fun _ : Space => (1 : ℝ)) (g := u) (v := v) (by simp) (by simpa using h1)
    (by simpa using h2) (fun x _ => by fun_prop)
    (fun x _ => (hu.differentiable one_ne_zero) x)
  simpa using this

private theorem dv_param {F : Spacetime → Space → ℝ} {z : Spacetime} {R : ℝ}
    (hF : ∀ᶠ y in 𝓝 z, ∀ p, ContDiffAt ℝ 1 (fun q : Spacetime × Space => F q.1 q.2) (y, p))
    (hs : ∀ᶠ y in 𝓝 z, ∀ p, F y p ≠ 0 → ‖p‖ ≤ R) (v : Spacetime) :
    Integrable (F z) ∧
    Integrable (fun p => fderiv ℝ (fun y => F y p) z v) ∧
      fderiv ℝ (fun y => ∫ p, F y p) z v = ∫ p, fderiv ℝ (fun y => F y p) z v := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hF.and hs)
  have hF1 : ∀ y ∈ Metric.closedBall z r, ∀ p,
      ContDiffAt ℝ 1 (fun q : Spacetime × Space => F q.1 q.2) (y, p) := fun y hy => (hball hy).1
  have hs1 : ∀ y ∈ Metric.closedBall z r, ∀ p, F y p ≠ 0 → ‖p‖ ≤ R := fun y hy => (hball hy).2
  -- partial derivatives
  set F' : Spacetime → Space → (Spacetime →L[ℝ] ℝ) := fun y p =>
    (fderiv ℝ (fun q : Spacetime × Space => F q.1 q.2) (y, p)).comp
      (ContinuousLinearMap.inl ℝ Spacetime Space) with hF'def
  have hd : ∀ y ∈ Metric.closedBall z r, ∀ p, HasFDerivAt (fun y => F y p) (F' y p) y := by
    intro y hy p
    have h1 := ((hF1 y hy p).differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Spacetime => (y, p)) (ContinuousLinearMap.inl ℝ Spacetime Space) y :=
      hasFDerivAt_prodMk_left y p
    exact h1.comp y h2
  have hcontF : ∀ y ∈ Metric.closedBall z r, Continuous (F y) := by
    intro y hy
    rw [continuous_iff_continuousAt]
    intro p
    exact (hF1 y hy p).continuousAt.comp (f := fun p : Space => (y, p)) (by fun_prop)
  have hcontF' : ContinuousOn (fun q : Spacetime × Space => F' q.1 q.2)
      (Metric.closedBall z r ×ˢ (univ : Set Space)) := by
    rintro ⟨y, p⟩ ⟨hy, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fderiv ℝ (fun q : Spacetime × Space => F q.1 q.2)) (y, p) :=
      (hF1 y hy p).continuousAt_fderiv one_ne_zero
    exact h1.clm_comp continuousAt_const
  have hzmem : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hcomp : HasCompactSupport (F z) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) ?_
    intro p hp
    by_contra h
    exact hp (by simpa using hs1 z hzmem p h)
  have hint : Integrable (F z) := (hcontF z hzmem).integrable_of_hasCompactSupport hcomp
  obtain ⟨C, hC⟩ : ∃ C, ∀ q ∈ Metric.closedBall z r ×ˢ Metric.closedBall (0 : Space) R,
      ‖F' q.1 q.2‖ ≤ C := by
    refine IsCompact.exists_bound_of_continuousOn (f := fun q : Spacetime × Space => F' q.1 q.2) ?_ ?_
    · exact (isCompact_closedBall z r).prod (isCompact_closedBall 0 R)
    · exact hcontF'.mono (prod_mono subset_rfl (subset_univ _))
  have hzero : ∀ y ∈ Metric.ball z r, ∀ p, R < ‖p‖ → F' y p = 0 := by
    intro y hy p hp
    have h1 := hd y (Metric.ball_subset_closedBall hy) p
    have h2 : (fun y => F y p) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with x hx
      by_contra h
      exact absurd (hs1 x (Metric.ball_subset_closedBall hx) p h) (not_le.2 hp)
    exact (h2.hasFDerivAt_iff.1 h1).unique (hasFDerivAt_const _ _)
  have hcontF'z : Continuous (F' z) := by
    rw [← continuousOn_univ]
    exact hcontF'.comp (f := fun p : Space => (z, p)) (by fun_prop) (fun p _ => ⟨hzmem, mem_univ _⟩)
  have hF'supp : HasCompactSupport (F' z) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) ?_
    intro p hp
    exact hzero z (Metric.mem_ball_self hr) p (by simpa using hp)
  have hF'int : Integrable (F' z) := hcontF'z.integrable_of_hasCompactSupport hF'supp
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := (volume : Measure Space))
    (F := F) (F' := F') (x₀ := z) (s := Metric.ball z r)
    (bound := (Metric.closedBall (0 : Space) R).indicator fun _ => C)
    (Metric.ball_mem_nhds z hr)
    (by
      filter_upwards [Metric.closedBall_mem_nhds z hr] with y hy
      exact (hcontF y hy).aestronglyMeasurable)
    hint hcontF'z.aestronglyMeasurable
    (by
      refine Eventually.of_forall fun p y hy => ?_
      by_cases hp : p ∈ Metric.closedBall (0 : Space) R
      · rw [indicator_of_mem hp]
        exact hC (y, p) ⟨Metric.ball_subset_closedBall hy, hp⟩
      · rw [indicator_of_notMem hp, hzero y hy p (by simpa using hp), norm_zero])
    (by
      refine (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 ?_
      exact integrableOn_const (isCompact_closedBall (0 : Space) R).measure_lt_top.ne)
    (Eventually.of_forall fun p y hy => hd y (Metric.ball_subset_closedBall hy) p)
  have he : ∀ p, fderiv ℝ (fun y => F y p) z v = F' z p v := fun p => by
    rw [(hd z hzmem p).fderiv]
  refine ⟨hint, ?_, ?_⟩
  · simp_rw [he]
    exact hF'int.apply_continuousLinearMap v
  · simp_rw [he]
    rw [key.fderiv, ContinuousLinearMap.integral_apply hF'int]

private theorem dv_hasFDerivAt_det {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix ι ι ℝ} {M' : ι → ι → (E →L[ℝ] ℝ)} {x : E}
    (h : ∀ i j, HasFDerivAt (fun y => M y i j) (M' i j) x) (hu : IsUnit (M x).det) :
    HasFDerivAt (fun y => (M y).det)
      (∑ i, ∑ j, ((M x).det * (M x)⁻¹ j i) • M' i j) x := by
  let D : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
    { (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
      cont := by
        change Continuous fun A : Matrix ι ι ℝ => A.det
        exact Continuous.matrix_det continuous_id }
  have h1 : HasFDerivAt (fun y i => M y i)
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => M' i j) x := by
    rw [hasFDerivAt_pi]
    intro i
    rw [hasFDerivAt_pi]
    intro j
    exact h i j
  have h2 := (D.hasFDerivAt (fun i => M x i)).comp x h1
  refine (h2.congr_fderiv ?_)
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : D (Function.update (fun i => M x i) i (fun j => M' i j v))
      = ((M x).updateRow i (fun j => M' i j v)).det := rfl
  have h4 : (M x).adjugate = (M x).det • (M x)⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  refine h3.trans ?_
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec,
    dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h5 : (M x).transpose.adjugate i j = (M x).adjugate j i := by
    rw [← Matrix.adjugate_transpose]; rfl
  have h6 : (M x).adjugate j i = (M x).det * (M x)⁻¹ j i := by rw [h4]; rfl
  exact congrArg (· * M' i j v) (h5.trans h6)

section alg

variable {G H : Fin 4 → Fin 4 → ℝ} {D : Fin 4 → Fin 4 → Fin 4 → ℝ} {C : Fin 4 → Fin 4 → Fin 4 → ℝ}

private theorem dv_lower (hHG : ∀ ν κ, ∑ n, H n ν * G n κ = if ν = κ then 1 else 0)
    (hC : ∀ n α β, C n α β = (1 / 2) * ∑ ν, H n ν * (D α β ν + D β α ν - D ν α β))
    (α β κ : Fin 4) :
    ∑ n, C n α β * G n κ = (1 / 2) * (D α β κ + D β α κ - D κ α β) := by
  simp only [hC, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key : ∀ ν, ∑ n, 1 / 2 * (H n ν * (D α β ν + D β α ν - D ν α β)) * G n κ
      = (1 / 2 * (D α β ν + D β α ν - D ν α β)) * if ν = κ then 1 else 0 := by
    intro ν
    rw [← hHG ν κ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp only [key]
  simp

private theorem dv_lower_P (hHG : ∀ ν κ, ∑ n, H n ν * G n κ = if ν = κ then 1 else 0)
    (hC : ∀ n α β, C n α β = (1 / 2) * ∑ ν, H n ν * (D α β ν + D β α ν - D ν α β))
    (hG : ∀ α β, G α β = G β α)
    {P Pl : Fin 4 → ℝ} (hPl : ∀ l, Pl l = ∑ α, P α * G α l) (α β : Fin 4) :
    ∑ n, C n α β * Pl n = ∑ κ, P κ * ((1 / 2) * (D α β κ + D β α κ - D κ α β)) := by
  simp only [hPl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← dv_lower hHG hC α β κ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [hG κ n]; ring

/-- `P^μ Γ^n_{μν} P_n = ½ ∂_ν g(P,P)` -/
private theorem dv_alg3 (hHG : ∀ ν κ, ∑ n, H n ν * G n κ = if ν = κ then 1 else 0)
    (hC : ∀ n α β, C n α β = (1 / 2) * ∑ ν, H n ν * (D α β ν + D β α ν - D ν α β))
    (hG : ∀ α β, G α β = G β α) (hD : ∀ μ α β, D μ α β = D μ β α)
    {P Pl : Fin 4 → ℝ} (hPl : ∀ l, Pl l = ∑ α, P α * G α l) (ν : Fin 4) :
    ∑ μ, P μ * ∑ n, C n μ ν * Pl n = (1 / 2) * ∑ α, ∑ β, D ν α β * P α * P β := by
  simp only [dv_lower_P hHG hC hG hPl]
  simp only [fun κ μ => hD κ μ ν, Fin.sum_univ_four]
  ring

/-- `H^{μl} P_l = P^μ`. -/
private theorem dv_alg2 (hHG' : ∀ μ α, ∑ l, H μ l * G α l = if μ = α then 1 else 0)
    {P Pl : Fin 4 → ℝ} (hPl : ∀ l, Pl l = ∑ α, P α * G α l) (μ : Fin 4) :
    ∑ l, H μ l * Pl l = P μ := by
  simp only [hPl, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ α, ∑ l, H μ l * (P α * G α l) = P α * if μ = α then 1 else 0 := by
    intro α
    rw [← hHG' μ α, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp [this]

private theorem dv_alg1 (hHG : ∀ ν κ, ∑ n, H n ν * G n κ = if ν = κ then 1 else 0)
    (hHG' : ∀ μ α, ∑ l, H μ l * G α l = if μ = α then 1 else 0)
    (hC : ∀ n α β, C n α β = (1 / 2) * ∑ ν, H n ν * (D α β ν + D β α ν - D ν α β))
    (hG : ∀ α β, G α β = G β α) (hH : ∀ α β, H α β = H β α) (hD : ∀ μ α β, D μ α β = D μ β α)
    {P Pl Ex : Fin 4 → ℝ} (hPl : ∀ l, Pl l = ∑ α, P α * G α l) :
    ∑ μ, ∑ l, H μ l * ((∑ α, P α * D μ α l + Ex μ * G 0 l) - ∑ n, C n μ l * Pl n)
      = Ex 0 + (1 / 2) * ∑ μ, ∑ l, H μ l * ∑ α, P α * D α μ l := by
  simp only [dv_lower_P hHG hC hG hPl]
  have h1 : ∑ μ, ∑ l, H μ l * (Ex μ * G 0 l) = Ex 0 := by
    have : ∀ μ, ∑ l, H μ l * (Ex μ * G 0 l) = Ex μ * if μ = 0 then 1 else 0 := by
      intro μ
      rw [← hHG' μ 0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    simp [this]
  have h2 : ∑ μ, ∑ l, H μ l * ∑ α, P α * D μ α l = ∑ μ, ∑ l, H μ l * ∑ α, P α * D l μ α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hH l μ]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hD l α μ]
  have h3 : ∀ μ l, H μ l * ((∑ α, P α * D μ α l + Ex μ * G 0 l)
        - ∑ κ, P κ * ((1 / 2) * (D μ l κ + D l μ κ - D κ μ l)))
      = H μ l * (Ex μ * G 0 l) + (1 / 2) * (H μ l * ∑ α, P α * D μ α l)
        - (1 / 2) * (H μ l * ∑ α, P α * D l μ α) + (1 / 2) * (H μ l * ∑ α, P α * D α μ l) := by
    intro μ l
    simp only [fun α => hD μ l α, Fin.sum_univ_four]
    ring
  simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-- trace of the Christoffel symbols -/
private theorem dv_trace
    (hC : ∀ n α β, C n α β = (1 / 2) * ∑ ν, H n ν * (D α β ν + D β α ν - D ν α β))
    (hH : ∀ α β, H α β = H β α) (α : Fin 4) :
    ∑ μ, C μ α μ = (1 / 2) * ∑ μ, ∑ l, H μ l * D α μ l := by
  simp only [hC, ← Finset.mul_sum]
  congr 1
  have h1 : ∑ μ, ∑ l, H μ l * D μ α l = ∑ μ, ∑ l, H μ l * D l α μ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun l _ => by rw [hH l μ]
  simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1]
  ring

/-- the momentum divergence of the acceleration -/
private theorem dv_alg4 (hHG : ∀ ν κ, ∑ n, H n ν * G n κ = if ν = κ then 1 else 0)
    (hC : ∀ n α β, C n α β = (1 / 2) * ∑ ν, H n ν * (D α β ν + D β α ν - D ν α β))
    (hG : ∀ α β, G α β = G β α) (hH : ∀ α β, H α β = H β α) (hD : ∀ μ α β, D μ α β = D μ β α)
    {P Pl : Fin 4 → ℝ} (hPl : ∀ l, Pl l = ∑ α, P α * G α l) {Ep : Fin 3 → ℝ}
    (hEp : ∀ i, Ep i * Pl 0 = -Pl i.succ) :
    (∑ i : Fin 3, -∑ α, ∑ β, C i.succ α β *
        ((if α = 0 then Ep i else if α = i.succ then 1 else 0) * P β
          + P α * (if β = 0 then Ep i else if β = i.succ then 1 else 0))) * Pl 0
      = -(Pl 0 * ∑ μ, ∑ l, H μ l * ∑ α, P α * D α μ l) + ∑ α, ∑ β, D 0 α β * P α * P β := by
  have hCs : ∀ n α β, C n α β = C n β α := by
    intro n α β
    rw [hC, hC]
    congr 1
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [hD ν α β]
    ring
  have h1 : ∀ i : Fin 3, ∑ α, ∑ β, C i.succ α β *
        ((if α = 0 then Ep i else if α = i.succ then 1 else 0) * P β
          + P α * (if β = 0 then Ep i else if β = i.succ then 1 else 0))
      = 2 * (Ep i * ∑ α, P α * C i.succ α 0 + ∑ α, P α * C i.succ α i.succ) := by
    intro i
    simp only [mul_add, Finset.sum_add_distrib]
    have e1 : ∀ x : ℝ, ∀ α : Fin 4, (if α = 0 then Ep i else if α = i.succ then 1 else 0)
        = Ep i * (if α = 0 then 1 else 0) + (if α = i.succ then 1 else 0) := by
      intro _ α
      by_cases h : α = 0
      · subst h; simp [(Fin.succ_ne_zero i).symm]
      · simp [h]
    have e2 : ∑ α, ∑ β, C i.succ α β *
        ((if α = 0 then Ep i else if α = i.succ then 1 else 0) * P β)
        = ∑ α, ∑ β, C i.succ α β *
        (P α * (if β = 0 then Ep i else if β = i.succ then 1 else 0)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hCs i.succ β α]; ring
    have e3 : ∑ α, ∑ β, C i.succ α β *
        (P α * (if β = 0 then Ep i else if β = i.succ then 1 else 0))
        = Ep i * ∑ α, P α * C i.succ α 0 + ∑ α, P α * C i.succ α i.succ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [e1 0, mul_add, Finset.sum_add_distrib]
      simp
      ring
    rw [e2, e3]; ring
  simp only [h1]
  have h2 : ∑ n, (∑ α, P α * C n α 0) * Pl n = (1 / 2) * ∑ α, ∑ β, D 0 α β * P α * P β := by
    rw [← dv_alg3 hHG hC hG hD hPl 0]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have h3 : ∑ n, ∑ α, P α * C n α n = (1 / 2) * ∑ μ, ∑ l, H μ l * ∑ α, P α * D α μ l := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, dv_trace hC hH]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun α _ => by ring
  rw [Fin.sum_univ_succ] at h2 h3
  have h4 : ∀ i : Fin 3, -(2 * (Ep i * ∑ α, P α * C i.succ α 0 + ∑ α, P α * C i.succ α i.succ))
      * Pl 0 = 2 * ((∑ α, P α * C i.succ α 0) * Pl i.succ)
        - 2 * Pl 0 * ∑ α, P α * C i.succ α i.succ := by
    intro i
    linear_combination (-2 * ∑ α, P α * C i.succ α 0) * hEp i
  rw [Finset.sum_mul]
  simp only [h4, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linear_combination 2 * h2 - 2 * Pl 0 * h3

end alg

/-! ### The metric and the momentum along phase space -/

private theorem dv_sum_comp (v : Spacetime) : ∑ μ, comp v μ • stBasis μ = v := by
  rw [Fin.sum_univ_succ]
  refine Prod.ext ?_ ?_
  · simp [comp, stBasis, Prod.fst_sum]
  · simp only [comp, stBasis, Prod.snd_add, Prod.snd_sum, Prod.smul_mk, Fin.cons_zero, Fin.cons_succ,
      smul_zero, zero_add]
    ext i
    simp [spaceBasis, Finset.sum_apply, Pi.single_apply]

private theorem dv_expand1 (L : Spacetime →L[ℝ] ℝ) (v : Spacetime) :
    L v = ∑ α, comp v α * L (stBasis α) := by
  conv_lhs => rw [← dv_sum_comp v]
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]

private theorem dv_expandL (B : Bil Spacetime) (v e : Spacetime) :
    B v e = ∑ α, comp v α * B (stBasis α) e := by
  conv_lhs => rw [← dv_sum_comp v]
  rw [map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun α _ => by rw [map_smul, _root_.smul_apply, smul_eq_mul]

private theorem dv_expandD (T : Spacetime →L[ℝ] Bil Spacetime) (v u w : Spacetime) :
    T v u w = ∑ α, comp v α * T (stBasis α) u w := by
  conv_lhs => rw [← dv_sum_comp v]
  rw [map_sum, _root_.sum_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun α _ => by
    rw [map_smul, _root_.smul_apply, _root_.smul_apply, smul_eq_mul]

variable {m : ℝ} {g : Spacetime → Bil Spacetime} {f : Spacetime → Space → ℝ} {z : Spacetime}

private def dvP (m : ℝ) (g : Spacetime → Bil Spacetime) (e : Spacetime) (q : Spacetime × Space) : ℝ :=
  g q.1 (mom m g q.1 q.2) e

private def dvVol (g : Spacetime → Bil Spacetime) (y : Spacetime) : ℝ :=
  √|(Coord.gDown stBasis g y).det|

private def dvW (m : ℝ) (g : Spacetime → Bil Spacetime) (q : Spacetime × Space) : ℝ :=
  dvVol g q.1 / (-(dvP m g dt q))

private def dvA (m : ℝ) (g : Spacetime → Bil Spacetime) (i : Fin 3) (q : Spacetime × Space) : ℝ :=
  (accel g q.1 (mom m g q.1 q.2)).2 i

private theorem dv_pd (hg : DifferentiableAt ℝ g z) (μ α β : Fin 4) :
    Coord.pd stBasis μ (fun y => Coord.gDown stBasis g y α β) z
      = fderiv ℝ g z (stBasis μ) (stBasis α) (stBasis β) := by
  have h1 : HasFDerivAt (fun y => Coord.gDown stBasis g y α β)
      (((ContinuousLinearMap.apply ℝ ℝ (stBasis β)).comp
        (ContinuousLinearMap.apply ℝ (Spacetime →L[ℝ] ℝ) (stBasis α))).comp (fderiv ℝ g z)) z :=
    ((ContinuousLinearMap.apply ℝ ℝ (stBasis β)).comp
        (ContinuousLinearMap.apply ℝ (Spacetime →L[ℝ] ℝ) (stBasis α))).hasFDerivAt.comp z
        hg.hasFDerivAt
  rw [Coord.pd, h1.fderiv]
  rfl

private theorem dv_fderiv_symm (hsymm : ∀ᶠ y in 𝓝 z, ∀ u v, g y u v = g y v u)
    (hg : DifferentiableAt ℝ g z) (w u v : Spacetime) :
    fderiv ℝ g z w u v = fderiv ℝ g z w v u := by
  have h : ∀ a b : Spacetime, HasFDerivAt (fun y => g y a b)
      (((ContinuousLinearMap.apply ℝ ℝ b).comp
        (ContinuousLinearMap.apply ℝ (Spacetime →L[ℝ] ℝ) a)).comp (fderiv ℝ g z)) z := fun a b =>
    ((ContinuousLinearMap.apply ℝ ℝ b).comp
        (ContinuousLinearMap.apply ℝ (Spacetime →L[ℝ] ℝ) a)).hasFDerivAt.comp z
        hg.hasFDerivAt
  have h2 : (fun y => g y u v) =ᶠ[𝓝 z] fun y => g y v u := by
    filter_upwards [hsymm] with y hy using hy u v
  have h3 := (h u v).unique (h2.hasFDerivAt_iff.2 (h v u))
  exact congrArg (fun L => L w) h3

/-- derivative of the volume density -/
private theorem dv_hasFDerivAt_vol (hnear : ‖g z - eta‖ ≤ 1 / 100) (hg : DifferentiableAt ℝ g z) :
    ∃ L : Spacetime →L[ℝ] ℝ, HasFDerivAt (dvVol g) L z ∧
      ∀ v, L v = dvVol g z * ((1 / 2) * ∑ i, ∑ j, Coord.gUp stBasis g z j i *
        fderiv ℝ g z v (stBasis i) (stBasis j)) := by
  have hu := isUnit_det_gDown hnear
  have h1 := dv_hasFDerivAt_det (M := fun y => Coord.gDown stBasis g y)
    (M' := fun i j => ((ContinuousLinearMap.apply ℝ ℝ (stBasis j)).comp
        (ContinuousLinearMap.apply ℝ (Spacetime →L[ℝ] ℝ) (stBasis i))).comp (fderiv ℝ g z))
    (x := z) (fun i j => ((ContinuousLinearMap.apply ℝ ℝ (stBasis j)).comp
        (ContinuousLinearMap.apply ℝ (Spacetime →L[ℝ] ℝ) (stBasis i))).hasFDerivAt.comp z
        hg.hasFDerivAt) hu
  have hne : (Coord.gDown stBasis g z).det ≠ 0 := hu.ne_zero
  have ha := h1.abs hne
  have h2 := ha.sqrt (abs_ne_zero.2 hne)
  refine ⟨_, h2, fun v => ?_⟩
  have hpos : 0 < √|(Coord.gDown stBasis g z).det| := Real.sqrt_pos.2 (abs_pos.2 hne)
  have hsq : √|(Coord.gDown stBasis g z).det| * √|(Coord.gDown stBasis g z).det|
      = |(Coord.gDown stBasis g z).det| := Real.mul_self_sqrt (abs_nonneg _)
  have h3 : ∑ i, ∑ j, ((Coord.gDown stBasis g z).det * (Coord.gDown stBasis g z)⁻¹ j i) *
        fderiv ℝ g z v (stBasis i) (stBasis j)
      = (Coord.gDown stBasis g z).det * ∑ i, ∑ j, Coord.gUp stBasis g z j i *
        fderiv ℝ g z v (stBasis i) (stBasis j) := by
    simp only [Finset.mul_sum, mul_assoc]
    rfl
  simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, h3, dvVol]
  have e : (SignType.sign (Coord.gDown stBasis g z).det : ℝ) * (Coord.gDown stBasis g z).det
      = √|(Coord.gDown stBasis g z).det| * √|(Coord.gDown stBasis g z).det| := by
    rw [sign_mul_self, hsq]
  rw [← mul_assoc (SignType.sign _ : ℝ), e]
  field_simp

private theorem dv_contDiffAt_vol (hnear : ‖g z - eta‖ ≤ 1 / 100) (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (dvVol g) z := by
  have hne : (Coord.gDown stBasis g z).det ≠ 0 := (isUnit_det_gDown hnear).ne_zero
  have hg1 : ContDiffAt ℝ 1 g z := hg.of_le (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun y => (Coord.gDown stBasis g y).det) z := by
    simp only [Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
    exact (hg1.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact (h1.abs hne).sqrt (abs_ne_zero.2 hne)

section point

variable {p : Space}

private theorem dv_contDiffAt_mom (hm : 0 < m) (hnear : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (fun q : Spacetime × Space => mom m g q.1 q.2) (z, p) :=
  ((contDiffAt_energy hm.le hnear hg p (Or.inl hm)).of_le (by norm_num)).prodMk contDiffAt_snd

private theorem dv_contDiffAt_P (hm : 0 < m) (hnear : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (e : Spacetime) :
    ContDiffAt ℝ 1 (dvP m g e) (z, p) := by
  have hg1 : ContDiffAt ℝ 1 (fun q : Spacetime × Space => g q.1) (z, p) :=
    ContDiffAt.comp (z, p) (g := g) (hg.of_le (by norm_num)) contDiffAt_fst
  exact (hg1.clm_apply (dv_contDiffAt_mom hm hnear hg)).clm_apply contDiffAt_const

private theorem dv_P_dt_neg (hm : 0 < m) (hsymm : ∀ u v, g z u v = g z v u)
    (hnear : ‖g z - eta‖ ≤ 1 / 100) : dvP m g dt (z, p) < 0 := by
  obtain ⟨h1, h2⟩ := mom_spec hm.le hsymm hnear p (Or.inl hm)
  have := le_neg_dt_of_causal hnear (v := mom m g z p) (by rw [h1]; nlinarith) h2.le
  change g z (mom m g z p) dt < 0
  linarith

private theorem dv_contDiffAt_W (hm : 0 < m) (hsymm : ∀ u v, g z u v = g z v u)
    (hnear : ‖g z - eta‖ ≤ 1 / 100) (hg : ContDiffAt ℝ 2 g z) :
    ContDiffAt ℝ 1 (dvW m g) (z, p) := by
  have h1 : ContDiffAt ℝ 1 (fun q : Spacetime × Space => dvVol g q.1) (z, p) :=
    ContDiffAt.comp (z, p) (g := dvVol g) (dv_contDiffAt_vol hnear hg) contDiffAt_fst
  exact h1.div (dv_contDiffAt_P hm hnear hg dt).neg
    (neg_ne_zero.2 (dv_P_dt_neg hm hsymm hnear).ne)

private theorem dv_contDiffAt_A (hm : 0 < m) (hnear : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (i : Fin 3) :
    ContDiffAt ℝ 1 (dvA m g i) (z, p) := by
  have h1 : ContDiffAt ℝ 1 (fun q : Spacetime × Space => accel g q.1 (mom m g q.1 q.2)) (z, p) :=
    ContDiffAt.comp (z, p) (g := fun y : Spacetime × Spacetime => accel g y.1 y.2)
      (f := fun q : Spacetime × Space => (q.1, mom m g q.1 q.2))
      (contDiffAt_accel hnear hg _) (contDiffAt_fst.prodMk (dv_contDiffAt_mom hm hnear hg))
  have h2 : ContDiffAt ℝ 1 (fun q : Spacetime × Space => (accel g q.1 (mom m g q.1 q.2)).2) (z, p) :=
    ContDiffAt.comp (z, p) (g := fun v : Spacetime => v.2) contDiffAt_snd h1
  exact ContDiffAt.comp (z, p) (g := fun v : Space => v i) (contDiffAt_piLp_apply 2) h2

end point

section point2

variable {p : Space}

/-- the joint derivative of the energy on phase space -/
private def dvE (m : ℝ) (g : Spacetime → Bil Spacetime) (z : Spacetime) (p : Space) :
    Spacetime × Space →L[ℝ] ℝ :=
  fderiv ℝ (fun q : Spacetime × Space => energy m g q.1 q.2) (z, p)

private theorem dv_hasFDerivAt_E (hm : 0 < m) (hnear : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (fun q : Spacetime × Space => energy m g q.1 q.2) (dvE m g z p) (z, p) :=
  ((contDiffAt_energy hm.le hnear hg p (Or.inl hm)).differentiableAt (by norm_num)).hasFDerivAt

private theorem dv_hasFDerivAt_mom (hm : 0 < m) (hnear : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (fun q : Spacetime × Space => mom m g q.1 q.2)
      ((dvE m g z p).prod (ContinuousLinearMap.snd ℝ Spacetime Space)) (z, p) :=
  (dv_hasFDerivAt_E hm hnear hg).prodMk hasFDerivAt_snd

private theorem dv_hasFDerivAt_g (hg : ContDiffAt ℝ 2 g z) :
    HasFDerivAt (fun q : Spacetime × Space => g q.1)
      ((fderiv ℝ g z).comp (ContinuousLinearMap.fst ℝ Spacetime Space)) (z, p) :=
  HasFDerivAt.comp (z, p) (g := g) ((hg.differentiableAt (by norm_num)).hasFDerivAt) hasFDerivAt_fst

private theorem dv_fderiv_P (hm : 0 < m) (hnear : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (e : Spacetime) (y' : Spacetime) (p' : Space) :
    fderiv ℝ (dvP m g e) (z, p) (y', p') = fderiv ℝ g z y' (mom m g z p) e
      + g z (dvE m g z p (y', p'), p') e := by
  have h := ((dv_hasFDerivAt_g (p := p) hg).clm_apply
    (dv_hasFDerivAt_mom (p := p) hm hnear hg)).clm_apply (hasFDerivAt_const e (z, p))
  have h' : HasFDerivAt (dvP m g e) _ (z, p) := h
  rw [h'.fderiv]
  simp [add_comm]

private theorem dv_shell (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (y' : Spacetime) (p' : Space) :
    fderiv ℝ g z y' (mom m g z p) (mom m g z p)
      + 2 * g z (dvE m g z p (y', p'), p') (mom m g z p) = 0 := by
  have h := ((dv_hasFDerivAt_g (p := p) hg).clm_apply
    (dv_hasFDerivAt_mom (p := p) hm (hnear z hz.le) hg)).clm_apply
    (dv_hasFDerivAt_mom (p := p) hm (hnear z hz.le) hg)
  have h2 : (fun q : Spacetime × Space => g q.1 (mom m g q.1 q.2) (mom m g q.1 q.2))
      =ᶠ[𝓝 (z, p)] fun _ => -m ^ 2 := by
    have : ∀ᶠ q : Spacetime × Space in 𝓝 (z, p), 0 < q.1.1 :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hz
    filter_upwards [this] with q hq
    exact (mom_spec hm.le (hsymm _ hq.le) (hnear _ hq.le) q.2 (Or.inl hm)).1
  have h3 := (h2.hasFDerivAt_iff.1 h).unique (hasFDerivAt_const _ _)
  have h4 := congrArg (fun L => L (y', p')) h3
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.zero_apply] at h4
  rw [hsymm z hz.le (mom m g z p)] at h4
  linarith

private theorem dv_E_t (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (y' : Spacetime) :
    dvE m g z p (y', 0) * dvP m g dt (z, p)
      = -(1 / 2) * fderiv ℝ g z y' (mom m g z p) (mom m g z p) := by
  have h := dv_shell (p := p) hm hz hsymm hnear hg y' 0
  have e : ((dvE m g z p (y', 0), 0) : Spacetime) = dvE m g z p (y', 0) • dt := by
    simp [dt]
  rw [e, map_smul, _root_.smul_apply, smul_eq_mul, hsymm z hz.le dt] at h
  change _ * g z (mom m g z p) dt = _
  linarith

private theorem dv_E_p (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (i : Fin 3) :
    dvE m g z p (0, spaceBasis i) * dvP m g dt (z, p) = -dvP m g (stBasis i.succ) (z, p) := by
  have h := dv_shell (p := p) hm hz hsymm hnear hg 0 (spaceBasis i)
  have e : ((dvE m g z p (0, spaceBasis i), spaceBasis i) : Spacetime)
      = dvE m g z p (0, spaceBasis i) • dt + stBasis i.succ := by
    simp [dt, stBasis]
  rw [e, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    hsymm z hz.le dt, hsymm z hz.le (stBasis _), map_zero] at h
  change _ * g z (mom m g z p) dt = -(g z (mom m g z p) (stBasis i.succ))
  simp only [_root_.zero_apply] at h
  linarith

private theorem dv_E_char (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) :
    dvE m g z p (mom m g z p, (accel g z (mom m g z p)).2) = (accel g z (mom m g z p)).1 := by
  have h := dv_shell (p := p) hm hz hsymm hnear hg (mom m g z p) (accel g z (mom m g z p)).2
  have h1 := accel_spec (hsymm z hz.le) (hnear z hz.le) (hg.differentiableAt (by norm_num))
    (mom m g z p) (mom m g z p)
  set c := dvE m g z p (mom m g z p, (accel g z (mom m g z p)).2) with hc
  have e : ((c, (accel g z (mom m g z p)).2) : Spacetime)
      = (c - (accel g z (mom m g z p)).1) • dt + accel g z (mom m g z p) := by
    refine Prod.ext ?_ ?_ <;> simp [dt]
  rw [e, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1,
    hsymm z hz.le dt] at h
  have h2 := dv_P_dt_neg (p := p) hm (hsymm z hz.le) (hnear z hz.le)
  change g z (mom m g z p) dt < 0 at h2
  have h3 : (c - (accel g z (mom m g z p)).1) * g z (mom m g z p) dt = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · exact absurd h4 h2.ne

/-- `S(P_e) = ½ ∂_e g(P,P)` along the geodesic spray. -/
private theorem dv_S_P (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (e : Spacetime) :
    fderiv ℝ (dvP m g e) (z, p) (mom m g z p, (accel g z (mom m g z p)).2)
      = (1 / 2) * fderiv ℝ g z e (mom m g z p) (mom m g z p) := by
  rw [dv_fderiv_P hm (hnear z hz.le) hg, dv_E_char hm hz hsymm hnear hg]
  have h1 := accel_spec (hsymm z hz.le) (hnear z hz.le) (hg.differentiableAt (by norm_num))
    (mom m g z p) e
  change _ + g z (accel g z (mom m g z p)) e = _
  linarith

private theorem dv_S_W (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) :
    fderiv ℝ (dvW m g) (z, p) (mom m g z p, (accel g z (mom m g z p)).2) * dvP m g dt (z, p)
      = dvW m g (z, p) * ((1 / 2) * (∑ i, ∑ j, Coord.gUp stBasis g z j i *
        fderiv ℝ g z (mom m g z p) (stBasis i) (stBasis j)) * dvP m g dt (z, p)
        - (1 / 2) * fderiv ℝ g z dt (mom m g z p) (mom m g z p)) := by
  obtain ⟨L, hL, hL'⟩ := dv_hasFDerivAt_vol (hnear z hz.le) (hg.differentiableAt (by norm_num))
  have h1 : HasFDerivAt (fun q : Spacetime × Space => dvVol g q.1)
      (L.comp (ContinuousLinearMap.fst ℝ Spacetime Space)) (z, p) :=
    HasFDerivAt.comp (z, p) (g := dvVol g) hL hasFDerivAt_fst
  have h2 : HasFDerivAt (dvP m g dt) (fderiv ℝ (dvP m g dt) (z, p)) (z, p) :=
    ((dv_contDiffAt_P hm (hnear z hz.le) hg dt).differentiableAt one_ne_zero).hasFDerivAt
  have hne := (dv_P_dt_neg (p := p) hm (hsymm z hz.le) (hnear z hz.le)).ne
  have h3 : (fun q => dvW m g q * -(dvP m g dt q)) =ᶠ[𝓝 (z, p)] fun q => dvVol g q.1 := by
    filter_upwards [h2.continuousAt.eventually_ne hne] with q hq
    exact div_mul_cancel₀ _ (neg_ne_zero.2 hq)
  have h4 : HasFDerivAt (dvW m g) (fderiv ℝ (dvW m g) (z, p)) (z, p) :=
    ((dv_contDiffAt_W hm (hsymm z hz.le) (hnear z hz.le) hg).differentiableAt
      one_ne_zero).hasFDerivAt
  have h5 := (h3.hasFDerivAt_iff.1 (h4.mul h2.neg)).unique h1
  have h6 := congrArg (fun L => L (mom m g z p, (accel g z (mom m g z p)).2)) h5
  have h7 := h3.self_of_nhds
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', hL',
    dv_S_P hm hz hsymm hnear hg] at h6
  change dvW m g (z, p) * -(dvP m g dt (z, p)) = dvVol g z at h7
  rw [← h7] at h6
  linarith

private theorem dv_accel_snd (v : Spacetime) (i : Fin 3) :
    (accel g z v).2 i = -∑ α, ∑ β, Coord.christoffel stBasis g i.succ α β z * comp v α * comp v β := by
  have h : ∀ c : Fin 4 → ℝ, (∑ μ, c μ • stBasis μ).2 i = c i.succ := by
    intro c
    rw [Fin.sum_univ_succ]
    simp [stBasis, spaceBasis, Prod.snd_sum, Pi.single_apply]
  exact h _

private theorem dv_fderiv_A (hm : 0 < m) (hnear : ‖g z - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z) (i : Fin 3) :
    fderiv ℝ (dvA m g i) (z, p) (0, spaceBasis i)
      = -∑ α, ∑ β, Coord.christoffel stBasis g i.succ α β z *
        ((if α = 0 then dvE m g z p (0, spaceBasis i) else if α = i.succ then 1 else 0)
            * comp (mom m g z p) β
          + comp (mom m g z p) α *
            (if β = 0 then dvE m g z p (0, spaceBasis i) else if β = i.succ then 1 else 0)) := by
  have hr : HasFDerivAt (fun q : Space => (z, q)) (ContinuousLinearMap.inr ℝ Spacetime Space) p :=
    hasFDerivAt_prodMk_right z p
  have h1 : HasFDerivAt (fun q : Space => dvA m g i (z, q))
      ((fderiv ℝ (dvA m g i) (z, p)).comp (ContinuousLinearMap.inr ℝ Spacetime Space)) p :=
    HasFDerivAt.comp p (g := dvA m g i) (f := fun q : Space => (z, q))
      ((dv_contDiffAt_A hm hnear hg i).differentiableAt one_ne_zero).hasFDerivAt hr
  have hE : HasFDerivAt (fun q : Space => energy m g z q)
      ((dvE m g z p).comp (ContinuousLinearMap.inr ℝ Spacetime Space)) p :=
    HasFDerivAt.comp p (g := fun q : Spacetime × Space => energy m g q.1 q.2)
      (f := fun q : Space => (z, q)) (dv_hasFDerivAt_E hm hnear hg) hr
  have hc : ∀ α : Fin 4, ∃ c : Space →L[ℝ] ℝ, HasFDerivAt (fun q => comp (mom m g z q) α) c p ∧
      c (spaceBasis i) =
        if α = 0 then dvE m g z p (0, spaceBasis i) else if α = i.succ then 1 else 0 := by
    intro α
    refine Fin.cases ?_ (fun j => ?_) α
    · exact ⟨_, hE, by simp⟩
    · refine ⟨EuclideanSpace.proj j, (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt, ?_⟩
      simp [spaceBasis]
  choose c hc1 hc2 using hc
  have this : (fun q : Space => dvA m g i (z, q)) = fun q => -∑ α, ∑ β,
      Coord.christoffel stBasis g i.succ α β z *
        (comp (mom m g z q) α * comp (mom m g z q) β) := by
    funext q
    refine (dv_accel_snd _ i).trans ?_
    simp only [mul_assoc]
  have h2 := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun α _ =>
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun β _ =>
      ((hc1 α).mul (hc1 β)).const_mul (Coord.christoffel stBasis g i.succ α β z)).neg
  rw [this] at h1
  have h3 := congrArg (fun L => L (spaceBasis i)) (h1.unique h2)
  simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hc2] at h3
  rw [h3]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  ring

end point2

section identity

variable {p : Space}

private def dvPsi (m : ℝ) (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (ν : Fin 4)
    (q : Spacetime × Space) : ℝ :=
  f q.1 q.2 * dvP m g (stBasis ν) q * dvW m g q

private def dvK (m : ℝ) (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (l ν : Fin 4)
    (q : Spacetime × Space) : ℝ :=
  f q.1 q.2 * dvP m g (stBasis l) q * dvP m g (stBasis ν) q * dvW m g q

private theorem dv_K_eq (l ν : Fin 4) :
    dvK m g f l ν = fun q => dvP m g (stBasis l) q * dvPsi m g f ν q := by
  funext q
  simp only [dvK, dvPsi]
  ring

private theorem dv_contDiffAt_Psi (hm : 0 < m) (hsymm : ∀ u v, g z u v = g z v u)
    (hnear : ‖g z - eta‖ ≤ 1 / 100) (hg : ContDiffAt ℝ 2 g z)
    (hf : ContDiffAt ℝ 1 (fun q : Spacetime × Space => f q.1 q.2) (z, p)) (ν : Fin 4) :
    ContDiffAt ℝ 1 (dvPsi m g f ν) (z, p) :=
  (hf.mul (dv_contDiffAt_P hm hnear hg _)).mul (dv_contDiffAt_W hm hsymm hnear hg)

private theorem dv_contDiffAt_K (hm : 0 < m) (hsymm : ∀ u v, g z u v = g z v u)
    (hnear : ‖g z - eta‖ ≤ 1 / 100) (hg : ContDiffAt ℝ 2 g z)
    (hf : ContDiffAt ℝ 1 (fun q : Spacetime × Space => f q.1 q.2) (z, p)) (l ν : Fin 4) :
    ContDiffAt ℝ 1 (dvK m g f l ν) (z, p) := by
  rw [dv_K_eq]
  exact (dv_contDiffAt_P hm hnear hg _).mul (dv_contDiffAt_Psi hm hsymm hnear hg hf ν)

/-- `S ψ = ½ f W ∂_ν g(P,P) + f P_ν S(W)` for a solution of the Vlasov equation. -/
private theorem dv_S_Psi (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z)
    (hf : ContDiffAt ℝ 1 (fun q : Spacetime × Space => f q.1 q.2) (z, p))
    (hv : vlasovOp m g f z p = 0) (ν : Fin 4) :
    fderiv ℝ (dvPsi m g f ν) (z, p) (mom m g z p, (accel g z (mom m g z p)).2)
      = f z p * ((1 / 2) * fderiv ℝ g z (stBasis ν) (mom m g z p) (mom m g z p)) * dvW m g (z, p)
        + f z p * dvP m g (stBasis ν) (z, p) *
          fderiv ℝ (dvW m g) (z, p) (mom m g z p, (accel g z (mom m g z p)).2) := by
  have hf' := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hP := ((dv_contDiffAt_P (p := p) hm (hnear z hz.le) hg (stBasis ν)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hW := ((dv_contDiffAt_W (p := p) hm (hsymm z hz.le) (hnear z hz.le) hg).differentiableAt
    one_ne_zero).hasFDerivAt
  have hPsi : HasFDerivAt (dvPsi m g f ν) _ (z, p) := (hf'.mul hP).mul hW
  have hfv : fderiv ℝ (fun q : Spacetime × Space => f q.1 q.2) (z, p)
      (mom m g z p, (accel g z (mom m g z p)).2) = 0 := by
    have h1 : HasFDerivAt (fun y => f y p) _ z :=
      HasFDerivAt.comp z (g := fun q : Spacetime × Space => f q.1 q.2) (f := fun y => (y, p))
        hf' (hasFDerivAt_prodMk_left z p)
    have h2 : HasFDerivAt (fun q => f z q) _ p :=
      HasFDerivAt.comp p (g := fun q : Spacetime × Space => f q.1 q.2) (f := fun q => (z, q))
        hf' (hasFDerivAt_prodMk_right z p)
    rw [vlasovOp, h1.fderiv, h2.fderiv] at hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply] at hv
    rw [← map_add] at hv
    simpa using hv
  rw [hPsi.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hfv, Pi.mul_apply,
    dv_S_P hm hz hsymm hnear hg]
  ring

/-- The pointwise identity behind the conservation law: the divergence of the integrand is a
divergence in momentum space. -/
private theorem dv_pointwise (hm : 0 < m) (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hg : ContDiffAt ℝ 2 g z)
    (hf : ContDiffAt ℝ 1 (fun q : Spacetime × Space => f q.1 q.2) (z, p))
    (hv : vlasovOp m g f z p = 0) (ν : Fin 4) :
    ∑ μ, ∑ l, Coord.gUp stBasis g z μ l *
      (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (Coord.christoffel stBasis g n μ l z * dvK m g f n ν (z, p)
          + Coord.christoffel stBasis g n μ ν z * dvK m g f l n (z, p)))
      = -∑ i, fderiv ℝ (fun q => dvPsi m g f ν (z, q) * dvA m g i (z, q)) p (spaceBasis i) := by
  have hgd : DifferentiableAt ℝ g z := hg.differentiableAt (by norm_num)
  set P : Fin 4 → ℝ := comp (mom m g z p) with hPdef
  set Pl : Fin 4 → ℝ := fun l => dvP m g (stBasis l) (z, p) with hPldef
  set H : Fin 4 → Fin 4 → ℝ := fun a b => Coord.gUp stBasis g z a b with hHdef
  set G : Fin 4 → Fin 4 → ℝ := fun a b => g z (stBasis a) (stBasis b) with hGdef
  set D : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun a b c => fderiv ℝ g z (stBasis a) (stBasis b) (stBasis c) with hDdef
  set C : Fin 4 → Fin 4 → Fin 4 → ℝ := fun n a b => Coord.christoffel stBasis g n a b z with hCdef
  set A := accel g z (mom m g z p) with hAdef
  set ψ := dvPsi m g f ν (z, p) with hψdef
  set ψ' := fderiv ℝ (dvPsi m g f ν) (z, p) with hψ'def
  set W := dvW m g (z, p) with hWdef
  have hu := isUnit_det_gDown (hnear z hz.le)
  -- algebraic facts
  have hGs : ∀ a b, G a b = G b a := fun a b => hsymm z hz.le _ _
  have hmat : (Coord.gUp stBasis g z) * (Coord.gDown stBasis g z) = 1 := Matrix.nonsing_inv_mul _ hu
  have hmat' : (Coord.gDown stBasis g z) * (Coord.gUp stBasis g z) = 1 := Matrix.mul_nonsing_inv _ hu
  have hGT : (Coord.gDown stBasis g z).IsSymm := by
    ext a b; exact hGs b a
  have hHs : ∀ a b, H a b = H b a := by
    intro a b
    have : (Coord.gUp stBasis g z).IsSymm := hGT.inv
    exact (this.apply a b).symm
  have hHG' : ∀ a b, ∑ l, H a l * G b l = if a = b then 1 else 0 := by
    intro a b
    have := congrFun (congrFun hmat a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => by rw [hGs b l]; rfl
  have hHG : ∀ a b, ∑ n, H n a * G n b = if a = b then 1 else 0 := by
    intro a b
    rw [← hHG' a b]
    exact Finset.sum_congr rfl fun l _ => by rw [hGs b l, hHs l a]
  have hev : ∀ᶠ y in 𝓝 z, ∀ u v, g y u v = g y v u := by
    have : ∀ᶠ y : Spacetime in 𝓝 z, 0 < y.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds hz
    filter_upwards [this] with y hy using hsymm y hy.le
  have hDs : ∀ a b c, D a b c = D a c b := fun a b c => dv_fderiv_symm hev hgd _ _ _
  have hC : ∀ n α β, C n α β = (1 / 2) * ∑ ν, H n ν * (D α β ν + D β α ν - D ν α β) := by
    intro n α β
    simp only [hCdef, Coord.christoffel, dv_pd hgd]
    rfl
  have hPl : ∀ l, Pl l = ∑ α, P α * G α l := fun l => dv_expandL _ _ _
  have hP0 : Pl 0 = dvP m g dt (z, p) := rfl
  have hP0ne : Pl 0 ≠ 0 := (dv_P_dt_neg hm (hsymm z hz.le) (hnear z hz.le)).ne
  set Ex : Fin 4 → ℝ := fun μ => dvE m g z p (stBasis μ, 0) with hExdef
  set Ep : Fin 3 → ℝ := fun i => dvE m g z p (0, spaceBasis i) with hEpdef
  -- quadratic forms
  have hq : ∀ e, fderiv ℝ g z e (mom m g z p) (mom m g z p)
      = ∑ α, ∑ β, fderiv ℝ g z e (stBasis α) (stBasis β) * P α * P β := by
    intro e
    rw [dv_expandL]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [dv_expand1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  have htr : ∑ i, ∑ j, Coord.gUp stBasis g z j i *
        fderiv ℝ g z (mom m g z p) (stBasis i) (stBasis j)
      = ∑ μ, ∑ l, H μ l * ∑ α, P α * D α μ l := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dv_expandD]
    change H j i * _ = _
    rw [← hHs i j]
  have hEx0 : Ex 0 * Pl 0 = -(1 / 2) * ∑ α, ∑ β, D 0 α β * P α * P β := by
    rw [← hq (stBasis 0)]
    exact dv_E_t hm hz hsymm hnear hg _
  have hEpi : ∀ i, Ep i * Pl 0 = -Pl i.succ := fun i => dv_E_p hm hz hsymm hnear hg i
  -- derivatives of the integrand
  have hPsi : HasFDerivAt (dvPsi m g f ν) ψ' (z, p) :=
    ((dv_contDiffAt_Psi hm (hsymm z hz.le) (hnear z hz.le) hg hf ν).differentiableAt
      one_ne_zero).hasFDerivAt
  have hK : ∀ μ l, fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
      = (∑ α, P α * D μ α l + Ex μ * G 0 l) * ψ + Pl l * ψ' (stBasis μ, 0) := by
    intro μ l
    have h1 := ((dv_contDiffAt_P (p := p) hm (hnear z hz.le) hg (stBasis l)).differentiableAt
      one_ne_zero).hasFDerivAt.mul hPsi
    have h2 : HasFDerivAt (fun y => dvK m g f l ν (y, p)) _ z :=
      HasFDerivAt.comp z (g := dvK m g f l ν) (f := fun y => (y, p))
        (by rw [dv_K_eq]; exact h1) (hasFDerivAt_prodMk_left z p)
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, dv_fderiv_P hm (hnear z hz.le) hg]
    have e1 : g z ((dvE m g z p (stBasis μ, 0), 0) : Spacetime) (stBasis l) = Ex μ * G 0 l := by
      have : ((dvE m g z p (stBasis μ, 0), 0) : Spacetime) = Ex μ • stBasis 0 := by
        simp [stBasis, hExdef]
      rw [this, map_smul, _root_.smul_apply, smul_eq_mul]
    rw [e1, dv_expandL (fderiv ℝ g z (stBasis μ)) (mom m g z p) (stBasis l)]
    ring
  have hV : ∀ i, fderiv ℝ (fun q => dvPsi m g f ν (z, q) * dvA m g i (z, q)) p (spaceBasis i)
      = A.2 i * ψ' (0, spaceBasis i) + ψ * fderiv ℝ (dvA m g i) (z, p) (0, spaceBasis i) := by
    intro i
    have h1 := hPsi.mul ((dv_contDiffAt_A (p := p) hm (hnear z hz.le) hg i).differentiableAt
      one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun q => dvPsi m g f ν (z, q) * dvA m g i (z, q)) _ p :=
      HasFDerivAt.comp p (g := fun q => dvPsi m g f ν q * dvA m g i q) (f := fun q => (z, q))
        h1 (hasFDerivAt_prodMk_right z p)
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul]
    rw [add_comm]
    rfl
  -- the two parts of the spray
  have hS : ψ' (mom m g z p, A.2)
      = ∑ μ, P μ * ψ' (stBasis μ, 0) + ∑ i, A.2 i * ψ' (0, spaceBasis i) := by
    have e1 : ((mom m g z p, A.2) : Spacetime × Space)
        = ContinuousLinearMap.inl ℝ Spacetime Space (mom m g z p)
          + ContinuousLinearMap.inr ℝ Spacetime Space A.2 := by simp
    have e2 : A.2 = ∑ i, A.2 i • spaceBasis i := by
      ext j
      simp [spaceBasis, Finset.sum_apply, Pi.single_apply]
    rw [e1, map_add]
    congr 1
    · exact dv_expand1 (ψ'.comp (ContinuousLinearMap.inl ℝ Spacetime Space)) (mom m g z p)
    · conv_lhs => rw [e2]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      rfl
  have hSPsi := dv_S_Psi hm hz hsymm hnear hg hf hv ν
  have hSW := dv_S_W (p := p) hm hz hsymm hnear hg
  rw [hq dt, htr] at hSW
  rw [hq (stBasis ν)] at hSPsi
  -- assemble
  have a1 := dv_alg1 hHG hHG' hC hGs hHs hDs (Ex := Ex) hPl
  have a3 := dv_alg3 hHG hC hGs hDs hPl ν
  have a4 := dv_alg4 hHG hC hGs hHs hDs hPl hEpi
  have hdA : ∀ i, fderiv ℝ (dvA m g i) (z, p) (0, spaceBasis i) = _ :=
    fun i => dv_fderiv_A hm (hnear z hz.le) hg i
  have hterm : ∀ μ l, H μ l * (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (C n μ l * dvK m g f n ν (z, p) + C n μ ν * dvK m g f l n (z, p)))
      = ψ * (H μ l * ((∑ α, P α * D μ α l + Ex μ * G 0 l) - ∑ n, C n μ l * Pl n))
        + (H μ l * Pl l) * (ψ' (stBasis μ, 0) - f z p * W * ∑ n, C n μ ν * Pl n) := by
    intro μ l
    rw [hK μ l, Finset.sum_add_distrib]
    have e1 : ∑ n, C n μ l * dvK m g f n ν (z, p) = ψ * ∑ n, C n μ l * Pl n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [dv_K_eq]
      simp only [hPldef, hψdef]
      ring
    have e2 : ∑ n, C n μ ν * dvK m g f l n (z, p) = Pl l * (f z p * W * ∑ n, C n μ ν * Pl n) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hPldef, hWdef, dvK]
      ring
    rw [e1, e2]
    ring
  change ∑ μ, ∑ l, H μ l * (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (C n μ l * dvK m g f n ν (z, p) + C n μ ν * dvK m g f l n (z, p))) = _
  simp only [hterm, hV]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [a1]
  simp only [dv_alg2 hHG' hPl, mul_sub, Finset.sum_sub_distrib]
  have a3' : ∑ μ, P μ * (f z p * W * ∑ n, C n μ ν * Pl n)
      = f z p * W * ((1 / 2) * ∑ α, ∑ β, D ν α β * P α * P β) := by
    rw [← a3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by ring
  rw [a3']
  set divA := ∑ i, fderiv ℝ (dvA m g i) (z, p) (0, spaceBasis i) with hdivA
  have a4' : divA * Pl 0 = -(Pl 0 * ∑ μ, ∑ l, H μ l * ∑ α, P α * D α μ l)
      + ∑ α, ∑ β, D 0 α β * P α * P β := by
    rw [← a4, hdivA]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hdA i
  have hψ : ψ = f z p * Pl ν * W := rfl
  rw [hS] at hSPsi
  set SW := fderiv ℝ (dvW m g) (z, p) (mom m g z p, A.2) with hSWdef
  set Q0 := ∑ α, ∑ β, D 0 α β * P α * P β with hQ0
  set tr := ∑ μ, ∑ l, H μ l * ∑ α, P α * D α μ l with htrdef
  have hSW' : SW * Pl 0 = W * ((1 / 2) * tr * Pl 0 - (1 / 2) * Q0) := hSW
  have hSPsi' : ∑ μ, P μ * ψ' (stBasis μ, 0) + ∑ i, A.2 i * ψ' (0, spaceBasis i)
      = f z p * ((1 / 2) * ∑ α, ∑ β, D ν α β * P α * P β) * W + f z p * Pl ν * SW := hSPsi
  refine mul_right_cancel₀ hP0ne ?_
  linear_combination Pl 0 * hSPsi' + f z p * Pl ν * hSW' + ψ * a4' + ψ * hEx0
    + ((1 / 2) * Q0 - (1 / 2) * tr * Pl 0) * hψ

end identity

/-- **Conservation of energy-momentum.** On a curved background close to Minkowski, the
energy-momentum tensor of a solution of the Vlasov equation is divergence free:
`g^{μλ} (∂_μ T_{λν} - Γ^n_{μλ} T_{nν} - Γ^n_{μν} T_{λn}) = 0`. -/
theorem divergence_energyMomentum {m : ℝ} (hm : 0 < m) {g : Spacetime → Bil Spacetime}
    {f : Spacetime → Space → ℝ} {z : Spacetime} (hz : 0 < z.1)
    (hsymm : ∀ y : Spacetime, 0 ≤ y.1 → ∀ u v, g y u v = g y v u)
    (hnear : ∀ y : Spacetime, 0 ≤ y.1 → ‖g y - eta‖ ≤ 1 / 100)
    (hsmooth : ∀ y : Spacetime, 0 ≤ y.1 → ContDiffAt ℝ 2 g y)
    (hf : IsVlasovSolution m g f)
    {R : ℝ} (hsupp : ∀ᶠ y in 𝓝 z, ∀ p, f y p ≠ 0 → ‖p‖ ≤ R) (ν : Fin 4) :
    ∑ μ, ∑ l, Coord.gUp stBasis g z μ l *
      (Coord.pd stBasis μ (energyMomentum m g f l ν) z
        - ∑ n, (Coord.christoffel stBasis g n μ l z * energyMomentum m g f n ν z
          + Coord.christoffel stBasis g n μ ν z * energyMomentum m g f l n z)) = 0 := by
  have hpos : ∀ᶠ y : Spacetime in 𝓝 z, 0 < y.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hz
  have hT : ∀ l n, energyMomentum m g f l n = fun y => ∫ p, dvK m g f l n (y, p) :=
    fun l n => rfl
  have hpar : ∀ l n (v : Spacetime), Integrable (fun p => dvK m g f l n (z, p)) ∧
      Integrable (fun p => fderiv ℝ (fun y => dvK m g f l n (y, p)) z v) ∧
      fderiv ℝ (fun y => ∫ p, dvK m g f l n (y, p)) z v
        = ∫ p, fderiv ℝ (fun y => dvK m g f l n (y, p)) z v := by
    intro l n v
    refine dv_param (F := fun y p => dvK m g f l n (y, p)) (R := R) ?_ ?_ v
    · filter_upwards [hpos] with y hy p
      exact dv_contDiffAt_K hm (hsymm y hy.le) (hnear y hy.le) (hsmooth y hy.le)
        (hf.differentiable y p hy.le (Or.inl hm)) l n
    · filter_upwards [hsupp] with y hy p hp
      refine hy p fun h0 => hp ?_
      simp [dvK, h0]
  have hV : ∀ i : Fin 3,
      Integrable (fun p => fderiv ℝ (fun q => dvPsi m g f ν (z, q) * dvA m g i (z, q)) p
        (spaceBasis i)) ∧
      ∫ p, fderiv ℝ (fun q => dvPsi m g f ν (z, q) * dvA m g i (z, q)) p (spaceBasis i) = 0 := by
    intro i
    refine dv_integral_fderiv_eq_zero ?_ ?_ _
    · rw [contDiff_iff_contDiffAt]
      intro p
      exact ContDiffAt.comp p (g := fun q => dvPsi m g f ν q * dvA m g i q) (f := fun q => (z, q))
        ((dv_contDiffAt_Psi hm (hsymm z hz.le) (hnear z hz.le) (hsmooth z hz.le)
          (hf.differentiable z p hz.le (Or.inl hm)) ν).mul
          (dv_contDiffAt_A hm (hnear z hz.le) (hsmooth z hz.le) i))
        (contDiffAt_const.prodMk contDiffAt_id)
    · refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) R) fun p hp => ?_
      have h0 : f z p = 0 := by
        by_contra h
        exact hp (by simpa using hsupp.self_of_nhds p h)
      simp [dvPsi, h0]
  have h0 : ∀ μ l n, Integrable (fun p =>
      Coord.christoffel stBasis g n μ l z * dvK m g f n ν (z, p)
        + Coord.christoffel stBasis g n μ ν z * dvK m g f l n (z, p)) := fun μ l n =>
    ((hpar n ν 0).1.const_mul _).add ((hpar l n 0).1.const_mul _)
  have h1 : ∀ μ l, Integrable (fun p => Coord.gUp stBasis g z μ l *
      (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (Coord.christoffel stBasis g n μ l z * dvK m g f n ν (z, p)
          + Coord.christoffel stBasis g n μ ν z * dvK m g f l n (z, p)))) := by
    intro μ l
    refine (Integrable.sub (hpar l ν _).2.1 (integrable_finsetSum _ fun n _ => h0 μ l n)).const_mul _
  have h2 : ∀ μ l, Coord.gUp stBasis g z μ l *
      (Coord.pd stBasis μ (energyMomentum m g f l ν) z
        - ∑ n, (Coord.christoffel stBasis g n μ l z * energyMomentum m g f n ν z
          + Coord.christoffel stBasis g n μ ν z * energyMomentum m g f l n z))
      = ∫ p, Coord.gUp stBasis g z μ l *
      (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (Coord.christoffel stBasis g n μ l z * dvK m g f n ν (z, p)
          + Coord.christoffel stBasis g n μ ν z * dvK m g f l n (z, p))) := by
    intro μ l
    rw [integral_const_mul, integral_sub (hpar l ν _).2.1
      (integrable_finsetSum _ fun n _ => h0 μ l n), integral_finsetSum _ fun n _ => h0 μ l n]
    congr 2
    · rw [Coord.pd, hT]
      exact (hpar l ν _).2.2
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_add ((hpar n ν 0).1.const_mul _) ((hpar l n 0).1.const_mul _),
        integral_const_mul, integral_const_mul, hT, hT]
  simp only [h2]
  have h3 : ∀ μ, ∑ l, ∫ p, Coord.gUp stBasis g z μ l *
      (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (Coord.christoffel stBasis g n μ l z * dvK m g f n ν (z, p)
          + Coord.christoffel stBasis g n μ ν z * dvK m g f l n (z, p)))
      = ∫ p, ∑ l, Coord.gUp stBasis g z μ l *
      (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (Coord.christoffel stBasis g n μ l z * dvK m g f n ν (z, p)
          + Coord.christoffel stBasis g n μ ν z * dvK m g f l n (z, p))) :=
    fun μ => (integral_finsetSum _ fun l _ => h1 μ l).symm
  simp only [h3]
  rw [← integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun l _ => h1 μ l]
  have h4 : ∀ p : Space, ∑ μ, ∑ l, Coord.gUp stBasis g z μ l *
      (fderiv ℝ (fun y => dvK m g f l ν (y, p)) z (stBasis μ)
        - ∑ n, (Coord.christoffel stBasis g n μ l z * dvK m g f n ν (z, p)
          + Coord.christoffel stBasis g n μ ν z * dvK m g f l n (z, p)))
      = -∑ i, fderiv ℝ (fun q => dvPsi m g f ν (z, q) * dvA m g i (z, q)) p (spaceBasis i) :=
    fun p => dv_pointwise hm hz hsymm hnear (hsmooth z hz.le)
      (hf.differentiable z p hz.le (Or.inl hm)) (hf.vlasov z p hz.le (Or.inl hm)) ν
  simp only [h4]
  rw [integral_neg, integral_finsetSum _ fun i _ => (hV i).1]
  simp [(hV _).2]

end EinsteinVlasov
