import StaticUniqueness.CovKey

/-!
# Transformation law of the Riemann and Ricci tensors
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

theorem cov_two_le : (2 : WithTop ℕ∞) ≤ ∞ := by
  simp

theorem cov_one_le : (1 : WithTop ℕ∞) ≤ ∞ := by
  simp

/-! ### Algebra -/

/-- Curvature of a gauge transformed connection. -/
theorem cov_alg_curv (P Tl Ti Cl Ci Al Ai Dli Dil S Eli Eil : Matrix (Fin 3) (Fin 3) ℝ)
    (h1 : P * Cl = Tl + Al * P) (h2 : P * Ci = Ti + Ai * P)
    (h3 : Tl * Ci + P * Dli = S + Eli * P + Ai * Tl)
    (h4 : Ti * Cl + P * Dil = S + Eil * P + Al * Ti) :
    P * (Dli - Dil + (Cl * Ci - Ci * Cl)) = (Eli - Eil + (Al * Ai - Ai * Al)) * P := by
  have e1 : Tl = P * Cl - Al * P := by rw [h1]; abel
  have e2 : Ti = P * Ci - Ai * P := by rw [h2]; abel
  have e3 : P * Dli = S + Eli * P + Ai * Tl - Tl * Ci := by rw [← h3]; abel
  have e4 : P * Dil = S + Eil * P + Al * Ti - Ti * Cl := by rw [← h4]; abel
  rw [Matrix.mul_add, Matrix.mul_sub, e3, e4, e1, e2]
  noncomm_ring

theorem cov_alg_contract {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.det ≠ 0)
    (X : Fin 3 → Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (h : ∀ k a, ∑ c, P a c * X c k = ∑ e, P e k * M a e) :
    ∑ k, X k k = ∑ a, M a a := by
  have h1 : P * Matrix.of X = Matrix.of M * P := by
    ext a k
    simp only [Matrix.mul_apply, Matrix.of_apply, h k a]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h2 : Matrix.of X = P⁻¹ * (Matrix.of M * P) := by
    rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP.isUnit, Matrix.one_mul]
  have h3 : (Matrix.of X).trace = (Matrix.of M).trace := by
    rw [h2, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP.isUnit,
      Matrix.mul_one]
  simpa [Matrix.trace] using h3

/-! ### The Riemann tensor -/

/-- `Rᵃ_{c e b} = ∂_eΓᵃ_bc - ∂_bΓᵃ_ec + Γᵃ_em Γᵐ_bc - Γᵃ_bm Γᵐ_ec`. -/
def cov_R (G : MetricField) (a c e b : Fin 3) (x : E3) : ℝ :=
  pd univ e (christoffel univ G a b c) x - pd univ b (christoffel univ G a e c) x
    + (∑ m, christoffel univ G a e m x * christoffel univ G m b c x
      - ∑ m, christoffel univ G a b m x * christoffel univ G m e c x)

theorem cov_ricci_eq {G : MetricField} {x : E3} (hP : ∀ᶠ y in 𝓝 x, (G y).PosDef) (i j : Fin 3) :
    ricci univ G i j x = ∑ k, cov_R G k i k j x := by
  have hsym : ∀ᶠ y in 𝓝 x, ∀ k i j, christoffel univ G k i j y = christoffel univ G k j i y := by
    filter_upwards [hP.eventually_nhds] with y hy k i j
      using cov_christoffel_symm (fun a b c => cov_pd_symm hy a b c) k i j
  have hs := hsym.self_of_nhds
  have hpd : ∀ l k i j, pd univ l (christoffel univ G k i j) x
      = pd univ l (christoffel univ G k j i) x := fun l k i j =>
    cov_pd_congr (hsym.mono fun y hy => hy k i j) l
  simp only [ricci, cov_R, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun k _ => hpd k k i j
    · exact Finset.sum_congr rfl fun k _ => hpd j k i k
  · congr 1
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs l i j]
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hs l i k]

theorem cov_eventually_key {τ : E3 → E3} {G : MetricField} {y : E3} (hτ : ContDiffAt ℝ 2 τ y)
    (hG : ∀ i j, ContDiffAt ℝ 1 (fun x => G x i j) (τ y))
    (hP : ∀ᶠ x in 𝓝 (τ y), (G x).PosDef) (hJ : (cov_J τ y).det ≠ 0) :
    ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 τ z ∧ (∀ i j, DifferentiableAt ℝ (fun x => G x i j) (τ z)) ∧
      (∀ᶠ x in 𝓝 (τ z), (G x).PosDef) ∧ (cov_J τ z).det ≠ 0 := by
  have hc : ContinuousAt τ y := hτ.continuousAt
  have h1 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 τ z := hτ.eventually (by simp)
  have h2 : ∀ᶠ z in 𝓝 y, ∀ i j, DifferentiableAt ℝ (fun x => G x i j) (τ z) := by
    refine hc.eventually (p := fun w => ∀ i j, DifferentiableAt ℝ (fun x => G x i j) w) ?_
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    exact ((hG i j).eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
  have h3 : ∀ᶠ z in 𝓝 y, ∀ᶠ x in 𝓝 (τ z), (G x).PosDef := hc.eventually hP.eventually_nhds
  have h4 : ∀ᶠ z in 𝓝 y, (cov_J τ z).det ≠ 0 :=
    (cov_contDiffAt_det (n := 1) fun i j =>
      cov_contDiffAt_J hτ (by norm_num) i j).continuousAt.eventually_ne hJ
  filter_upwards [h1, h2, h3, h4] with z a b c d using ⟨a, b, c, d⟩

/-- The key identity, differentiated. -/
theorem cov_key_deriv {τ : E3 → E3} {G : MetricField} {y : E3} (hG : SmoothMetricAt G (τ y))
    (hτ : ContDiffAt ℝ ∞ τ y) (hJ : (cov_J τ y).det ≠ 0)
    (hG' : ∀ k i j, DifferentiableAt ℝ (christoffel univ (cov_cc τ G) k i j) y)
    (l i j a : Fin 3) :
    ∑ c, (cov_T τ l c a y * christoffel univ (cov_cc τ G) c i j y
        + cov_J τ y c a * pd univ l (christoffel univ (cov_cc τ G) c i j) y)
      = pd univ l (cov_T τ i j a) y
        + ∑ b, ∑ c, ((∑ e, cov_J τ y l e * pd univ e (christoffel univ G a b c) (τ y))
            * (cov_J τ y i b * cov_J τ y j c)
          + christoffel univ G a b c (τ y)
            * (cov_T τ l i b y * cov_J τ y j c + cov_J τ y i b * cov_T τ l j c y)) := by
  have hτ2 : ContDiffAt ℝ 2 τ y := hτ.of_le cov_two_le
  have hd := cov_diff_τ hτ2
  have hJd := cov_diff_J hτ2
  have hΓ : ∀ a b c, DifferentiableAt ℝ (christoffel univ G a b c) (τ y) := fun a b c =>
    (cov_contDiffAt_christoffel hG.smooth hG.posDef.self_of_nhds.det_pos.ne' a b c).differentiableAt
      (by simp)
  have hΓc : ∀ a b c, DifferentiableAt ℝ (fun z => christoffel univ G a b c (τ z)) y :=
    fun a b c => DifferentiableAt.comp (g := christoffel univ G a b c) y (hΓ a b c) hd
  have hT : DifferentiableAt ℝ (cov_T τ i j a) y :=
    (cov_contDiffAt_pd (m := ∞) (cov_contDiffAt_J (m := ∞) hτ (by simp) j a)
      (by simp) i).differentiableAt (by simp)
  have hev : (fun z => ∑ c, cov_J τ z c a * christoffel univ (cov_cc τ G) c i j z) =ᶠ[𝓝 y]
      fun z => cov_T τ i j a z
        + ∑ b, ∑ c, christoffel univ G a b c (τ z) * (cov_J τ z i b * cov_J τ z j c) := by
    filter_upwards [cov_eventually_key hτ2 (fun i j => (hG.smooth i j).of_le cov_one_le)
      hG.posDef hJ] with z ⟨h1, h2, h3, h4⟩ using cov_key h1 h2 h3 h4 i j a
  have hmain := cov_pd_congr hev l
  have hterm : ∀ b c, DifferentiableAt ℝ
      (fun z => christoffel univ G a b c (τ z) * (cov_J τ z i b * cov_J τ z j c)) y :=
    fun b c => (hΓc a b c).mul ((hJd i b).mul (hJd j c))
  have hterm' : ∀ b, DifferentiableAt ℝ
      (fun z => ∑ c, christoffel univ G a b c (τ z) * (cov_J τ z i b * cov_J τ z j c)) y :=
    fun b => DifferentiableAt.fun_sum fun c _ => hterm b c
  rw [cov_pd_sum (f := fun c z => cov_J τ z c a * christoffel univ (cov_cc τ G) c i j z)
      (fun c => (hJd c a).mul (hG' c i j)),
    cov_pd_add (g := fun z => ∑ b, ∑ c, christoffel univ G a b c (τ z)
      * (cov_J τ z i b * cov_J τ z j c)) hT (DifferentiableAt.fun_sum fun b _ => hterm' b),
    cov_pd_sum hterm'] at hmain
  refine Eq.trans ?_ (hmain.trans ?_)
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [cov_pd_mul (hJd c a) (hG' c i j)]
    rfl
  · congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cov_pd_sum (hterm b)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [cov_pd_mul (g := fun z => cov_J τ z i b * cov_J τ z j c)
      (hΓc a b c) ((hJd i b).mul (hJd j c)), cov_pd_mul (hJd i b) (hJd j c),
      cov_chain hd (hΓ a b c)]
    rfl

theorem cov_T3_symm {τ : E3 → E3} {y : E3} (hτ : ContDiffAt ℝ ∞ τ y) (l i j a : Fin 3) :
    pd univ l (cov_T τ i j a) y = pd univ i (cov_T τ l j a) y :=
  cov_pd_comm ((cov_contDiffAt_J (m := ∞) hτ (by simp) j a).of_le cov_two_le) l i

/-- The transformation law of the Riemann tensor. -/
theorem cov_riemann {τ : E3 → E3} {G : MetricField} {y : E3} (hG : SmoothMetricAt G (τ y))
    (hτ : ContDiffAt ℝ ∞ τ y) (hJ : (cov_J τ y).det ≠ 0)
    (hG' : ∀ k i j, DifferentiableAt ℝ (christoffel univ (cov_cc τ G) k i j) y)
    (a j l i : Fin 3) :
    ∑ c, cov_J τ y c a * cov_R (cov_cc τ G) c j l i y
      = ∑ c, (∑ e, ∑ b, cov_J τ y l e * cov_J τ y i b * cov_R G a c e b (τ y)) * cov_J τ y j c := by
  have hτ2 : ContDiffAt ℝ 2 τ y := hτ.of_le cov_two_le
  have hkey := cov_key hτ2 (fun i j => (hG.smooth i j).differentiableAt (by simp)) hG.posDef hJ
  have hder := cov_key_deriv hG hτ hJ hG'
  have H := cov_alg_curv (cov_J τ y)ᵀ (Matrix.of fun a c => cov_T τ l c a y)
    (Matrix.of fun a c => cov_T τ i c a y)
    (Matrix.of fun a c => christoffel univ (cov_cc τ G) a l c y)
    (Matrix.of fun a c => christoffel univ (cov_cc τ G) a i c y)
    (Matrix.of fun a c => ∑ b, cov_J τ y l b * christoffel univ G a b c (τ y))
    (Matrix.of fun a c => ∑ b, cov_J τ y i b * christoffel univ G a b c (τ y))
    (Matrix.of fun a c => pd univ l (christoffel univ (cov_cc τ G) a i c) y)
    (Matrix.of fun a c => pd univ i (christoffel univ (cov_cc τ G) a l c) y)
    (Matrix.of fun a c => pd univ l (cov_T τ i c a) y)
    (Matrix.of fun a c => ∑ b, ((∑ e, cov_J τ y l e * pd univ e (christoffel univ G a b c) (τ y))
      * cov_J τ y i b + christoffel univ G a b c (τ y) * cov_T τ l i b y))
    (Matrix.of fun a c => ∑ b, ((∑ e, cov_J τ y i e * pd univ e (christoffel univ G a b c) (τ y))
      * cov_J τ y l b + christoffel univ G a b c (τ y) * cov_T τ l i b y))
    (by
      ext a j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [hkey l j a]
      simp only [Fin.sum_univ_three]; ring)
    (by
      ext a j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [hkey i j a]
      simp only [Fin.sum_univ_three]; ring)
    (by
      ext a j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [← Finset.sum_add_distrib, hder l i j a]
      simp only [Fin.sum_univ_three]; ring)
    (by
      ext a j
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.transpose_apply]
      rw [← Finset.sum_add_distrib, hder i l j a, cov_T3_symm hτ l i j a]
      simp only [cov_T_symm hτ2 l i]
      simp only [Fin.sum_univ_three]; ring)
  have H' := congrFun (congrFun H a) j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.transpose_apply] at H'
  refine H'.trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [cov_R, Fin.sum_univ_three]
  ring

theorem cov_ricci {τ : E3 → E3} {G : MetricField} {y : E3} (hG : SmoothMetricAt G (τ y))
    (hτ : ContDiffAt ℝ ∞ τ y) (hJ : (cov_J τ y).det ≠ 0) (hcc : SmoothMetricAt (cov_cc τ G) y)
    (i j : Fin 3) :
    ricci univ (cov_cc τ G) i j y
      = ∑ a, ∑ b, cov_J τ y i a * cov_J τ y j b * ricci univ G a b (τ y) := by
  have hG' : ∀ k i j, DifferentiableAt ℝ (christoffel univ (cov_cc τ G) k i j) y := fun a b c =>
    (cov_contDiffAt_christoffel hcc.smooth hcc.posDef.self_of_nhds.det_pos.ne'
      a b c).differentiableAt (by simp)
  rw [cov_ricci_eq hcc.posDef]
  simp only [cov_ricci_eq hG.posDef]
  rw [cov_alg_contract (P := (cov_J τ y)ᵀ) (by rwa [Matrix.det_transpose])
    (fun c k => cov_R (cov_cc τ G) c i k j y)
    (fun a e => ∑ c, ∑ b, cov_J τ y i c * cov_J τ y j b * cov_R G a c e b (τ y))]
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
  · intro k a
    simp only [Matrix.transpose_apply]
    rw [cov_riemann hG hτ hJ hG' a i k j]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun b _ => ?_
    ring

/-! ### Smoothness and positivity -/

theorem cov_smoothMetricAt {τ : E3 → E3} {G : MetricField} {y : E3} (hG : SmoothMetricAt G (τ y))
    (hτ : ContDiffAt ℝ ∞ τ y) (hJ : (cov_J τ y).det ≠ 0) : SmoothMetricAt (cov_cc τ G) y := by
  constructor
  · intro i j
    simp only [cov_cc_apply]
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    exact ((cov_contDiffAt_J hτ (by simp) i a).mul (cov_contDiffAt_J hτ (by simp) j b)).mul
      (ContDiffAt.comp y (hG.smooth a b) hτ)
  · filter_upwards [cov_eventually_key (hτ.of_le cov_two_le)
      (fun i j => (hG.smooth i j).of_le cov_one_le) hG.posDef hJ]
      with z ⟨_, _, h3, h4⟩
    have := h3.self_of_nhds.mul_mul_conjTranspose_same (B := cov_J τ z)
      (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 h4.isUnit))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this

end StaticUniqueness
