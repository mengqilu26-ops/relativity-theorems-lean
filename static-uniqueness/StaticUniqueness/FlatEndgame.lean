import StaticUniqueness.Conformal
import StaticUniqueness.FlatBasic

/-!
# Conformally flat static vacuum metrics with flat `((1+V)/2)⁴ γ`

If `((1+V)/2)⁴ γ` is the Euclidean metric then, with `w = (1-V)/(1+V)`, the static vacuum equations
become `w ∂ᵢ∂ⱼw = 3 ∂ᵢw ∂ⱼw - |∇w|² δᵢⱼ`, whose nonconstant positive solutions are `a/|x - x₀|`.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-! ### Conformally flat static metrics -/

theorem flat_smoothMetricAt (x : E3) : SmoothMetricAt (fun _ => 1) x where
  smooth := fun _ _ => contDiffAt_const
  posDef := Eventually.of_forall fun _ => Matrix.PosDef.one

theorem flat_hessian (f : E3 → ℝ) (i j : Fin 3) (x : E3) :
    hessian univ (fun _ => 1) f i j x = pd univ i (pd univ j f) x := by
  simp [hessian, christoffel_flat]

theorem flat_laplacian (f : E3 → ℝ) (x : E3) :
    laplacian univ (fun _ => 1) f x = ∑ i, pd univ i (pd univ i f) x := by
  simp [laplacian, flat_hessian, Matrix.one_apply]

theorem flat_gradSq (f : E3 → ℝ) (x : E3) :
    gradSq univ (fun _ => 1) f x = ∑ i, pd univ i f x ^ 2 := by
  simp [gradSq, Matrix.one_apply, sq]

theorem flat_confM_inv {u : E3 → ℝ} {x : E3} (hu : u x ≠ 0) (i j : Fin 3) :
    (confM u (fun _ => 1) x)⁻¹ i j = if i = j then (u x ^ 4)⁻¹ else 0 := by
  have h : (confM u (fun _ => 1) x)⁻¹ = (u x ^ 4)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [confM, smul_smul, pow_ne_zero 4 hu]
  rw [h]
  simp [Matrix.one_apply]

theorem flat_confM_christoffel {u : E3 → ℝ} {x : E3} (hu : DifferentiableAt ℝ u x)
    (hu0 : u x ≠ 0) (k i j : Fin 3) :
    christoffel univ (confM u (fun _ => 1)) k i j x
      = 2 / u x * ((if k = i then pd univ j u x else 0) + (if k = j then pd univ i u x else 0)
        - (if i = j then pd univ k u x else 0)) := by
  rw [christoffel_conformal (G := fun _ => 1) uniqueDiffWithinAt_univ (fun i j => differentiableWithinAt_const _)
    (by simp) hu.differentiableWithinAt hu0, christoffel_flat]
  simp [Matrix.one_apply]

section Static

variable {w : E3 → ℝ} {x : E3}

theorem flat_hasDerivAt_V {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (1 - t) / (1 + t)) (-2 / (1 + t) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have h3 : 1 + t ≠ 0 := by positivity
  convert h1.div h2 h3 using 1
  ring

theorem flat_hasDerivAt_V' {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -2 / (1 + t) ^ 2) (4 / (1 + t) ^ 3) t := by
  have h2 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have h3 : 1 + t ≠ 0 := by positivity
  convert (hasDerivAt_const t (-2 : ℝ)).div (h2.pow 2) (pow_ne_zero 2 h3) using 1
  simp
  field_simp
  ring

theorem flat_pd_V (hw : DifferentiableAt ℝ w x) (h0 : 0 < w x) (j : Fin 3) :
    pd univ j (fun y => (1 - w y) / (1 + w y)) x = -2 / (1 + w x) ^ 2 * pd univ j w x :=
  flat_pd_comp hw (flat_hasDerivAt_V h0) j

theorem flat_pd_pd_V (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (i j : Fin 3) :
    pd univ i (pd univ j (fun y => (1 - w y) / (1 + w y))) x
      = 4 / (1 + w x) ^ 3 * pd univ i w x * pd univ j w x
        + -2 / (1 + w x) ^ 2 * pd univ i (pd univ j w) x := by
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  have h : pd univ j (fun y => (1 - w y) / (1 + w y))
      =ᶠ[𝓝 x] fun y => -2 / (1 + w y) ^ 2 * pd univ j w y := by
    have h1 : ∀ᶠ y in 𝓝 x, 0 < w y := hw.continuousAt.eventually (lt_mem_nhds h0)
    have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 w y := (hw.of_le (by simp)).eventually (by simp)
    filter_upwards [h1, h2] with y hy1 hy2
    exact flat_pd_V (hy2.differentiableAt (by simp)) hy1 j
  have hc := flat_hasDerivAt_V' h0
  rw [flat_pd_congr h i, flat_pd_mul (f := fun y => -2 / (1 + w y) ^ 2)
    (hc.comp_hasFDerivAt x hwd.hasFDerivAt).differentiableAt
    ((flat_pd_smooth hw j).differentiableAt (by simp)), flat_pd_comp hwd hc]

theorem flat_pd_one_add (hw : DifferentiableAt ℝ w x) (j : Fin 3) :
    pd univ j (fun y => 1 + w y) x = pd univ j w x := by
  rw [flat_pd_hasFDerivAt (hw.hasFDerivAt.const_add 1) j, flat_pd_eq]

theorem flat_pd_pd_one_add (hw : ContDiffAt ℝ ∞ w x) (i j : Fin 3) :
    pd univ i (pd univ j (fun y => 1 + w y)) x = pd univ i (pd univ j w) x := by
  apply flat_pd_congr
  have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 w y := (hw.of_le (by simp)).eventually (by simp)
  filter_upwards [h2] with y hy2
  exact flat_pd_one_add (hy2.differentiableAt (by simp)) j

theorem flat_alg_hess (U : ℝ) (hU : U ≠ 0) (p : Fin 3 → ℝ) (Q : ℝ) (i j : Fin 3) :
    (4 / U ^ 3 * p i * p j + -2 / U ^ 2 * Q)
      - ∑ k, (2 / U * ((if k = i then p j else 0) + (if k = j then p i else 0)
        - (if i = j then p k else 0))) * (-2 / U ^ 2 * p k)
      = (-2 * U * Q + 12 * (p i * p j) - 4 * (if i = j then ∑ k, p k ^ 2 else 0)) / U ^ 3 := by
  have e : ∑ k, (2 / U * ((if k = i then p j else 0) + (if k = j then p i else 0)
        - (if i = j then p k else 0))) * (-2 / U ^ 2 * p k)
      = -4 / U ^ 3 * (2 * (p i * p j) - (if i = j then ∑ k, p k ^ 2 else 0)) := by
    have e1 : ∀ k, (2 / U * ((if k = i then p j else 0) + (if k = j then p i else 0)
        - (if i = j then p k else 0))) * (-2 / U ^ 2 * p k)
        = -4 / U ^ 3 * (((if k = i then p j * p k else 0) + (if k = j then p i * p k else 0))
          - (if i = j then p k ^ 2 else 0)) := by
      intro k
      split_ifs <;> field_simp <;> ring
    rw [Finset.sum_congr rfl fun k _ => e1 k, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    congr 1
    split_ifs with h
    · simp [h]; ring
    · simp; ring
  rw [e]
  field_simp
  ring

/-- The covariant Hessian of `(1-w)/(1+w)` for the metric `(1+w)⁴ δ`. -/
theorem flat_hessian_V (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (i j : Fin 3) :
    hessian univ (confM (fun y => 1 + w y) (fun _ => 1)) (fun y => (1 - w y) / (1 + w y)) i j x
      = (-2 * (1 + w x) * pd univ i (pd univ j w) x + 12 * (pd univ i w x * pd univ j w x)
          - 4 * (if i = j then ∑ k, pd univ k w x ^ 2 else 0)) / (1 + w x) ^ 3 := by
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  have hU : 1 + w x ≠ 0 := by positivity
  rw [← flat_alg_hess (1 + w x) hU (fun k => pd univ k w x)]
  unfold hessian
  rw [flat_pd_pd_V hw h0]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [flat_confM_christoffel (u := fun y => 1 + w y) (hwd.const_add 1) hU, flat_pd_V hwd h0]
  simp only [flat_pd_one_add hwd]

theorem flat_ricci (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (i j : Fin 3) :
    ricci univ (confM (fun y => 1 + w y) (fun _ => 1)) i j x
      = - 2 / (1 + w x) * pd univ i (pd univ j w) x
        + 6 / (1 + w x) ^ 2 * (pd univ i w x * pd univ j w x)
        - (2 / (1 + w x) ^ 2 * ∑ k, pd univ k w x ^ 2
          + 2 / (1 + w x) * ∑ k, pd univ k (pd univ k w) x) * (if i = j then 1 else 0) := by
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  have hU : 0 < 1 + w x := by positivity
  rw [ricci_conformal (u := fun y => 1 + w y) (flat_smoothMetricAt x) (contDiffAt_const.add hw) hU,
    ricci_flat, flat_hessian, flat_laplacian, flat_gradSq]
  simp only [flat_pd_one_add hwd, flat_pd_pd_one_add hw, Matrix.one_apply]
  ring

theorem flat_harmonic (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x)
    (hharm : laplacian univ (confM (fun y => 1 + w y) (fun _ => 1))
      (fun y => (1 - w y) / (1 + w y)) x = 0) : ∑ k, pd univ k (pd univ k w) x = 0 := by
  have hU : 0 < 1 + w x := by positivity
  unfold laplacian at hharm
  simp only [flat_confM_inv (u := fun y => 1 + w y) (x := x) hU.ne', flat_hessian_V hw h0] at hharm
  simp only [Fin.sum_univ_three] at hharm ⊢
  simp at hharm
  field_simp at hharm
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hU.ne')
  linear_combination -hharm

theorem flat_static_pde_at (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x) (h1 : w x < 1)
    (hharm : laplacian univ (confM (fun y => 1 + w y) (fun _ => 1))
      (fun y => (1 - w y) / (1 + w y)) x = 0)
    (i j : Fin 3)
    (hstat : ricci univ (confM (fun y => 1 + w y) (fun _ => 1)) i j x
      = ((1 - w x) / (1 + w x))⁻¹ * hessian univ (confM (fun y => 1 + w y) (fun _ => 1))
        (fun y => (1 - w y) / (1 + w y)) i j x) :
    w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0) := by
  have hU : 0 < 1 + w x := by positivity
  have hV : 0 < 1 - w x := by linarith
  rw [flat_ricci hw h0, flat_hessian_V hw h0, flat_harmonic hw h0 hharm] at hstat
  generalize pd univ i (pd univ j w) x = Q at hstat ⊢
  generalize pd univ i w x * pd univ j w x = P at hstat ⊢
  generalize ∑ k, pd univ k w x ^ 2 = S at hstat ⊢
  generalize w x = W at *
  have hU' := hU.ne'
  have hV' := hV.ne'
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hU')
  split_ifs at hstat ⊢
  · field_simp at hstat
    linear_combination hstat
  · field_simp at hstat
    linear_combination hstat

end Static

theorem flat_static_pde {Ω : Set E3} (hΩ : IsOpen Ω) {w : E3 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω)
    (h0 : ∀ x ∈ Ω, 0 < w x) (h1 : ∀ x ∈ Ω, w x < 1)
    (hharm : ∀ x ∈ Ω, laplacian univ (confM (fun y => 1 + w y) (fun _ => 1))
      (fun y => (1 - w y) / (1 + w y)) x = 0)
    (hstat : ∀ x ∈ Ω, ∀ i j, ricci univ (confM (fun y => 1 + w y) (fun _ => 1)) i j x
      = ((1 - w x) / (1 + w x))⁻¹ * hessian univ (confM (fun y => 1 + w y) (fun _ => 1))
        (fun y => (1 - w y) / (1 + w y)) i j x) :
    ∀ x ∈ Ω, ∀ i j, w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0) :=
  fun x hx i j => flat_static_pde_at (hw.contDiffAt (hΩ.mem_nhds hx)) (h0 x hx) (h1 x hx)
    (hharm x hx) i j (hstat x hx i j)

/-! ### The PDE and its solutions -/

theorem flat_alg_lambda {W : ℝ} (hW : 0 < W) {p : Fin 3 → ℝ} {q : Fin 3 → Fin 3 → ℝ}
    (hq : ∀ i j, W * q i j = 3 * (p i * p j) - (if i = j then ∑ k, p k ^ 2 else 0)) (i : Fin 3) :
    (∑ k, (q i k * p k + p k * q i k)) * (W ^ 4)⁻¹
      + (∑ k, p k * p k) * (-(4 * W ^ 3) / (W ^ 4) ^ 2 * p i) = 0 := by
  have key : W * ∑ k, (q i k * p k + p k * q i k) = 4 * p i * ∑ k, p k * p k := by
    have h0 := hq i 0
    have h1 := hq i 1
    have h2 := hq i 2
    rw [Fin.sum_univ_three] at h0 h1 h2 ⊢
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp at h0 h1 h2 ⊢ <;>
      linear_combination 2 * p 0 * h0 + 2 * p 1 * h1 + 2 * p 2 * h2
  have hW' := hW.ne'
  generalize (∑ k, (q i k * p k + p k * q i k)) = A at key ⊢
  generalize (∑ k, p k * p k) = B at key ⊢
  field_simp
  linear_combination key

theorem flat_alg_grad {W : ℝ} (hW : 0 < W) {p : Fin 3 → ℝ} {q : Fin 3 → Fin 3 → ℝ}
    (hq : ∀ i j, W * q i j = 3 * (p i * p j) - (if i = j then ∑ k, p k ^ 2 else 0)) (i j : Fin 3) :
    q i j * (W ^ 3)⁻¹ + p j * (-(3 * W ^ 2) / (W ^ 3) ^ 2 * p i)
      = - ((∑ k, p k * p k) * (W ^ 4)⁻¹) * (if i = j then 1 else 0) := by
  have h := hq i j
  have hW' := hW.ne'
  have e : ∑ k, p k ^ 2 = ∑ k, p k * p k := by simp [sq]
  rw [e] at h
  generalize (∑ k, p k * p k) = B at h ⊢
  split_ifs at h ⊢
  · field_simp
    linear_combination h
  · field_simp
    linear_combination h

theorem flat_hasDerivAt_inv_pow {t : ℝ} (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (t ^ n)⁻¹) (-((n : ℝ) * t ^ (n - 1)) / (t ^ n) ^ 2) t :=
  (hasDerivAt_pow n t).inv (pow_pos ht n).ne'

section PDE

variable {Ω : Set E3} {w : E3 → ℝ}

theorem flat_pd_lambda {x : E3} (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x)
    (hpde : ∀ i j, w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0))
    (i : Fin 3) :
    pd univ i (fun y => (∑ k, pd univ k w y * pd univ k w y) * (w y ^ 4)⁻¹) x = 0 := by
  have hd : ∀ k, DifferentiableAt ℝ (pd univ k w) x := fun k =>
    (flat_pd_smooth hw k).differentiableAt (by simp)
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  rw [flat_pd_mul (f := fun y => ∑ k, pd univ k w y * pd univ k w y) (g := fun y => (w y ^ 4)⁻¹)
    (DifferentiableAt.fun_sum fun k _ => (hd k).mul (hd k))
    (((hwd.pow 4).inv (pow_pos h0 4).ne')),
    flat_pd_sum (f := fun k y => pd univ k w y * pd univ k w y) (fun k => (hd k).mul (hd k)),
    flat_pd_comp (f := w) (g := fun t => (t ^ 4)⁻¹) hwd (flat_hasDerivAt_inv_pow h0 4)]
  simp only [flat_pd_mul (hd _) (hd _)]
  exact flat_alg_lambda h0 hpde i

theorem flat_pd_grad {x : E3} (hw : ContDiffAt ℝ ∞ w x) (h0 : 0 < w x)
    (hpde : ∀ i j, w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0))
    (i j : Fin 3) (c : ℝ) (hc : (∑ k, pd univ k w x * pd univ k w x) * (w x ^ 4)⁻¹ = c) :
    pd univ i (fun y => pd univ j w y * (w y ^ 3)⁻¹ + c * y j) x = 0 := by
  have hd : ∀ k, DifferentiableAt ℝ (pd univ k w) x := fun k =>
    (flat_pd_smooth hw k).differentiableAt (by simp)
  have hwd : DifferentiableAt ℝ w x := hw.differentiableAt (by simp)
  have hi : DifferentiableAt ℝ (fun y => (w y ^ 3)⁻¹) x := (hwd.pow 3).inv (pow_pos h0 3).ne'
  have e : pd univ i (fun y => pd univ j w y * (w y ^ 3)⁻¹ + c * y j) x
      = pd univ i (fun y => pd univ j w y * (w y ^ 3)⁻¹) x + c * pd univ i (fun y => y j) x := by
    refine (flat_pd_hasFDerivAt (((hd j).mul hi).hasFDerivAt.add
      ((flat_diff_coord j x).hasFDerivAt.const_mul c)) i).trans ?_
    rw [flat_pd_eq, flat_pd_eq]
    rfl
  rw [e, flat_pd_mul (hd j) hi,
    flat_pd_comp (f := w) (g := fun t => (t ^ 3)⁻¹) hwd (flat_hasDerivAt_inv_pow h0 3),
    flat_pd_coord]
  have := flat_alg_grad h0 hpde i j
  rw [hc] at this
  push_cast
  rw [this]
  ring

end PDE

theorem pde_solution {Ω : Set E3} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    {w : E3 → ℝ} (hw : ContDiffOn ℝ ∞ w Ω) (h0 : ∀ x ∈ Ω, 0 < w x)
    (hpde : ∀ x ∈ Ω, ∀ i j, w x * pd univ i (pd univ j w) x
      = 3 * (pd univ i w x * pd univ j w x) - (if i = j then ∑ k, pd univ k w x ^ 2 else 0)) :
    (∃ c, ∀ x ∈ Ω, w x = c) ∨
      ∃ (x₀ : E3) (a : ℝ), 0 < a ∧ ∀ x ∈ Ω, x ≠ x₀ ∧ w x = a / ‖x - x₀‖ := by
  have hwA : ∀ x ∈ Ω, ContDiffAt ℝ ∞ w x := fun x hx => hw.contDiffAt (hΩ.mem_nhds hx)
  have hwd : ∀ x ∈ Ω, DifferentiableAt ℝ w x := fun x hx =>
    (hwA x hx).differentiableAt (by simp)
  have hd : ∀ x ∈ Ω, ∀ k, DifferentiableAt ℝ (pd univ k w) x := fun x hx k =>
    (flat_pd_smooth (hwA x hx) k).differentiableAt (by simp)
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨c, hcdef⟩ : ∃ c, c = (∑ k, pd univ k w y₀ * pd univ k w y₀) * (w y₀ ^ 4)⁻¹ := ⟨_, rfl⟩
  have hc : ∀ x ∈ Ω, (∑ k, pd univ k w x * pd univ k w x) * (w x ^ 4)⁻¹ = c := by
    intro x hx
    rw [hcdef]
    refine flat_const hΩ hconn
      (f := fun y => (∑ k, pd univ k w y * pd univ k w y) * (w y ^ 4)⁻¹) (fun z hz => ?_)
      (fun z hz i => flat_pd_lambda (hwA z hz) (h0 z hz) (hpde z hz) i) hx hy₀
    exact (DifferentiableAt.fun_sum fun k _ => (hd z hz k).mul (hd z hz k)).mul
      (((hwd z hz).pow 4).inv (pow_pos (h0 z hz) 4).ne')
  have hc' : ∀ x ∈ Ω, ∑ k, pd univ k w x * pd univ k w x = c * w x ^ 4 := by
    intro x hx
    have := (pow_pos (h0 x hx) 4).ne'
    rw [← hc x hx, mul_assoc, inv_mul_cancel₀ this, mul_one]
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    have := pow_pos (h0 y₀ hy₀) 4
    exact mul_nonneg (Finset.sum_nonneg fun k _ => mul_self_nonneg _) (by positivity)
  rcases hc0.eq_or_lt with hcz | hcpos
  · left
    refine ⟨w y₀, fun x hx => flat_const hΩ hconn hwd (fun z hz i => ?_) hx hy₀⟩
    have h1 := hc' z hz
    rw [← hcz, zero_mul, Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg _)] at h1
    exact mul_self_eq_zero.mp (h1 i (Finset.mem_univ i))
  · right
    refine ⟨WithLp.toLp 2 (fun j => (pd univ j w y₀ * (w y₀ ^ 3)⁻¹ + c * y₀ j) / c),
      Real.sqrt (1 / c), by positivity, fun x hx => ?_⟩
    set x₀ : E3 := WithLp.toLp 2 (fun j => (pd univ j w y₀ * (w y₀ ^ 3)⁻¹ + c * y₀ j) / c)
      with hx₀
    have hW := h0 x hx
    have hgrad : ∀ j, pd univ j w x = - c * w x ^ 3 * (x - x₀) j := by
      intro j
      have h2 : pd univ j w x * (w x ^ 3)⁻¹ + c * x j
          = pd univ j w y₀ * (w y₀ ^ 3)⁻¹ + c * y₀ j := by
        refine flat_const hΩ hconn
          (f := fun y => pd univ j w y * (w y ^ 3)⁻¹ + c * y j) (fun z hz => ?_)
          (fun z hz i => flat_pd_grad (hwA z hz) (h0 z hz) (hpde z hz) i j c (hc z hz)) hx hy₀
        exact ((hd z hz j).mul (((hwd z hz).pow 3).inv (pow_pos (h0 z hz) 3).ne')).add
          ((flat_diff_coord j z).const_mul c)
      have h3 : c * x₀ j = pd univ j w x * (w x ^ 3)⁻¹ + c * x j := by
        rw [h2, hx₀]
        simp only
        field_simp
      have h4 : pd univ j w x * (w x ^ 3)⁻¹ = - c * (x j - x₀ j) := by linear_combination -h3
      have h5 : (x - x₀) j = x j - x₀ j := rfl
      rw [h5]
      have h6 : pd univ j w x = pd univ j w x * (w x ^ 3)⁻¹ * w x ^ 3 := by
        field_simp
      rw [h6, h4]
      ring
    have hnorm : ∑ j, (x - x₀) j * (x - x₀) j = ‖x - x₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [sq]
    have h7 : c ^ 2 * w x ^ 6 * ‖x - x₀‖ ^ 2 = c * w x ^ 4 := by
      rw [← hc' x hx, ← hnorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hgrad j]
      ring
    have h8 : c * (w x * ‖x - x₀‖) ^ 2 = 1 := by
      have h9 : c * w x ^ 4 ≠ 0 := by positivity
      apply mul_left_cancel₀ h9
      linear_combination h7
    have h10 : x ≠ x₀ := by
      intro h
      rw [h] at h8
      simp at h8
    have h11 : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h10)
    refine ⟨h10, ?_⟩
    rw [eq_div_iff h11.ne']
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_eq_iff hcpos.ne']
    linear_combination -h8

end StaticUniqueness
