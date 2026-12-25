import StaticUniqueness.Conformal
import StaticUniqueness.SpacetimeCalc

/-!
# The static vacuum equations are `Ric(-V² dt² + γ) = 0`

In coordinates `(t, x)` on `ℝ × Σ`, the Lorentzian metric `g = -V² dt² + γ` is Ricci flat if and only
if `Δ V = 0` and `Ric(γ) = V⁻¹ ∇²V`.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- Coordinates `(t, x¹, x², x³)`. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The partial derivative `∂_μ` on `ℝ⁴`. -/
def pd4 (μ : Fin 4) (f : E4 → ℝ) (y : E4) : ℝ := fderiv ℝ f y (EuclideanSpace.single μ 1)

/-- Christoffel symbols of a (pseudo-Riemannian) metric on `ℝ⁴`. -/
def christoffel4 (g : E4 → Matrix (Fin 4) (Fin 4) ℝ) (κ μ ν : Fin 4) (y : E4) : ℝ :=
  (1 / 2) * ∑ l, (g y)⁻¹ κ l *
    (pd4 μ (fun z => g z l ν) y + pd4 ν (fun z => g z l μ) y - pd4 l (fun z => g z μ ν) y)

/-- Ricci tensor of a (pseudo-Riemannian) metric on `ℝ⁴`. -/
def ricci4 (g : E4 → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : E4) : ℝ :=
  ∑ k, pd4 k (christoffel4 g k μ ν) y - ∑ k, pd4 ν (christoffel4 g k μ k) y
    + ∑ k, ∑ l, (christoffel4 g k k l y * christoffel4 g l μ ν y
        - christoffel4 g k ν l y * christoffel4 g l μ k y)

/-- The spatial part `x` of `(t, x)`. -/
def spatial (y : E4) : E3 := WithLp.toLp 2 fun i => y i.succ

/-- The static metric `-V² dt² + Gᵢⱼ dxⁱ dxʲ`. -/
def staticMetric (V : E3 → ℝ) (G : MetricField) (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons (-(V (spatial y)) ^ 2) fun _ => 0)
    fun i => Fin.cons 0 fun j => G (spatial y) i j)

/-! ### Splitting time and space -/

theorem spacetime_sum4 (f : Fin 4 → ℝ) : ∑ k, f k = f 0 + ∑ k : Fin 3, f k.succ :=
  Fin.sum_univ_succ f

/-- `spatial` as a continuous linear map. -/
def spacetime_L : E4 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := spatial
      map_add' := fun a b => by ext i; simp [spatial]
      map_smul' := fun c a => by ext i; simp [spatial] }

theorem spacetime_L_apply (y : E4) : spacetime_L y = spatial y := rfl

theorem spacetime_spatial_zero : spatial (EuclideanSpace.single 0 1) = 0 := by
  ext i; simp [spatial]

theorem spacetime_spatial_succ (i : Fin 3) : spatial (EuclideanSpace.single i.succ 1) = bv i := by
  ext j; simp [spatial, bv]

theorem spacetime_continuous_spatial : Continuous spatial := spacetime_L.continuous

theorem spacetime_fderiv_comp {f : E3 → ℝ} {y : E4} (hf : DifferentiableAt ℝ f (spatial y))
    (v : E4) : fderiv ℝ (fun z => f (spatial z)) y v = fderiv ℝ f (spatial y) (spatial v) := by
  have h := (hf.hasFDerivAt.comp y (spacetime_L.hasFDerivAt (x := y))).fderiv
  exact congrFun (congrArg DFunLike.coe h) v

theorem spacetime_pd4_zero {f : E3 → ℝ} {y : E4} (hf : DifferentiableAt ℝ f (spatial y)) :
    pd4 0 (fun z => f (spatial z)) y = 0 := by
  rw [pd4, spacetime_fderiv_comp hf, spacetime_spatial_zero, map_zero]

theorem spacetime_pd4_succ {f : E3 → ℝ} {y : E4} (hf : DifferentiableAt ℝ f (spatial y))
    (i : Fin 3) : pd4 i.succ (fun z => f (spatial z)) y = pd univ i f (spatial y) := by
  rw [pd4, spacetime_fderiv_comp hf, spacetime_spatial_succ, spacetime_pd_univ]

theorem spacetime_pd4_const (μ : Fin 4) (c : ℝ) (y : E4) : pd4 μ (fun _ => c) y = 0 := by
  simp [pd4]

theorem spacetime_pd4_congr {f g : E4 → ℝ} {y : E4} (h : f =ᶠ[𝓝 y] g) (μ : Fin 4) :
    pd4 μ f y = pd4 μ g y := by
  rw [pd4, pd4, h.fderiv_eq]

/-! ### The static metric and its inverse -/

variable {V : E3 → ℝ} {G : MetricField} {y : E4}

theorem spacetime_g00 (V : E3 → ℝ) (G : MetricField) (y : E4) :
    staticMetric V G y 0 0 = -(V (spatial y)) ^ 2 := rfl

theorem spacetime_g0s (V : E3 → ℝ) (G : MetricField) (y : E4) (j : Fin 3) :
    staticMetric V G y 0 j.succ = 0 := rfl

theorem spacetime_gs0 (V : E3 → ℝ) (G : MetricField) (y : E4) (i : Fin 3) :
    staticMetric V G y i.succ 0 = 0 := rfl

theorem spacetime_gss (V : E3 → ℝ) (G : MetricField) (y : E4) (i j : Fin 3) :
    staticMetric V G y i.succ j.succ = G (spatial y) i j := rfl

/-- The inverse of the static metric. -/
def spacetime_inv (V : E3 → ℝ) (G : MetricField) (y : E4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons (-((V (spatial y)) ^ 2)⁻¹) fun _ => 0)
    fun i => Fin.cons 0 fun j => (G (spatial y))⁻¹ i j)

theorem spacetime_inv_eq (hdet : IsUnit (G (spatial y)).det) (hV : V (spatial y) ≠ 0) :
    (staticMetric V G y)⁻¹ = spacetime_inv V G y := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  rw [Matrix.mul_apply, spacetime_sum4]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp only [spacetime_g00, spacetime_gs0, mul_zero, Finset.sum_const_zero, add_zero]
    change -((V (spatial y)) ^ 2)⁻¹ * _ = _
    simp [hV]
  · simp only [spacetime_g0s, spacetime_gss, mul_zero, zero_add]
    change ∑ k : Fin 3, (0 : ℝ) * _ = _
    simp [(Fin.succ_ne_zero j).symm]
  · simp only [spacetime_g00, spacetime_gs0, mul_zero, Finset.sum_const_zero, add_zero]
    change (0 : ℝ) * _ = _
    simp
  · simp only [spacetime_g0s, spacetime_gss, mul_zero, zero_add]
    change ∑ k : Fin 3, (G (spatial y))⁻¹ i k * _ = _
    rw [spacetime_inv_mul hdet]
    simp [Matrix.one_apply]

/-! ### Christoffel symbols of the static metric at a point -/

/-- The first-order regularity used to compute the Christoffel symbols. -/
structure spacetime_Reg (V : E3 → ℝ) (G : MetricField) (x : E3) : Prop where
  det : IsUnit (G x).det
  ne : V x ≠ 0
  dV : DifferentiableAt ℝ V x
  dG : ∀ i j, DifferentiableAt ℝ (fun z => G z i j) x

theorem spacetime_pd_neg_sq {x : E3} (hV : DifferentiableAt ℝ V x) (i : Fin 3) :
    pd univ i (fun z => -(V z) ^ 2) x = -(2 * V x * pd univ i V x) := by
  have e : (fun z => -(V z) ^ 2) = fun z => (-1) * (V z * V z) := by funext z; ring
  rw [e, spacetime_pd_const_mul _ (hV.fun_mul hV), spacetime_pd_mul hV hV]
  ring

section
variable (h : spacetime_Reg V G (spatial y))
include h

theorem spacetime_d_0_00 : pd4 0 (fun z => staticMetric V G z 0 0) y = 0 :=
  spacetime_pd4_zero (f := fun z => -(V z) ^ 2) (h.dV.pow 2).neg

theorem spacetime_d_s_00 (i : Fin 3) : pd4 i.succ (fun z => staticMetric V G z 0 0) y
    = -(2 * V (spatial y) * pd univ i V (spatial y)) := by
  rw [← spacetime_pd_neg_sq h.dV]
  exact spacetime_pd4_succ (f := fun z => -(V z) ^ 2) (h.dV.pow 2).neg i

omit h in
theorem spacetime_d_0s (μ : Fin 4) (j : Fin 3) :
    pd4 μ (fun z => staticMetric V G z 0 j.succ) y = 0 := spacetime_pd4_const μ 0 y

omit h in
theorem spacetime_d_s0 (μ : Fin 4) (j : Fin 3) :
    pd4 μ (fun z => staticMetric V G z j.succ 0) y = 0 := spacetime_pd4_const μ 0 y

theorem spacetime_d_0_ss (i j : Fin 3) :
    pd4 0 (fun z => staticMetric V G z i.succ j.succ) y = 0 :=
  spacetime_pd4_zero (f := fun z => G z i j) (h.dG i j)

theorem spacetime_d_s_ss (k i j : Fin 3) :
    pd4 k.succ (fun z => staticMetric V G z i.succ j.succ) y
      = pd univ k (fun z => G z i j) (spatial y) :=
  spacetime_pd4_succ (f := fun z => G z i j) (h.dG i j) k

theorem spacetime_chr_zero (μ ν : Fin 4) : christoffel4 (staticMetric V G) 0 μ ν y
    = (1 / 2) * (-((V (spatial y)) ^ 2)⁻¹ *
      (pd4 μ (fun z => staticMetric V G z 0 ν) y + pd4 ν (fun z => staticMetric V G z 0 μ) y
        - pd4 0 (fun z => staticMetric V G z μ ν) y)) := by
  rw [christoffel4, spacetime_inv_eq h.det h.ne, spacetime_sum4]
  have : ∀ l : Fin 3, spacetime_inv V G y 0 l.succ = 0 := fun l => rfl
  simp only [this, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

theorem spacetime_chr_succ (k : Fin 3) (μ ν : Fin 4) :
    christoffel4 (staticMetric V G) k.succ μ ν y
    = (1 / 2) * ∑ l : Fin 3, (G (spatial y))⁻¹ k l *
      (pd4 μ (fun z => staticMetric V G z l.succ ν) y
        + pd4 ν (fun z => staticMetric V G z l.succ μ) y
        - pd4 l.succ (fun z => staticMetric V G z μ ν) y) := by
  rw [christoffel4, spacetime_inv_eq h.det h.ne, spacetime_sum4]
  have : spacetime_inv V G y k.succ 0 = 0 := rfl
  simp only [this, zero_mul, zero_add]
  rfl

theorem spacetime_chr_0_00 : christoffel4 (staticMetric V G) 0 0 0 y = 0 := by
  rw [spacetime_chr_zero h, spacetime_d_0_00 h]; simp

theorem spacetime_chr_0_0s (i : Fin 3) : christoffel4 (staticMetric V G) 0 0 i.succ y
    = pd univ i V (spatial y) * (V (spatial y))⁻¹ := by
  rw [spacetime_chr_zero h, spacetime_d_s_00 h, spacetime_d_0s]
  have := h.ne
  field_simp
  ring

theorem spacetime_chr_0_s0 (i : Fin 3) : christoffel4 (staticMetric V G) 0 i.succ 0 y
    = pd univ i V (spatial y) * (V (spatial y))⁻¹ := by
  rw [spacetime_chr_zero h, spacetime_d_s_00 h, spacetime_d_0s, spacetime_d_s0]
  have := h.ne
  field_simp
  ring

theorem spacetime_chr_0_ss (i j : Fin 3) :
    christoffel4 (staticMetric V G) 0 i.succ j.succ y = 0 := by
  rw [spacetime_chr_zero h, spacetime_d_0_ss h, spacetime_d_0s, spacetime_d_0s]; simp

theorem spacetime_chr_s_00 (k : Fin 3) : christoffel4 (staticMetric V G) k.succ 0 0 y
    = V (spatial y) * spacetime_F G V k (spatial y) := by
  rw [spacetime_chr_succ h, spacetime_F, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [spacetime_d_s0, spacetime_d_s_00 h]
  ring

theorem spacetime_chr_s_0s (k j : Fin 3) :
    christoffel4 (staticMetric V G) k.succ 0 j.succ y = 0 := by
  rw [spacetime_chr_succ h]
  simp only [spacetime_d_0_ss h, spacetime_d_s0, spacetime_d_0s]
  simp

theorem spacetime_chr_s_s0 (k j : Fin 3) :
    christoffel4 (staticMetric V G) k.succ j.succ 0 y = 0 := by
  rw [spacetime_chr_succ h]
  simp only [spacetime_d_0_ss h, spacetime_d_s0]
  simp

theorem spacetime_chr_s_ss (k i j : Fin 3) :
    christoffel4 (staticMetric V G) k.succ i.succ j.succ y
      = christoffel univ G k i j (spatial y) := by
  rw [spacetime_chr_succ h, christoffel]
  simp only [spacetime_d_s_ss h]

end

/-! ### Derivatives of the Christoffel symbols -/

theorem spacetime_reg_ev (hG : SmoothMetricAt G (spatial y)) (hV : ContDiffAt ℝ ∞ V (spatial y))
    (hV0 : 0 < V (spatial y)) : ∀ᶠ z in 𝓝 y, spacetime_Reg V G (spatial z) := by
  refine (spacetime_continuous_spatial.tendsto y).eventually
    (p := fun x => spacetime_Reg V G x) ?_
  have h1 : ∀ᶠ y in 𝓝 (spatial y), ∀ i j, DifferentiableAt ℝ (fun y => G y i j) y := by
    rw [eventually_all]; intro i
    rw [eventually_all]; intro j
    have : ContDiffAt ℝ 1 (fun y => G y i j) (spatial y) := (hG.smooth i j).of_le (by simp)
    filter_upwards [this.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have h2 : ∀ᶠ y in 𝓝 (spatial y), DifferentiableAt ℝ V y := by
    have : ContDiffAt ℝ 1 V (spatial y) := hV.of_le (by simp)
    filter_upwards [this.eventually (by simp)] with y hy using hy.differentiableAt (by simp)
  have h3 : ∀ᶠ y in 𝓝 (spatial y), 0 < V y := hV.continuousAt.eventually (lt_mem_nhds hV0)
  filter_upwards [h1, h2, h3, hG.posDef] with x hx1 hx2 hx3 hx4
  exact ⟨hx4.det_pos.ne'.isUnit, hx3.ne', hx2, hx1⟩

section
variable (hG : SmoothMetricAt G (spatial y)) (hV : ContDiffAt ℝ ∞ V (spatial y))
  (hV0 : 0 < V (spatial y))
include hG hV hV0

theorem spacetime_dchr_zero {κ μ ν : Fin 4} {f : E3 → ℝ} (hf : ContDiffAt ℝ ∞ f (spatial y))
    (h : ∀ z, spacetime_Reg V G (spatial z) →
      christoffel4 (staticMetric V G) κ μ ν z = f (spatial z)) :
    pd4 0 (christoffel4 (staticMetric V G) κ μ ν) y = 0 := by
  have hev : christoffel4 (staticMetric V G) κ μ ν =ᶠ[𝓝 y] fun z => f (spatial z) := by
    filter_upwards [spacetime_reg_ev hG hV hV0] with z hz using h z hz
  rw [spacetime_pd4_congr hev, spacetime_pd4_zero (hf.differentiableAt (by simp))]

theorem spacetime_dchr_succ {κ μ ν : Fin 4} {f : E3 → ℝ} (hf : ContDiffAt ℝ ∞ f (spatial y))
    (h : ∀ z, spacetime_Reg V G (spatial z) →
      christoffel4 (staticMetric V G) κ μ ν z = f (spatial z)) (i : Fin 3) :
    pd4 i.succ (christoffel4 (staticMetric V G) κ μ ν) y = pd univ i f (spatial y) := by
  have hev : christoffel4 (staticMetric V G) κ μ ν =ᶠ[𝓝 y] fun z => f (spatial z) := by
    filter_upwards [spacetime_reg_ev hG hV hV0] with z hz using h z hz
  rw [spacetime_pd4_congr hev, spacetime_pd4_succ (hf.differentiableAt (by simp))]

theorem spacetime_dchr_vanish (ρ : Fin 4) {κ μ ν : Fin 4}
    (h : ∀ z, spacetime_Reg V G (spatial z) → christoffel4 (staticMetric V G) κ μ ν z = 0) :
    pd4 ρ (christoffel4 (staticMetric V G) κ μ ν) y = 0 := by
  have hev : christoffel4 (staticMetric V G) κ μ ν =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [spacetime_reg_ev hG hV hV0] with z hz using h z hz
  rw [spacetime_pd4_congr hev, spacetime_pd4_const]

/-! ### Ricci tensor of the static metric -/

set_option linter.unusedSimpArgs false in
theorem spacetime_ricci_00 : ricci4 (staticMetric V G) 0 0 y
    = V (spatial y) * laplacian univ G V (spatial y) := by
  have r : spacetime_Reg V G (spatial y) := (spacetime_reg_ev hG hV hV0).self_of_nhds
  have hF := spacetime_contDiffAt_F hG hV
  have dV : DifferentiableAt ℝ V (spatial y) := r.dV
  have d1 : ∀ k : Fin 3, pd4 k.succ (christoffel4 (staticMetric V G) k.succ 0 0) y
      = pd univ k V (spatial y) * spacetime_F G V k (spatial y)
        + V (spatial y) * pd univ k (spacetime_F G V k) (spatial y) := fun k => by
    rw [spacetime_dchr_succ hG hV hV0 (hV.mul (hF k)) (fun z hz => spacetime_chr_s_00 hz k) k,
      ← spacetime_pd_mul dV ((hF k).differentiableAt (by simp))]
  have d0 : ∀ ρ, pd4 ρ (christoffel4 (staticMetric V G) 0 0 0) y = 0 := fun ρ =>
    spacetime_dchr_vanish hG hV hV0 ρ fun z hz => spacetime_chr_0_00 hz
  have d2 : ∀ k : Fin 3, pd4 0 (christoffel4 (staticMetric V G) k.succ 0 k.succ) y = 0 := fun k =>
    spacetime_dchr_vanish hG hV hV0 0 fun z hz => spacetime_chr_s_0s hz k k
  rw [ricci4]
  simp only [spacetime_sum4, d0, d1, d2, spacetime_chr_0_00 r, spacetime_chr_0_0s r,
    spacetime_chr_0_s0 r, spacetime_chr_0_ss r, spacetime_chr_s_00 r, spacetime_chr_s_0s r,
    spacetime_chr_s_s0 r, spacetime_chr_s_ss r]
  rw [← spacetime_div hG hV]
  have := r.ne
  simp only [Fin.sum_univ_three]
  field_simp
  ring

set_option linter.unusedSimpArgs false in
theorem spacetime_ricci_0s (i : Fin 3) : ricci4 (staticMetric V G) 0 i.succ y = 0 := by
  have r : spacetime_Reg V G (spatial y) := (spacetime_reg_ev hG hV hV0).self_of_nhds
  have hq : ContDiffAt ℝ ∞ (fun x => pd univ i V x * (V x)⁻¹) (spatial y) :=
    (spacetime_contDiffAt_pd hV i).mul (hV.inv hV0.ne')
  have d1 : pd4 0 (christoffel4 (staticMetric V G) 0 0 i.succ) y = 0 :=
    spacetime_dchr_zero hG hV hV0 hq (fun z hz => spacetime_chr_0_0s hz i)
  have d0 : ∀ ρ, pd4 ρ (christoffel4 (staticMetric V G) 0 0 0) y = 0 := fun ρ =>
    spacetime_dchr_vanish hG hV hV0 ρ fun z hz => spacetime_chr_0_00 hz
  have d2 : ∀ ρ, ∀ k j : Fin 3, pd4 ρ (christoffel4 (staticMetric V G) k.succ 0 j.succ) y = 0 :=
    fun ρ k j => spacetime_dchr_vanish hG hV hV0 ρ fun z hz => spacetime_chr_s_0s hz k j
  rw [ricci4]
  simp only [spacetime_sum4, d0, d1, d2, spacetime_chr_0_00 r, spacetime_chr_0_0s r,
    spacetime_chr_0_s0 r, spacetime_chr_0_ss r, spacetime_chr_s_00 r, spacetime_chr_s_0s r,
    spacetime_chr_s_s0 r, spacetime_chr_s_ss r]
  simp

set_option linter.unusedSimpArgs false in
theorem spacetime_ricci_s0 (i : Fin 3) : ricci4 (staticMetric V G) i.succ 0 y = 0 := by
  have r : spacetime_Reg V G (spatial y) := (spacetime_reg_ev hG hV hV0).self_of_nhds
  have hq : ContDiffAt ℝ ∞ (fun x => pd univ i V x * (V x)⁻¹) (spatial y) :=
    (spacetime_contDiffAt_pd hV i).mul (hV.inv hV0.ne')
  have d1 : pd4 0 (christoffel4 (staticMetric V G) 0 i.succ 0) y = 0 :=
    spacetime_dchr_zero hG hV hV0 hq (fun z hz => spacetime_chr_0_s0 hz i)
  have d2 : ∀ ρ, ∀ k j : Fin 3, pd4 ρ (christoffel4 (staticMetric V G) k.succ j.succ 0) y = 0 :=
    fun ρ k j => spacetime_dchr_vanish hG hV hV0 ρ fun z hz => spacetime_chr_s_s0 hz k j
  have d3 : ∀ k j : Fin 3, pd4 0 (christoffel4 (staticMetric V G) k.succ i.succ j.succ) y = 0 :=
    fun k j => spacetime_dchr_zero hG hV hV0
      (spacetime_contDiffAt_christoffel hG.smooth (spacetime_det_ne hG) k i j)
      (fun z hz => spacetime_chr_s_ss hz k i j)
  rw [ricci4]
  simp only [spacetime_sum4, d1, d2, d3, spacetime_chr_0_00 r, spacetime_chr_0_0s r,
    spacetime_chr_0_s0 r, spacetime_chr_0_ss r, spacetime_chr_s_00 r, spacetime_chr_s_0s r,
    spacetime_chr_s_s0 r, spacetime_chr_s_ss r]
  simp

set_option linter.unusedSimpArgs false in
theorem spacetime_ricci_ss (i j : Fin 3) : ricci4 (staticMetric V G) i.succ j.succ y
    = ricci univ G i j (spatial y)
      - (V (spatial y))⁻¹ * hessian univ G V i j (spatial y) := by
  have r : spacetime_Reg V G (spatial y) := (spacetime_reg_ev hG hV hV0).self_of_nhds
  have hd := spacetime_contDiffAt_pd hV i
  have hq : ContDiffAt ℝ ∞ (fun x => pd univ i V x * (V x)⁻¹) (spatial y) :=
    hd.mul (hV.inv hV0.ne')
  have hΓ := spacetime_contDiffAt_christoffel hG.smooth (spacetime_det_ne hG)
  have d0 : pd4 0 (christoffel4 (staticMetric V G) 0 i.succ j.succ) y = 0 :=
    spacetime_dchr_vanish hG hV hV0 0 fun z hz => spacetime_chr_0_ss hz i j
  have d1 : pd4 j.succ (christoffel4 (staticMetric V G) 0 i.succ 0) y
      = pd univ i (pd univ j V) (spatial y) * (V (spatial y))⁻¹
        - pd univ i V (spatial y) * (pd univ j V (spatial y) / V (spatial y) ^ 2) := by
    rw [spacetime_dchr_succ hG hV hV0 hq (fun z hz => spacetime_chr_0_s0 hz i) j,
      spacetime_pd_mul (hd.differentiableAt (by simp)) (r.dV.fun_inv r.ne),
      spacetime_pd_inv r.dV r.ne, spacetime_pd_comm hV]
    ring
  have d2 : ∀ m k a b : Fin 3, pd4 m.succ (christoffel4 (staticMetric V G) k.succ a.succ b.succ) y
      = pd univ m (christoffel univ G k a b) (spatial y) := fun m k a b =>
    spacetime_dchr_succ hG hV hV0 (hΓ k a b) (fun z hz => spacetime_chr_s_ss hz k a b) m
  rw [ricci4, ricci, hessian]
  simp only [spacetime_sum4, d0, d1, d2, spacetime_chr_0_00 r, spacetime_chr_0_0s r,
    spacetime_chr_0_s0 r, spacetime_chr_0_ss r, spacetime_chr_s_00 r, spacetime_chr_s_0s r,
    spacetime_chr_s_s0 r, spacetime_chr_s_ss r]
  have := r.ne
  simp only [Fin.sum_univ_three]
  field_simp
  ring

end

/-- `Ric(-V² dt² + γ) = 0` is equivalent to the static vacuum equations. -/
theorem ricciFlat_staticMetric_iff {V : E3 → ℝ} {G : MetricField} {y : E4}
    (hG : SmoothMetricAt G (spatial y)) (hV : ContDiffAt ℝ ∞ V (spatial y))
    (hV0 : 0 < V (spatial y)) :
    (∀ μ ν, ricci4 (staticMetric V G) μ ν y = 0) ↔
      laplacian univ G V (spatial y) = 0 ∧
        ∀ i j, ricci univ G i j (spatial y) = (V (spatial y))⁻¹ *
          hessian univ G V i j (spatial y) := by
  constructor
  · intro h
    refine ⟨?_, fun i j => ?_⟩
    · have := h 0 0
      rw [spacetime_ricci_00 hG hV hV0] at this
      exact (mul_eq_zero.mp this).resolve_left hV0.ne'
    · have := h i.succ j.succ
      rw [spacetime_ricci_ss hG hV hV0] at this
      exact sub_eq_zero.mp this
  · rintro ⟨h0, h⟩ μ ν
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · rw [spacetime_ricci_00 hG hV hV0, h0, mul_zero]
    · exact spacetime_ricci_0s hG hV hV0 j
    · exact spacetime_ricci_s0 hG hV hV0 i
    · rw [spacetime_ricci_ss hG hV hV0, h i j, sub_self]

end StaticUniqueness
