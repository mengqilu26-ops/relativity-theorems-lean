import Smarr.Conservation
import Smarr.FormSmooth
import Smarr.Stokes
import Smarr.Horizon
/-! # The Smarr formula for stationary axisymmetric vacuum black holes, in a coordinate region -/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Smarr

/-- The horizon Killing field `χ = ξ + Ω ψ`. -/
def horizonField (ξ ψ : R4 → R4) (Ω : ℝ) : R4 → R4 := fun x => ξ x + Ω • ψ x

/-- The unit sphere in `ℝ³`, the inner boundary of `Ext`. -/
def S2 : Set R3 := {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1}

/-- The exterior of a vacuum black hole with two Killing fields `ξ` (stationary) and `ψ` (axial),
whose horizon is a Killing horizon of `χ = ξ + Ω ψ` with surface gravity `κ`.

* `g` is a smooth Lorentzian metric on an open set `U ⊆ ℝ⁴`;
* `Φ`, defined near `Ext = {|x| ≥ 1} ⊆ ℝ³`, is a smooth map whose inner boundary `H = Φ {|x| = 1}`
  is a cross-section of the horizon.  It is meant to be a spatial slice running out to infinity; that
  it is spacelike, embedded or unbounded is not required, since the proof does not use it;
* the Ricci tensor vanishes along the slice. -/
structure IsVacuumBlackHole (U : Set R4) (g : R4 → Mat4) (ξ ψ : R4 → R4) (N : Set R3)
    (Φ : R3 → R4) (Ω κ : ℝ) : Prop where
  isOpen_U : IsOpen U
  smooth_g : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U
  lorentzian : ∀ x ∈ U, IsLorentzian (g x)
  smooth_ξ : ∀ a, ContDiffOn ℝ ∞ (fun x => ξ x a) U
  smooth_ψ : ∀ a, ContDiffOn ℝ ∞ (fun x => ψ x a) U
  /-- `ξ` is a Killing field: `L_ξ g = 0`. -/
  killing_ξ : ∀ x ∈ U, ∀ a b, lieMetric g ξ a b x = 0
  /-- `ψ` is a Killing field: `L_ψ g = 0`. -/
  killing_ψ : ∀ x ∈ U, ∀ a b, lieMetric g ψ a b x = 0
  isOpen_N : IsOpen N
  ext_subset : Ext ⊆ N
  smooth_Φ : ContDiffOn ℝ ∞ Φ N
  mapsTo : Set.MapsTo Φ N U
  /-- The vacuum Einstein equation on the slice. -/
  vacuum : ∀ x ∈ Ext, ∀ b c, ricci g b c (Φ x) = 0
  /-- `χ` is null on `H`. -/
  null : ∀ x ∈ S2, ip (g (Φ x)) (horizonField ξ ψ Ω (Φ x)) (horizonField ξ ψ Ω (Φ x)) = 0
  /-- `χ` is orthogonal to `H`: it is the null normal of the horizon, and `H` lies in it. -/
  normal : ∀ x ∈ S2, ∀ u : R3, x ⬝ᵥ u = 0 →
    ip (g (Φ x)) (horizonField ξ ψ Ω (Φ x)) (fderiv ℝ Φ x u) = 0
  /-- `κ` is the surface gravity: `∇ₐ(χ·χ) = -2κ χₐ` on `H`. -/
  surface_gravity : ∀ x ∈ S2, IsSurfaceGravityAt g (horizonField ξ ψ Ω) κ (Φ x)
  /-- `χ · ∂Φ/∂|x| > 0` on `H`.  For future-directed `χ` on a future horizon, this says that the slice
  leaves `H` towards the exterior. -/
  outward : ∀ x ∈ S2, 0 < ip (g (Φ x)) (horizonField ξ ψ Ω (Φ x)) (fderiv ℝ Φ x x)
  /-- Orientation convention: `(χ, ∂₁Φ, ∂₂Φ, ∂₃Φ)` is a positively oriented frame on `H`, that is
  `χ` points to the future side of the slice. -/
  oriented : ∀ x ∈ S2, 0 < (Matrix.of ![horizonField ξ ψ Ω (Φ x), fderiv ℝ Φ x (Pi.single 0 1),
    fderiv ℝ Φ x (Pi.single 1 1), fderiv ℝ Φ x (Pi.single 2 1)]).det

/-- Komar mass inside the sphere of radius `r`: `-(1/8π) ∮_{S_r} ⋆dξ♭`. -/
def komarMass (g : R4 → Mat4) (ξ : R4 → R4) (Φ : R3 → R4) (r : ℝ) : ℝ :=
  -(1 / (8 * Real.pi)) * komarFlux g ξ Φ r

/-- Komar angular momentum inside the sphere of radius `r`: `(1/16π) ∮_{S_r} ⋆dψ♭`. -/
def komarAngularMomentum (g : R4 → Mat4) (ψ : R4 → R4) (Φ : R3 → R4) (r : ℝ) : ℝ :=
  1 / (16 * Real.pi) * komarFlux g ψ Φ r

/-! ### Algebra of Lorentzian matrices -/

theorem IsLorentzian.det_neg {G : Mat4} (h : IsLorentzian G) : G.det < 0 := by
  obtain ⟨P, hP, hG⟩ := h
  have h1 := congrArg Matrix.det hG
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h1
  simp [Fin.prod_univ_four] at h1
  have h2 : 0 < P.det ^ 2 := by positivity
  nlinarith

theorem IsLorentzian.isSymm {G : Mat4} (h : IsLorentzian G) : G.IsSymm := by
  obtain ⟨P, hP, hG⟩ := h
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have h1 : (Pᵀ * G * P)ᵀ = Pᵀ * G * P := by rw [hG, Matrix.diagonal_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    at h1
  have hut : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  have h2 := congrArg (fun A => A * P⁻¹) h1
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] at h2
  have h3 := congrArg (fun A => (Pᵀ)⁻¹ * A) h2
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hut, Matrix.one_mul] at h3
  exact h3

theorem sph_mem_Ext {r : ℝ} (hr : 1 ≤ r) (θ φ : ℝ) : sph r θ φ ∈ Ext := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  have h3 : sph r θ φ 0 ^ 2 + sph r θ φ 1 ^ 2 + sph r θ φ 2 ^ 2 = r ^ 2 := by
    simp only [sph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (r ^ 2 * Real.sin θ ^ 2) * h2 + r ^ 2 * h1
  simp only [Ext, Set.mem_ofPred_eq, h3]
  nlinarith

/-! ### The Komar form as a closed two-form -/

section
variable {U : Set R4} {g : R4 → Mat4} {ξ ψ : R4 → R4} {N : Set R3} {Φ : R3 → R4} {Ω κ : ℝ}

/-- The density `√|det g|`. -/
def dens (g : R4 → Mat4) (x : R4) : ℝ := √|(g x).det|

theorem dens_sq (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) {x : R4} (hx : x ∈ U) :
    dens g x ^ 2 = -(g x).det := by
  have := (h.lorentzian x hx).det_neg
  rw [dens, Real.sq_sqrt (abs_nonneg _), abs_of_neg this]

theorem dens_pos (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) {x : R4} (hx : x ∈ U) :
    0 < dens g x :=
  Real.sqrt_pos.mpr (abs_pos.mpr (h.lorentzian x hx).det_neg.ne)

theorem smooth_dens (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) : ContDiffOn ℝ ∞ (dens g) U := by
  have hdet : ContDiffOn ℝ ∞ (fun x => -(g x).det) U := by
    simp only [Matrix.det_apply]
    refine ContDiffOn.neg (ContDiffOn.sum fun σ _ => ContDiffOn.const_smul _ ?_)
    exact contDiffOn_prod fun i _ => h.smooth_g _ _
  have : ∀ x ∈ U, dens g x = √(-(g x).det) := fun x hx => by
    rw [dens, abs_of_neg (h.lorentzian x hx).det_neg]
  refine (hdet.sqrt fun x hx => ?_).congr this
  exact (neg_pos.mpr (h.lorentzian x hx).det_neg).ne'

/-- For either Killing field `ζ`, the pullback of `⋆dζ♭` to the slice is a smooth two-form near
`Ext`, closed on `Ext`. -/
theorem exists_pullback (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) {ζ : R4 → R4}
    (hζ : ∀ a, ContDiffOn ℝ ∞ (fun x => ζ x a) U)
    (hK : ∀ x ∈ U, ∀ a b, lieMetric g ζ a b x = 0) :
    ∃ β : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ β N ∧ (∀ x ∈ Ext, extDeriv β x = 0) ∧
      ∀ x u v, β x ![u, v] = komarForm g ζ (Φ x) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) := by
  obtain ⟨K, hK1, hK2, hK3⟩ := exists_closed_komarForm U h.isOpen_U g ζ (dens g) h.smooth_g
    (fun x hx => (h.lorentzian x hx).isSymm) (smooth_dens h) (fun x hx => dens_sq h hx)
    (fun x hx => (dens_pos h hx).ne') hζ hK
  refine ⟨fun x => (K (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x), ?_, ?_, ?_⟩
  · intro x hx
    have hN := h.isOpen_N.mem_nhds hx
    have hΦ : ContDiffAt ℝ ∞ Φ x := (h.smooth_Φ x hx).contDiffAt hN
    have h1 : ContDiffAt ℝ ∞ (fun x => K (Φ x)) x :=
      ((hK2 _ (h.mapsTo hx)).contDiffAt (h.isOpen_U.mem_nhds (h.mapsTo hx))).comp x hΦ
    have h2 : ContDiffAt ℝ ∞ (fderiv ℝ Φ) x := hΦ.fderiv_right (by simp)
    exact (contDiffAt_compCLM h1 h2).contDiffWithinAt
  · intro x hx
    have hN := h.isOpen_N.mem_nhds (h.ext_subset hx)
    have hΦ : ContDiffAt ℝ ∞ Φ x := (h.smooth_Φ x (h.ext_subset hx)).contDiffAt hN
    have hxU := h.mapsTo (h.ext_subset hx)
    have h1 : DifferentiableAt ℝ K (Φ x) :=
      ((hK2 _ hxU).contDiffAt (h.isOpen_U.mem_nhds hxU)).differentiableAt (by simp)
    rw [extDeriv_pullback h1 hΦ (by simp)]
    rw [hK3 _ hxU (h.vacuum x hx)]
    rfl
  · intro x u v
    rw [komarForm, ← dens, ← hK1]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    ext i
    fin_cases i <;> rfl

/-- `(θ,φ) ↦ β (sph r θ φ) (∂_θ, ∂_φ)` is continuous for a two-form `β` continuous near the sphere. -/
theorem continuous_flux_integrand {β : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ContDiffOn ℝ ∞ β N)
    (hN : Ext ⊆ N) {r : ℝ} (hr : 1 ≤ r) :
    Continuous fun q : ℝ × ℝ => β (sph r q.1 q.2) ![eθ r q.1 q.2, eφ r q.1 q.2] := by
  have hs : Continuous fun q : ℝ × ℝ => sph r q.1 q.2 := by
    unfold sph
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have h1 : Continuous fun q : ℝ × ℝ => eθ r q.1 q.2 := by
    unfold eθ
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have h2 : Continuous fun q : ℝ × ℝ => eφ r q.1 q.2 := by
    unfold eφ
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hmem : ∀ q : ℝ × ℝ, sph r q.1 q.2 ∈ N := fun q => hN (sph_mem_Ext hr _ _)
  have h3 : Continuous fun q : ℝ × ℝ => β (sph r q.1 q.2) :=
    hβ.continuousOn.comp_continuous hs hmem
  have h4 : Continuous fun q : ℝ × ℝ => (![eθ r q.1 q.2, eφ r q.1 q.2] : Fin 2 → R3) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simpa
  exact h3.eval h4

theorem komarFlux_eq (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) {ζ : R4 → R4}
    (hζ : ∀ a, ContDiffOn ℝ ∞ (fun x => ζ x a) U)
    (hK : ∀ x ∈ U, ∀ a b, lieMetric g ζ a b x = 0) {r : ℝ} (hr : 1 ≤ r) :
    komarFlux g ζ Φ r = komarFlux g ζ Φ 1 := by
  obtain ⟨β, h1, h2, h3⟩ := exists_pullback h hζ hK
  have := flux_eq_of_closed N h.isOpen_N h.ext_subset β h1 h2 r hr
  simp only [h3] at this
  exact this

theorem continuous_komar_integrand (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) {ζ : R4 → R4}
    (hζ : ∀ a, ContDiffOn ℝ ∞ (fun x => ζ x a) U)
    (hK : ∀ x ∈ U, ∀ a b, lieMetric g ζ a b x = 0) {r : ℝ} (hr : 1 ≤ r) :
    Continuous fun q : ℝ × ℝ =>
      komarForm g ζ (Φ (sph r q.1 q.2)) (tθ Φ r q.1 q.2) (tφ Φ r q.1 q.2) := by
  obtain ⟨β, h1, h2, h3⟩ := exists_pullback h hζ hK
  have := continuous_flux_integrand h1 h.ext_subset hr
  simp only [h3] at this
  exact this

end

/-! ### The Komar integral of the horizon Killing field over the horizon -/
section
variable {U : Set R4} {g : R4 → Mat4} {ξ ψ : R4 → R4} {N : Set R3} {Φ : R3 → R4} {Ω κ : ℝ}

theorem pd_add_smul {f k : R4 → ℝ} {x : R4} (c : ℝ) (hf : DifferentiableAt ℝ f x)
    (hk : DifferentiableAt ℝ k x) (a : Fin 4) :
    pd a (fun y => f y + c * k y) x = pd a f x + c * pd a k x := by
  unfold pd
  rw [fderiv_fun_add hf (hk.const_mul c), fderiv_const_mul hk]
  simp

theorem horizonField_apply (x : R4) (a : Fin 4) :
    horizonField ξ ψ Ω x a = ξ x a + Ω * ψ x a := by simp [horizonField]

theorem lieMetric_horizonField {x : R4} (h1 : ∀ a, DifferentiableAt ℝ (fun x => ξ x a) x)
    (h2 : ∀ a, DifferentiableAt ℝ (fun x => ψ x a) x) (a b : Fin 4) :
    lieMetric g (horizonField ξ ψ Ω) a b x = lieMetric g ξ a b x + Ω * lieMetric g ψ a b x := by
  unfold lieMetric
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [horizonField_apply]
  rw [pd_add_smul Ω (h1 c) (h2 c), pd_add_smul Ω (h1 c) (h2 c)]
  ring

theorem dFlat_horizonField {x : R4} (hg : ∀ a b, DifferentiableAt ℝ (fun x => g x a b) x)
    (h1 : ∀ a, DifferentiableAt ℝ (fun x => ξ x a) x)
    (h2 : ∀ a, DifferentiableAt ℝ (fun x => ψ x a) x) :
    dFlat g (horizonField ξ ψ Ω) x = dFlat g ξ x + Ω • dFlat g ψ x := by
  have hd : ∀ ζ : R4 → R4, (∀ a, DifferentiableAt ℝ (fun x => ζ x a) x) → ∀ a,
      DifferentiableAt ℝ (flat g ζ a) x := fun ζ hζ a => by
    unfold flat
    exact DifferentiableAt.fun_sum fun b _ => (hg a b).mul (hζ b)
  have hf : ∀ a, flat g (horizonField ξ ψ Ω) a = fun y => flat g ξ a y + Ω * flat g ψ a y := by
    intro a
    ext y
    simp only [flat, horizonField_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  ext a b
  simp only [dFlat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hf]
  rw [pd_add_smul Ω (hd ξ h1 b) (hd ψ h2 b), pd_add_smul Ω (hd ξ h1 a) (hd ψ h2 a)]
  ring

theorem hodge2_add_smul (w Ω : ℝ) (G F₁ F₂ : Mat4) (u v : R4) :
    hodge2 w G (F₁ + Ω • F₂) u v = hodge2 w G F₁ u v + Ω * hodge2 w G F₂ u v := by
  unfold hodge2
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem det_frame (X : R4) (L : R3 →L[ℝ] R4) (x u v : R3) :
    (Matrix.of ![X, L x, L u, L v]).det =
      (Matrix.of ![x, u, v]).det *
        (Matrix.of ![X, L (Pi.single 0 1), L (Pi.single 1 1), L (Pi.single 2 1)]).det := by
  have hL : ∀ y : R3, L y = y 0 • L (Pi.single 0 1) + y 1 • L (Pi.single 1 1)
      + y 2 • L (Pi.single 2 1) := by
    intro y
    have : y = y 0 • (Pi.single 0 1 : R3) + y 1 • (Pi.single 1 1 : R3)
        + y 2 • (Pi.single 2 1 : R3) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul]
  rw [hL x, hL u, hL v]
  generalize L (Pi.single 0 1) = A
  generalize L (Pi.single 1 1) = B
  generalize L (Pi.single 2 1) = C
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  ring

theorem det_sph (r θ φ : ℝ) :
    (Matrix.of ![sph r θ φ, eθ r θ φ, eφ r θ φ]).det = r ^ 3 * Real.sin θ := by
  simp only [sph, eθ, eφ, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (r ^ 3 * Real.sin θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2)) *
      Real.sin_sq_add_cos_sq φ + (r ^ 3 * Real.sin θ) * Real.sin_sq_add_cos_sq θ

/-- The horizon Komar integrand is `-2κ` times the area element. -/
theorem horizon_integrand (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) {θ φ : ℝ}
    (hθ : 0 ≤ Real.sin θ) :
    komarForm g ξ (Φ (sph 1 θ φ)) (tθ Φ 1 θ φ) (tφ Φ 1 θ φ)
      + Ω * komarForm g ψ (Φ (sph 1 θ φ)) (tθ Φ 1 θ φ) (tφ Φ 1 θ φ) =
    -2 * κ * √(ip (g (Φ (sph 1 θ φ))) (tθ Φ 1 θ φ) (tθ Φ 1 θ φ)
        * ip (g (Φ (sph 1 θ φ))) (tφ Φ 1 θ φ) (tφ Φ 1 θ φ)
      - ip (g (Φ (sph 1 θ φ))) (tθ Φ 1 θ φ) (tφ Φ 1 θ φ) ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  have hsc' := Real.sin_sq_add_cos_sq φ
  have hS : sph 1 θ φ ∈ S2 := by
    simp only [S2, Set.mem_ofPred_eq, sph, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (Real.sin θ ^ 2) * hsc' + hsc
  have hxN : sph 1 θ φ ∈ N := h.ext_subset (sph_mem_Ext le_rfl _ _)
  have hp : Φ (sph 1 θ φ) ∈ U := h.mapsTo hxN
  have hnhds := h.isOpen_U.mem_nhds hp
  have hg : ∀ a b, DifferentiableAt ℝ (fun x => g x a b) (Φ (sph 1 θ φ)) := fun a b =>
    ((h.smooth_g a b _ hp).contDiffAt hnhds).differentiableAt (by simp)
  have h1 : ∀ a, DifferentiableAt ℝ (fun x => ξ x a) (Φ (sph 1 θ φ)) := fun a =>
    ((h.smooth_ξ a _ hp).contDiffAt hnhds).differentiableAt (by simp)
  have h2 : ∀ a, DifferentiableAt ℝ (fun x => ψ x a) (Φ (sph 1 θ φ)) := fun a =>
    ((h.smooth_ψ a _ hp).contDiffAt hnhds).differentiableAt (by simp)
  have hχ : ∀ a, DifferentiableAt ℝ (fun x => horizonField ξ ψ Ω x a) (Φ (sph 1 θ φ)) := by
    intro a
    simp only [horizonField_apply]
    exact (h1 a).add ((h2 a).const_mul Ω)
  have hK : ∀ a b, lieMetric g (horizonField ξ ψ Ω) a b (Φ (sph 1 θ φ)) = 0 := fun a b => by
    rw [lieMetric_horizonField h1 h2, h.killing_ξ _ hp, h.killing_ψ _ hp]; simp
  have hsymm : ∀ᶠ x in nhds (Φ (sph 1 θ φ)), (g x).IsSymm := by
    filter_upwards [hnhds] with x hx using (h.lorentzian x hx).isSymm
  unfold komarForm
  rw [← hodge2_add_smul, ← dFlat_horizonField hg h1 h2]
  change hodge2 (dens g _) _ _ _ _ = _
  refine hodge2_horizon (dens g (Φ (sph 1 θ φ))) κ (g (Φ (sph 1 θ φ))) _
    (horizonField ξ ψ Ω (Φ (sph 1 θ φ))) (fderiv ℝ Φ (sph 1 θ φ) (sph 1 θ φ)) _ _
    (h.lorentzian _ hp).isSymm (dens_pos h hp) (dens_sq h hp) (dFlat_antisymm g _ _)
    (dFlat_contract_of_killing g _ κ _ hg hχ hsymm hK (h.surface_gravity _ hS))
    (h.null _ hS) (h.normal _ hS _ ?_) (h.normal _ hS _ ?_) (h.outward _ hS) ?_
  · simp only [dotProduct, Fin.sum_univ_three, sph, eθ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linear_combination (Real.sin θ * Real.cos θ) * hsc'
  · simp only [dotProduct, Fin.sum_univ_three, sph, eφ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · unfold tθ tφ
    rw [det_frame, det_sph]
    have := h.oriented _ hS
    positivity

theorem horizon_flux (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) :
    komarFlux g ξ Φ 1 + Ω * komarFlux g ψ Φ 1 = -2 * κ * area g Φ 1 := by
  have hc1 := continuous_komar_integrand h h.smooth_ξ h.killing_ξ le_rfl
  have hc2 := continuous_komar_integrand h h.smooth_ψ h.killing_ψ le_rfl
  unfold komarFlux area
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun φ _ =>
        horizon_integrand h (Real.sin_nonneg_of_mem_Icc hθ)
    · exact (hc1.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _
    · exact ((hc2.comp (Continuous.prodMk_right θ)).const_mul Ω).intervalIntegrable _ _
  · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc1 _ _
      ).intervalIntegrable _ _
  · exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc2 _ _
      ).const_mul Ω).intervalIntegrable _ _

end

/-- **Smarr's mass formula** (Bardeen–Carter–Hawking), coordinate form.  The Komar mass `M` and
Komar angular momentum `J`, defined as limits of the Komar integrals over `S_r` as `r → ∞`, exist
and satisfy `M = 2 Ω_H J + κ A / 4π`, where `A` is the area of the horizon cross-section. -/
theorem smarr_formula_coordinates {U : Set R4} {g : R4 → Mat4} {ξ ψ : R4 → R4} {N : Set R3}
    {Φ : R3 → R4} {Ω κ : ℝ} (h : IsVacuumBlackHole U g ξ ψ N Φ Ω κ) :
    ∃ M J : ℝ, Tendsto (komarMass g ξ Φ) atTop (𝓝 M) ∧
      Tendsto (komarAngularMomentum g ψ Φ) atTop (𝓝 J) ∧
      M = 2 * Ω * J + κ * area g Φ 1 / (4 * Real.pi) := by
  have hπ := Real.pi_pos
  have h1 : ∀ᶠ r in atTop, komarMass g ξ Φ 1 = komarMass g ξ Φ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [komarMass, komarMass, komarFlux_eq h h.smooth_ξ h.killing_ξ hr]
  have h2 : ∀ᶠ r in atTop, komarAngularMomentum g ψ Φ 1 = komarAngularMomentum g ψ Φ r := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [komarAngularMomentum, komarAngularMomentum, komarFlux_eq h h.smooth_ψ h.killing_ψ hr]
  refine ⟨komarMass g ξ Φ 1, komarAngularMomentum g ψ Φ 1, tendsto_const_nhds.congr' h1,
    tendsto_const_nhds.congr' h2, ?_⟩
  have h3 := horizon_flux h
  rw [komarMass, komarAngularMomentum]
  have h4 : komarFlux g ξ Φ 1 = -2 * κ * area g Φ 1 - Ω * komarFlux g ψ Φ 1 := by linarith
  rw [h4]
  field_simp
  ring

end Smarr
