import Smarr.KerrNewmanKomar
import Smarr.EinsteinMaxwellCert

/-!
# Kerr–Newman solves the source-free Einstein–Maxwell equations

For the metric `KerrNewman.metric M a Q` (ingoing coordinates `(v, r, θ, φ)`) and the potential
`KerrNewman.potential a Q` which are used in the Smarr formula, with `F = dA = KerrNewman.maxwell a Q`:

* `∇_μ F^{μν} = 0`;
* `R_{μν} = 2 (F_{μα} F_ν{}^α - ¼ g_{μν} F_{αβ} F^{αβ})`, equivalently
  `R_{μν} - ½ R g_{μν} = 8π T_{μν}` with the Gaussian stress tensor
  `T_{μν} = (1/4π) (F_{μα} F_ν{}^α - ¼ g_{μν} F_{αβ} F^{αβ})`.

Units: `G = c = 1` and Gaussian charge, that is `Q = (1/4π) ∮ ⋆F` (`tendsto_charge`).

The equations hold for all real `M, a, Q` at every point with `Σ = r² + a² cos² θ ≠ 0` and
`sin θ ≠ 0`. So the horizons `Δ = 0` and the region `r ≤ 0` off the ring are included. The ring `Σ = 0`
is the curvature singularity; on the axis `sin θ = 0` the chart degenerates (`det g = 0`), and nothing
is asserted there.
-/

open Matrix Filter Topology

noncomputable section

namespace Smarr

/-! ### The Einstein–Maxwell equations in coordinates -/

/-- The field `F = dA` of a potential, `F_{bc} = ∂_b A_c - ∂_c A_b`. -/
def fieldStrength (A : R4 → R4) (x : R4) : Mat4 :=
  Matrix.of fun b c => pd b (fun y => A y c) x - pd c (fun y => A y b) x

/-- `F^{bc} = g^{bk} g^{cl} F_{kl}`. -/
def raise2 (g F : R4 → Mat4) (x : R4) : Mat4 := (g x)⁻¹ * F x * ((g x)⁻¹)ᵀ

/-- The covariant divergence `∇_b F^{bc} = ∂_b F^{bc} + Γ^b_{bd} F^{dc} + Γ^c_{bd} F^{bd}`. -/
def divField (g F : R4 → Mat4) (c : Fin 4) (x : R4) : ℝ :=
  ∑ b, (pd b (fun y => raise2 g F y b c) x + ∑ d, christoffel g b b d x * raise2 g F x d c
    + ∑ d, christoffel g c b d x * raise2 g F x b d)

/-- The invariant `F_{bc} F^{bc}`. -/
def fieldSq (g F : R4 → Mat4) (x : R4) : ℝ := ∑ b, ∑ c, F x b c * raise2 g F x b c

/-- The electromagnetic stress tensor in Gaussian units,
`T_{bc} = (1/4π) (F_{bk} F_{cl} g^{kl} - ¼ g_{bc} F_{kl} F^{kl})`. -/
def emStress (g F : R4 → Mat4) (b c : Fin 4) (x : R4) : ℝ :=
  1 / (4 * Real.pi) *
    (∑ k, ∑ l, (g x)⁻¹ k l * F x b k * F x c l - 1 / 4 * g x b c * fieldSq g F x)

/-- The scalar curvature `R = g^{bc} R_{bc}`. -/
def scalarCurv (g : R4 → Mat4) (x : R4) : ℝ := ∑ b, ∑ c, (g x)⁻¹ b c * ricci g b c x

/-- `(g, A)` satisfies the source-free Einstein–Maxwell equations at `x`
(`G = c = 1`, Gaussian units), with `F = dA`. -/
structure IsEinsteinMaxwellAt (g : R4 → Mat4) (A : R4 → R4) (x : R4) : Prop where
  /-- `∇_b F^{bc} = 0`. -/
  maxwell : ∀ c, divField g (fieldStrength A) c x = 0
  /-- `R_{bc} = 2 (F_{bk} F_c{}^k - ¼ g_{bc} F_{kl} F^{kl})`. -/
  einstein : ∀ b c, ricci g b c x =
    2 * (∑ k, ∑ l, (g x)⁻¹ k l * fieldStrength A x b k * fieldStrength A x c l
      - 1 / 4 * g x b c * fieldSq g (fieldStrength A) x)

namespace KerrNewman

variable {M a Q : ℝ}

/-- The regular region of the chart: off the ring singularity `Σ = 0` and off the axis. -/
def regular (a : ℝ) : Set R4 := {x | Sig a (x 1) (x 2) ≠ 0 ∧ Real.sin (x 2) ≠ 0}

theorem isOpen_regular (a : ℝ) : IsOpen (regular a) := by
  have h1 : Continuous fun x : R4 => Sig a (x 1) (x 2) := by unfold Sig; fun_prop
  have h2 : Continuous fun x : R4 => Real.sin (x 2) := by fun_prop
  exact (isOpen_ne_fun h1 continuous_const).inter (isOpen_ne_fun h2 continuous_const)

theorem maxwell_eq_fieldStrength (a Q : ℝ) : maxwell a Q = fieldStrength (potential a Q) := rfl

namespace EM

/-! ### Formal expressions as functions of the point -/

/-- The value of a formal expression at a point. -/
def at' (a : ℝ) (x : R4) (e : Ex) : ℝ :=
  e.ev (x 1) (Real.cos (x 2)) (Real.sin (x 2)) (Sig a (x 1) (x 2))⁻¹ (Real.sin (x 2))⁻¹

/-- The formal derivative at a point. -/
def Dat (a : ℝ) (x : R4) (i : Fin 4) (e : Ex) : ℝ :=
  D a (x 1) (Real.cos (x 2)) (Real.sin (x 2)) (Sig a (x 1) (x 2))⁻¹ (Real.sin (x 2))⁻¹ i e

theorem at_hasFDeriv {x : R4} (hx : x ∈ regular a) (e : Ex) :
    ∃ L : R4 →L[ℝ] ℝ, HasFDerivAt (fun y => at' a y e) L x ∧
      ∀ i, L (Pi.single i 1) = Dat a x i e := by
  obtain ⟨hS, hs⟩ := hx
  have h1 : HasFDerivAt (fun y : R4 => y 1) (ContinuousLinearMap.proj (R := ℝ) 1) x :=
    hasFDerivAt_apply 1 x
  have h2 : HasFDerivAt (fun y : R4 => y 2) (ContinuousLinearMap.proj (R := ℝ) 2) x :=
    hasFDerivAt_apply 2 x
  induction e with
  | k t => exact ⟨_, hasFDerivAt_const t x, fun i => by simp [Dat, D, Ex.dv]⟩
  | R =>
    refine ⟨_, h1, fun i => ?_⟩
    fin_cases i <;> simp [Dat, D, Ex.dv]
  | C =>
    refine ⟨_, h2.cos, fun i => ?_⟩
    fin_cases i <;> simp [Dat, D, Ex.dv]
  | N =>
    refine ⟨_, h2.sin, fun i => ?_⟩
    fin_cases i <;> simp [Dat, D, Ex.dv]
  | S =>
    have h := (hasDerivAt_inv hS).comp_hasFDerivAt x
      ((h1.pow 2).add ((h2.cos.pow 2).const_mul (a ^ 2)))
    refine ⟨_, h, fun i => ?_⟩
    fin_cases i <;> simp [Dat, D, Ex.dv] <;> ring
  | T =>
    have h := (hasDerivAt_inv hs).comp_hasFDerivAt x h2.sin
    refine ⟨_, h, fun i => ?_⟩
    fin_cases i <;> simp [Dat, D, Ex.dv]
    all_goals ring
  | add e f he hf =>
    obtain ⟨L, hL, hL'⟩ := he
    obtain ⟨K, hK, hK'⟩ := hf
    refine ⟨_, hL.add hK, fun i => ?_⟩
    simp only [_root_.add_apply, hL', hK']
    rfl
  | mul e f he hf =>
    obtain ⟨L, hL, hL'⟩ := he
    obtain ⟨K, hK, hK'⟩ := hf
    refine ⟨_, hL.mul hK, fun i => ?_⟩
    simp only [_root_.add_apply, _root_.smul_apply, hL', hK', smul_eq_mul]
    simp only [Dat, D, Ex.dv, at']
    ring
  | pow e n he =>
    obtain ⟨L, hL, hL'⟩ := he
    refine ⟨_, hL.pow n, fun i => ?_⟩
    simp only [_root_.smul_apply, hL', smul_eq_mul, nsmul_eq_mul]
    simp only [Dat, D, Ex.dv, at']

theorem pd_at {x : R4} (hx : x ∈ regular a) (i : Fin 4) (e : Ex) :
    pd i (fun y => at' a y e) x = Dat a x i e := by
  obtain ⟨L, hL, hL'⟩ := at_hasFDeriv hx e
  rw [pd, hL.fderiv, hL']

/-- The derivative of a function which agrees with a formal expression on the regular region. -/
theorem pd_of_eqOn {f : R4 → ℝ} {e : Ex} (h : ∀ y ∈ regular a, f y = at' a y e) {x : R4}
    (hx : x ∈ regular a) (i : Fin 4) : pd i f x = Dat a x i e := by
  have h' : f =ᶠ[𝓝 x] fun y => at' a y e := by
    filter_upwards [(isOpen_regular a).mem_nhds hx] with y hy using h y hy
  rw [pd, h'.fderiv_eq]
  exact pd_at hx i e

/-! ### The three relations -/

section Relations

variable {x : R4}

theorem rel_c (x : R4) : Real.cos (x 2) ^ 2 + Real.sin (x 2) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem rel_S (hx : x ∈ regular a) :
    (Sig a (x 1) (x 2))⁻¹ * (x 1 ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2)) = 1 := by
  rw [← Real.cos_sq']
  exact inv_mul_cancel₀ hx.1

theorem rel_T (hx : x ∈ regular a) : (Real.sin (x 2))⁻¹ * Real.sin (x 2) = 1 :=
  inv_mul_cancel₀ hx.2

end Relations

/-! ### The tables describe the metric, the connection and the field -/

theorem metric_eq {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    metric M a Q x i j = at' a x (gm M a Q i j) := by
  have hS := rel_S hx
  have hSi : ∀ t : ℝ, t / Sig a (x 1) (x 2) = t * (Sig a (x 1) (x 2))⁻¹ := fun t => rfl
  have hc := rel_c x
  have hSd : Sig a (x 1) (x 2) = x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 := rfl
  simp only [metric, at', hSi, Del]
  generalize (Sig a (x 1) (x 2))⁻¹ = S at *
  rw [hSd]
  generalize (Real.sin (x 2))⁻¹ = T at *
  generalize Real.sin (x 2) = s at *
  generalize Real.cos (x 2) = c at *
  generalize x 1 = r at *
  fin_cases i <;> fin_cases j <;> simp [gm, Ex.ev] <;> first
    | ring1
    | linear_combination (-1 : ℝ) * hS
    | linear_combination (s ^ 2 * (r ^ 2 + a ^ 2)) * hS

theorem potential_eq (M : ℝ) (x : R4) (i : Fin 4) :
    potential a Q x i = at' a x (pot M a Q i) := by
  fin_cases i <;> simp [potential, pot, at', Ex.ev, div_eq_mul_inv]
  all_goals ring

theorem metric_inv {x : R4} (hx : x ∈ regular a) :
    (metric M a Q x)⁻¹ = Matrix.of fun i j => at' a x (gi M a Q i j) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, metric_eq hx, Matrix.of_apply, Matrix.one_apply]
  exact gi_mul (rel_c x) (rel_S hx) (rel_T hx) i j

theorem metric_inv_apply {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    (metric M a Q x)⁻¹ i j = at' a x (gi M a Q i j) := by
  rw [metric_inv hx, Matrix.of_apply]

theorem pd_metric {x : R4} (hx : x ∈ regular a) (k i j : Fin 4) :
    pd k (fun y => metric M a Q y i j) x = Dat a x k (gm M a Q i j) :=
  pd_of_eqOn (fun _ hy => metric_eq hy i j) hx k

/-- The Christoffel symbols of the Kerr–Newman metric are those of the table. -/
theorem christoffel_eq {x : R4} (hx : x ∈ regular a) (i j k : Fin 4) :
    christoffel (metric M a Q) i j k x = at' a x (G M a Q i j k) := by
  refine Eq.trans ?_ (chr_eq (rel_c x) (rel_S hx) (rel_T hx) i j k)
  simp only [christoffel, metric_inv_apply hx, pd_metric hx]
  rfl

theorem trace_eq {x : R4} (hx : x ∈ regular a) (j : Fin 4) :
    ∑ k, at' a x (G M a Q k j k) = at' a x (tr M a Q j) :=
  tr_eq (rel_c x) (rel_S hx) (rel_T hx) j

theorem Dat_trace {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    ∑ k, Dat a x i (G M a Q k j k) = Dat a x i (tr M a Q j) := by
  let e : Ex := .add (.add (.add (G M a Q 0 j 0) (G M a Q 1 j 1)) (G M a Q 2 j 2)) (G M a Q 3 j 3)
  have h := pd_of_eqOn (f := fun y => at' a y e) (e := tr M a Q j) (fun y hy => by
    rw [← trace_eq hy, Fin.sum_univ_four]; rfl) hx i
  rw [pd_at hx] at h
  rw [← h, Fin.sum_univ_four]
  rfl

theorem G_symm (M a Q : ℝ) (i j k : Fin 4) : G M a Q i j k = G M a Q i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem trace_eq' {x : R4} (hx : x ∈ regular a) (j : Fin 4) :
    ∑ k, at' a x (G M a Q k k j) = at' a x (tr M a Q j) := by
  rw [← trace_eq hx]
  exact Finset.sum_congr rfl fun k _ => by rw [G_symm]

theorem ricci_eq {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    ricci (metric M a Q) i j x = ric M a Q (x 1) (Real.cos (x 2)) (Real.sin (x 2))
      (Sig a (x 1) (x 2))⁻¹ (Real.sin (x 2))⁻¹ i j := by
  have h2 : ∑ k, ∑ d, at' a x (G M a Q k k d) * at' a x (G M a Q d i j)
      = ∑ d, at' a x (tr M a Q d) * at' a x (G M a Q d i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_mul, trace_eq' hx]
  have h3 : ∀ m k i j, pd m (christoffel (metric M a Q) k i j) x = Dat a x m (G M a Q k i j) :=
    fun m k i j => pd_of_eqOn (fun _ hy => christoffel_eq hy k i j) hx m
  simp only [ricci, h3, christoffel_eq hx, Finset.sum_sub_distrib]
  rw [Dat_trace hx, h2]
  rfl

theorem field_eq {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    fieldStrength (potential a Q) x i j = at' a x (Fd M a Q i j) := by
  refine Eq.trans ?_ (Fd_eq (rel_c x) (rel_S hx) (rel_T hx) i j)
  simp only [fieldStrength, Matrix.of_apply, potential_eq M, pd_at hx]
  rfl

theorem raise_eq {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    raise2 (metric M a Q) (fieldStrength (potential a Q)) x i j = at' a x (Fu M a Q i j) := by
  refine Eq.trans ?_ (Fu_eq (rel_c x) (rel_S hx) (rel_T hx) i j)
  simp only [raise2, Matrix.mul_apply, Matrix.transpose_apply, metric_inv_apply hx,
    field_eq (M := M) hx, Finset.sum_mul]
  rfl

theorem fieldSq_eq {x : R4} (hx : x ∈ regular a) :
    fieldSq (metric M a Q) (fieldStrength (potential a Q)) x = at' a x (fsq M a Q) := by
  refine Eq.trans ?_ (fsq_eq (rel_c x) (rel_S hx) (rel_T hx))
  simp only [fieldSq, raise_eq hx, field_eq (M := M) hx]
  rfl

theorem Fu_antisymm (r c s S T : ℝ) (i j : Fin 4) :
    (Fu M a Q i j).ev r c s S T = -(Fu M a Q j i).ev r c s S T := by
  fin_cases i <;> fin_cases j <;> simp [Fu, Ex.ev] <;> ring

end EM

open EM

/-- **Maxwell's equations** `∇_μ F^{μν} = 0` for the Kerr–Newman field `F = dA`. -/
theorem divField_eq_zero {x : R4} (hx : x ∈ regular a) (j : Fin 4) :
    divField (metric M a Q) (maxwell a Q) j x = 0 := by
  rw [maxwell_eq_fieldStrength]
  have h1 : ∀ m, pd m (fun y => raise2 (metric M a Q) (fieldStrength (potential a Q)) y m j) x
      = Dat a x m (Fu M a Q m j) := fun m => pd_of_eqOn (fun _ hy => raise_eq hy m j) hx m
  have h2 : ∑ m, ∑ d, at' a x (G M a Q m m d) * at' a x (Fu M a Q d j)
      = ∑ d, at' a x (tr M a Q d) * at' a x (Fu M a Q d j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_mul, trace_eq' hx]
  have h3 : ∑ m, ∑ d, at' a x (G M a Q j m d) * at' a x (Fu M a Q m d) = 0 := by
    have h : ∑ m, ∑ d, at' a x (G M a Q j m d) * at' a x (Fu M a Q m d)
        = -∑ m, ∑ d, at' a x (G M a Q j m d) * at' a x (Fu M a Q m d) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
      have := Fu_antisymm (M := M) (a := a) (Q := Q) (x 1) (Real.cos (x 2))
        (Real.sin (x 2)) (Sig a (x 1) (x 2))⁻¹ (Real.sin (x 2))⁻¹ m d
      rw [G_symm, at', at', at', this]
      ring
    linarith
  simp only [divField, h1, christoffel_eq hx, raise_eq hx, Finset.sum_add_distrib]
  rw [h2, h3, add_zero]
  exact div_eq (rel_c x) (rel_S hx) (rel_T hx) j

/-- **Einstein's equations** `R_{μν} = 2 (F_{μα} F_ν{}^α - ¼ g_{μν} F_{αβ} F^{αβ})` for the
Kerr–Newman metric and field. -/
theorem ricci_eq_field {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    ricci (metric M a Q) i j x =
      2 * (∑ k, ∑ l, (metric M a Q x)⁻¹ k l * maxwell a Q x i k * maxwell a Q x j l
        - 1 / 4 * metric M a Q x i j * fieldSq (metric M a Q) (maxwell a Q) x) := by
  rw [maxwell_eq_fieldStrength, ricci_eq hx, ein_eq (rel_c x) (rel_S hx) (rel_T hx), fieldSq_eq hx,
    metric_eq hx]
  simp only [metric_inv_apply hx, field_eq (M := M) hx]
  rfl

/-- **The Kerr–Newman metric and potential solve the source-free Einstein–Maxwell equations** off
the ring singularity and the axis, for all real `M, a, Q`. -/
theorem isEinsteinMaxwellAt (M a Q : ℝ) {x : R4} (hS : x 1 ^ 2 + a ^ 2 * Real.cos (x 2) ^ 2 ≠ 0)
    (hs : Real.sin (x 2) ≠ 0) : IsEinsteinMaxwellAt (metric M a Q) (potential a Q) x :=
  ⟨divField_eq_zero ⟨hS, hs⟩, ricci_eq_field ⟨hS, hs⟩⟩

/-- The homogeneous Maxwell equation `dF = 0`. -/
theorem maxwell_closed {x : R4} (hx : x ∈ regular a) (i j k : Fin 4) :
    pd i (fun y => maxwell a Q y j k) x + pd j (fun y => maxwell a Q y k i) x
      + pd k (fun y => maxwell a Q y i j) x = 0 := by
  have h : ∀ i j k, pd i (fun y => maxwell a Q y j k) x = Dat a x i (Fd 0 a Q j k) :=
    fun i j k => pd_of_eqOn (fun _ hy => field_eq hy j k) hx i
  rw [h, h, h]
  exact dF_eq (rel_c x) (rel_S hx) (rel_T hx) i j k

/-- The scalar curvature of the Kerr–Newman metric vanishes. -/
theorem scalarCurv_eq_zero {x : R4} (hx : x ∈ regular a) : scalarCurv (metric M a Q) x = 0 := by
  have hinv : ∑ b, ∑ c, (metric M a Q x)⁻¹ b c * metric M a Q x b c = 4 := by
    have h : metric M a Q x * (metric M a Q x)⁻¹ = 1 := by
      apply Matrix.mul_nonsing_inv
      rw [det_metric x hx.1]
      exact (neg_ne_zero.2 (pow_ne_zero 2 (mul_ne_zero hx.1 hx.2))).isUnit
    have hs : ∀ b c, metric M a Q x b c = metric M a Q x c b := fun b c => by
      fin_cases b <;> fin_cases c <;> rfl
    have ht := congrArg Matrix.trace h
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply_eq] at ht
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
    refine Eq.trans ?_ (ht.trans (by norm_num))
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [hs c b, mul_comm]
  have hF : ∑ b, ∑ c, (metric M a Q x)⁻¹ b c *
      ∑ k, ∑ l, (metric M a Q x)⁻¹ k l * maxwell a Q x b k * maxwell a Q x c l
        = fieldSq (metric M a Q) (maxwell a Q) x := by
    simp only [fieldSq, raise2, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    ring
  have : scalarCurv (metric M a Q) x = 2 * (∑ b, ∑ c, (metric M a Q x)⁻¹ b c *
      ∑ k, ∑ l, (metric M a Q x)⁻¹ k l * maxwell a Q x b k * maxwell a Q x c l)
      - 1 / 2 * fieldSq (metric M a Q) (maxwell a Q) x *
        ∑ b, ∑ c, (metric M a Q x)⁻¹ b c * metric M a Q x b c := by
    simp only [scalarCurv, ricci_eq_field hx, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    simp only [← Finset.mul_sum]
    ring
  rw [this, hinv, hF]
  ring

/-- Einstein's equations in the form `R_{μν} - ½ R g_{μν} = 8π T_{μν}`, with the electromagnetic
stress tensor in Gaussian units. -/
theorem einstein_eq_stress {x : R4} (hx : x ∈ regular a) (i j : Fin 4) :
    ricci (metric M a Q) i j x - 1 / 2 * scalarCurv (metric M a Q) x * metric M a Q x i j
      = 8 * Real.pi * emStress (metric M a Q) (maxwell a Q) i j x := by
  rw [scalarCurv_eq_zero hx, ricci_eq_field hx, emStress]
  have := Real.pi_ne_zero
  field_simp
  ring

end KerrNewman
end Smarr
