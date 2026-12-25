import Smarr.Main
/-!
# Schwarzschild satisfies the hypotheses of the vacuum Smarr formula

Kerr–Schild (ingoing Cartesian) coordinates `(t, x, y, z)`: `g = η + (2m/r) k ⊗ k`,
`k = dt + dr`, `r² = x² + y² + z²`.  The slice is `t = 0, r ≥ 2m`.
-/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace Smarr
namespace Schwarzschild

/-- `r = √(x² + y² + z²)`. -/
def rad (x : R4) : ℝ := √(x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)
/-- `k = dt + dr`. -/
def kvec (x : R4) : R4 := ![1, x 1 / rad x, x 2 / rad x, x 3 / rad x]
/-- The Schwarzschild metric in Kerr–Schild coordinates. -/
def metric (m : ℝ) (x : R4) : Mat4 :=
  Matrix.diagonal ![-1, 1, 1, 1] + (2 * m / rad x) • Matrix.vecMulVec (kvec x) (kvec x)
/-- `∂_t`. -/
def dt : R4 → R4 := fun _ => ![1, 0, 0, 0]
/-- `∂_φ = x ∂_y - y ∂_x`. -/
def dφ : R4 → R4 := fun x => ![0, -x 2, x 1, 0]
/-- The slice `t = 0`, with the horizon `r = 2m` at `|x| = 1`. -/
def slice (m : ℝ) : R3 → R4 := fun x => ![0, 2 * m * x 0, 2 * m * x 1, 2 * m * x 2]

/-! ### Partial derivatives -/

/-- The linear form with components `f'`. -/
private def gradL (f' : R4) : R4 →L[ℝ] ℝ :=
  ∑ a, f' a • (ContinuousLinearMap.proj a : R4 →L[ℝ] ℝ)

private theorem gradL_apply (f' v : R4) : gradL f' v = ∑ a, f' a * v a := by
  simp [gradL, _root_.sum_apply]

/-- `f` is differentiable at `x` with partial derivatives `f'`. -/
private def HasPD (f : R4 → ℝ) (f' : R4) (x : R4) : Prop := HasFDerivAt f (gradL f') x

private theorem HasPD.pd {f : R4 → ℝ} {f' x : R4} (h : HasPD f f' x) (a : Fin 4) :
    pd a f x = f' a := by
  unfold Smarr.pd
  rw [HasFDerivAt.fderiv h, gradL_apply]
  simp [Pi.single_apply]

private theorem HasPD.congr {f : R4 → ℝ} {f' g' x : R4} (h : HasPD f f' x)
    (e : ∀ a, g' a = f' a) : HasPD f g' x := by
  rwa [show g' = f' from funext e]

private theorem HasPD.congr_eventually {f g : R4 → ℝ} {f' x : R4} (h : HasPD f f' x)
    (e : g =ᶠ[𝓝 x] f) : HasPD g f' x := HasFDerivAt.congr_of_eventuallyEq h e

private theorem hasPD_of {f : R4 → ℝ} {L : R4 →L[ℝ] ℝ} {f' x : R4} (h : HasFDerivAt f L x)
    (e : ∀ v, L v = ∑ a, f' a * v a) : HasPD f f' x :=
  h.congr_fderiv (ContinuousLinearMap.ext fun v => by rw [e, gradL_apply])

private theorem hasPD_const (c : ℝ) (x : R4) : HasPD (fun _ => c) 0 x :=
  hasPD_of (hasFDerivAt_const c x) fun v => by simp

private theorem hasPD_coord (i : Fin 4) (x : R4) : HasPD (fun y => y i) (Pi.single i 1) x :=
  hasPD_of (ContinuousLinearMap.proj i : R4 →L[ℝ] ℝ).hasFDerivAt fun v => by
    simp [Pi.single_apply]

private theorem HasPD.add {f g : R4 → ℝ} {f' g' x : R4} (hf : HasPD f f' x) (hg : HasPD g g' x) :
    HasPD (fun y => f y + g y) (fun a => f' a + g' a) x :=
  hasPD_of (HasFDerivAt.add hf hg) fun v => by
    simp only [_root_.add_apply, gradL_apply, Fin.sum_univ_four]
    ring

private theorem HasPD.mul {f g : R4 → ℝ} {f' g' x : R4} (hf : HasPD f f' x) (hg : HasPD g g' x) :
    HasPD (fun y => f y * g y) (fun a => f' a * g x + f x * g' a) x :=
  hasPD_of (HasFDerivAt.mul hf hg) fun v => by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, gradL_apply, Fin.sum_univ_four]
    ring

private theorem HasPD.const_mul {f : R4 → ℝ} {f' x : R4} (c : ℝ) (hf : HasPD f f' x) :
    HasPD (fun y => c * f y) (fun a => c * f' a) x :=
  ((hasPD_const c x).mul hf).congr fun a => by simp

private theorem HasPD.sub {f g : R4 → ℝ} {f' g' x : R4} (hf : HasPD f f' x) (hg : HasPD g g' x) :
    HasPD (fun y => f y - g y) (fun a => f' a - g' a) x := by
  have := hf.add (hg.const_mul (-1))
  simp only [neg_one_mul, ← sub_eq_add_neg] at this
  exact this

private theorem HasPD.inv {f : R4 → ℝ} {f' x : R4} (hf : HasPD f f' x) (h0 : f x ≠ 0) :
    HasPD (fun y => (f y)⁻¹) (fun a => -(f x ^ 2)⁻¹ * f' a) x :=
  hasPD_of ((hasDerivAt_inv h0).comp_hasFDerivAt x hf) fun v => by
    simp only [_root_.smul_apply, smul_eq_mul, gradL_apply, Fin.sum_univ_four]
    ring

/-! ### The building blocks `u = 1/r`, `n = dr`, `q = δ - n ⊗ n` -/

/-- The region `r > 0`. -/
private def V : Set R4 := {x | 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2}

private theorem isOpen_V : IsOpen V := isOpen_lt continuous_const (by fun_prop)

private theorem rad_pos {x : R4} (hx : x ∈ V) : 0 < rad x := Real.sqrt_pos.2 hx

private theorem rad_sq {x : R4} (hx : x ∈ V) : rad x ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 :=
  Real.sq_sqrt (le_of_lt hx)

private def T : R4 := ![1, 0, 0, 0]
private def u (x : R4) : ℝ := (rad x)⁻¹
private def n (x : R4) : R4 := ![0, x 1 * u x, x 2 * u x, x 3 * u x]
private def S : Mat4 := Matrix.diagonal ![0, 1, 1, 1]
private def q (x : R4) (a b : Fin 4) : ℝ := S a b - n x a * n x b
private def eta : Mat4 := Matrix.diagonal ![-1, 1, 1, 1]

private theorem n_sq {x : R4} (hx : x ∈ V) : n x 1 ^ 2 + n x 2 ^ 2 + n x 3 ^ 2 = 1 := by
  have h := rad_sq hx
  have h0 := (rad_pos hx).ne'
  simp only [n, u, Matrix.cons_val]
  field_simp
  linarith

private theorem n_zero (x : R4) : n x 0 = 0 := rfl

private theorem hasPD_rad {x : R4} (hx : x ∈ V) : HasPD rad (n x) x := by
  have h1 : HasPD (fun y : R4 => y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) ![0, 2 * x 1, 2 * x 2, 2 * x 3] x := by
    have := (((hasPD_coord 1 x).mul (hasPD_coord 1 x)).add
      ((hasPD_coord 2 x).mul (hasPD_coord 2 x))).add ((hasPD_coord 3 x).mul (hasPD_coord 3 x))
    simp only [← sq] at this
    refine this.congr fun a => ?_
    fin_cases a <;> simp <;> ring
  refine hasPD_of (HasFDerivAt.sqrt h1 (ne_of_gt hx)) fun v => ?_
  simp only [_root_.smul_apply, smul_eq_mul, gradL_apply, Fin.sum_univ_four, n, u, rad,
    Matrix.cons_val]
  ring

private theorem hasPD_u {x : R4} (hx : x ∈ V) : HasPD u (fun e => -u x ^ 2 * n x e) x := by
  refine ((hasPD_rad hx).inv (rad_pos hx).ne').congr fun a => ?_
  simp [u]

private theorem hasPD_n {x : R4} (hx : x ∈ V) (a : Fin 4) :
    HasPD (fun y => n y a) (fun e => u x * q x e a) x := by
  have key : ∀ i : Fin 4, HasPD (fun y => y i * u y)
      (fun e => u x * ((Pi.single i 1 : R4) e - n x e * (x i * u x))) x := fun i =>
    ((hasPD_coord i x).mul (hasPD_u hx)).congr fun e => by ring
  fin_cases a
  · refine (hasPD_const 0 x).congr fun e => ?_
    fin_cases e <;> simp [q, S, n]
  · refine (key 1).congr fun e => ?_
    fin_cases e <;> simp [q, S, n]
  · refine (key 2).congr fun e => ?_
    fin_cases e <;> simp [q, S, n]
  · refine (key 3).congr fun e => ?_
    fin_cases e <;> simp [q, S, n]

private theorem hasPD_q {x : R4} (hx : x ∈ V) (a b : Fin 4) :
    HasPD (fun y => q y a b) (fun e => -u x * (q x e a * n x b + n x a * q x e b)) x := by
  refine ((hasPD_const (S a b) x).sub ((hasPD_n hx a).mul (hasPD_n hx b))).congr fun e => ?_
  simp only [Pi.zero_apply]
  ring

/-! ### The metric -/

private theorem metric_apply (m : ℝ) (x : R4) (a b : Fin 4) :
    metric m x a b = eta a b + 2 * m * u x * ((n x a + T a) * (n x b + T b)) := by
  have hk : ∀ i, kvec x i = n x i + T i := fun i => by
    fin_cases i <;> simp [kvec, n, T, u, div_eq_mul_inv]
  simp only [metric, eta, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hk,
    smul_eq_mul, u, div_eq_mul_inv]

private theorem hasPD_metric (m : ℝ) {x : R4} (hx : x ∈ V) (a b : Fin 4) :
    HasPD (fun y => metric m y a b)
      (fun e => 2 * m * u x ^ 2 * (-n x e * ((n x a + T a) * (n x b + T b))
        + q x e a * (n x b + T b) + q x e b * (n x a + T a))) x := by
  simp only [metric_apply]
  refine ((hasPD_const (eta a b) x).add (((hasPD_u hx).const_mul (2 * m)).mul
    (((hasPD_n hx a).add (hasPD_const (T a) x)).mul
      ((hasPD_n hx b).add (hasPD_const (T b) x))))).congr fun e => ?_
  simp only [Pi.zero_apply]
  ring

private def ginv (m : ℝ) (x : R4) : Mat4 :=
  Matrix.of fun a b => eta a b - 2 * m * u x * ((n x a - T a) * (n x b - T b))

private theorem metric_inv (m : ℝ) {x : R4} (hx : x ∈ V) : (metric m x)⁻¹ = ginv m x := by
  apply Matrix.inv_eq_right_inv
  have h := n_sq hx
  ext a b
  rw [Matrix.mul_apply]
  simp only [metric_apply, ginv, Matrix.of_apply, Fin.sum_univ_four]
  generalize u x = w at *
  generalize h1 : n x 1 = n1 at *
  generalize h2 : n x 2 = n2 at *
  generalize h3 : n x 3 = n3 at *
  fin_cases a <;> fin_cases b <;>
    simp [n_zero, h1, h2, h3, eta, T] <;> grind

private theorem q_comm (x : R4) (a b : Fin 4) : q x a b = q x b a := by
  fin_cases a <;> fin_cases b <;> simp [q, S] <;> ring

private theorem sum_ginv_k (m : ℝ) {x : R4} (hx : x ∈ V) (a : Fin 4) :
    ∑ d, ginv m x a d * (n x d + T d) = n x a - T a := by
  have h := n_sq hx
  simp only [ginv, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases a <;> simp [n_zero, eta, T] <;> grind

private theorem sum_ginv_n (m : ℝ) {x : R4} (hx : x ∈ V) (a : Fin 4) :
    ∑ d, ginv m x a d * n x d = n x a - 2 * m * u x * (n x a - T a) := by
  have h := n_sq hx
  simp only [ginv, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases a <;> simp [n_zero, eta, T] <;> grind

/-- The Christoffel symbols `Γᵃ_{bc}` in closed form. -/
private def Gam (m : ℝ) (a b c : Fin 4) (x : R4) : ℝ :=
  m * u x ^ 2 * ((2 * q x b c - n x b * (n x c + T c) - n x c * (n x b + T b)
      - 2 * m * u x * ((n x b + T b) * (n x c + T c))) * (n x a - T a)
    + n x a * ((n x b + T b) * (n x c + T c)))

private theorem christoffel_eq (m : ℝ) {x : R4} (hx : x ∈ V) (a b c : Fin 4) :
    christoffel (metric m) a b c x = Gam m a b c x := by
  have h1 := sum_ginv_k m hx a
  have h2 := sum_ginv_n m hx a
  unfold christoffel Gam
  simp only [metric_inv m hx, (hasPD_metric m hx _ _).pd, Fin.sum_univ_four] at h1 h2 ⊢
  rw [q_comm x c b, q_comm x 0 b, q_comm x 0 c, q_comm x 1 b, q_comm x 1 c, q_comm x 2 b,
    q_comm x 2 c, q_comm x 3 b, q_comm x 3 c]
  linear_combination m * u x ^ 2 * (2 * q x b c - n x b * (n x c + T c) - n x c * (n x b + T b))
    * h1 + m * u x ^ 2 * ((n x b + T b) * (n x c + T c)) * h2

/-- The partial derivatives `∂ₑ Γᵃ_{bc}`. -/
private def dGam (m : ℝ) (a b c : Fin 4) (x : R4) (e : Fin 4) : ℝ :=
  -2 * m * u x ^ 3 * n x e * ((2 * q x b c - n x b * (n x c + T c) - n x c * (n x b + T b)
      - 2 * m * u x * ((n x b + T b) * (n x c + T c))) * (n x a - T a)
    + n x a * ((n x b + T b) * (n x c + T c)))
  + m * u x ^ 3 * ((-2 * (q x e b * n x c + n x b * q x e c)
        - q x e b * (n x c + T c) - n x b * q x e c - q x e c * (n x b + T b) - n x c * q x e b
        + 2 * m * u x * n x e * ((n x b + T b) * (n x c + T c))
        - 2 * m * u x * (q x e b * (n x c + T c) + (n x b + T b) * q x e c)) * (n x a - T a)
      + (2 * q x b c - n x b * (n x c + T c) - n x c * (n x b + T b)
        - 2 * m * u x * ((n x b + T b) * (n x c + T c))) * q x e a
      + q x e a * ((n x b + T b) * (n x c + T c))
      + n x a * (q x e b * (n x c + T c) + (n x b + T b) * q x e c))

private theorem hasPD_Gam (m : ℝ) {x : R4} (hx : x ∈ V) (a b c : Fin 4) :
    HasPD (Gam m a b c) (dGam m a b c x) x := by
  have hn := fun a => hasPD_n hx a
  have hk := fun a => (hasPD_n hx a).add (hasPD_const (T a) x)
  have hl := fun a => (hasPD_n hx a).sub (hasPD_const (T a) x)
  have hu := hasPD_u hx
  have hK := (hk b).mul (hk c)
  have h := ((hu.mul hu).const_mul m).mul (((((((hasPD_q hx b c).const_mul 2).sub
    ((hn b).mul (hk c))).sub ((hn c).mul (hk b))).sub ((hu.const_mul (2 * m)).mul hK)).mul
      (hl a)).add ((hn a).mul hK))
  have e : Gam m a b c = _ := funext fun y => by
    unfold Gam
    rw [sq (u y)]
  rw [e]
  refine h.congr fun e => ?_
  simp only [Pi.zero_apply, dGam]
  ring

private theorem pd_christoffel (m : ℝ) {x : R4} (hx : x ∈ V) (a b c e : Fin 4) :
    pd e (christoffel (metric m) a b c) x = dGam m a b c x e :=
  ((hasPD_Gam m hx a b c).congr_eventually
    (Filter.eventuallyEq_of_mem (isOpen_V.mem_nhds hx) fun _ hy => christoffel_eq m hy a b c)).pd e

private theorem sum_q_n {x : R4} (hx : x ∈ V) (b : Fin 4) :
    q x b 1 * n x 1 + q x b 2 * n x 2 + q x b 3 * n x 3 = 0 := by
  have h := n_sq hx
  fin_cases b <;> simp [q, S, n_zero] <;> grind

private theorem q_zero (x : R4) (b : Fin 4) : q x b 0 = 0 := by
  fin_cases b <;> simp [q, S, n_zero]

private theorem trace_q {x : R4} (hx : x ∈ V) : q x 1 1 + q x 2 2 + q x 3 3 = 2 := by
  have h := n_sq hx
  simp [q, S]; linarith

private theorem T0 : T 0 = 1 := rfl
private theorem T1 : T 1 = 0 := rfl
private theorem T2 : T 2 = 0 := rfl
private theorem T3 : T 3 = 0 := rfl

private theorem ricci_div (m : ℝ) {x : R4} (hx : x ∈ V) (b c : Fin 4) :
    ∑ a, dGam m a b c x a = 2 * m ^ 2 * u x ^ 4 * ((n x b + T b) * (n x c + T c)) := by
  have h := n_sq hx
  simp only [dGam, Fin.sum_univ_four, q]
  generalize u x = w at *
  generalize h1 : n x 1 = n1 at *
  generalize h2 : n x 2 = n2 at *
  generalize h3 : n x 3 = n3 at *
  fin_cases b <;> fin_cases c <;> simp [n_zero, h1, h2, h3, T, S] <;> grind

private theorem ricci_trace (m : ℝ) {x : R4} (hx : x ∈ V) (b c : Fin 4) :
    ∑ a, dGam m a b a x c = 0 := by
  have h := n_sq hx
  simp only [dGam, Fin.sum_univ_four, q]
  generalize u x = w at *
  generalize h1 : n x 1 = n1 at *
  generalize h2 : n x 2 = n2 at *
  generalize h3 : n x 3 = n3 at *
  fin_cases b <;> fin_cases c <;> simp [n_zero, h1, h2, h3, T, S] <;> grind

private theorem trace_Gam (m : ℝ) {x : R4} (hx : x ∈ V) (d : Fin 4) :
    ∑ a, Gam m a a d x = 0 := by
  have h := n_sq hx
  simp only [Gam, Fin.sum_univ_four, q]
  generalize u x = w at *
  generalize h1 : n x 1 = n1 at *
  generalize h2 : n x 2 = n2 at *
  generalize h3 : n x 3 = n3 at *
  fin_cases d <;> simp [n_zero, h1, h2, h3, T, S] <;> grind

/-- `Γᵃ_{cd} = m u² (A_{cd} lᵃ + K_{cd} nᵃ)`: contractions of `A` and `K` with `l` and `n`. -/
private def A (m : ℝ) (x : R4) (b c : Fin 4) : ℝ :=
  2 * q x b c - n x b * (n x c + T c) - n x c * (n x b + T b)
      - 2 * m * u x * ((n x b + T b) * (n x c + T c))

private theorem A_l (m : ℝ) {x : R4} (hx : x ∈ V) (c : Fin 4) :
    ∑ d, A m x c d * (n x d - T d) = -(n x c + T c) := by
  have h := n_sq hx
  have h' := sum_q_n hx c
  simp only [A, Fin.sum_univ_four, n_zero, T0, T1, T2, T3, q_zero]
  linear_combination 2 * h' - (n x c + T c + n x c + 2 * m * u x * (n x c + T c)) * h

private theorem A_n (m : ℝ) {x : R4} (hx : x ∈ V) (c : Fin 4) :
    ∑ d, A m x c d * n x d = -n x c - (1 + 2 * m * u x) * (n x c + T c) := by
  have h := n_sq hx
  have h' := sum_q_n hx c
  simp only [A, Fin.sum_univ_four, n_zero, T0, T1, T2, T3, q_zero]
  linear_combination 2 * h' - (n x c + T c + n x c + 2 * m * u x * (n x c + T c)) * h

private theorem A_comm (m : ℝ) (x : R4) (b c : Fin 4) : A m x b c = A m x c b := by
  rw [A, A, q_comm]; ring

private theorem Gam_eq (m : ℝ) (a b c : Fin 4) (x : R4) : Gam m a b c x =
    m * u x ^ 2 * (A m x b c * (n x a - T a) + n x a * ((n x b + T b) * (n x c + T c))) := rfl

private theorem ricci_quad (m : ℝ) {x : R4} (hx : x ∈ V) (b c : Fin 4) :
    ∑ a, ∑ d, Gam m a c d x * Gam m d b a x
      = 2 * m ^ 2 * u x ^ 4 * ((n x b + T b) * (n x c + T c)) := by
  have h := n_sq hx
  have e : ∀ a d, Gam m a c d x * Gam m d b a x = (m * u x ^ 2) ^ 2 *
      ((A m x c d * (n x d - T d)) * (A m x b a * (n x a - T a))
        + (A m x c d * n x d) * (n x b + T b) * ((n x a + T a) * (n x a - T a))
        + (n x c + T c) * ((n x d + T d) * (n x d - T d)) * (A m x b a * n x a)
        + (n x c + T c) * (n x b + T b) * ((n x d + T d) * n x d) * ((n x a + T a) * n x a)) := by
    intro a d
    rw [Gam_eq, Gam_eq]; ring
  have k1 : ∑ a, (n x a + T a) * (n x a - T a) = 0 := by
    simp only [Fin.sum_univ_four, n_zero, T0, T1, T2, T3]; linear_combination h
  have k2 : ∑ a, (n x a + T a) * n x a = 1 := by
    simp only [Fin.sum_univ_four, n_zero, T0, T1, T2, T3]; linear_combination h
  simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_add_distrib, A_l m hx, A_n m hx,
    k1, k2]
  ring

private theorem ricci_eq_zero (m : ℝ) {x : R4} (hx : x ∈ V) (b c : Fin 4) :
    ricci (metric m) b c x = 0 := by
  have h3 : ∑ a, ∑ d, Gam m a a d x * Gam m d b c x = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, trace_Gam m hx, zero_mul, Finset.sum_const_zero]
  unfold ricci
  simp only [pd_christoffel m hx, christoffel_eq m hx, Finset.sum_sub_distrib, h3,
    ricci_div m hx, ricci_trace m hx, ricci_quad m hx]
  ring

/-! ### Signature and symmetries -/

private theorem isLorentzian (m : ℝ) {x : R4} (hx : x ∈ V) : IsLorentzian (metric m x) := by
  have h := n_sq hx
  set P : Mat4 := Matrix.of fun a b =>
    (Matrix.diagonal ![1, 1, 1, 1] : Mat4) a b - m * u x * ((n x a - T a) * (n x b + T b)) with hP
  have key : Pᵀ * metric m x * P = Matrix.diagonal ![-1, 1, 1, 1] := by
    have k1 : metric m x * P = Matrix.of fun a b =>
        eta a b + m * u x * (n x a + T a) * (n x b + T b) := by
      ext a b
      rw [Matrix.mul_apply]
      simp only [metric_apply, hP, Matrix.of_apply, Fin.sum_univ_four]
      fin_cases a <;> fin_cases b <;> simp [n_zero, eta, T] <;> grind
    rw [Matrix.mul_assoc, k1]
    ext a b
    rw [Matrix.mul_apply]
    simp only [hP, Matrix.of_apply, Fin.sum_univ_four, Matrix.transpose_apply]
    fin_cases a <;> fin_cases b <;> simp [n_zero, eta, T] <;> grind
  refine ⟨P, fun h0 => ?_, key⟩
  have := congrArg Matrix.det key
  simp [Matrix.det_mul, h0, Matrix.det_diagonal, Fin.prod_univ_four] at this

private theorem killing_dt (m : ℝ) {x : R4} (hx : x ∈ V) (a b : Fin 4) :
    lieMetric (metric m) dt a b x = 0 := by
  have hc : ∀ e c : Fin 4, pd e (fun y => dt y c) x = 0 := fun e c =>
    (hasPD_const ((![1, 0, 0, 0] : R4) c) x).pd e
  simp only [lieMetric, hc, (hasPD_metric m hx _ _).pd, Fin.sum_univ_four, q_comm x 0, q_zero,
    n_zero]
  simp [dt]

private theorem killing_dφ (m : ℝ) {x : R4} (hx : x ∈ V) (a b : Fin 4) :
    lieMetric (metric m) dφ a b x = 0 := by
  have h := n_sq hx
  have hr : rad x * u x = 1 := mul_inv_cancel₀ (rad_pos hx).ne'
  have x1 : x 1 = rad x * n x 1 := by
    simp only [n, Matrix.cons_val]; linear_combination -x 1 * hr
  have x2 : x 2 = rad x * n x 2 := by
    simp only [n, Matrix.cons_val]; linear_combination -x 2 * hr
  have d0 : ∀ e, pd e (fun y => dφ y 0) x = 0 := fun e => (hasPD_const 0 x).pd e
  have d1 : ∀ e, pd e (fun y => dφ y 1) x = -(Pi.single 2 1 : R4) e := fun e =>
    (((hasPD_coord 2 x).const_mul (-1)).congr (g' := fun e => -(Pi.single 2 1 : R4) e)
      fun e => by ring).congr_eventually (.of_forall fun y => by simp [dφ]) |>.pd e
  have d2 : ∀ e, pd e (fun y => dφ y 2) x = (Pi.single 1 1 : R4) e := fun e =>
    (hasPD_coord 1 x).pd e
  have d3 : ∀ e, pd e (fun y => dφ y 3) x = 0 := fun e => (hasPD_const 0 x).pd e
  have v0 : dφ x 0 = 0 := rfl
  have v1 : dφ x 1 = -(rad x * n x 2) := by rw [← x2]; rfl
  have v2 : dφ x 2 = rad x * n x 1 := by rw [← x1]; rfl
  have v3 : dφ x 3 = 0 := rfl
  simp only [lieMetric, (hasPD_metric m hx _ _).pd, Fin.sum_univ_four, d0, d1, d2, d3, v0, v1, v2,
    v3]
  simp only [metric_apply, q]
  generalize u x = w at *
  generalize rad x = r at *
  generalize h1 : n x 1 = n1 at *
  generalize h2 : n x 2 = n2 at *
  generalize h3 : n x 3 = n3 at *
  fin_cases a <;> fin_cases b <;> simp [n_zero, h1, h2, h3, T, S, eta] <;> grind

/-! ### Smoothness -/

private theorem contDiffOn_u : ContDiffOn ℝ ∞ u V := by
  have h : ContDiffOn ℝ ∞ rad V :=
    ContDiffOn.sqrt (by fun_prop) fun x hx => ne_of_gt hx
  exact h.inv fun x hx => (rad_pos hx).ne'

private theorem contDiffOn_n (a : Fin 4) : ContDiffOn ℝ ∞ (fun x => n x a) V := by
  have h : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun x : R4 => x i * u x) V := fun i =>
    ContDiffOn.mul (by fun_prop) contDiffOn_u
  fin_cases a
  · exact contDiffOn_const
  · exact h 1
  · exact h 2
  · exact h 3

private theorem contDiffOn_metric (m : ℝ) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => metric m x a b) V := by
  simp only [metric_apply]
  exact contDiffOn_const.add ((contDiffOn_const.mul contDiffOn_u).mul
    (((contDiffOn_n a).add contDiffOn_const).mul ((contDiffOn_n b).add contDiffOn_const)))

private theorem contDiff_slice (m : ℝ) : ContDiff ℝ ∞ (slice m) := by
  refine contDiff_pi.2 fun a => ?_
  fin_cases a <;> simp [slice] <;> fun_prop

/-! ### The slice and the horizon -/

private theorem fderiv_slice (m : ℝ) (x v : R3) : fderiv ℝ (slice m) x v = slice m v := by
  let L : R3 →ₗ[ℝ] R4 :=
    { toFun := slice m
      map_add' := fun a b => by ext i; fin_cases i <;> simp [slice, mul_add]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [slice, mul_left_comm] }
  exact congrArg (fun f : R3 →L[ℝ] R4 => f v) (LinearMap.toContinuousLinearMap L).fderiv

private theorem slice_mem {m : ℝ} (hm : 0 < m) {x : R3} (hx : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :
    slice m x ∈ V := by
  have : 0 < (2 * m) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by positivity
  show 0 < (2 * m * x 0) ^ 2 + (2 * m * x 1) ^ 2 + (2 * m * x 2) ^ 2
  linarith

private theorem u_horizon {m : ℝ} (hm : 0 < m) {x : R3} (hx : x ∈ S2) :
    u (slice m x) = (2 * m)⁻¹ := by
  have h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := hx
  have : rad (slice m x) = 2 * m := by
    show √((2 * m * x 0) ^ 2 + (2 * m * x 1) ^ 2 + (2 * m * x 2) ^ 2) = 2 * m
    rw [show (2 * m * x 0) ^ 2 + (2 * m * x 1) ^ 2 + (2 * m * x 2) ^ 2 = (2 * m) ^ 2 by
      linear_combination (2 * m) ^ 2 * h]
    exact Real.sqrt_sq (by positivity)
  rw [u, this]

private theorem n_horizon {m : ℝ} (hm : 0 < m) {x : R3} (hx : x ∈ S2) :
    n (slice m x) = ![0, x 0, x 1, x 2] := by
  have h : 2 * m ≠ 0 := by positivity
  rw [n, u_horizon hm hx]
  ext i
  fin_cases i <;> simp [slice] <;> field_simp

private theorem metric_horizon {m : ℝ} (hm : 0 < m) {x : R3} (hx : x ∈ S2) (a b : Fin 4) :
    metric m (slice m x) a b
      = eta a b + (![1, x 0, x 1, x 2] : R4) a * (![1, x 0, x 1, x 2] : R4) b := by
  have h : 2 * m ≠ 0 := by positivity
  have hk : ∀ i, n (slice m x) i + T i = (![1, x 0, x 1, x 2] : R4) i := fun i => by
    rw [n_horizon hm hx]
    fin_cases i <;> simp [T]
  rw [metric_apply, hk, hk, u_horizon hm hx, mul_inv_cancel₀ h, one_mul]

private theorem horizonField_eq : horizonField dt dφ 0 = dt := by
  funext x
  simp [horizonField]

private theorem ip_dt {m : ℝ} (hm : 0 < m) {x : R3} (hx : x ∈ S2) (v : R3) :
    ip (metric m (slice m x)) (dt (slice m x)) (slice m v)
      = 2 * m * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) := by
  simp only [ip, metric_horizon hm hx, Fin.sum_univ_four]
  simp [eta, dt, slice]
  ring

private theorem flat_dt {m : ℝ} (hm : 0 < m) {x : R3} (hx : x ∈ S2) (a : Fin 4) :
    flat (metric m) dt a (slice m x) = n (slice m x) a := by
  simp only [flat, metric_horizon hm hx, Fin.sum_univ_four, n_horizon hm hx]
  fin_cases a <;> simp [eta, dt]

private theorem S2_pos {x : R3} (hx : x ∈ S2) : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  lt_of_lt_of_eq one_pos (Eq.symm hx)

/-- Schwarzschild is a vacuum black hole in the sense of `IsVacuumBlackHole`, with `Ω_H = 0` and
`κ = 1/(4m)`. -/
theorem isVacuumBlackHole {m : ℝ} (hm : 0 < m) :
    IsVacuumBlackHole {x | 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2} (metric m) dt dφ
      {x | 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2} (slice m) 0 (1 / (4 * m)) where
  isOpen_U := isOpen_V
  smooth_g := contDiffOn_metric m
  lorentzian _ hx := isLorentzian m hx
  smooth_ξ _ := contDiffOn_const
  smooth_ψ a := by
    refine ContDiff.contDiffOn ?_
    fin_cases a <;> simp [dφ] <;> fun_prop
  killing_ξ _ hx := killing_dt m hx
  killing_ψ _ hx := killing_dφ m hx
  isOpen_N := isOpen_lt continuous_const (by fun_prop)
  ext_subset x hx := show 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 from lt_of_lt_of_le one_pos hx
  smooth_Φ := (contDiff_slice m).contDiffOn
  mapsTo _ hx := slice_mem hm hx
  vacuum _ hx := ricci_eq_zero m (slice_mem hm (lt_of_lt_of_le one_pos hx))
  null x hx := by
    rw [horizonField_eq]
    simp only [ip, metric_horizon hm hx, Fin.sum_univ_four]
    simp [eta, dt]
  normal x hx v hv := by
    rw [horizonField_eq, fderiv_slice, ip_dt hm hx]
    simp only [dotProduct, Fin.sum_univ_three] at hv
    rw [hv, mul_zero]
  surface_gravity x hx a := by
    have hV := slice_mem hm (S2_pos hx)
    have e : (fun y => ip (metric m y) (dt y) (dt y)) = fun y => metric m y 0 0 := by
      funext y
      simp [ip, dt, Fin.sum_univ_four]
    rw [horizonField_eq, e, (hasPD_metric m hV 0 0).pd, flat_dt hm hx, u_horizon hm hx]
    simp only [q_zero, n_zero, T0]
    field_simp
    ring
  outward x hx := by
    rw [horizonField_eq, fderiv_slice, ip_dt hm hx]
    have := S2_pos hx
    have h : 0 < 2 * m * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by positivity
    linarith
  oriented x hx := by
    rw [horizonField_eq, fderiv_slice, fderiv_slice, fderiv_slice]
    have : (Matrix.of ![dt (slice m x), slice m (Pi.single 0 1), slice m (Pi.single 1 1),
        slice m (Pi.single 2 1)]).det = (2 * m) ^ 3 := by
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, dt, slice, Fin.succAbove]
      ring
    rw [this]
    positivity

/-- The horizon area is `16π m²`. -/
theorem area_horizon {m : ℝ} (hm : 0 < m) : area (metric m) (slice m) 1 = 16 * Real.pi * m ^ 2 := by
  have h1 : ∀ θ ∈ Set.uIcc 0 Real.pi, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      √(ip (metric m (slice m (sph 1 θ φ))) (tθ (slice m) 1 θ φ) (tθ (slice m) 1 θ φ)
        * ip (metric m (slice m (sph 1 θ φ))) (tφ (slice m) 1 θ φ) (tφ (slice m) 1 θ φ)
      - ip (metric m (slice m (sph 1 θ φ))) (tθ (slice m) 1 θ φ) (tφ (slice m) 1 θ φ) ^ 2))
      = 8 * Real.pi * m ^ 2 * Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have h2 : ∀ φ, √(ip (metric m (slice m (sph 1 θ φ))) (tθ (slice m) 1 θ φ) (tθ (slice m) 1 θ φ)
        * ip (metric m (slice m (sph 1 θ φ))) (tφ (slice m) 1 θ φ) (tφ (slice m) 1 θ φ)
      - ip (metric m (slice m (sph 1 θ φ))) (tθ (slice m) 1 θ φ) (tφ (slice m) 1 θ φ) ^ 2)
      = 4 * m ^ 2 * Real.sin θ := by
      intro φ
      have c1 := Real.sin_sq_add_cos_sq θ
      have c2 := Real.sin_sq_add_cos_sq φ
      have hS : sph 1 θ φ ∈ S2 := by
        show sph 1 θ φ 0 ^ 2 + sph 1 θ φ 1 ^ 2 + sph 1 θ φ 2 ^ 2 = 1
        simp only [sph, Matrix.cons_val]
        linear_combination c1 + Real.sin θ ^ 2 * c2
      have e1 : ip (metric m (slice m (sph 1 θ φ))) (tθ (slice m) 1 θ φ) (tθ (slice m) 1 θ φ)
          = 4 * m ^ 2 := by
        simp only [ip, metric_horizon hm hS, Fin.sum_univ_four, tθ, fderiv_slice]
        simp [eta, slice, eθ, sph]
        grind
      have e2 : ip (metric m (slice m (sph 1 θ φ))) (tφ (slice m) 1 θ φ) (tφ (slice m) 1 θ φ)
          = 4 * m ^ 2 * Real.sin θ ^ 2 := by
        simp only [ip, metric_horizon hm hS, Fin.sum_univ_four, tφ, fderiv_slice]
        simp [eta, slice, eφ, sph]
        grind
      have e3 : ip (metric m (slice m (sph 1 θ φ))) (tθ (slice m) 1 θ φ) (tφ (slice m) 1 θ φ)
          = 0 := by
        simp only [ip, metric_horizon hm hS, Fin.sum_univ_four, tθ, tφ, fderiv_slice]
        simp [eta, slice, eθ, eφ, sph]
        grind
      rw [e1, e2, e3, show 4 * m ^ 2 * (4 * m ^ 2 * Real.sin θ ^ 2) - 0 ^ 2
        = (4 * m ^ 2 * Real.sin θ) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    simp only [h2, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [area, intervalIntegral.integral_congr h1, intervalIntegral.integral_const_mul, integral_sin]
  simp
  ring

/-- The Komar mass of Schwarzschild, computed from the general theorem, is `m`. -/
theorem tendsto_komarMass {m : ℝ} (hm : 0 < m) :
    Tendsto (komarMass (metric m) dt (slice m)) atTop (𝓝 m) := by
  obtain ⟨M, J, hM, -, h⟩ := smarr_formula_coordinates (isVacuumBlackHole hm)
  rw [area_horizon hm] at h
  have : M = m := by
    have := Real.pi_ne_zero
    rw [h]
    field_simp
    ring
  rwa [this] at hM

end Schwarzschild
end Smarr
