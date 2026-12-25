import Smarr.Defs
/-! # The Komar integrand on a Killing horizon -/
open Matrix
noncomputable section
namespace Smarr

private lemma det4 (a b c d : R4) : (Matrix.of ![a, b, c, d]).det =
    a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) + b 3 * (c 1 * d 2 - c 2 * d 1))
    - a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 2 - c 2 * d 0))
    + a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) + b 3 * (c 0 * d 1 - c 1 * d 0))
    - a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) + b 2 * (c 0 * d 1 - c 1 * d 0)) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- `½ Σ f^{cd} det[u,v,e_c,e_d]` in components. -/
private lemma star_expand (f : Mat4) (hf : ∀ a b, f a b = -f b a) (w : ℝ) (u v : R4) :
    1 / 2 * ∑ c, ∑ d, f c d * (w * (Matrix.of ![u, v, Pi.single c 1, Pi.single d 1]).det) =
    w * (f 0 1 * (u 2 * v 3 - u 3 * v 2) - f 0 2 * (u 1 * v 3 - u 3 * v 1)
      + f 0 3 * (u 1 * v 2 - u 2 * v 1) + f 1 2 * (u 0 * v 3 - u 3 * v 0)
      - f 1 3 * (u 0 * v 2 - u 2 * v 0) + f 2 3 * (u 0 * v 1 - u 1 * v 0)) := by
  simp only [det4, Fin.sum_univ_four]
  simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  linear_combination (-w/2) * (u 2 * v 3 - u 3 * v 2) * hf 0 1
    + (w/2) * (u 1 * v 3 - u 3 * v 1) * hf 0 2
    - (w/2) * (u 1 * v 2 - u 2 * v 1) * hf 0 3
    - (w/2) * (u 0 * v 3 - u 3 * v 0) * hf 1 2
    + (w/2) * (u 0 * v 2 - u 2 * v 0) * hf 1 3
    - (w/2) * (u 0 * v 1 - u 1 * v 0) * hf 2 3

private lemma contract_identity (f : Mat4) (hf : ∀ a b, f a b = -f b a) (κ : ℝ) (α X s u v : R4)
    (hα : ∀ d, ∑ c, α c * f c d = 2 * κ * X d)
    (hu : ∑ c, α c * u c = 0) (hv : ∑ c, α c * v c = 0) :
    (∑ c, α c * s c) * (f 0 1 * (u 2 * v 3 - u 3 * v 2) - f 0 2 * (u 1 * v 3 - u 3 * v 1)
      + f 0 3 * (u 1 * v 2 - u 2 * v 1) + f 1 2 * (u 0 * v 3 - u 3 * v 0)
      - f 1 3 * (u 0 * v 2 - u 2 * v 0) + f 2 3 * (u 0 * v 1 - u 1 * v 0)) =
    -2 * κ * (Matrix.of ![X, s, u, v]).det := by
  have h00 : f 0 0 = 0 := by linarith [hf 0 0]
  have h11 : f 1 1 = 0 := by linarith [hf 1 1]
  have h22 : f 2 2 = 0 := by linarith [hf 2 2]
  have h33 : f 3 3 = 0 := by linarith [hf 3 3]
  have e0 := hα 0
  have e1 := hα 1
  have e2 := hα 2
  have e3 := hα 3
  simp only [Fin.sum_univ_four, h00, h11, h22, h33, hf 1 0, hf 2 0, hf 3 0, hf 2 1, hf 3 1, hf 3 2]
    at e0 e1 e2 e3 hu hv ⊢
  have key : (Matrix.of ![fun d => 2 * κ * X d, s, u, v]).det
      = 2 * κ * (Matrix.of ![X, s, u, v]).det := by
    simp only [det4]; ring
  have : -2 * κ * (Matrix.of ![X, s, u, v]).det
      = -(Matrix.of ![fun d => 2 * κ * X d, s, u, v]).det := by rw [key]; ring
  rw [this]
  simp only [det4, ← e0, ← e1, ← e2, ← e3]
  linear_combination (- (f 0 1 * (v 2 * s 3 - v 3 * s 2) - f 0 2 * (v 1 * s 3 - v 3 * s 1)
      + f 0 3 * (v 1 * s 2 - v 2 * s 1) + f 1 2 * (v 0 * s 3 - v 3 * s 0)
      - f 1 3 * (v 0 * s 2 - v 2 * s 0) + f 2 3 * (v 0 * s 1 - v 1 * s 0))) * hu
     + (f 0 1 * (u 2 * s 3 - u 3 * s 2) - f 0 2 * (u 1 * s 3 - u 3 * s 1)
      + f 0 3 * (u 1 * s 2 - u 2 * s 1) + f 1 2 * (u 0 * s 3 - u 3 * s 0)
      - f 1 3 * (u 0 * s 2 - u 2 * s 0) + f 2 3 * (u 0 * s 1 - u 1 * s 0)) * hv

private lemma gram_entry (G : Mat4) (P : Mat4) (i j : Fin 4) :
    (P * G * Pᵀ) i j = ip G (P i) (P j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ip, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma ip_comm {G : Mat4} (h : G.IsSymm) (u v : R4) : ip G u v = ip G v u := by
  simp only [ip]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.apply a b]; ring

private lemma gram_identity (G : Mat4) (X s u v : R4) (hsymm : G.IsSymm)
    (hXX : ip G X X = 0) (hXu : ip G X u = 0) (hXv : ip G X v = 0) :
    G.det * (Matrix.of ![X, s, u, v]).det ^ 2 =
      -(ip G X s ^ 2 * (ip G u u * ip G v v - ip G u v ^ 2)) := by
  set P : Mat4 := Matrix.of ![X, s, u, v] with hP
  have h1 : (P * G * Pᵀ).det = G.det * P.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have h2 : P * G * Pᵀ = Matrix.of ![![0, ip G X s, 0, 0],
      ![ip G X s, ip G s s, ip G s u, ip G s v],
      ![0, ip G s u, ip G u u, ip G u v], ![0, ip G s v, ip G u v, ip G v v]] := by
    ext i j
    rw [gram_entry]
    change ip G (![X, s, u, v] i) (![X, s, u, v] j) = _
    fin_cases i <;> fin_cases j
    · exact hXX
    · rfl
    · exact hXu
    · exact hXv
    · exact ip_comm hsymm s X
    · rfl
    · rfl
    · rfl
    · exact (ip_comm hsymm u X).trans hXu
    · exact ip_comm hsymm u s
    · rfl
    · rfl
    · exact (ip_comm hsymm v X).trans hXv
    · exact ip_comm hsymm v s
    · exact ip_comm hsymm v u
    · rfl
  rw [← h1, h2, det4]
  simp
  ring

/-- Pointwise evaluation of `⋆F` on a cross-section of a null hypersurface with null normal `X`,
when `F(X,·) = 2κ X♭`.  Here `u, v` are tangent to the cross-section and `s` points to the
exterior.  (For `F = dχ♭`, `X = χ`, this is the horizon Komar integrand.) -/
theorem hodge2_horizon (w κ : ℝ) (G F : Mat4) (X s u v : R4)
    (hsymm : G.IsSymm) (hw : 0 < w) (hw2 : w ^ 2 = -G.det)
    (hFa : ∀ a b, F a b = -F b a)
    (hF : ∀ b, ∑ a, F a b * X a = 2 * κ * ∑ a, G b a * X a)
    (hXX : ip G X X = 0) (hXu : ip G X u = 0) (hXv : ip G X v = 0) (hXs : 0 < ip G X s)
    (hdet : 0 ≤ (Matrix.of ![X, s, u, v]).det) :
    hodge2 w G F u v = -2 * κ * √(ip G u u * ip G v v - ip G u v ^ 2) := by
  have hGu : IsUnit G.det := by
    refine isUnit_iff_ne_zero.mpr fun h => ?_
    rw [h] at hw2; nlinarith [sq_pos_of_pos hw]
  set f : Mat4 := G⁻¹ * F * (G⁻¹)ᵀ with hfdef
  have hFT : Fᵀ = -F := by ext a b; simp [hFa b a]
  have hfT : fᵀ = -f := by
    rw [hfdef, Matrix.transpose_mul, Matrix.transpose_mul, hFT, Matrix.transpose_transpose]
    simp [Matrix.mul_assoc]
  have hf : ∀ a b, f a b = -f b a := by
    intro a b
    have := congrFun (congrFun hfT b) a
    simpa using this
  set α : R4 := G *ᵥ X with hαdef
  have hαv : ∀ y : R4, ∑ c, α c * y c = ip G X y := by
    intro y
    simp only [hαdef, Matrix.mulVec, dotProduct, ip, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsymm.apply a b]
  have hFv : X ᵥ* F = (2 * κ) • α := by
    ext b
    have := hF b
    simp only [Matrix.vecMul, dotProduct, hαdef, Matrix.mulVec, Pi.smul_apply, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hαf : ∀ d, ∑ c, α c * f c d = 2 * κ * X d := by
    intro d
    have h1 : α ᵥ* f = (2 * κ) • X := by
      have ha : α = X ᵥ* G := by
        rw [hαdef, ← Matrix.vecMul_transpose, hsymm.eq]
      have : α ᵥ* f = (X ᵥ* F) ᵥ* (G⁻¹)ᵀ := by
        rw [hfdef, ha, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
          ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mul]
      rw [this, hFv, Matrix.vecMul_transpose, Matrix.mulVec_smul, hαdef, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec]
    have := congrFun h1 d
    simpa [Matrix.vecMul, dotProduct] using this
  have hc := contract_identity f hf κ α X s u v hαf (by rw [hαv, hXu]) (by rw [hαv, hXv])
  rw [hαv] at hc
  have hg := gram_identity G X s u v hsymm hXX hXu hXv
  unfold hodge2
  rw [← hfdef, star_expand f hf]
  set D := (Matrix.of ![X, s, u, v]).det with hD
  set Q := ip G u u * ip G v v - ip G u v ^ 2 with hQ
  set S := f 0 1 * (u 2 * v 3 - u 3 * v 2) - f 0 2 * (u 1 * v 3 - u 3 * v 1)
      + f 0 3 * (u 1 * v 2 - u 2 * v 1) + f 1 2 * (u 0 * v 3 - u 3 * v 0)
      - f 1 3 * (u 0 * v 2 - u 2 * v 0) + f 2 3 * (u 0 * v 1 - u 1 * v 0) with hS
  set m := ip G X s with hm
  have hQe : Q = (w * D / m) ^ 2 := by
    field_simp
    linear_combination hg - D ^ 2 * hw2
  rw [hQe, Real.sqrt_sq (by positivity)]
  field_simp
  linear_combination hc

private lemma pd_sum {ι : Type*} (S : Finset ι) (c : Fin 4) (p : R4) (f : ι → R4 → ℝ)
    (hf : ∀ i ∈ S, DifferentiableAt ℝ (f i) p) :
    pd c (fun y => ∑ i ∈ S, f i y) p = ∑ i ∈ S, pd c (f i) p := by
  simp only [pd]
  rw [fderiv_fun_sum hf, _root_.sum_apply]

private lemma pd_mul (c : Fin 4) (p : R4) (f h : R4 → ℝ)
    (hf : DifferentiableAt ℝ f p) (hh : DifferentiableAt ℝ h p) :
    pd c (fun y => f y * h y) p = pd c f p * h p + f p * pd c h p := by
  simp only [pd]
  rw [fderiv_fun_mul hf hh]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma contract_algebra (g : Mat4) (Dg : Fin 4 → Fin 4 → Fin 4 → ℝ) (Dχ : Fin 4 → Fin 4 → ℝ)
    (χ : R4) (κ : ℝ) (b : Fin 4) (hs : ∀ a b, g a b = g b a)
    (hDs : ∀ c a b, Dg c a b = Dg c b a)
    (hK : ∀ a, ∑ c, (χ c * Dg c a b + g c b * Dχ a c + g a c * Dχ b c) = 0)
    (hκ : ∑ a, ∑ d, ((Dg b a d * χ a + g a d * Dχ b a) * χ d + g a d * χ a * Dχ b d)
      = -2 * κ * ∑ a, g b a * χ a) :
    ∑ a, (∑ d, (Dg a b d * χ d + g b d * Dχ a d) - ∑ d, (Dg b a d * χ d + g a d * Dχ b d)) * χ a
      = 2 * κ * ∑ a, g b a * χ a := by
  have K : ∑ a, χ a * ∑ c, (χ c * Dg c a b + g c b * Dχ a c + g a c * Dχ b c) = 0 := by
    simp [hK]
  have e1 : ∑ a, ∑ c, χ a * (χ c * Dg c a b) = ∑ a, ∑ d, Dg a b d * χ d * χ a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hDs a b c]; ring
  have e2 : ∑ a, ∑ c, χ a * (g c b * Dχ a c) = ∑ a, ∑ d, g b d * Dχ a d * χ a := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hs b c]; ring
  have e3 : ∑ a, ∑ c, χ a * (g a c * Dχ b c) = ∑ a, ∑ d, g a d * Dχ b d * χ a := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have e4 : ∑ a, ∑ d, g a d * Dχ b a * χ d = ∑ a, ∑ d, g a d * Dχ b d * χ a := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hs a c]
  have e5 : ∑ a, ∑ d, g a d * χ a * Dχ b d = ∑ a, ∑ d, g a d * Dχ b d * χ a :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  have e6 : ∑ a, ∑ d, Dg b a d * χ a * χ d = ∑ a, ∑ d, Dg b a d * χ d * χ a :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at K
  simp only [add_mul, Finset.sum_add_distrib] at hκ
  simp only [sub_mul, add_mul, Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-- For a Killing field `χ` with surface gravity `κ` at `p`: `(dχ♭)(χ,·) = 2κ χ♭`. -/
theorem dFlat_contract_of_killing (g : R4 → Mat4) (χ : R4 → R4) (κ : ℝ) (p : R4)
    (hg : ∀ a b, DifferentiableAt ℝ (fun x => g x a b) p)
    (hχ : ∀ a, DifferentiableAt ℝ (fun x => χ x a) p)
    (hsymm : ∀ᶠ x in nhds p, (g x).IsSymm)
    (hK : ∀ a b, lieMetric g χ a b p = 0)
    (hκ : IsSurfaceGravityAt g χ κ p) (b : Fin 4) :
    ∑ a, dFlat g χ p a b * χ p a = 2 * κ * ∑ a, g p b a * χ p a := by
  have hflat : ∀ c a, pd c (flat g χ a) p
      = ∑ d, (pd c (fun y => g y a d) p * χ p d + g p a d * pd c (fun y => χ y d) p) := by
    intro c a
    have : flat g χ a = fun y => ∑ d, g y a d * χ y d := rfl
    rw [this, pd_sum _ _ _ _ fun d _ => (hg a d).fun_mul (hχ d)]
    exact Finset.sum_congr rfl fun d _ => pd_mul c p _ _ (hg a d) (hχ d)
  have hip : pd b (fun y => ip (g y) (χ y) (χ y)) p
      = ∑ a, ∑ d, ((pd b (fun y => g y a d) p * χ p a + g p a d * pd b (fun y => χ y a) p) * χ p d
        + g p a d * χ p a * pd b (fun y => χ y d) p) := by
    simp only [ip]
    rw [pd_sum _ _ _ _ fun a _ => DifferentiableAt.fun_sum fun d _ =>
      ((hg a d).fun_mul (hχ a)).fun_mul (hχ d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd_sum _ _ _ _ fun d _ => ((hg a d).fun_mul (hχ a)).fun_mul (hχ d)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pd_mul b p _ _ ((hg a d).fun_mul (hχ a)) (hχ d), pd_mul b p _ _ (hg a d) (hχ a)]
  have hDs : ∀ c a d, pd c (fun y => g y a d) p = pd c (fun y => g y d a) p := by
    intro c a d
    have : (fun y => g y a d) =ᶠ[nhds p] fun y => g y d a := by
      filter_upwards [hsymm] with y hy using hy.apply d a
    simp only [pd, this.fderiv_eq]
  have hs : ∀ a d, g p a d = g p d a := fun a d => hsymm.self_of_nhds.apply d a
  have hκb := hκ b
  rw [hip] at hκb
  have := contract_algebra (g p) (fun c a d => pd c (fun y => g y a d) p)
    (fun c a => pd c (fun y => χ y a) p) (χ p) κ b hs hDs (fun a => hK a b) hκb
  simp only [dFlat, Matrix.of_apply, hflat]
  exact this

theorem dFlat_antisymm (g : R4 → Mat4) (χ : R4 → R4) (p : R4) (a b : Fin 4) :
    dFlat g χ p a b = -dFlat g χ p b a := by
  simp [dFlat]

end Smarr
