import Smarr.Defs
/-! # Conservation of the Komar two-form: `d ⋆ dξ♭ = 0` where `Ric = 0`, for a Killing field `ξ` -/
open Matrix
open scoped ContDiff
noncomputable section
namespace Smarr

section Analysis
variable {U : Set R4}

private lemma dAt (hU : IsOpen U) {f : R4 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : R4} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

private lemma pd_smooth (hU : IsOpen U) {f : R4 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (a : Fin 4) :
    ContDiffOn ℝ ∞ (pd a f) U :=
  (((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2).clm_apply contDiffOn_const

private lemma pd_congr (hU : IsOpen U) {f h : R4 → ℝ} (e : ∀ y ∈ U, f y = h y) {x : R4}
    (hx : x ∈ U) (a : Fin 4) : pd a f x = pd a h x := by
  have : f =ᶠ[nhds x] h := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) e
  simp only [pd, this.fderiv_eq]

private lemma pd_add {f h : R4 → ℝ} {x : R4} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (a : Fin 4) :
    pd a (fun y => f y + h y) x = pd a f x + pd a h x := by
  simp only [pd, fderiv_fun_add hf hh, _root_.add_apply]

private lemma pd_mul {f h : R4 → ℝ} {x : R4} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (a : Fin 4) :
    pd a (fun y => f y * h y) x = pd a f x * h x + f x * pd a h x := by
  simp only [pd, fderiv_fun_mul hf hh, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul]
  ring

private lemma pd_const (c : ℝ) (a : Fin 4) (x : R4) : pd a (fun _ => c) x = 0 := by
  simp [pd]

private lemma pd_sum {ι : Type*} (s : Finset ι) {f : ι → R4 → ℝ} {x : R4}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (a : Fin 4) :
    pd a (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, pd a (f i) x := by
  simp only [pd, fderiv_fun_sum hf]
  simp

private lemma pd_comm (hU : IsOpen U) {f : R4 → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : R4}
    (hx : x ∈ U) (a b : Fin 4) : pd a (pd b f) x = pd b (pd a f) x := by
  have hs := (hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have key : ∀ a b, pd a (pd b f) x
      = fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    have : pd b f = fun y => fderiv ℝ f y (Pi.single b 1) := rfl
    rw [this, pd, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hs _ _

private lemma det_smooth {M : R4 → Mat4} (hM : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) U) :
    ContDiffOn ℝ ∞ (fun x => (M x).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM _ _)

private lemma inv_smooth {M : R4 → Mat4} (hM : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) U)
    (h0 : ∀ x ∈ U, (M x).det ≠ 0) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ a b) U := by
  have : ∀ x, (M x)⁻¹ a b = ((M x).det)⁻¹ * ((M x).updateRow b (Pi.single a 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp only [this]
  refine ((det_smooth hM).inv h0).mul (det_smooth fun i j => ?_)
  by_cases h : i = b
  · subst h; simp only [Matrix.updateRow_self]; exact contDiffOn_const
  · simp only [Matrix.updateRow_ne h]; exact hM _ _

private lemma prod_dAt (hU : IsOpen U) {M : R4 → Mat4}
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) U) {x : R4} (hx : x ∈ U)
    (σ : Equiv.Perm (Fin 4)) : DifferentiableAt ℝ (fun y => ∏ i, M y (σ i) i) x :=
  dAt hU (contDiffOn_prod fun _ _ => hM _ _) hx

private lemma pd_det (hU : IsOpen U) {M : R4 → Mat4}
    (hM : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) U) {x : R4} (hx : x ∈ U) (a : Fin 4) :
    pd a (fun y => (M y).det) x
      = ∑ i, ∑ j, (M x).adjugate i j * pd a (fun y => M y j i) x := by
  have h1 : ∀ i, ∑ j, (M x).adjugate i j * pd a (fun y => M y j i) x
      = ((M x).updateCol i (fun j => pd a (fun y => M y j i) x)).det := by
    intro i
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  simp only [h1, Matrix.det_apply']
  rw [pd_sum]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [pd_mul (differentiableAt_const _) (prod_dAt hU hM hx σ), pd_const, zero_mul, zero_add,
      ← Finset.mul_sum]
    congr 1
    have := (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i y => M y (σ i) i) (x := x)
      (fun i _ => (dAt hU (hM (σ i) i) hx).hasFDerivAt)).fderiv
    simp only [pd]
    rw [this]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
    simp only [Matrix.updateCol_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]
  · intro σ _
    exact (differentiableAt_const _).mul (prod_dAt hU hM hx σ)

end Analysis

section Algebra

/-- Lowering the first index of the Christoffel symbol. -/
private lemma alg_lower {g H : Mat4} (hgH : g * H = 1) (dg : Fin 4 → Mat4)
    (G : Fin 4 → Mat4)
    (hG : ∀ a b c, G b a c = 1 / 2 * ∑ d, H a d * (dg b d c + dg c d b - dg d b c))
    (a b c : Fin 4) :
    (g * G a) b c = 1 / 2 * (dg a b c + dg c b a - dg b a c) := by
  have h1 : (G a) = H * Matrix.of fun d c => 1 / 2 * (dg a d c + dg c d a - dg d a c) := by
    ext b c
    rw [hG, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Matrix.of_apply]; ring
  rw [h1, ← Matrix.mul_assoc, hgH, Matrix.one_mul, Matrix.of_apply]

/-- Metric compatibility. -/
private lemma alg_compat {g H : Mat4} (hgH : g * H = 1) (dg : Fin 4 → Mat4)
    (hdg : ∀ a, (dg a)ᵀ = dg a) (G : Fin 4 → Mat4)
    (hG : ∀ a b c, G b a c = 1 / 2 * ∑ d, H a d * (dg b d c + dg c d b - dg d b c))
    (a : Fin 4) : dg a = g * G a + (g * G a)ᵀ := by
  ext b c
  rw [Matrix.add_apply, Matrix.transpose_apply, alg_lower hgH dg G hG, alg_lower hgH dg G hG]
  have h1 : dg a c b = dg a b c := congrFun (congrFun (hdg a) b) c
  have h2 : dg b c a = dg b a c := congrFun (congrFun (hdg b) a) c
  have h3 : dg c b a = dg c a b := congrFun (congrFun (hdg c) a) b
  rw [h1, h2, h3]; ring

private lemma alg_dH {g H : Mat4} (hgH : g * H = 1) (hHg : H * g = 1) (hg : gᵀ = g)
    (dg : Fin 4 → Mat4)
    (hdg : ∀ a, (dg a)ᵀ = dg a) (G : Fin 4 → Mat4)
    (hG : ∀ a b c, G b a c = 1 / 2 * ∑ d, H a d * (dg b d c + dg c d b - dg d b c))
    (a : Fin 4) (dH : Mat4) (h : dH * g + H * dg a = 0) :
    dH = -(G a * H) - H * (G a)ᵀ := by
  have h1 : dH = -(H * dg a * H) := by
    have : (dH * g + H * dg a) * H = 0 := by rw [h, Matrix.zero_mul]
    rw [Matrix.add_mul, Matrix.mul_assoc, hgH, Matrix.mul_one] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [h1, alg_compat hgH dg hdg G hG a, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, hg,
    ← Matrix.mul_assoc, hHg, Matrix.one_mul, Matrix.mul_assoc H, Matrix.mul_assoc _ g, hgH,
    Matrix.mul_one]
  abel

private lemma alg_trace {g H : Mat4} (hgH : g * H = 1) (hHg : H * g = 1) (hg : gᵀ = g)
    (dg : Fin 4 → Mat4)
    (hdg : ∀ a, (dg a)ᵀ = dg a) (G : Fin 4 → Mat4)
    (hG : ∀ a b c, G b a c = 1 / 2 * ∑ d, H a d * (dg b d c + dg c d b - dg d b c))
    (a : Fin 4) : (H * dg a).trace = 2 * (G a).trace := by
  rw [alg_compat hgH dg hdg G hG a, Matrix.mul_add, Matrix.trace_add, Matrix.transpose_mul, hg,
    ← Matrix.mul_assoc, hHg, Matrix.one_mul, Matrix.trace_mul_comm H, Matrix.mul_assoc, hgH,
    Matrix.mul_one, Matrix.trace_transpose]
  ring

/-- `T = ∇ξ`, lowered. -/
private lemma alg_N {g H : Mat4} (hgH : g * H = 1) (hg : gᵀ = g)
    (dg : Fin 4 → Mat4)
    (G : Fin 4 → Mat4)
    (hG : ∀ a b c, G b a c = 1 / 2 * ∑ d, H a d * (dg b d c + dg c d b - dg d b c))
    (ξ : R4) (dξ T : Mat4) (hT : ∀ b a, T b a = dξ b a + ∑ d, G b a d * ξ d) (a b : Fin 4) :
    (T * g) a b = ∑ d, (dξ a d * g d b + ξ d * (1 / 2 * (dg a b d + dg d b a - dg b a d))) := by
  simp only [← alg_lower hgH dg G hG, Matrix.mul_apply, hT, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  have : g b e = g e b := congrFun (congrFun hg e) b
  rw [this]; ring

private lemma alg_killing {g H : Mat4} (hgH : g * H = 1) (hg : gᵀ = g)
    (dg : Fin 4 → Mat4) (hdg : ∀ a, (dg a)ᵀ = dg a)
    (G : Fin 4 → Mat4)
    (hG : ∀ a b c, G b a c = 1 / 2 * ∑ d, H a d * (dg b d c + dg c d b - dg d b c))
    (ξ : R4) (dξ T : Mat4) (hT : ∀ b a, T b a = dξ b a + ∑ d, G b a d * ξ d)
    (hK : ∀ a b, ∑ c, (ξ c * dg c a b + g c b * dξ a c + g a c * dξ b c) = 0) :
    (T * g)ᵀ = -(T * g) := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, ← sub_eq_zero, sub_neg_eq_add,
    alg_N hgH hg dg G hG ξ dξ T hT, alg_N hgH hg dg G hG ξ dξ T hT, ← Finset.sum_add_distrib,
    ← hK a b]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h0 : g a d = g d a := congrFun (congrFun hg d) a
  have h1 : dg b d a = dg b a d := congrFun (congrFun (hdg b) a) d
  have h2 : dg a b d = dg a d b := congrFun (congrFun (hdg a) d) b
  have h3 : dg d b a = dg d a b := congrFun (congrFun (hdg d) a) b
  rw [h0, h2, h3]; ring

private lemma alg_W {g H : Mat4} (hgH : g * H = 1) (hHg : H * g = 1) (hg : gᵀ = g)
    (T : Mat4) (hN : (T * g)ᵀ = -(T * g)) :
    (H * T)ᵀ = -(H * T) ∧ T.trace = 0 ∧ H * ((2 : ℝ) • (T * g)) * Hᵀ = (2 : ℝ) • (H * T) := by
  have hH : Hᵀ = H := by
    have h1 : g * Hᵀ = 1 := by
      have := congrArg Matrix.transpose hHg
      rwa [Matrix.transpose_mul, hg, Matrix.transpose_one] at this
    calc Hᵀ = (H * g) * Hᵀ := by rw [hHg, Matrix.one_mul]
      _ = H := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have h2 : g * Tᵀ = -(T * g) := by rw [← hN, Matrix.transpose_mul, hg]
  have h3 : Tᵀ * H = -(H * T) := by
    calc Tᵀ * H = H * (g * Tᵀ) * H := by rw [← Matrix.mul_assoc H, hHg, Matrix.one_mul]
      _ = -(H * T) := by
        rw [h2, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hgH,
          Matrix.mul_one]
  refine ⟨by rw [Matrix.transpose_mul, hH, h3], ?_, ?_⟩
  · have h4 : (Tᵀ * H * g).trace = T.trace := by
      rw [Matrix.mul_assoc, hHg, Matrix.mul_one, Matrix.trace_transpose]
    have h5 : (Tᵀ * H * g).trace = -T.trace := by
      rw [h3, Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc, hgH, Matrix.mul_one]
    linarith
  · rw [hH, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hgH,
      Matrix.mul_one]

/-- The algebraic core of `∇ₐ ∇^c ξ^a = R^c_d ξ^d`. -/
private lemma alg_core (G : Fin 4 → Mat4) (hGs : ∀ a b c, G b a c = G c a b)
    (dG : Fin 4 → Fin 4 → Mat4) (hdGs : ∀ a b c d, dG a b c d = dG a d c b)
    (ξ : R4) (dξ T : Mat4) (ddξ : Fin 4 → Mat4)
    (hT : ∀ b a, T b a = dξ b a + ∑ d, G b a d * ξ d)
    (hdd : ∀ a b c, ddξ a b c = ddξ b a c)
    (b : Fin 4)
    (htr : ∑ a, (ddξ b a a + ∑ d, (dG b a a d * ξ d + G a a d * dξ b d)) = 0) :
    ∑ a, ((G a).trace * T b a - ∑ e, G a e b * T e a
        + (ddξ a b a + ∑ d, (dG a b a d * ξ d + G b a d * dξ a d)))
      = ∑ d, (∑ a, dG a d a b - ∑ a, dG b d a a
          + ∑ a, ∑ e, (G a a e * G d e b - G b a e * G d e a)) * ξ d := by
  have e1 : ∀ a, (G a).trace = ∑ d, G d d a := fun a => by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun d _ => hGs _ _ _
  have e2 : ∀ a e, G a e b = G b e a := fun a e => hGs _ _ _
  have e3 : ∀ a, ddξ b a a = ddξ a b a := fun a => hdd _ _ _
  have e4 : ∀ d, (∑ a, dG a d a b - ∑ a, dG b d a a
          + ∑ a, ∑ e, (G a a e * G d e b - G b a e * G d e a))
        = (∑ a, dG a b a d - ∑ a, dG b a a d
          + ∑ a, ∑ e, (G a a e * G b e d - G b a e * G a e d)) := fun d => by
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => hdGs _ _ _ _
      · exact Finset.sum_congr rfl fun a _ => hdGs _ _ _ _
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
      rw [hGs e d b, hGs e d a]
  simp only [e4]
  rw [← sub_eq_zero, ← htr]
  simp only [e1, e2, e3, hT]
  clear e1 e2 e3 e4 hT hdd hGs hdGs htr
  simp only [Fin.sum_univ_four]
  ring

end Algebra

section Forms

/-- The constant two-form `(u,v) ↦ ε(u,v,p,q)`. -/
private def volForm (p q : R4) : R4 [⋀^Fin 2]→L[ℝ] ℝ where
  toFun v := (Matrix.of ![v 0, v 1, p, q]).det
  map_update_add' := by
    intro inst m i x y
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;>
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
  map_update_smul' := by
    intro inst m i c x
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;>
    · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
  map_eq_zero_of_eq' v i j h hij := by
    have h01 : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    exact Matrix.det_zero_of_row_eq (i := 0) (j := 1) (by decide)
      (by change v 0 = v 1; exact h01)
  cont := by
    refine Continuous.matrix_det ?_
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> simp <;> fun_prop

private lemma volForm_apply (p q u v : R4) :
    volForm p q ![u, v] = (Matrix.of ![u, v, p, q]).det := rfl

/-- The Levi-Civita symbol. -/
private def eps (i j k l : Fin 4) : ℤ :=
  (Matrix.of ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] :
    Matrix (Fin 4) (Fin 4) ℤ).det

private lemma eps_eq (i j k l : Fin 4) :
    (Matrix.of ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] : Mat4).det
      = (eps i j k l : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ)
    (Matrix.of ![Pi.single i 1, Pi.single j 1, Pi.single k 1, Pi.single l 1] :
      Matrix (Fin 4) (Fin 4) ℤ)
  simp only [eq_intCast] at h
  rw [eps, h]
  congr 1
  ext a b
  fin_cases a <;> simp [Pi.single_apply]

private lemma eps_formula : ∀ i j k l : Fin 4, 12 * eps i j k l =
    ((j : ℤ) - i) * ((k : ℤ) - i) * ((l : ℤ) - i) * ((k : ℤ) - j) * ((l : ℤ) - j) * ((l : ℤ) - k) := by
  decide +kernel

private def epsR (i j k l : Fin 4) : ℝ :=
  ((j : ℕ) - (i : ℕ) : ℝ) * ((k : ℕ) - (i : ℕ)) * ((l : ℕ) - (i : ℕ)) * ((k : ℕ) - (j : ℕ))
    * ((l : ℕ) - (j : ℕ)) * ((l : ℕ) - (k : ℕ)) / 12

private lemma eps_real (i j k l : Fin 4) : (eps i j k l : ℝ) = epsR i j k l := by
  have h := congrArg (Int.cast : ℤ → ℝ) (eps_formula i j k l)
  push_cast at h
  rw [epsR, ← h]; ring

set_option maxHeartbeats 4000000 in
private lemma form_core (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (hD : ∀ a c d, D a c d = -D a d c)
    (hdiv : ∀ c, ∑ d, D d c d = 0) (i j k : Fin 4) :
    ∑ c, ∑ d, D i c d * (eps j k c d : ℝ) - ∑ c, ∑ d, D j c d * (eps i k c d : ℝ)
      + ∑ c, ∑ d, D k c d * (eps i j c d : ℝ) = 0 := by
  have h0 := hdiv 0
  have h1 := hdiv 1
  have h2 := hdiv 2
  have h3 := hdiv 3
  have d0 : ∀ a c, D a c c = 0 := fun a c => by have := hD a c c; linarith
  have d1 : ∀ a, D a 1 0 = - D a 0 1 := fun a => hD a 1 0
  have d2 : ∀ a, D a 2 0 = - D a 0 2 := fun a => hD a 2 0
  have d3 : ∀ a, D a 3 0 = - D a 0 3 := fun a => hD a 3 0
  have d4 : ∀ a, D a 2 1 = - D a 1 2 := fun a => hD a 2 1
  have d5 : ∀ a, D a 3 1 = - D a 1 3 := fun a => hD a 3 1
  have d6 : ∀ a, D a 3 2 = - D a 2 3 := fun a => hD a 3 2
  clear hD hdiv
  simp only [eps_real, epsR, Fin.sum_univ_four] at *
  simp only [d0, d1, d2, d3, d4, d5, d6] at *
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num <;> linarith
end Forms

section Main
variable {U : Set R4}

private lemma pd_sum_mul (hU : IsOpen U) {f h : Fin 4 → R4 → ℝ}
    (hf : ∀ d, ContDiffOn ℝ ∞ (f d) U) (hh : ∀ d, ContDiffOn ℝ ∞ (h d) U) {x : R4} (hx : x ∈ U)
    (a : Fin 4) : pd a (fun y => ∑ d, f d y * h d y) x
      = ∑ d, (pd a (f d) x * h d x + f d x * pd a (h d) x) := by
  rw [pd_sum Finset.univ (f := fun d y => f d y * h d y)
    fun d _ => (dAt hU (hf d) hx).mul (dAt hU (hh d) hx)]
  exact Finset.sum_congr rfl fun d _ => pd_mul (dAt hU (hf d) hx) (dAt hU (hh d) hx) a

/-- `∇_b ξ^a`. -/
private def Tf (g : R4 → Mat4) (ξ : R4 → R4) (x : R4) : Mat4 :=
  Matrix.of fun b a => pd b (fun y => ξ y a) x + ∑ d, christoffel g a b d x * ξ x d

private lemma det_ne (w : R4 → ℝ) (g : R4 → Mat4)
    (hw2 : ∀ x ∈ U, w x ^ 2 = -(g x).det) (hw0 : ∀ x ∈ U, w x ≠ 0) : ∀ x ∈ U, (g x).det ≠ 0 := by
  intro x hx h
  have := hw2 x hx
  rw [h, neg_zero] at this
  exact hw0 x hx (pow_eq_zero_iff (two_ne_zero) |>.1 this)

private lemma christoffel_smooth (hU : IsOpen U) {g : R4 → Mat4}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U) (h0 : ∀ x ∈ U, (g x).det ≠ 0)
    (a b c : Fin 4) : ContDiffOn ℝ ∞ (christoffel g a b c) U := by
  unfold christoffel
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (inv_smooth hg h0 a d).mul
    (((pd_smooth hU (hg d c) b).add (pd_smooth hU (hg d b) c)).sub (pd_smooth hU (hg b c) d)))

private lemma Tf_smooth (hU : IsOpen U) {g : R4 → Mat4} {ξ : R4 → R4}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U) (h0 : ∀ x ∈ U, (g x).det ≠ 0)
    (hξ : ∀ a, ContDiffOn ℝ ∞ (fun x => ξ x a) U) (b a : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => Tf g ξ x b a) U := by
  simp only [Tf, Matrix.of_apply]
  exact (pd_smooth hU (hξ a) b).add
    (ContDiffOn.sum fun d _ => (christoffel_smooth hU hg h0 a b d).mul (hξ d))

/-- pointwise data -/
private lemma pointwise (hU : IsOpen U) {g : R4 → Mat4} 
    (hsymm : ∀ x ∈ U, (g x).IsSymm) {x : R4} (hx : x ∈ U) (a : Fin 4) :
    (Matrix.of fun b c => pd a (fun y => g y b c) x : Mat4)ᵀ
      = Matrix.of fun b c => pd a (fun y => g y b c) x := by
  ext b c
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  exact pd_congr hU (fun y hy => congrFun (congrFun (hsymm y hy) b) c) hx a

private lemma christoffel_symm (hU : IsOpen U) {g : R4 → Mat4} 
    (hsymm : ∀ x ∈ U, (g x).IsSymm) {x : R4} (hx : x ∈ U) (a b c : Fin 4) :
    christoffel g a b c x = christoffel g a c b x := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have := congrFun (congrFun (pointwise hU hsymm hx d) c) b
  simp only [Matrix.transpose_apply, Matrix.of_apply] at this
  rw [this]; ring

private lemma killing_facts (hU : IsOpen U) {g : R4 → Mat4} {ξ : R4 → R4}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U)
    (hsymm : ∀ x ∈ U, (g x).IsSymm) (h0 : ∀ x ∈ U, (g x).det ≠ 0)
    (hξ : ∀ a, ContDiffOn ℝ ∞ (fun x => ξ x a) U)
    (hK : ∀ x ∈ U, ∀ a b, lieMetric g ξ a b x = 0) {x : R4} (hx : x ∈ U) :
    ((g x)⁻¹ * Tf g ξ x)ᵀ = -((g x)⁻¹ * Tf g ξ x) ∧ (Tf g ξ x).trace = 0 ∧
      (g x)⁻¹ * dFlat g ξ x * ((g x)⁻¹)ᵀ = (2 : ℝ) • ((g x)⁻¹ * Tf g ξ x) := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.2 (h0 x hx)
  have hgH := Matrix.mul_nonsing_inv _ hu
  have hHg := Matrix.nonsing_inv_mul _ hu
  have hs : (g x)ᵀ = g x := hsymm x hx
  set dg : Fin 4 → Mat4 := fun a => Matrix.of fun b c => pd a (fun y => g y b c) x with hdg
  set G : Fin 4 → Mat4 := fun b => Matrix.of fun a c => christoffel g a b c x with hG
  set dξ : Mat4 := Matrix.of fun a c => pd a (fun y => ξ y c) x with hdξ
  have hsd : ∀ a, (dg a)ᵀ = dg a := pointwise hU hsymm hx
  have hGG : ∀ a b c, G b a c = 1 / 2 * ∑ d, (g x)⁻¹ a d * (dg b d c + dg c d b - dg d b c) :=
    fun a b c => rfl
  have hT : ∀ b a, Tf g ξ x b a = dξ b a + ∑ d, G b a d * ξ x d := fun b a => rfl
  have hN := alg_killing hgH hs dg hsd G hGG (ξ x) dξ (Tf g ξ x) hT (hK x hx)
  obtain ⟨h1, h2, h3⟩ := alg_W hgH hHg hs _ hN
  refine ⟨h1, h2, ?_⟩
  rw [← h3]
  congr 2
  have h5 : ∀ a b, dFlat g ξ x a b = (Tf g ξ x * g x) a b - (Tf g ξ x * g x) b a := by
    intro a b
    have h6 : ∀ a b, pd a (flat g ξ b) x
        = ∑ d, (dg a b d * ξ x d + g x b d * dξ a d) := by
      intro a b
      exact pd_sum_mul hU (hg b) hξ hx a
    rw [dFlat, Matrix.of_apply, h6, h6, alg_N hgH hs dg G hGG (ξ x) dξ _ hT,
      alg_N hgH hs dg G hGG (ξ x) dξ _ hT, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : g x b d = g x d b := congrFun (congrFun hs d) b
    have e2 : g x a d = g x d a := congrFun (congrFun hs d) a
    have e3 : dg d b a = dg d a b := congrFun (congrFun (hsd d) a) b
    rw [e1, e2, e3]; ring
  ext a b
  have h7 := congrFun (congrFun hN a) b
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h7
  rw [h5, h7, Matrix.smul_apply, smul_eq_mul]; ring

private lemma alg_div (G : Fin 4 → Mat4) (hGs : ∀ a b c, G b a c = G c a b) (H T : Mat4)
    (dH : Fin 4 → Mat4) (hdH : ∀ a, dH a = -(G a * H) - H * (G a)ᵀ)
    (hW : (H * T)ᵀ = -(H * T)) (DT : Fin 4 → Mat4) (c : Fin 4) :
    ∑ a, ((G a).trace * (∑ b, H c b * T b a) + ∑ b, (dH a c b * T b a + H c b * DT a b a))
      = ∑ b, H c b * ∑ a, ((G a).trace * T b a - ∑ e, G a e b * T e a + DT a b a) := by
  have hz : ∑ a, ∑ e, G a c e * (H * T) e a = 0 := by
    have h1 : ∑ a, ∑ e, G a c e * (H * T) e a = -∑ a, ∑ e, G a c e * (H * T) e a := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have := congrFun (congrFun hW e) a
      rw [Matrix.transpose_apply, Matrix.neg_apply] at this
      rw [hGs, this]; ring
    linarith
  rw [← sub_eq_zero, ← neg_eq_zero, ← hz]
  simp only [hdH, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
  clear hz hW hdH hGs
  generalize hf : (fun a => (G a).trace) = f
  have hf' : ∀ a, (G a).trace = f a := fun a => congrFun hf a
  simp only [hf']
  clear hf hf'
  simp only [Fin.sum_univ_four]
  ring

private lemma pd_w (hU : IsOpen U) {g : R4 → Mat4} {w : R4 → ℝ}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U)
    (hsymm : ∀ x ∈ U, (g x).IsSymm) (h0 : ∀ x ∈ U, (g x).det ≠ 0)
    (hw : ContDiffOn ℝ ∞ w U) (hw2 : ∀ x ∈ U, w x ^ 2 = -(g x).det) (hw0 : ∀ x ∈ U, w x ≠ 0)
    {x : R4} (hx : x ∈ U) (a : Fin 4) :
    pd a w x = w x * (Matrix.of fun b c => christoffel g b a c x : Mat4).trace := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.2 (h0 x hx)
  have hgH := Matrix.mul_nonsing_inv _ hu
  have hHg := Matrix.nonsing_inv_mul _ hu
  have hs : (g x)ᵀ = g x := hsymm x hx
  have ht := alg_trace hgH hHg hs
    (fun a => Matrix.of fun b c => pd a (fun y => g y b c) x) (pointwise hU hsymm hx)
    (fun b => Matrix.of fun a c => christoffel g a b c x) (fun a b c => rfl) a
  have h1 : pd a (fun y => w y * w y) x = -pd a (fun y => (g y).det) x := by
    rw [pd_congr hU (h := fun y => (-1) * (g y).det) (fun y hy => by
      have := hw2 y hy; rw [← sq, this]; ring) hx a,
      pd_mul (differentiableAt_const _) (dAt hU (det_smooth hg) hx), pd_const]
    ring
  rw [pd_mul (dAt hU hw hx) (dAt hU hw hx), pd_det hU hg hx] at h1
  have h2 : ∑ i, ∑ j, (g x).adjugate i j * pd a (fun y => g y j i) x
      = (g x).det * ((g x)⁻¹ * Matrix.of fun b c => pd a (fun y => g y b c) x).trace := by
    have h3 : (g x).adjugate = (g x).det • (g x)⁻¹ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ (h0 x hx), one_smul]
    simp only [h3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  rw [h2, ht] at h1
  have h4 : (g x).det = -(w x ^ 2) := by rw [hw2 x hx, neg_neg]
  rw [h4] at h1
  have h5 : (2 * w x) * pd a w x = (2 * w x)
      * (w x * (Matrix.of fun b c => christoffel g b a c x : Mat4).trace) := by
    linear_combination h1
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (hw0 x hx)) h5

private lemma pd_H (hU : IsOpen U) {g : R4 → Mat4}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U)
    (hsymm : ∀ x ∈ U, (g x).IsSymm) (h0 : ∀ x ∈ U, (g x).det ≠ 0)
    {x : R4} (hx : x ∈ U) (a : Fin 4) :
    (Matrix.of fun b c => pd a (fun y => (g y)⁻¹ b c) x : Mat4)
      = -((Matrix.of fun b c => christoffel g b a c x) * (g x)⁻¹)
        - (g x)⁻¹ * (Matrix.of fun b c => christoffel g b a c x)ᵀ := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.2 (h0 x hx)
  have hgH := Matrix.mul_nonsing_inv _ hu
  have hHg := Matrix.nonsing_inv_mul _ hu
  have hs : (g x)ᵀ = g x := hsymm x hx
  refine alg_dH hgH hHg hs
    (fun a => Matrix.of fun b c => pd a (fun y => g y b c) x) (pointwise hU hsymm hx)
    (fun b => Matrix.of fun a c => christoffel g a b c x) (fun a b c => rfl) a _ ?_
  ext b c
  have h1 := pd_sum_mul hU (fun d => inv_smooth hg h0 b d) (fun d => hg d c) hx a
  rw [pd_congr hU (h := fun _ => (1 : Mat4) b c) (fun y hy => by
    rw [← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h0 y hy)), Matrix.mul_apply]) hx a,
    pd_const, Finset.sum_add_distrib] at h1
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.zero_apply]
  exact h1.symm

private lemma pd_T (hU : IsOpen U) {g : R4 → Mat4} {ξ : R4 → R4}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U) (h0 : ∀ x ∈ U, (g x).det ≠ 0)
    (hξ : ∀ a, ContDiffOn ℝ ∞ (fun x => ξ x a) U) {x : R4} (hx : x ∈ U) (e b a : Fin 4) :
    pd e (fun y => Tf g ξ y b a) x = pd e (pd b (fun y => ξ y a)) x
      + ∑ d, (pd e (christoffel g a b d) x * ξ x d
        + christoffel g a b d x * pd e (fun y => ξ y d) x) := by
  rw [← pd_sum_mul hU (fun d => christoffel_smooth hU hg h0 a b d) hξ hx e]
  exact pd_add (dAt hU (pd_smooth hU (hξ a) b) hx) (dAt hU (ContDiffOn.sum fun d _ =>
    (christoffel_smooth hU hg h0 a b d).mul (hξ d)) hx) e

/-- `∂ₐ (w ∇^c ξ^a) = w R^c_d ξ^d`. -/
private lemma divergence (hU : IsOpen U) {g : R4 → Mat4} {ξ : R4 → R4} {w : R4 → ℝ}
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U)
    (hsymm : ∀ x ∈ U, (g x).IsSymm) (h0 : ∀ x ∈ U, (g x).det ≠ 0)
    (hw : ContDiffOn ℝ ∞ w U) (hw2 : ∀ x ∈ U, w x ^ 2 = -(g x).det) (hw0 : ∀ x ∈ U, w x ≠ 0)
    (hξ : ∀ a, ContDiffOn ℝ ∞ (fun x => ξ x a) U)
    (hK : ∀ x ∈ U, ∀ a b, lieMetric g ξ a b x = 0) {x : R4} (hx : x ∈ U) (c : Fin 4) :
    ∑ a, pd a (fun y => w y * ∑ b, (g y)⁻¹ c b * Tf g ξ y b a) x
      = w x * ∑ b, (g x)⁻¹ c b * ∑ d, ricci g d b x * ξ x d := by
  have hTs := Tf_smooth hU hg h0 hξ
  have hHs := inv_smooth hg h0
  have hGs : ∀ a b c, christoffel g a b c x = christoffel g a c b x :=
    christoffel_symm hU hsymm hx
  obtain ⟨hW, -, -⟩ := killing_facts hU hg hsymm h0 hξ hK hx
  set G : Fin 4 → Mat4 := fun b => Matrix.of fun a c => christoffel g a b c x with hG
  have e1 : ∀ a, pd a (fun y => w y * ∑ b, (g y)⁻¹ c b * Tf g ξ y b a) x
      = w x * ((G a).trace * (∑ b, (g x)⁻¹ c b * Tf g ξ x b a)
        + ∑ b, (pd a (fun y => (g y)⁻¹ c b) x * Tf g ξ x b a
          + (g x)⁻¹ c b * pd a (fun y => Tf g ξ y b a) x)) := by
    intro a
    rw [pd_mul (dAt hU hw hx) (dAt hU (ContDiffOn.sum fun b _ => (hHs c b).mul (hTs b a)) hx),
      pd_sum_mul hU (hHs c) (fun b => hTs b a) hx, pd_w hU hg hsymm h0 hw hw2 hw0 hx]
    ring
  simp only [e1]
  rw [← Finset.mul_sum]
  congr 1
  have e2 := alg_div G (fun a b c => hGs a b c) (g x)⁻¹ (Tf g ξ x)
    (fun a => Matrix.of fun b c => pd a (fun y => (g y)⁻¹ b c) x)
    (fun a => pd_H hU hg hsymm h0 hx a) hW
    (fun a => Matrix.of fun b a' => pd a (fun y => Tf g ξ y b a') x) c
  refine e2.trans (Finset.sum_congr rfl fun b _ => ?_)
  congr 1
  have htr : ∑ a, (pd b (pd a (fun y => ξ y a)) x
      + ∑ d, (pd b (christoffel g a a d) x * ξ x d
        + christoffel g a a d x * pd b (fun y => ξ y d) x)) = 0 := by
    simp only [← pd_T hU hg h0 hξ hx]
    rw [← pd_sum Finset.univ (f := fun a y => Tf g ξ y a a) (fun a _ => dAt hU (hTs a a) hx) b]
    exact (pd_congr hU (h := fun _ => 0)
      (fun y hy => (killing_facts hU hg hsymm h0 hξ hK hy).2.1) hx b).trans (pd_const 0 b x)
  have e3 := alg_core G (fun a b c => hGs a b c)
    (fun a b => Matrix.of fun c d => pd a (christoffel g c b d) x)
    (fun a b c d => pd_congr hU (fun y hy => christoffel_symm hU hsymm hy c b d) hx a)
    (ξ x) (Matrix.of fun a c => pd a (fun y => ξ y c) x) (Tf g ξ x)
    (fun a => Matrix.of fun b c => pd a (pd b (fun y => ξ y c)) x)
    (fun b a => rfl) (fun a b c => pd_comm hU (hξ c) hx a b) b htr
  simp only [Matrix.of_apply, pd_T hU hg h0 hξ hx]
  exact e3

end Main

/-- For a Killing field `ξ` of a smooth metric `g` on an open set `U ⊆ ℝ⁴`, with volume form
`w dx⁰∧dx¹∧dx²∧dx³` (`w² = -det g`), the two-form `⋆dξ♭` is smooth, and it is closed at every
point where the Ricci tensor vanishes. -/
theorem exists_closed_komarForm (U : Set R4) (hU : IsOpen U) (g : R4 → Mat4) (ξ : R4 → R4)
    (w : R4 → ℝ)
    (hg : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U)
    (hsymm : ∀ x ∈ U, (g x).IsSymm)
    (hw : ContDiffOn ℝ ∞ w U) (hw2 : ∀ x ∈ U, w x ^ 2 = -(g x).det) (hw0 : ∀ x ∈ U, w x ≠ 0)
    (hξ : ∀ a, ContDiffOn ℝ ∞ (fun x => ξ x a) U)
    (hK : ∀ x ∈ U, ∀ a b, lieMetric g ξ a b x = 0) :
    ∃ K : R4 → R4 [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ x u v, K x ![u, v] = hodge2 (w x) (g x) (dFlat g ξ x) u v) ∧
      ContDiffOn ℝ ∞ K U ∧
      ∀ x ∈ U, (∀ b c, ricci g b c x = 0) → extDeriv K x = 0 := by
  have h0 := det_ne w g hw2 hw0
  have hTs := Tf_smooth hU hg h0 hξ
  have hHs := inv_smooth hg h0
  -- the components of the form
  set f : Fin 4 → Fin 4 → R4 → ℝ := fun c d x =>
    1 / 2 * ((g x)⁻¹ * dFlat g ξ x * ((g x)⁻¹)ᵀ) c d * w x with hf
  have hfU : ∀ c d, ∀ y ∈ U, f c d y = w y * ∑ b, (g y)⁻¹ c b * Tf g ξ y b d := by
    intro c d y hy
    simp only [hf]
    rw [(killing_facts hU hg hsymm h0 hξ hK hy).2.2, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul]
    ring
  have hfs : ∀ c d, ContDiffOn ℝ ∞ (f c d) U := fun c d =>
    (hw.mul (ContDiffOn.sum fun b _ => (hHs c b).mul (hTs b d))).congr (hfU c d)
  have hfa : ∀ c d, ∀ y ∈ U, f c d y = (-1) * f d c y := by
    intro c d y hy
    have h1 := congrFun (congrFun (killing_facts hU hg hsymm h0 hξ hK hy).1 d) c
    rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply] at h1
    rw [hfU c d y hy, hfU d c y hy, h1]
    ring
  set K : R4 → R4 [⋀^Fin 2]→L[ℝ] ℝ := fun x =>
    ∑ c, ∑ d, f c d x • volForm (Pi.single c 1) (Pi.single d 1) with hKdef
  have hKv : ∀ x v, K x v
      = ∑ c, ∑ d, f c d x * volForm (Pi.single c 1) (Pi.single d 1) v := by
    intro x v
    simp [hKdef]
  have hKs : ContDiffOn ℝ ∞ K U :=
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => (hfs c d).smul contDiffOn_const
  refine ⟨K, ?_, hKs, ?_⟩
  · intro x u v
    rw [hKv, hodge2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [volForm_apply]
    simp only [hf]
    ring
  · intro x hx hric
    have hKd : DifferentiableAt ℝ K x :=
      (hKs.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hD : ∀ a (v : Fin 2 → R4), fderiv ℝ (K · v) x (Pi.single a 1)
        = ∑ c, ∑ d, pd a (f c d) x * volForm (Pi.single c 1) (Pi.single d 1) v := by
      intro a v
      change pd a (fun y => K y v) x = _
      simp only [hKv]
      rw [pd_sum Finset.univ fun c _ => dAt hU (ContDiffOn.sum fun d _ =>
        (hfs c d).mul contDiffOn_const) hx]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [pd_sum Finset.univ fun d _ => dAt hU ((hfs c d).mul contDiffOn_const) hx]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [pd_mul (dAt hU (hfs c d) hx) (differentiableAt_const _), pd_const]
      ring
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    refine Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin 4)) fun v _ => ?_
    have hdiv : ∀ c, ∑ d, pd d (f c d) x = 0 := by
      intro c
      have := divergence hU hg hsymm h0 hw hw2 hw0 hξ hK hx c
      simp only [hric, zero_mul, Finset.sum_const_zero, mul_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun d _ => pd_congr hU (hfU c d) hx d
    have hanti : ∀ a c d, pd a (f c d) x = -pd a (f d c) x := by
      intro a c d
      rw [pd_congr hU (hfa c d) hx a, pd_mul (differentiableAt_const _) (dAt hU (hfs d c) hx),
        pd_const]
      ring
    have hcore := form_core (fun a c d => pd a (f c d) x) hanti hdiv (v 0) (v 1) (v 2)
    change extDeriv K x (fun i => Pi.basisFun ℝ (Fin 4) (v i)) = 0
    rw [extDeriv_apply hKd]
    simp only [Pi.basisFun_apply, hD]
    rw [← hcore, Fin.sum_univ_three]
    have hv : ∀ (p q r s : Fin 4) (z : Fin 2 → R4), z 0 = Pi.single p 1 → z 1 = Pi.single q 1 →
        volForm (Pi.single r 1) (Pi.single s 1) z = (eps p q r s : ℝ) := by
      intro p q r s z h1 h2
      rw [← eps_eq]
      change (Matrix.of ![z 0, z 1, _, _]).det = _
      rw [h1, h2]
    have c0 := fun r s => hv (v 1) (v 2) r s
      ((0 : Fin 3).removeNth fun i => (Pi.single (v i) 1 : R4)) (by rfl) (by rfl)
    have c1 := fun r s => hv (v 0) (v 2) r s
      ((1 : Fin 3).removeNth fun i => (Pi.single (v i) 1 : R4)) (by rfl) (by rfl)
    have c2 := fun r s => hv (v 0) (v 1) r s
      ((2 : Fin 3).removeNth fun i => (Pi.single (v i) 1 : R4)) (by rfl) (by rfl)
    simp only [c0, c1, c2]
    simp
    ring

end Smarr
