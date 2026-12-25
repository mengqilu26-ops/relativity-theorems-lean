import BDNK.Linearize

/-!
# The linearized Cauchy problem at a constant state, Fourier side

After a Fourier transform in space the linearized equations about a fluid at rest become, for each
wave vector `k`, a system of ordinary differential equations (`FourierSol`).  Strong hyperbolicity
gives an energy estimate with constants independent of `k`, which is well-posedness in every
Sobolev space `H^{s+1} × H^s`.
-/

noncomputable section
namespace BDNK
open scoped BigOperators Matrix ComplexConjugate

/-- `∑ |y_i|²`. -/
def sq2 {ι : Type*} [Fintype ι] (y : ι → ℂ) : ℝ := ∑ i, Complex.normSq (y i)

theorem sq2_nonneg {ι : Type*} [Fintype ι] (y : ι → ℂ) : 0 ≤ sq2 y :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem normSq_le_sq2 {ι : Type*} [Fintype ι] (y : ι → ℂ) (i : ι) :
    Complex.normSq (y i) ≤ sq2 y :=
  Finset.single_le_sum (f := fun i => Complex.normSq (y i))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

theorem sq2_mulVec_le {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) (x : ι → ℂ) :
    sq2 (P *ᵥ x) ≤ (∑ i, ∑ j, ‖P i j‖ ^ 2) * sq2 x := by
  unfold sq2
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq]
  calc ‖(P *ᵥ x) i‖ ^ 2 ≤ (∑ j, ‖P i j‖ * ‖x j‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ (∑ j, ‖P i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [Complex.normSq_eq_norm_sq]

theorem hasDerivAt_normSq {y : ℝ → ℂ} {y' : ℂ} {t : ℝ} (h : HasDerivAt y y' t) :
    HasDerivAt (fun s => Complex.normSq (y s)) (2 * (conj (y t) * y').re) t := by
  have h1 : HasDerivAt (fun s => (y s).re) y'.re t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h)
  have h2 : HasDerivAt (fun s => (y s).im) y'.im t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)
  have h3 := (h1.mul h1).add (h2.mul h2)
  refine h3.congr_deriv ?_
  simp [Complex.mul_re]; ring

/-- Grönwall estimate for a diagonal oscillatory system with a bounded perturbation; the rate does
not depend on the frequency `K`. -/
theorem diag_estimate {ι : Type*} [Fintype ι] (μ : ι → ℝ) (N : Matrix ι ι ℂ) :
    ∃ ν : ℝ, 0 ≤ ν ∧ ∀ (K : ℝ) (y : ℝ → ι → ℂ),
      (∀ t i, HasDerivAt (fun s => y s i)
        (Complex.I * K * μ i * y t i + (N *ᵥ y t) i) t) →
      ∀ t, 0 ≤ t → sq2 (y t) ≤ Real.exp (ν * t) * sq2 (y 0) := by
  set m := ∑ i, ∑ j, ‖N i j‖ ^ 2 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨1 + m, by linarith, fun K y hy t ht => ?_⟩
  have hder : ∀ s, HasDerivAt (fun s => sq2 (y s))
      (∑ i, 2 * (conj (y s i) * (Complex.I * K * μ i * y s i + (N *ᵥ y s) i)).re) s :=
    fun s => HasDerivAt.fun_sum fun i _ => hasDerivAt_normSq (hy s i)
  have hle : ∀ s, (∑ i, 2 * (conj (y s i) * (Complex.I * K * μ i * y s i + (N *ᵥ y s) i)).re)
      ≤ (1 + m) * sq2 (y s) := by
    intro s
    have h1 : ∀ i, 2 * (conj (y s i) * (Complex.I * K * μ i * y s i + (N *ᵥ y s) i)).re
        ≤ Complex.normSq (y s i) + Complex.normSq ((N *ᵥ y s) i) := by
      intro i
      generalize (N *ᵥ y s) i = z
      generalize y s i = x
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [sq_nonneg (x.re - z.re), sq_nonneg (x.im - z.im)]
    calc _ ≤ ∑ i, (Complex.normSq (y s i) + Complex.normSq ((N *ᵥ y s) i)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = sq2 (y s) + sq2 (N *ᵥ y s) := Finset.sum_add_distrib
      _ ≤ _ := by have := sq2_mulVec_le N (y s); linarith
  have hanti : Antitone fun s => Real.exp (-(1 + m) * s) * sq2 (y s) := by
    have hd : ∀ s, HasDerivAt (fun s => Real.exp (-(1 + m) * s) * sq2 (y s)) _ s := fun s =>
      (((hasDerivAt_id s).const_mul (-(1 + m))).exp).mul (hder s)
    refine antitone_of_hasDerivAt_nonpos hd fun s => ?_
    have := hle s
    have he := Real.exp_pos (-(1 + m) * s)
    have h5 := mul_le_mul_of_nonneg_left this he.le
    simp only [id, mul_one, Pi.zero_apply]
    linarith
  have := hanti ht
  simp only [mul_zero, Real.exp_zero, one_mul] at this
  calc sq2 (y t) = Real.exp ((1 + m) * t) * (Real.exp (-(1 + m) * t) * sq2 (y t)) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ _ := by gcongr


/-! ### The longitudinal (sound) channel -/

/-- Principal part of the longitudinal system for `(K E, E', K W, W')`. -/
def Coef.longM (c : Coef) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     ((c.βε / c.τε : ℝ) : ℂ), 0, 0, ((-(c.ρ * (c.τε + c.τQ) / c.τε) : ℝ) : ℂ);
     0, 0, 0, 1;
     0, (((c.τP + c.βε) / (c.ρ * c.τQ) : ℝ) : ℂ),
       (((c.ρ * c.τP - c.visc) / (c.ρ * c.τQ) : ℝ) : ℂ), 0]

/-- Lower-order part of the longitudinal system. -/
def Coef.longN (c : Coef) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, ((-(1 / c.τε) : ℝ) : ℂ), ((-(c.ρ / c.τε) : ℝ) : ℂ), 0;
     0, 0, 0, 0;
     ((c.c2 / (c.ρ * c.τQ) : ℝ) : ℂ), 0, 0, ((-(1 / c.τQ) : ℝ) : ℂ)]

theorem long_eigenvector {c : Coef} (hb : c.Basic) {r μ : ℝ} (hμ : μ ^ 2 = r)
    (hr : c.quadA * r ^ 2 - c.quadB * r + c.quadD = 0) :
    ∃ x : Fin 4 → ℂ, x ≠ 0 ∧ c.longM *ᵥ x = (Complex.I * μ) • x := by
  obtain ⟨h1, h2, h3, -⟩ := hb
  set d1 := c.βε / c.τε with hd1
  set d2 := c.ρ * (c.τε + c.τQ) / c.τε with hd2
  set c1 := (c.ρ * c.τP - c.visc) / (c.ρ * c.τQ) with hc1
  set c2' := (c.τP + c.βε) / (c.ρ * c.τQ) with hc2
  have hdet : (d1 + r) * (c1 + r) - r * (d2 * c2') = 0 := by
    have : (d1 + r) * (c1 + r) - r * (d2 * c2')
        = (c.quadA * r ^ 2 - c.quadB * r + c.quadD) / (c.ρ * c.τε * c.τQ) := by
      rw [hd1, hd2, hc1, hc2, Coef.quadA, Coef.quadB, Coef.quadD]
      field_simp
      ring
    rw [this, hr, zero_div]
  have hdetC : ((d1 : ℂ) + r) * (c1 + r) - r * (d2 * c2') = 0 := by exact_mod_cast hdet
  have hμC : (μ : ℂ) ^ 2 = r := by exact_mod_cast hμ
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![(d1 : ℂ) + r, -(Complex.I * μ * d2); Complex.I * μ * c2', (c1 : ℂ) + r] with hA
  have hAdet : A.det = 0 := by
    rw [hA, Matrix.det_fin_two_of]
    linear_combination hdetC + (μ : ℂ) ^ 2 * d2 * c2' * hI - d2 * c2' * hμC
  obtain ⟨z, hz, hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAdet
  have e0 := congrFun hAz 0
  have e1 := congrFun hAz 1
  simp only [hA, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at e0 e1
  refine ⟨![z 0, Complex.I * μ * z 0, z 1, Complex.I * μ * z 1], ?_, ?_⟩
  · intro h
    apply hz
    funext i
    fin_cases i
    · simpa using congrFun h 0
    · simpa using congrFun h 2
  · funext i
    fin_cases i
    · simp [Coef.longM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp only [Coef.longM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp [-Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, ← hd1, ← hd2]
      push_cast
      linear_combination e0 - (μ : ℂ) ^ 2 * z 0 * hI + z 0 * hμC
    · simp [Coef.longM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp only [Coef.longM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      simp [-Complex.ofReal_div, -Complex.ofReal_neg, -Complex.ofReal_mul, ← hc1, ← hc2]
      linear_combination e1 - (μ : ℂ) ^ 2 * z 1 * hI + z 1 * hμC


theorem sound_roots {c : Coef} (hb : c.Basic) (hs : c.StrictIneq) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ c.quadA * r₁ ^ 2 - c.quadB * r₁ + c.quadD = 0 ∧
      c.quadA * r₂ ^ 2 - c.quadB * r₂ + c.quadD = 0 := by
  have hA : 0 < c.quadA := mul_pos (mul_pos hb.ρ_pos hb.τε_pos) hb.τQ_pos
  have hdisc : 0 < c.quadB ^ 2 - 4 * c.quadA * c.quadD := by linarith [hs.disc]
  set S := √(c.quadB ^ 2 - 4 * c.quadA * c.quadD) with hS
  have hS0 : 0 < S := Real.sqrt_pos.2 hdisc
  have hS2 : S ^ 2 = c.quadB ^ 2 - 4 * c.quadA * c.quadD := Real.sq_sqrt hdisc.le
  have hSB : S < c.quadB := by
    refine lt_of_pow_lt_pow_left₀ 2 hs.B_nonneg ?_
    rw [hS2]; nlinarith [mul_pos hA hs.D_pos]
  refine ⟨(c.quadB - S) / (2 * c.quadA), (c.quadB + S) / (2 * c.quadA), ?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) (by linarith)
  · gcongr; linarith
  · field_simp; linear_combination hS2
  · field_simp; linear_combination hS2

/-- Uniform estimate for the longitudinal system. -/
theorem long_estimate {c : Coef} (hb : c.Basic) (hs : c.StrictIneq) :
    ∃ M ν : ℝ, 0 ≤ M ∧ 0 ≤ ν ∧ ∀ (K : ℝ) (X : ℝ → Fin 4 → ℂ),
      (∀ t i, HasDerivAt (fun s => X s i)
        ((K : ℂ) * (c.longM *ᵥ X t) i + (c.longN *ᵥ X t) i) t) →
      ∀ t, 0 ≤ t → sq2 (X t) ≤ M * Real.exp (ν * t) * sq2 (X 0) := by
  obtain ⟨r₁, r₂, h1, h12, hr1, hr2⟩ := sound_roots hb hs
  have h2 : 0 < r₂ := h1.trans h12
  have hs1 : 0 < √r₁ := Real.sqrt_pos.2 h1
  have hs12 : √r₁ < √r₂ := Real.sqrt_lt_sqrt h1.le h12
  set μ : Fin 4 → ℝ := ![√r₁, -√r₁, √r₂, -√r₂] with hμ
  have hμinj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [hμ] at hij ⊢ <;> linarith
  have hev : ∀ i, ∃ x : Fin 4 → ℂ, x ≠ 0 ∧ c.longM *ᵥ x = (Complex.I * μ i) • x := by
    intro i
    fin_cases i
    · exact long_eigenvector hb (Real.sq_sqrt h1.le) hr1
    · exact long_eigenvector hb (show (-√r₁) ^ 2 = r₁ by rw [neg_sq, Real.sq_sqrt h1.le]) hr1
    · exact long_eigenvector hb (Real.sq_sqrt h2.le) hr2
    · exact long_eigenvector hb (show (-√r₂) ^ 2 = r₂ by rw [neg_sq, Real.sq_sqrt h2.le]) hr2
  choose x hx0 hx using hev
  have hli : LinearIndependent ℂ x := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' c.longM)
      (fun i => Complex.I * (μ i : ℂ)) ?_ x fun i => ?_
    · intro i j hij
      exact hμinj (by exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero hij)
    · exact ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hx i), hx0 i⟩
  -- `P` has the eigenvectors as columns
  set P : Matrix (Fin 4) (Fin 4) ℂ := (Matrix.of x)ᵀ with hP
  have hPu : IsUnit P := by
    rw [hP, Matrix.isUnit_transpose]
    exact Matrix.linearIndependent_row_iff_isUnit.1 hli
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hPu
  have hdiag : c.longM * P = P * Matrix.diagonal (fun i => Complex.I * (μ i : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have := congrFun (hx j) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [mul_comm, hP, Matrix.transpose_apply, Matrix.of_apply, ← this]
    rfl
  have hdiag' : P⁻¹ * c.longM = Matrix.diagonal (fun i => Complex.I * (μ i : ℂ)) * P⁻¹ := by
    calc P⁻¹ * c.longM = P⁻¹ * (c.longM * P) * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one]
      _ = _ := by
          rw [hdiag, ← Matrix.mul_assoc P⁻¹, Matrix.nonsing_inv_mul _ hPdet, Matrix.one_mul]
  obtain ⟨ν, hν, hest⟩ := diag_estimate μ (P⁻¹ * c.longN * P)
  set m1 := ∑ i, ∑ j, ‖P i j‖ ^ 2
  set m2 := ∑ i, ∑ j, ‖P⁻¹ i j‖ ^ 2
  have hm1 : 0 ≤ m1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hm2 : 0 ≤ m2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨m1 * m2, ν, mul_nonneg hm1 hm2, hν, fun K X hX t ht => ?_⟩
  have hPX : ∀ t, P *ᵥ (P⁻¹ *ᵥ X t) = X t := by
    intro t; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mulVec]
  have hy := hest K (fun t => P⁻¹ *ᵥ X t) (by
    intro t i
    have h3 : HasDerivAt (fun s => (P⁻¹ *ᵥ X s) i)
        (∑ j, P⁻¹ i j * ((K : ℂ) * (c.longM *ᵥ X t) j + (c.longN *ᵥ X t) j)) t := by
      change HasDerivAt (fun s => ∑ j, P⁻¹ i j * X s j) _ t
      exact HasDerivAt.fun_sum fun j _ => (hX t j).const_mul _
    refine h3.congr_deriv ?_
    have h4 : ∑ j, P⁻¹ i j * ((K : ℂ) * (c.longM *ᵥ X t) j + (c.longN *ᵥ X t) j)
        = K * ((P⁻¹ * c.longM) *ᵥ X t) i + (P⁻¹ *ᵥ (c.longN *ᵥ X t)) i := by
      rw [← Matrix.mulVec_mulVec]
      generalize c.longM *ᵥ X t = z1
      generalize c.longN *ᵥ X t = z2
      change _ = (K : ℂ) * ∑ j, P⁻¹ i j * z1 j + ∑ j, P⁻¹ i j * z2 j
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h4, hdiag', ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    have h5 : (P⁻¹ * c.longN * P) *ᵥ (P⁻¹ *ᵥ X t) = P⁻¹ *ᵥ (c.longN *ᵥ X t) := by
      rw [← Matrix.mulVec_mulVec, hPX, Matrix.mulVec_mulVec]
    rw [h5]; ring) t ht
  calc sq2 (X t) = sq2 (P *ᵥ (P⁻¹ *ᵥ X t)) := by rw [hPX]
    _ ≤ m1 * sq2 (P⁻¹ *ᵥ X t) := sq2_mulVec_le _ _
    _ ≤ m1 * (Real.exp (ν * t) * sq2 (P⁻¹ *ᵥ X 0)) := by gcongr
    _ ≤ m1 * (Real.exp (ν * t) * (m2 * sq2 (X 0))) := by gcongr; exact sq2_mulVec_le _ _
    _ = _ := by ring

/-! ### Reduction to the longitudinal and transverse channels -/

/-- One spatial Fourier mode of the equations linearized about the fluid at rest,
`δε = E(t) e^{i k·x}`, `δu = (0, W(t) e^{i k·x})`; `E1, W1` and `E2, W2` are the first and second
time derivatives. -/
structure FourierSol (c : Coef) (k : Fin 3 → ℝ) (E E1 E2 : ℝ → ℂ) (W W1 W2 : ℝ → Fin 3 → ℂ) :
    Prop where
  dE : ∀ t, HasDerivAt E (E1 t) t
  dE1 : ∀ t, HasDerivAt E1 (E2 t) t
  dW : ∀ t i, HasDerivAt (fun s => W s i) (W1 t i) t
  dW1 : ∀ t i, HasDerivAt (fun s => W1 s i) (W2 t i) t
  eqT : ∀ t, (c.τε : ℂ) * E2 t + E1 t - c.βε * ((∑ j, k j ^ 2 : ℝ) : ℂ) * E t
      + c.ρ * (c.τε + c.τQ) * ∑ j, Complex.I * k j * W1 t j
      + c.ρ * ∑ j, Complex.I * k j * W t j = 0
  eqX : ∀ t i, (((c.τP : ℂ) + c.βε) * E1 t + c.c2 * E t
        + (c.ρ * c.τP - c.ζ - c.η / 3) * ∑ j, Complex.I * k j * W t j) * (Complex.I * k i)
      + c.ρ * c.τQ * W2 t i + c.ρ * W1 t i
      + c.η * ((∑ j, k j ^ 2 : ℝ) : ℂ) * W t i = 0

/-- Homogeneous energy density of a mode. -/
def homE (k : Fin 3 → ℝ) (E E1 : ℂ) (W W1 : Fin 3 → ℂ) : ℝ :=
  (∑ j, k j ^ 2) * (Complex.normSq E + sq2 W) + Complex.normSq E1 + sq2 W1

theorem homE_nonneg (k : Fin 3 → ℝ) (E E1 : ℂ) (W W1 : Fin 3 → ℂ) : 0 ≤ homE k E E1 W W1 := by
  have h1 : 0 ≤ ∑ j, k j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have := sq2_nonneg W
  have := sq2_nonneg W1
  have := Complex.normSq_nonneg E
  have := Complex.normSq_nonneg E1
  unfold homE; positivity

theorem exists_direction (k : Fin 3 → ℝ) :
    ∃ (K : ℝ) (h : Fin 3 → ℝ), 0 ≤ K ∧ ∑ j, h j ^ 2 = 1 ∧ (∀ j, k j = K * h j) ∧
      K ^ 2 = ∑ j, k j ^ 2 := by
  have h0 : 0 ≤ ∑ j, k j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hk : ∑ j, k j ^ 2 = 0
  · refine ⟨0, ![1, 0, 0], le_rfl, by simp [Fin.sum_univ_three], fun j => ?_, by simp [hk]⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (k j)).1 hk j (Finset.mem_univ j)
    simpa using this
  · have hpos : 0 < ∑ j, k j ^ 2 := lt_of_le_of_ne h0 (Ne.symm hk)
    have hs := Real.sqrt_pos.2 hpos
    refine ⟨√(∑ j, k j ^ 2), fun j => k j / √(∑ j, k j ^ 2), hs.le, ?_, fun j => ?_,
      Real.sq_sqrt h0⟩
    · simp only [div_pow, Real.sq_sqrt h0, ← Finset.sum_div]
      exact div_self hk
    · field_simp

theorem normSq_add_le (a b : ℂ) :
    Complex.normSq (a + b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
  nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]

/-- `i h·W`. -/
def lon (h : Fin 3 → ℝ) (W : Fin 3 → ℂ) : ℂ := ∑ j, Complex.I * h j * W j

/-- The part of `W` orthogonal to `h`. -/
def tra (h : Fin 3 → ℝ) (W : Fin 3 → ℂ) (i : Fin 3) : ℂ := W i + Complex.I * h i * lon h W

theorem normSq_lon_le {h : Fin 3 → ℝ} (hh : ∑ j, h j ^ 2 = 1) (W : Fin 3 → ℂ) :
    Complex.normSq (lon h W) ≤ sq2 W := by
  rw [Complex.normSq_eq_norm_sq]
  calc ‖lon h W‖ ^ 2 ≤ (∑ j, |h j| * ‖W j‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => by simp
    _ ≤ (∑ j, |h j| ^ 2) * ∑ j, ‖W j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by simp only [sq_abs, hh, one_mul, sq2, Complex.normSq_eq_norm_sq]

theorem sq2_h {h : Fin 3 → ℝ} (hh : ∑ j, h j ^ 2 = 1) (z : ℂ) :
    ∑ i, Complex.normSq (Complex.I * h i * z) = Complex.normSq z := by
  simp only [map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal, ← Finset.sum_mul, ← pow_two,
    hh]

theorem sq2_tra_le {h : Fin 3 → ℝ} (hh : ∑ j, h j ^ 2 = 1) (W : Fin 3 → ℂ) :
    sq2 (tra h W) ≤ 4 * sq2 W := by
  have h1 : sq2 (tra h W) ≤ ∑ i, (2 * Complex.normSq (W i)
      + 2 * Complex.normSq (Complex.I * h i * lon h W)) :=
    Finset.sum_le_sum fun i _ => normSq_add_le _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sq2_h hh] at h1
  have := normSq_lon_le hh W
  unfold sq2 at *
  linarith

theorem sq2_le_tra {h : Fin 3 → ℝ} (hh : ∑ j, h j ^ 2 = 1) (W : Fin 3 → ℂ) :
    sq2 W ≤ 2 * sq2 (tra h W) + 2 * Complex.normSq (lon h W) := by
  have h1 : sq2 W ≤ ∑ i, (2 * Complex.normSq (tra h W i)
      + 2 * Complex.normSq (Complex.I * h i * (-lon h W))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := normSq_add_le (tra h W i) (Complex.I * h i * (-lon h W))
    rwa [show tra h W i + Complex.I * h i * (-lon h W) = W i by unfold tra; ring] at this
  rwa [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sq2_h hh,
    Complex.normSq_neg] at h1

/-- The transverse part obeys a damped wave equation, whose energy does not increase. -/
theorem trans_energy {ρ' τ η' : ℝ} (hρ : 0 ≤ ρ') {K2 : ℝ} {Y Y1 Y2 : ℝ → Fin 3 → ℂ}
    (h1 : ∀ t i, HasDerivAt (fun s => Y s i) (Y1 t i) t)
    (h2 : ∀ t i, HasDerivAt (fun s => Y1 s i) (Y2 t i) t)
    (heq : ∀ t i, (τ : ℂ) * Y2 t i + ρ' * Y1 t i + η' * K2 * Y t i = 0) {t : ℝ} (ht : 0 ≤ t) :
    τ * sq2 (Y1 t) + η' * K2 * sq2 (Y t) ≤ τ * sq2 (Y1 0) + η' * K2 * sq2 (Y 0) := by
  have hanti : Antitone fun s => τ * sq2 (Y1 s) + η' * K2 * sq2 (Y s) := by
    have hd : ∀ s, HasDerivAt (fun s => τ * sq2 (Y1 s) + η' * K2 * sq2 (Y s))
        (τ * (∑ i, 2 * (conj (Y1 s i) * Y2 s i).re)
          + η' * K2 * ∑ i, 2 * (conj (Y s i) * Y1 s i).re) s := fun s =>
      ((HasDerivAt.fun_sum fun i _ => hasDerivAt_normSq (h2 s i)).const_mul τ).add
        ((HasDerivAt.fun_sum fun i _ => hasDerivAt_normSq (h1 s i)).const_mul (η' * K2))
    refine antitone_of_hasDerivAt_nonpos hd fun s => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun i _ => ?_
    have e := heq s i
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp at e1 e2
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have : τ * (2 * ((Y1 s i).re * (Y2 s i).re - -(Y1 s i).im * (Y2 s i).im))
        + η' * K2 * (2 * ((Y s i).re * (Y1 s i).re - -(Y s i).im * (Y1 s i).im))
        = -(2 * ρ' * ((Y1 s i).re ^ 2 + (Y1 s i).im ^ 2)) := by
      linear_combination 2 * (Y1 s i).re * e1 + 2 * (Y1 s i).im * e2
    rw [this]
    have : 0 ≤ 2 * ρ' * ((Y1 s i).re ^ 2 + (Y1 s i).im ^ 2) := by positivity
    linarith
  exact hanti ht

theorem hasDerivAt_lon {h : Fin 3 → ℝ} {W W1 : ℝ → Fin 3 → ℂ}
    (hW : ∀ t i, HasDerivAt (fun s => W s i) (W1 t i) t) (t : ℝ) :
    HasDerivAt (fun s => lon h (W s)) (lon h (W1 t)) t :=
  HasDerivAt.fun_sum fun j _ => (hW t j).const_mul _

theorem hasDerivAt_tra {h : Fin 3 → ℝ} {W W1 : ℝ → Fin 3 → ℂ}
    (hW : ∀ t i, HasDerivAt (fun s => W s i) (W1 t i) t) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun s => tra h (W s) i) (tra h (W1 t) i) t :=
  (hW t i).add ((hasDerivAt_lon hW t).const_mul _)

theorem homE_compare {τ η' ν t M K : ℝ} (hτ : 0 < τ) (hη : 0 < η') (hνt : 0 ≤ ν * t) (hM : 0 ≤ M)
    {k h : Fin 3 → ℝ} (hh : ∑ j, h j ^ 2 = 1) (hK2 : K ^ 2 = ∑ j, k j ^ 2)
    {E E1 E' E1' : ℂ} {W W1 W' W1' : Fin 3 → ℂ}
    (hlong : K ^ 2 * Complex.normSq E' + Complex.normSq E1'
        + K ^ 2 * Complex.normSq (lon h W') + Complex.normSq (lon h W1')
      ≤ M * Real.exp (ν * t) * (K ^ 2 * Complex.normSq E + Complex.normSq E1
        + K ^ 2 * Complex.normSq (lon h W) + Complex.normSq (lon h W1)))
    (htr : τ * sq2 (tra h W1') + η' * K ^ 2 * sq2 (tra h W')
      ≤ τ * sq2 (tra h W1) + η' * K ^ 2 * sq2 (tra h W)) :
    homE k E' E1' W' W1' ≤ (2 * M + 8 * ((τ + η') / min τ η')) * Real.exp (ν * t)
      * homE k E E1 W W1 := by
  have a1 := normSq_lon_le hh W
  have a2 := normSq_lon_le hh W1
  have a3 := sq2_tra_le hh W
  have a4 := sq2_tra_le hh W1
  have a5 := sq2_le_tra hh W'
  have a6 := sq2_le_tra hh W1'
  have hKK : 0 ≤ K ^ 2 := sq_nonneg K
  have p1 := sq2_nonneg (tra h W')
  have p2 := sq2_nonneg (tra h W1')
  have p3 := sq2_nonneg (tra h W)
  have p4 := sq2_nonneg (tra h W1)
  have hom0 := homE_nonneg k E E1 W W1
  have hexp : 1 ≤ Real.exp (ν * t) := Real.one_le_exp hνt
  set m := min τ η' with hm
  have hm0 : 0 < m := lt_min hτ hη
  have m1 : m ≤ τ := min_le_left _ _
  have m2 : m ≤ η' := min_le_right _ _
  clear_value m
  unfold homE at *
  rw [← hK2] at *
  set H0 := K ^ 2 * (Complex.normSq E + sq2 W) + Complex.normSq E1 + sq2 W1 with hH0
  have b1 := mul_le_mul_of_nonneg_left a1 hKK
  have b3 := mul_le_mul_of_nonneg_left a3 hKK
  have b5 := mul_le_mul_of_nonneg_left a5 hKK
  have c1 := mul_nonneg hKK (Complex.normSq_nonneg E)
  have c2 := mul_nonneg hKK (Complex.normSq_nonneg E')
  have c3 := Complex.normSq_nonneg E1
  have c4 := Complex.normSq_nonneg E1'
  have c5 := mul_nonneg hKK p1
  have c6 := mul_nonneg hKK p3
  have q0 : K ^ 2 * Complex.normSq E + Complex.normSq E1
        + K ^ 2 * Complex.normSq (lon h W) + Complex.normSq (lon h W1) ≤ H0 := by
    rw [hH0]; linarith
  set T0 := K ^ 2 * sq2 (tra h W) + sq2 (tra h W1) with hT0
  set T1 := K ^ 2 * sq2 (tra h W') + sq2 (tra h W1') with hT1
  have q1 : T0 ≤ 4 * H0 := by rw [hT0, hH0]; linarith
  have q2 : m * T1 ≤ (τ + η') * T0 := by
    have l1 : m * T1 ≤ τ * sq2 (tra h W1') + η' * K ^ 2 * sq2 (tra h W') := by
      have := mul_le_mul_of_nonneg_right m1 p2
      have := mul_le_mul_of_nonneg_right m2 c5
      rw [hT1]; linarith
    have l2 : τ * sq2 (tra h W1) + η' * K ^ 2 * sq2 (tra h W) ≤ (τ + η') * T0 := by
      have := mul_nonneg hτ.le c6
      have := mul_nonneg hη.le p4
      rw [hT0]; linarith
    linarith
  have q3 : T1 ≤ (τ + η') / m * (4 * H0) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    calc T1 * m = m * T1 := mul_comm _ _
      _ ≤ (τ + η') * T0 := q2
      _ ≤ _ := by gcongr
  have q4 : K ^ 2 * (Complex.normSq E' + sq2 W') + Complex.normSq E1' + sq2 W1'
      ≤ 2 * (K ^ 2 * Complex.normSq E' + Complex.normSq E1'
        + K ^ 2 * Complex.normSq (lon h W') + Complex.normSq (lon h W1')) + 2 * T1 := by
    rw [hT1]; linarith
  have q5 := hlong.trans (mul_le_mul_of_nonneg_left q0 (by positivity : 0 ≤ M * Real.exp (ν * t)))
  have q6 : (τ + η') / m * (4 * H0) ≤ Real.exp (ν * t) * ((τ + η') / m * (4 * H0)) :=
    le_mul_of_one_le_left (by positivity) hexp
  calc _ ≤ _ := q4
    _ ≤ 2 * (M * Real.exp (ν * t) * H0)
        + 2 * (Real.exp (ν * t) * ((τ + η') / m * (4 * H0))) := by linarith
    _ = _ := by ring

/-- Uniform-in-`k` estimate for the homogeneous energy. -/
theorem homE_estimate {c : Coef} (hb : c.Basic) (hs : c.StrictIneq) :
    ∃ M ν : ℝ, 0 ≤ M ∧ 0 ≤ ν ∧ ∀ (k : Fin 3 → ℝ) (E E1 E2 : ℝ → ℂ) (W W1 W2 : ℝ → Fin 3 → ℂ),
      FourierSol c k E E1 E2 W W1 W2 → ∀ t, 0 ≤ t →
        homE k (E t) (E1 t) (W t) (W1 t)
          ≤ M * Real.exp (ν * t) * homE k (E 0) (E1 0) (W 0) (W1 0) := by
  obtain ⟨M, ν, hM, hν, hest⟩ := long_estimate hb hs
  have hρ := hb.ρ_pos
  have hτ : 0 < c.ρ * c.τQ := mul_pos hρ hb.τQ_pos
  have hη := hs.η_pos
  have hm0 : 0 < min (c.ρ * c.τQ) c.η := lt_min hτ hη
  refine ⟨2 * M + 8 * ((c.ρ * c.τQ + c.η) / min (c.ρ * c.τQ) c.η), ν, by positivity, hν,
    fun k E E1 E2 W W1 W2 hsol t ht => ?_⟩
  obtain ⟨K, h, hK, hh, hk, hK2⟩ := exists_direction k
  have hkC : ∀ j, (k j : ℂ) = K * h j := fun j => by rw [hk j]; push_cast; rfl
  have hlk : ∀ V : Fin 3 → ℂ, ∑ j, Complex.I * k j * V j = K * lon h V := by
    intro V; simp only [lon, Finset.mul_sum, hkC]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hhC : ∑ j, (h j : ℂ) ^ 2 = 1 := by exact_mod_cast hh
  have hKC : ((∑ j, k j ^ 2 : ℝ) : ℂ) = (K : ℂ) ^ 2 := by rw [← hK2]; push_cast; rfl
  -- contraction of the momentum equation with `i h`
  have hcon : ∀ t, -(K : ℂ) * (((c.τP : ℂ) + c.βε) * E1 t + c.c2 * E t
        + (c.ρ * c.τP - c.ζ - c.η / 3) * (K * lon h (W t)))
      + c.ρ * c.τQ * lon h (W2 t) + c.ρ * lon h (W1 t) + c.η * (K : ℂ) ^ 2 * lon h (W t) = 0 := by
    intro t
    have h1 : ∑ i, Complex.I * h i * ((((c.τP : ℂ) + c.βε) * E1 t + c.c2 * E t
        + (c.ρ * c.τP - c.ζ - c.η / 3) * ∑ j, Complex.I * k j * W t j) * (Complex.I * k i)
      + c.ρ * c.τQ * W2 t i + c.ρ * W1 t i
      + c.η * ((∑ j, k j ^ 2 : ℝ) : ℂ) * W t i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hsol.eqX t i, mul_zero]
    rw [hlk, hKC] at h1
    rw [← h1]
    simp only [lon, Fin.sum_univ_three, hkC] at hhC ⊢
    linear_combination (-(K : ℂ) * (((c.τP : ℂ) + c.βε) * E1 t + c.c2 * E t
        + (c.ρ * c.τP - c.ζ - c.η / 3) * (K * (Complex.I * h 0 * W t 0 + Complex.I * h 1 * W t 1
          + Complex.I * h 2 * W t 2)))) * (-hhC) - (K : ℂ) * (((c.τP : ℂ) + c.βε) * E1 t
        + c.c2 * E t + (c.ρ * c.τP - c.ζ - c.η / 3) * (K * (Complex.I * h 0 * W t 0
          + Complex.I * h 1 * W t 1 + Complex.I * h 2 * W t 2)))
        * ((h 0 : ℂ) ^ 2 + (h 1 : ℂ) ^ 2 + (h 2 : ℂ) ^ 2) * Complex.I_sq
  -- longitudinal channel
  set X : ℝ → Fin 4 → ℂ := fun t => ![K * E t, E1 t, K * lon h (W t), lon h (W1 t)] with hX
  have hτεC : (c.τε : ℂ) ≠ 0 := by exact_mod_cast hb.τε_pos.ne'
  have hτQC : (c.τQ : ℂ) ≠ 0 := by exact_mod_cast hb.τQ_pos.ne'
  have hρC : (c.ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hXd : ∀ t i, HasDerivAt (fun s => X s i)
      ((K : ℂ) * (c.longM *ᵥ X t) i + (c.longN *ᵥ X t) i) t := by
    intro t i
    fin_cases i
    · refine ((hsol.dE t).const_mul (K : ℂ)).congr_deriv ?_
      simp [hX, Coef.longM, Coef.longN, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · refine (hsol.dE1 t).congr_deriv ?_
      have e := hsol.eqT t
      rw [hlk, hlk, hKC] at e
      simp [hX, Coef.longM, Coef.longN, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      field_simp
      linear_combination e
    · refine ((hasDerivAt_lon hsol.dW t).const_mul (K : ℂ)).congr_deriv ?_
      simp [hX, Coef.longM, Coef.longN, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · refine (hasDerivAt_lon hsol.dW1 t).congr_deriv ?_
      have e := hcon t
      simp [hX, Coef.longM, Coef.longN, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Coef.visc]
      field_simp
      linear_combination 3 * e
  have hlong := hest K X hXd t ht
  have hXsq : ∀ t, sq2 (X t) = K ^ 2 * Complex.normSq (E t) + Complex.normSq (E1 t)
      + K ^ 2 * Complex.normSq (lon h (W t)) + Complex.normSq (lon h (W1 t)) := by
    intro t
    simp [hX, sq2, Fin.sum_univ_four, Complex.normSq_mul, Complex.normSq_ofReal, pow_two]
  -- transverse channel
  have htr := trans_energy (ρ' := c.ρ) (τ := c.ρ * c.τQ) (η' := c.η) hρ.le (K2 := K ^ 2)
    (Y := fun t => tra h (W t)) (Y1 := fun t => tra h (W1 t)) (Y2 := fun t => tra h (W2 t))
    (hasDerivAt_tra hsol.dW) (hasDerivAt_tra hsol.dW1) (by
      intro t i
      have e := hsol.eqX t i
      have e' := hcon t
      rw [hlk, hKC, hkC] at e
      simp only [tra]
      push_cast
      linear_combination e + Complex.I * h i * e') ht
  rw [hXsq, hXsq] at hlong
  exact homE_compare hτ hs.η_pos (by positivity) hM hh hK2 hlong htr

/-! ### The Cauchy problem -/

open MeasureTheory ENNReal

/-- Cauchy data of one Fourier mode, `(E, ∂_t E, W, ∂_t W)`. -/
abbrev ModeData := ℂ × ℂ × (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- A curve of mode data solving the linearized equations at wave vector `k`. -/
def SolvesMode (c : Coef) (k : Fin 3 → ℝ) (ψ : ℝ → ModeData) : Prop :=
  ∃ (E2 : ℝ → ℂ) (W2 : ℝ → Fin 3 → ℂ), FourierSol c k (fun t => (ψ t).1) (fun t => (ψ t).2.1) E2
    (fun t => (ψ t).2.2.1) (fun t => (ψ t).2.2.2) W2

/-- Inhomogeneous energy density `(1+|k|²)(|E|²+|W|²) + |∂_t E|² + |∂_t W|²`. -/
def sobE (k : Fin 3 → ℝ) (d : ModeData) : ℝ :=
  (1 + ∑ j, k j ^ 2) * (Complex.normSq d.1 + sq2 d.2.2.1) + Complex.normSq d.2.1 + sq2 d.2.2.2

theorem sobE_eq (k : Fin 3 → ℝ) (d : ModeData) :
    sobE k d = homE k d.1 d.2.1 d.2.2.1 d.2.2.2 + (Complex.normSq d.1 + sq2 d.2.2.1) := by
  unfold sobE homE; ring

theorem sobE_nonneg (k : Fin 3 → ℝ) (d : ModeData) : 0 ≤ sobE k d := by
  rw [sobE_eq]
  have := homE_nonneg k d.1 d.2.1 d.2.2.1 d.2.2.2
  have := Complex.normSq_nonneg d.1
  have := sq2_nonneg d.2.2.1
  linarith

theorem sobE_eq_zero {k : Fin 3 → ℝ} {d : ModeData} (h : sobE k d = 0) : d = 0 := by
  rw [sobE_eq] at h
  have h1 := homE_nonneg k d.1 d.2.1 d.2.2.1 d.2.2.2
  have h2 := Complex.normSq_nonneg d.1
  have h3 := sq2_nonneg d.2.2.1
  have e1 : Complex.normSq d.1 = 0 := by linarith
  have e2 : sq2 d.2.2.1 = 0 := by linarith
  have e3 : homE k d.1 d.2.1 d.2.2.1 d.2.2.2 = 0 := by linarith
  unfold homE at e3
  rw [e1, e2] at e3
  have h4 := Complex.normSq_nonneg d.2.1
  have h5 := sq2_nonneg d.2.2.2
  have e4 : Complex.normSq d.2.1 = 0 := by linarith
  have e5 : sq2 d.2.2.2 = 0 := by linarith
  have hz : ∀ y : Fin 3 → ℂ, sq2 y = 0 → y = 0 := by
    intro y hy; funext i
    exact Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (y i)).1 hy i
        (Finset.mem_univ i))
  exact Prod.ext (Complex.normSq_eq_zero.1 e1) (Prod.ext (Complex.normSq_eq_zero.1 e4)
    (Prod.ext (hz _ e2) (hz _ e5)))

/-- Uniform-in-`k` estimate for the inhomogeneous energy. -/
theorem sobE_estimate {c : Coef} (hb : c.Basic) (hs : c.StrictIneq) :
    ∃ M ν : ℝ, 0 ≤ M ∧ 0 ≤ ν ∧ ∀ (k : Fin 3 → ℝ) (ψ : ℝ → ModeData), SolvesMode c k ψ →
      ∀ t, 0 ≤ t → sobE k (ψ t) ≤ M * Real.exp (ν * t) * sobE k (ψ 0) := by
  obtain ⟨M, ν, hM, hν, hest⟩ := homE_estimate hb hs
  refine ⟨2 * M + 1, ν + 1, by linarith, by linarith, fun k ψ ⟨E2, W2, hsol⟩ t ht => ?_⟩
  set H : ℝ → ℝ := fun t => homE k (ψ t).1 (ψ t).2.1 (ψ t).2.2.1 (ψ t).2.2.2 with hH
  set G : ℝ → ℝ := fun t => Complex.normSq (ψ t).1 + sq2 (ψ t).2.2.1 with hG
  have hH1 : ∀ t, 0 ≤ t → H t ≤ M * Real.exp (ν * t) * H 0 := fun t ht => hest k _ _ _ _ _ _ hsol t ht
  have hH0 : 0 ≤ H 0 := homE_nonneg _ _ _ _ _
  have hG0 : ∀ t, 0 ≤ G t := fun t => add_nonneg (Complex.normSq_nonneg _) (sq2_nonneg _)
  set G' : ℝ → ℝ := fun t => 2 * (conj (ψ t).1 * (ψ t).2.1).re
    + ∑ i, 2 * (conj ((ψ t).2.2.1 i) * (ψ t).2.2.2 i).re with hG'
  have hGd : ∀ t, HasDerivAt G (G' t) t := fun t =>
    (hasDerivAt_normSq (hsol.dE t)).add (HasDerivAt.fun_sum fun i _ => hasDerivAt_normSq (hsol.dW t i))
  have hle1 : ∀ a b : ℂ, 2 * (conj a * b).re ≤ Complex.normSq a + Complex.normSq b := by
    intro a b
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]
  have hGle : ∀ t, G' t ≤ G t + H t := by
    intro t
    have h1 := hle1 (ψ t).1 (ψ t).2.1
    have h2 : ∑ i, 2 * (conj ((ψ t).2.2.1 i) * (ψ t).2.2.2 i).re
        ≤ sq2 (ψ t).2.2.1 + sq2 (ψ t).2.2.2 := by
      unfold sq2; rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hle1 _ _
    have h3 : 0 ≤ (∑ j, k j ^ 2) * (Complex.normSq (ψ t).1 + sq2 (ψ t).2.2.1) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hG0 t)
    simp only [hG', hG, hH, homE]
    linarith
  set Q : ℝ → ℝ := fun t => Real.exp (-(ν + 1) * t) * G t + M * H 0 * Real.exp (-t) with hQ
  have hQd : ∀ t, HasDerivAt Q (Real.exp (-(ν + 1) * t) * (G' t - (ν + 1) * G t)
      - M * H 0 * Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (-(ν + 1) * t)) (Real.exp (-(ν + 1) * t) * (-(ν + 1))) t := by
      simpa using ((hasDerivAt_id t).const_mul (-(ν + 1))).exp
    have h2 : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    refine ((h1.mul (hGd t)).add (h2.const_mul (M * H 0))).congr_deriv ?_
    ring
  have hanti : AntitoneOn Q (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hQd t).continuousAt.continuousWithinAt)
      (fun t _ => (hQd t).differentiableAt.differentiableWithinAt) fun t ht' => ?_
    rw [interior_Ici] at ht'
    have ht0 : 0 ≤ t := le_of_lt ht'
    rw [(hQd t).deriv]
    have h1 := hGle t
    have h2 := hH1 t ht0
    have h3 : G' t - (ν + 1) * G t ≤ M * Real.exp (ν * t) * H 0 := by
      nlinarith [mul_nonneg hν (hG0 t)]
    have h4 : Real.exp (-(ν + 1) * t) * (M * Real.exp (ν * t) * H 0) = M * H 0 * Real.exp (-t) := by
      rw [show -t = -(ν + 1) * t + ν * t by ring, Real.exp_add]; ring
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(ν + 1) * t)).le
    linarith
  have h0 := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [hQ, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_one] at h0
  have h6 : Real.exp (-(ν + 1) * t) * G t ≤ G 0 + M * H 0 := by
    have : 0 ≤ M * H 0 * Real.exp (-t) := by positivity
    linarith
  have h7 : G t ≤ Real.exp ((ν + 1) * t) * (G 0 + M * H 0) := by
    calc G t = Real.exp ((ν + 1) * t) * (Real.exp (-(ν + 1) * t) * G t) := by
          rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ _ := by gcongr
  have h8 : Real.exp (ν * t) ≤ Real.exp ((ν + 1) * t) := Real.exp_le_exp.2 (by nlinarith)
  have h9 : H t ≤ M * Real.exp ((ν + 1) * t) * H 0 := (hH1 t ht).trans (by gcongr)
  have e0 : sobE k (ψ 0) = H 0 + G 0 := sobE_eq _ _
  have e1 : sobE k (ψ t) = H t + G t := sobE_eq _ _
  rw [e0, e1]
  have h10 := hG0 0
  have h11 := Real.exp_pos ((ν + 1) * t)
  have h12 : 0 ≤ M * G 0 := mul_nonneg hM h10
  nlinarith [mul_nonneg h11.le h12, mul_nonneg h11.le hH0]

/-- Generator of the evolution of the mode `k`. -/
def genLin (c : Coef) (k : Fin 3 → ℝ) : ModeData →ₗ[ℝ] ModeData where
  toFun d := (d.2.1,
    -(d.2.1 - c.βε * ((∑ j, k j ^ 2 : ℝ) : ℂ) * d.1
      + c.ρ * (c.τε + c.τQ) * ∑ j, Complex.I * k j * d.2.2.2 j
      + c.ρ * ∑ j, Complex.I * k j * d.2.2.1 j) / c.τε,
    d.2.2.2,
    fun i => -((((c.τP : ℂ) + c.βε) * d.2.1 + c.c2 * d.1
        + (c.ρ * c.τP - c.ζ - c.η / 3) * ∑ j, Complex.I * k j * d.2.2.1 j) * (Complex.I * k i)
      + c.ρ * d.2.2.2 i + c.η * ((∑ j, k j ^ 2 : ℝ) : ℂ) * d.2.2.1 i) / (c.ρ * c.τQ))
  map_add' x y := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_)))
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]; ring
  map_smul' r x := by
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_)))
    · simp [Fin.sum_univ_three]; ring
    · simp [Fin.sum_univ_three]; ring

/-- The generator as a continuous linear map. -/
def gen (c : Coef) (k : Fin 3 → ℝ) : ModeData →L[ℝ] ModeData := (genLin c k).toContinuousLinearMap

theorem continuous_gen (c : Coef) : Continuous (gen c) := by
  rw [continuous_clm_apply]
  intro d
  change Continuous fun k => genLin c k d
  simp only [genLin, LinearMap.coe_mk, AddHom.coe_mk]
  fun_prop

/-- The evolution operator of the mode `k`. -/
def flow (c : Coef) (t : ℝ) (k : Fin 3 → ℝ) : ModeData →L[ℝ] ModeData :=
  NormedSpace.exp (t • gen c k)

theorem hasDerivAt_flow (c : Coef) (k : Fin 3 → ℝ) (d : ModeData) (t : ℝ) :
    HasDerivAt (fun s => flow c s k d) (gen c k (flow c t k d)) t := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (gen c k) t
  have h1 := h.clm_apply (hasDerivAt_const t d)
  simpa [flow] using h1

theorem hasDerivAt_fst' {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A × B} {f' : A × B} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_snd' {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A × B} {f' : A × B} {t : ℝ}
    (h : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt t h

theorem flow_zero (c : Coef) (k : Fin 3 → ℝ) (d : ModeData) : flow c 0 k d = d := by
  have h : (0 : ℝ) • gen c k = 0 := ContinuousLinearMap.ext fun d => zero_smul ℝ (gen c k d)
  rw [flow, h, NormedSpace.exp_zero]; rfl

theorem continuous_flow (c : Coef) (t : ℝ) : Continuous (flow c t) := by
  let : NormedAlgebra ℚ (ModeData →L[ℝ] ModeData) :=
    NormedAlgebra.restrictScalars ℚ ℝ (ModeData →L[ℝ] ModeData)
  exact NormedSpace.exp_continuous.comp ((continuous_gen c).const_smul t)

instance : BorelSpace ModeData := by
  have h1 : BorelSpace (Fin 3 → ℂ) := Pi.borelSpace
  have h2 : BorelSpace ((Fin 3 → ℂ) × (Fin 3 → ℂ)) := Prod.borelSpace
  have h3 : BorelSpace (ℂ × (Fin 3 → ℂ) × (Fin 3 → ℂ)) := Prod.borelSpace
  exact Prod.borelSpace

instance : MeasurableSMul₂ ℝ ModeData :=
  ⟨(continuous_fst.smul continuous_snd).measurable⟩

theorem measurable_flow (c : Coef) (t : ℝ) {D : (Fin 3 → ℝ) → ModeData} (hD : Measurable D) :
    Measurable fun k => flow c t k (D k) := by
  set b := Module.finBasis ℝ ModeData with hb
  have h1 : (fun k => flow c t k (D k)) = fun k => ∑ i, b.equivFunL (D k) i • flow c t k (b i) := by
    funext k
    conv_lhs => rw [← b.sum_repr (D k)]
    simp only [map_sum, map_smul]
    rfl
  rw [h1]
  refine Finset.measurable_sum _ fun i _ => ?_
  have m1 : Measurable fun k => b.equivFunL (D k) i :=
    (measurable_pi_apply i).comp (b.equivFunL.continuous.measurable.comp hD)
  have m2 : Measurable fun k => flow c t k (b i) :=
    ((continuous_flow c t).clm_apply continuous_const).measurable
  exact m1.smul m2

theorem solves_of_hasDerivAt {c : Coef} (hb : c.Basic) {k : Fin 3 → ℝ} {ψ : ℝ → ModeData}
    (h : ∀ t, HasDerivAt ψ (gen c k (ψ t)) t) : SolvesMode c k ψ := by
  have hτε : (c.τε : ℂ) ≠ 0 := by exact_mod_cast hb.τε_pos.ne'
  have hτQ : (c.τQ : ℂ) ≠ 0 := by exact_mod_cast hb.τQ_pos.ne'
  have hρ : (c.ρ : ℂ) ≠ 0 := by exact_mod_cast hb.ρ_pos.ne'
  have p1 : ∀ t, HasDerivAt (fun t => (ψ t).1) (gen c k (ψ t)).1 t := fun t =>
    hasDerivAt_fst' (h t)
  have p2 : ∀ t, HasDerivAt (fun t => (ψ t).2) (gen c k (ψ t)).2 t := fun t =>
    hasDerivAt_snd' (h t)
  have p3 : ∀ t, HasDerivAt (fun t => (ψ t).2.1) (gen c k (ψ t)).2.1 t := fun t =>
    hasDerivAt_fst' (p2 t)
  have p4 : ∀ t, HasDerivAt (fun t => (ψ t).2.2) (gen c k (ψ t)).2.2 t := fun t =>
    hasDerivAt_snd' (p2 t)
  have p5 : ∀ t, HasDerivAt (fun t => (ψ t).2.2.1) (gen c k (ψ t)).2.2.1 t := fun t =>
    hasDerivAt_fst' (p4 t)
  have p6 : ∀ t, HasDerivAt (fun t => (ψ t).2.2.2) (gen c k (ψ t)).2.2.2 t := fun t =>
    hasDerivAt_snd' (p4 t)
  refine ⟨fun t => (gen c k (ψ t)).2.1, fun t => (gen c k (ψ t)).2.2.2, ⟨p1, p3,
    fun t i => (hasDerivAt_pi.1 (p5 t)) i, fun t i => (hasDerivAt_pi.1 (p6 t)) i,
    fun t => ?_, fun t i => ?_⟩⟩
  · simp only [gen, genLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    field_simp
    ring
  · simp only [gen, genLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    field_simp
    ring

theorem SolvesMode.sub {c : Coef} {k : Fin 3 → ℝ} {ψ ψ' : ℝ → ModeData} (h : SolvesMode c k ψ)
    (h' : SolvesMode c k ψ') : SolvesMode c k (fun t => ψ t - ψ' t) := by
  obtain ⟨E2, W2, h⟩ := h
  obtain ⟨E2', W2', h'⟩ := h'
  refine ⟨fun t => E2 t - E2' t, fun t i => W2 t i - W2' t i, ⟨fun t => (h.dE t).sub (h'.dE t),
    fun t => (h.dE1 t).sub (h'.dE1 t), fun t i => (h.dW t i).sub (h'.dW t i),
    fun t i => (h.dW1 t i).sub (h'.dW1 t i), fun t => ?_, fun t i => ?_⟩⟩
  · have a := h.eqT t
    have b := h'.eqT t
    simp only [Fin.sum_univ_three, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at a b ⊢
    linear_combination a - b
  · have a := h.eqX t i
    have b := h'.eqX t i
    simp only [Fin.sum_univ_three, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply] at a b ⊢
    linear_combination a - b

/-- The square of the `H^{s+1} × H^s` norm of Cauchy data given by their Fourier transforms:
`∫ (1+|k|²)^s [ (1+|k|²)(|E|²+|W|²) + |∂_t E|² + |∂_t W|² ] dk`. -/
def sobolevSq (s : ℝ) (D : (Fin 3 → ℝ) → ModeData) : ℝ≥0∞ :=
  ∫⁻ k, ENNReal.ofReal ((1 + ∑ j, k j ^ 2) ^ s * sobE k (D k))

/-- **Well-posedness of the linearized Cauchy problem in Sobolev spaces** (Fourier side).  Under the
strict inequalities there are constants `M, ν` such that for every `s` and all measurable data of
finite `H^{s+1} × H^s` norm there is a solution, measurable in `k` at each time, whose norm at time
`t ≥ 0` is at most `M e^{ν t}` times that of the data, and it is the only solution. -/
theorem linear_cauchy_wellPosed {c : Coef} (hb : c.Basic) (hs : c.StrictIneq) :
    ∃ M ν : ℝ, 0 ≤ M ∧ 0 ≤ ν ∧ ∀ (s : ℝ) (D : (Fin 3 → ℝ) → ModeData), Measurable D →
      sobolevSq s D < ∞ →
      ∃ Ψ : ℝ → (Fin 3 → ℝ) → ModeData,
        Ψ 0 = D ∧ (∀ k, SolvesMode c k fun t => Ψ t k) ∧ (∀ t, Measurable (Ψ t)) ∧
        (∀ t, 0 ≤ t → sobolevSq s (Ψ t) ≤ ENNReal.ofReal (M * Real.exp (ν * t)) * sobolevSq s D) ∧
        (∀ t, 0 ≤ t → sobolevSq s (Ψ t) < ∞) ∧
        ∀ Ψ' : ℝ → (Fin 3 → ℝ) → ModeData, Ψ' 0 = D → (∀ k, SolvesMode c k fun t => Ψ' t k) →
          ∀ t, 0 ≤ t → Ψ' t = Ψ t := by
  obtain ⟨M, ν, hM, hν, hest⟩ := sobE_estimate hb hs
  refine ⟨M, ν, hM, hν, fun s D hD hfin => ?_⟩
  have h0 : ∀ k, flow c 0 k (D k) = D k := fun k => flow_zero c k _
  have hsol : ∀ k, SolvesMode c k fun t => flow c t k (D k) := fun k =>
    solves_of_hasDerivAt hb fun t => hasDerivAt_flow c k (D k) t
  have hbound : ∀ t, 0 ≤ t → sobolevSq s (fun k => flow c t k (D k))
      ≤ ENNReal.ofReal (M * Real.exp (ν * t)) * sobolevSq s D := by
    intro t ht
    unfold sobolevSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun k => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hest k _ (hsol k) t ht
    simp only [h0] at h1
    have h2 : 0 ≤ (1 + ∑ j, k j ^ 2) ^ s := by positivity
    calc _ ≤ (1 + ∑ j, k j ^ 2) ^ s * (M * Real.exp (ν * t) * sobE k (D k)) := by gcongr
      _ = _ := by ring
  refine ⟨fun t k => flow c t k (D k), funext h0, hsol, fun t => ?_, hbound,
    fun t ht => (hbound t ht).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin),
    fun Ψ' h1 h2 t ht => ?_⟩
  · exact measurable_flow c t hD
  · funext k
    have h3 := hest k _ ((h2 k).sub (hsol k)) t ht
    have h4 : Ψ' 0 k - flow c 0 k (D k) = 0 := by rw [h0, h1, sub_self]
    simp only [h4] at h3
    have h5 : sobE k (0 : ModeData) = 0 := by simp [sobE, sq2]
    rw [h5, mul_zero] at h3
    exact sub_eq_zero.1 (sobE_eq_zero (le_antisymm h3 (sobE_nonneg _ _)))

/-! ### Link with the field equations -/

/-- The fluid at rest. -/
def restVel : Fin 4 → ℝ := ![1, 0, 0, 0]

theorem restVel_unit : ∑ a, ∑ b, mink a b * restVel a * restVel b = -1 := by
  simp [restVel, mink, Fin.sum_univ_four, Matrix.diagonal]

/-- `e^{i k·x}`. -/
def spaceMode (k : Fin 3 → ℝ) (x : Pt) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, (k j : ℂ) * (x j.succ : ℂ))

theorem spaceMode_eq (k : Fin 3 → ℝ) (x : Pt) : spaceMode k x = mode 0 k x := by
  simp [spaceMode, mode]

/-- `F(t) e^{i k·x}`. -/
def wave (k : Fin 3 → ℝ) (F : ℝ → ℂ) (x : Pt) : ℂ := F (x 0) * spaceMode k x

/-- Derivatives of `F(t) e^{i k·x}` on the amplitude. -/
def ampD (k : Fin 3 → ℝ) (F F1 : ℝ → ℂ) (a : Fin 4) (t : ℝ) : ℂ :=
  (Fin.cons (F1 t) (fun j => Complex.I * k j * F t) : Fin 4 → ℂ) a

theorem hasFDerivAt_wave (k : Fin 3 → ℝ) {F : ℝ → ℂ} {F1 : ℂ} {x : Pt} (hF : HasDerivAt F F1 (x 0)) :
    HasFDerivAt (wave k F)
      (F (x 0) • (spaceMode k x • phase (modeCov 0 k))
        + spaceMode k x • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight F1)
      x := by
  have h1 : HasFDerivAt (spaceMode k) (spaceMode k x • phase (modeCov 0 k)) x := by
    have h := ((phase (modeCov 0 k)).hasFDerivAt (x := x)).cexp
    have e : spaceMode k = fun x => Complex.exp (phase (modeCov 0 k) x) := by
      funext y; rw [spaceMode_eq, mode_eq]
    rw [e]; exact h
  have h2 : HasFDerivAt (fun y : Pt => F (y 0))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight F1) x := by
    have h := hF.hasFDerivAt.comp x
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v
    simp
  exact h2.mul h1

theorem pd_wave (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℝ) {F F1 : ℝ → ℂ} (hF : ∀ t, HasDerivAt F (F1 t) t)
    (a : Fin 4) (x : Pt) :
    pd a (fun y => L (wave k F y)) x = L (wave k (ampD k F F1 a) x) := by
  have h := (L.hasFDerivAt.comp x (hasFDerivAt_wave k (hF (x 0)))).fderiv
  simp only [Function.comp_def] at h
  unfold pd
  rw [h]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, phase_single,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  refine Fin.cases ?_ (fun j => ?_) a
  · simp [wave, ampD, modeCov, mul_comm]
  · simp [wave, ampD, modeCov, (Fin.succ_ne_zero j).symm]
    ring

theorem contDiff_two_of {F F1 F2 : ℝ → ℂ} (h1 : ∀ t, HasDerivAt F (F1 t) t)
    (h2 : ∀ t, HasDerivAt F1 (F2 t) t) (h3 : Continuous F2) : ContDiff ℝ 2 F := by
  have d1 : deriv F = F1 := funext fun t => (h1 t).deriv
  have d2 : deriv F1 = F2 := funext fun t => (h2 t).deriv
  have e1 : ContDiff ℝ 1 F1 :=
    contDiff_one_iff_deriv.2 ⟨fun t => (h2 t).differentiableAt, by rw [d2]; exact h3⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun t => (h1 t).differentiableAt, by simp, by rw [d1]; exact e1⟩

theorem contDiff_wave (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℝ) {F : ℝ → ℂ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 fun x => L (wave k F x) := by
  have h1 : ContDiff ℝ 2 (spaceMode k) := by
    have e : spaceMode k = fun x => Complex.exp (phase (modeCov 0 k) x) := by
      funext y; rw [spaceMode_eq, mode_eq]
    rw [e]; exact (phase _).contDiff.cexp
  exact L.contDiff.comp ((hF.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff).mul h1)

/-- The linearized stress tensor at rest, in components. -/
theorem linT_rest (c : Coef) (E : ℂ) (dE V : Fin 4 → ℂ) (dV : Fin 4 → Fin 4 → ℂ)
    (hV : V 0 = 0) (hdV : ∀ a, dV a 0 = 0) :
    (linT c restVel E dE V dV 0 0 = E + c.τε * (dE 0 + c.ρ * ∑ j : Fin 3, dV j.succ j.succ)) ∧
    (∀ i : Fin 3, linT c restVel E dE V dV 0 i.succ
      = c.ρ * V i.succ + c.τQ * c.ρ * dV 0 i.succ + c.βε * dE i.succ) ∧
    (∀ i : Fin 3, linT c restVel E dE V dV i.succ 0
      = c.ρ * V i.succ + c.τQ * c.ρ * dV 0 i.succ + c.βε * dE i.succ) ∧
    (∀ i j : Fin 3, linT c restVel E dE V dV i.succ j.succ
      = (if i = j then c.c2 * E - c.ζ * ∑ l : Fin 3, dV l.succ l.succ
          + c.τP * (dE 0 + c.ρ * ∑ l : Fin 3, dV l.succ l.succ)
          + 2 / 3 * c.η * ∑ l : Fin 3, dV l.succ l.succ else 0)
        - c.η * (dV i.succ j.succ + dV j.succ i.succ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [linT, linS, linQ, linShear, Dup, Dlow, restVel, mink, Matrix.diagonal, Fin.sum_univ_four,
      Fin.sum_univ_three, hV, hdV]
    ring
  · intro i
    fin_cases i <;>
    · simp [linT, linS, linQ, linShear, Dup, Dlow, restVel, mink, Matrix.diagonal,
        Fin.sum_univ_four, hV, hdV]
      try ring
  · intro i
    fin_cases i <;>
    · simp [linT, linS, linQ, linShear, Dup, Dlow, restVel, mink, Matrix.diagonal,
        Fin.sum_univ_four, hV, hdV]
      try ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
    · simp [linT, linS, linQ, linShear, Dup, Dlow, restVel, mink, Matrix.diagonal,
        Fin.sum_univ_four, Fin.sum_univ_three, hdV]
      try ring

theorem linT_wave (L : ℂ →L[ℝ] ℝ) (c : Coef) (u : Fin 4 → ℝ) (k : Fin 3 → ℝ)
    (E : ℝ → ℂ) (dE V : Fin 4 → ℝ → ℂ) (dV : Fin 4 → Fin 4 → ℝ → ℂ) (m n : Fin 4) (y : Pt) :
    linT c u (L (wave k E y)) (fun a => L (wave k (dE a) y)) (fun a => L (wave k (V a) y))
        (fun a b => L (wave k (dV a b) y)) m n =
      L (wave k (fun t => linT c u (E t) (fun a => dE a t) (fun a => V a t)
        (fun a b => dV a b t) m n) y) := by
  have := map_linT ((L : ℂ →ₗ[ℝ] ℝ).comp (LinearMap.mulRight ℝ (spaceMode k y))) c u (E (y 0))
    (fun a => dE a (y 0)) (fun a => V a (y 0)) (fun a b => dV a b (y 0)) m n
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe] at this
  simp only [wave, this]

/-- Left-hand sides of the two families of equations in `FourierSol`. -/
def fourierEq (c : Coef) (k : Fin 3 → ℝ) (E E1 E2 : ℂ) (W W1 W2 : Fin 3 → ℂ) (n : Fin 4) : ℂ :=
  (Fin.cons ((c.τε : ℂ) * E2 + E1 - c.βε * ((∑ j, k j ^ 2 : ℝ) : ℂ) * E
      + c.ρ * (c.τε + c.τQ) * ∑ j, Complex.I * k j * W1 j
      + c.ρ * ∑ j, Complex.I * k j * W j)
    (fun i => (((c.τP : ℂ) + c.βε) * E1 + c.c2 * E
        + (c.ρ * c.τP - c.ζ - c.η / 3) * ∑ j, Complex.I * k j * W j) * (Complex.I * k i)
      + c.ρ * c.τQ * W2 i + c.ρ * W1 i
      + c.η * ((∑ j, k j ^ 2 : ℝ) : ℂ) * W i) : Fin 4 → ℂ) n

/-- First variation of the fluid equations along `Re` or `Im` of `(E(t), 0, W(t)) e^{i k·x}`. -/
theorem hasDerivAt_wave {C : Fluid} {ε₀ : ℝ}
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀) (L : ℂ →L[ℝ] ℝ) (k : Fin 3 → ℝ)
    {E E1 E2 : ℝ → ℂ} {W W1 W2 : ℝ → Fin 3 → ℂ}
    (dE : ∀ t, HasDerivAt E (E1 t) t) (dE1 : ∀ t, HasDerivAt E1 (E2 t) t)
    (dW : ∀ t i, HasDerivAt (fun s => W s i) (W1 t i) t)
    (dW1 : ∀ t i, HasDerivAt (fun s => W1 s i) (W2 t i) t)
    (cE : Continuous E2) (cW : ∀ i, Continuous fun t => W2 t i) (x : Pt) (n : Fin 4) :
    HasDerivAt (fun s => (linePerturb ε₀ restVel (fun x => L (wave k E x))
        (fun x a => L (wave k (fun t => (Fin.cons 0 (W t) : Fin 4 → ℂ) a) x)) s).divStress C n x)
      (L (wave k (fun t => fourierEq (C.coef ε₀) k (E t) (E1 t) (E2 t) (W t) (W1 t) (W2 t) n) x))
      0 := by
  set c := C.coef ε₀ with hc
  set V : Fin 4 → ℝ → ℂ := fun a t => (Fin.cons 0 (W t) : Fin 4 → ℂ) a with hV
  set V1 : Fin 4 → ℝ → ℂ := fun a t => (Fin.cons 0 (W1 t) : Fin 4 → ℂ) a with hV1
  set V2 : Fin 4 → ℝ → ℂ := fun a t => (Fin.cons 0 (W2 t) : Fin 4 → ℂ) a with hV2
  have dV : ∀ a t, HasDerivAt (V a) (V1 a t) t := by
    intro a t
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hasDerivAt_const t (0 : ℂ)
    · exact dW t j
  have dV1 : ∀ a t, HasDerivAt (V1 a) (V2 a t) t := by
    intro a t
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hasDerivAt_const t (0 : ℂ)
    · exact dW1 t j
  have cV : ∀ a, Continuous (V2 a) := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · exact continuous_const
    · exact cW j
  have h := hasDerivAt_divStress (u₀ := restVel) (e := fun x => L (wave k E x))
    (v := fun x a => L (wave k (V a) x)) (contDiff_wave L k (contDiff_two_of dE dE1 cE))
    (fun a => contDiff_wave L k (contDiff_two_of (dV a) (dV1 a) (cV a)))
    x hP hη hζ hτε hτP hτQ hβ n
  rw [← hc] at h
  refine h.congr_deriv ?_
  simp only [pd_wave L k dE, fun b => pd_wave L k (dV b), linT_wave]
  set T : Fin 4 → ℝ → ℂ := fun m t => linT c restVel (E t) (fun a => ampD k E E1 a t)
    (fun a => V a t) (fun a b => ampD k (V b) (V1 b) a t) m n with hT
  have zV : ∀ t, V 0 t = 0 := fun _ => rfl
  have zdV : ∀ t a, ampD k (V 0) (V1 0) a t = 0 := by
    intro t a
    refine Fin.cases ?_ (fun j => ?_) a <;> simp [ampD, hV, hV1]
  have dEd : Differentiable ℝ E := fun t => (dE t).differentiableAt
  have dE1d : Differentiable ℝ E1 := fun t => (dE1 t).differentiableAt
  have dWd : ∀ i, Differentiable ℝ fun t => W t i := fun i t => (dW t i).differentiableAt
  have dW1d : ∀ i, Differentiable ℝ fun t => W1 t i := fun i t => (dW1 t i).differentiableAt
  have hrest := fun t => linT_rest c (E t) (fun a => ampD k E E1 a t) (fun a => V a t)
    (fun a b => ampD k (V b) (V1 b) a t) (zV t) (zdV t)
  -- explicit time-dependent stress components and their time derivatives
  have key : ∀ m, ∃ T1 : ℝ → ℂ, (∀ t, HasDerivAt (T m) (T1 t) t) ∧
      (m = 0 → ∀ t, T1 t + ∑ j : Fin 3, Complex.I * k j * T j.succ t
        = fourierEq c k (E t) (E1 t) (E2 t) (W t) (W1 t) (W2 t) n) := by
    intro m
    have hsumd : ∀ t, HasDerivAt (fun s => ∑ j : Fin 3, Complex.I * k j * W s j)
        (∑ j : Fin 3, Complex.I * k j * W1 t j) t := fun t =>
      HasDerivAt.fun_sum fun j _ => (dW t j).const_mul _
    refine Fin.cases ?_ (fun i => ?_) m
    · revert T
      refine Fin.cases ?_ (fun l => ?_) n
      · intro T hT
        have hT0 : T 0 = fun t => E t + c.τε * (E1 t + c.ρ * ∑ j : Fin 3, Complex.I * k j * W t j) :=
          funext fun t => (hrest t).1
        have hTj : ∀ j : Fin 3, T j.succ = fun t => c.ρ * W t j + c.τQ * c.ρ * W1 t j
            + c.βε * (Complex.I * k j * E t) := fun j => funext fun t => (hrest t).2.2.1 j
        refine ⟨fun t => E1 t + c.τε * (E2 t + c.ρ * ∑ j : Fin 3, Complex.I * k j * W1 t j),
          fun t => ?_, fun _ t => ?_⟩
        · rw [hT0]
          exact (dE t).add (((dE1 t).add ((hsumd t).const_mul _)).const_mul _)
        · simp only [hTj, fourierEq, Fin.cons_zero, Fin.sum_univ_three]
          push_cast
          linear_combination ((c.βε : ℂ) * E t * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2))
            * Complex.I_sq
      · intro T hT
        have hT0 : T 0 = fun t => c.ρ * W t l + c.τQ * c.ρ * W1 t l
            + c.βε * (Complex.I * k l * E t) := funext fun t => (hrest t).2.1 l
        have hTj : ∀ j : Fin 3, T j.succ = fun t => (if j = l then c.c2 * E t
              - c.ζ * ∑ i : Fin 3, Complex.I * k i * W t i
              + c.τP * (E1 t + c.ρ * ∑ i : Fin 3, Complex.I * k i * W t i)
              + 2 / 3 * c.η * ∑ i : Fin 3, Complex.I * k i * W t i else 0)
            - c.η * (Complex.I * k j * W t l + Complex.I * k l * W t j) :=
          fun j => funext fun t => (hrest t).2.2.2 j l
        refine ⟨fun t => c.ρ * W1 t l + c.τQ * c.ρ * W2 t l + c.βε * (Complex.I * k l * E1 t),
          fun t => ?_, fun _ t => ?_⟩
        · rw [hT0]
          exact (((dW t l).const_mul _).add ((dW1 t l).const_mul _)).add
            (((dE t).const_mul _).const_mul _)
        · simp only [hTj, fourierEq, Fin.cons_succ, Fin.sum_univ_three]
          push_cast
          fin_cases l <;>
          · simp
            linear_combination (-(c.η : ℂ) * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2)
              * W t _) * Complex.I_sq
    · have hd : Differentiable ℝ (T i.succ) := by
        have dVd : ∀ a, Differentiable ℝ (V a) := fun a t => (dV a t).differentiableAt
        have dV1d : ∀ a, Differentiable ℝ (V1 a) := fun a t => (dV1 a t).differentiableAt
        have dA : ∀ a, Differentiable ℝ (ampD k E E1 a) := by
          intro a
          refine Fin.cases ?_ (fun j => ?_) a
          · exact dE1d
          · exact dEd.const_mul _
        have dB : ∀ a b, Differentiable ℝ (ampD k (V b) (V1 b) a) := by
          intro a b
          refine Fin.cases ?_ (fun j => ?_) a
          · exact dV1d b
          · exact (dVd b).const_mul _
        simp only [hT, linT, linS, linQ, linShear]
        fun_prop
      exact ⟨deriv (T i.succ), fun t => (hd t).hasDerivAt, fun h0 => absurd h0 (Fin.succ_ne_zero i)⟩
  choose T1 hT1 hT1' using key
  have e1 : ∀ m, pd m (fun y => L (wave k (T m) y)) x = L (wave k (ampD k (T m) (T1 m) m) x) :=
    fun m => pd_wave L k (hT1 m) m x
  change ∑ m, pd m (fun y => L (wave k (T m) y)) x = _
  simp only [e1]
  rw [← map_sum]
  congr 1
  simp only [wave, ← Finset.sum_mul]
  congr 1
  rw [Fin.sum_univ_succ, ← hT1' 0 rfl]
  simp [ampD]

/-- `FourierSol` is the spatial Fourier transform of the linearized field equations: for twice
continuously differentiable `(E, W)`, the complex perturbation `(E(t), 0, W(t)) e^{i k·x}` of the
fluid at rest solves the linearized equations (its real and imaginary parts do) if and only if
`(E, W)` satisfies the ordinary differential equations of `FourierSol`. -/
theorem fourier_linearized_iff {C : Fluid} {ε₀ : ℝ}
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀) (k : Fin 3 → ℝ)
    {E E1 E2 : ℝ → ℂ} {W W1 W2 : ℝ → Fin 3 → ℂ}
    (dE : ∀ t, HasDerivAt E (E1 t) t) (dE1 : ∀ t, HasDerivAt E1 (E2 t) t)
    (dW : ∀ t i, HasDerivAt (fun s => W s i) (W1 t i) t)
    (dW1 : ∀ t i, HasDerivAt (fun s => W1 s i) (W2 t i) t)
    (cE : Continuous E2) (cW : ∀ i, Continuous fun t => W2 t i) :
    (IsLinearizedSolution C ε₀ restVel (fun x => (E (x 0) * spaceMode k x).re)
        (fun x a => ((Fin.cons 0 (W (x 0)) : Fin 4 → ℂ) a * spaceMode k x).re) ∧
      IsLinearizedSolution C ε₀ restVel (fun x => (E (x 0) * spaceMode k x).im)
        (fun x a => ((Fin.cons 0 (W (x 0)) : Fin 4 → ℂ) a * spaceMode k x).im)) ↔
      FourierSol (C.coef ε₀) k E E1 E2 W W1 W2 := by
  have hcon : ∀ (L : ℂ →L[ℝ] ℝ) (x : Pt), ∑ a, ∑ b, mink a b * restVel a
      * L ((Fin.cons 0 (W (x 0)) : Fin 4 → ℂ) b * spaceMode k x) = 0 := by
    intro L x
    simp [restVel, mink, Fin.sum_univ_four, Matrix.diagonal]
  have hmain : ∀ L : ℂ →L[ℝ] ℝ,
      IsLinearizedSolution C ε₀ restVel (fun x => L (E (x 0) * spaceMode k x))
        (fun x a => L ((Fin.cons 0 (W (x 0)) : Fin 4 → ℂ) a * spaceMode k x)) ↔
      ∀ x n, L (fourierEq (C.coef ε₀) k (E (x 0)) (E1 (x 0)) (E2 (x 0)) (W (x 0)) (W1 (x 0))
        (W2 (x 0)) n * spaceMode k x) = 0 := by
    intro L
    have h := hasDerivAt_wave hP hη hζ hτε hτP hτQ hβ L k dE dE1 dW dW1 cE cW
    constructor
    · intro hs x n; exact (h x n).unique (hs.2 x n)
    · intro hs
      refine ⟨hcon L, fun x n => ?_⟩
      have h1 := h x n
      simp only [wave] at h1
      rwa [hs x n] at h1
  have hre := hmain Complex.reCLM
  have him := hmain Complex.imCLM
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  rw [hre, him]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ t n, fourierEq (C.coef ε₀) k (E t) (E1 t) (E2 t) (W t) (W1 t) (W2 t) n = 0 := by
      intro t n
      have h4 : fourierEq (C.coef ε₀) k (E t) (E1 t) (E2 t) (W t) (W1 t) (W2 t) n
          * spaceMode k (fun _ => t) = 0 :=
        Complex.ext (h1 (fun _ => t) n) (h2 (fun _ => t) n)
      exact (mul_eq_zero.1 h4).resolve_right (Complex.exp_ne_zero _)
    exact ⟨dE, dE1, dW, dW1, fun t => h3 t 0, fun t i => h3 t i.succ⟩
  · intro h
    have h3 : ∀ t n, fourierEq (C.coef ε₀) k (E t) (E1 t) (E2 t) (W t) (W1 t) (W2 t) n = 0 := by
      intro t n
      refine Fin.cases ?_ (fun i => ?_) n
      · exact h.eqT t
      · exact h.eqX t i
    exact ⟨fun x n => by rw [h3]; simp, fun x n => by rw [h3]; simp⟩

end BDNK
