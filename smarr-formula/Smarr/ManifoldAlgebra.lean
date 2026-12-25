import Smarr.Defs
/-!
# Linear algebra and calculus used for the Komar form on a manifold

Behaviour of `hodge2` and `dFlat` under a change of coordinates, and pull-back of two-forms.
-/
open Matrix Topology
open scoped ContDiff
noncomputable section
namespace Smarr.Mfd

lemma det_expand_last (a b p q : R4) :
    (Matrix.of ![a, b, p, q]).det
      = ∑ c, ∑ d, p c * q d * (Matrix.of ![a, b, Pi.single c 1, Pi.single d 1]).det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix, Pi.single_apply]
  ring

lemma det_rows_mulVec (A : Mat4) (a b c d : R4) :
    (Matrix.of ![A *ᵥ a, A *ᵥ b, A *ᵥ c, A *ᵥ d]).det = A.det * (Matrix.of ![a, b, c, d]).det := by
  have h : (Matrix.of ![A *ᵥ a, A *ᵥ b, A *ᵥ c, A *ᵥ d]) = Matrix.of ![a, b, c, d] * Aᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_transpose, mul_comm]

lemma sum4_swap (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ c, ∑ d, ∑ i, ∑ j, f c d i j = ∑ i, ∑ j, ∑ c, ∑ d, f c d i j := by
  calc _ = ∑ c, ∑ i, ∑ d, ∑ j, f c d i j :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ i, ∑ c, ∑ d, ∑ j, f c d i j := Finset.sum_comm
    _ = ∑ i, ∑ c, ∑ j, ∑ d, f c d i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma hodge2_pullback (w : ℝ) (G F A : Mat4) (hA : A.det ≠ 0) (u v : R4) :
    hodge2 (w * A.det) (Aᵀ * G * A) (Aᵀ * F * A) u v = hodge2 w G F (A *ᵥ u) (A *ᵥ v) := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hut : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  set H := G⁻¹ * F * (G⁻¹)ᵀ with hH
  set H' := (Aᵀ * G * A)⁻¹ * (Aᵀ * F * A) * ((Aᵀ * G * A)⁻¹)ᵀ with hH'
  have hHH : H = A * H' * Aᵀ := by
    have h1 : A * (Aᵀ * G * A)⁻¹ * Aᵀ = G⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
        Matrix.nonsing_inv_mul_cancel_right _ _ hut]
    have h2 : (G⁻¹)ᵀ = A * ((Aᵀ * G * A)⁻¹)ᵀ * Aᵀ := by
      rw [← h1]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hH, h2, ← h1, hH']
    simp only [Matrix.mul_assoc]
  unfold hodge2
  rw [← hH, ← hH', hHH]
  congr 1
  have e1 : ∀ c d : Fin 4, w * A.det * (Matrix.of ![u, v, Pi.single c 1, Pi.single d 1]).det
      = w * ∑ i, ∑ j, A i c * A j d *
        (Matrix.of ![A *ᵥ u, A *ᵥ v, Pi.single i 1, Pi.single j 1]).det := by
    intro c d
    rw [mul_assoc, ← det_rows_mulVec, det_expand_last]
    simp
  simp only [e1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_swap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `hodge2` is odd in the pair `(u,v)`. -/
lemma hodge2_swap (w : ℝ) (G F : Mat4) (u v : R4) : hodge2 w G F v u = hodge2 (-w) G F u v := by
  have : ∀ c d : Fin 4, (Matrix.of ![v, u, Pi.single c 1, Pi.single d 1]).det
      = -(Matrix.of ![u, v, Pi.single c 1, Pi.single d 1]).det := by
    intro c d
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
    ring
  simp only [hodge2, this]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma hodge2_add_smul (w Ω : ℝ) (G F F' : Mat4) (u v : R4) :
    hodge2 w G (F + Ω • F') u v = hodge2 w G F u v + Ω * hodge2 w G F' u v := by
  have : ∀ c d, (G⁻¹ * (F + Ω • F') * (G⁻¹)ᵀ) c d
      = (G⁻¹ * F * (G⁻¹)ᵀ) c d + Ω * (G⁻¹ * F' * (G⁻¹)ᵀ) c d := by
    intro c d
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp
  unfold hodge2
  simp only [this]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma fderiv_eq_sum_pd (f : R4 → ℝ) (x v : R4) : fderiv ℝ f x v = ∑ b, v b * pd b f x := by
  conv_lhs => rw [show v = ∑ b, v b • (Pi.single b (1:ℝ) : R4) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, smul_eq_mul, pd]

lemma pd_pullback (f : Fin 4 → R4 → ℝ) (f' : R4 → ℝ) (τ : R4 → R4) (y : R4) (j : Fin 4)
    (hτ : ContDiffAt ℝ 2 τ y) (hf : ∀ a, DifferentiableAt ℝ (f a) (τ y))
    (h : ∀ᶠ y' in 𝓝 y, f' y' = ∑ a, fderiv ℝ τ y' (Pi.single j 1) a * f a (τ y')) (i : Fin 4) :
    pd i f' y = ∑ a, (fderiv ℝ (fderiv ℝ τ) y (Pi.single i 1) (Pi.single j 1) a * f a (τ y)
      + fderiv ℝ τ y (Pi.single j 1) a *
        ∑ b, fderiv ℝ τ y (Pi.single i 1) b * pd b (f a) (τ y)) := by
  have h1 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) y) y :=
    ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hτ1 : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiableAt two_ne_zero).hasFDerivAt
  have h2 : ∀ a, HasFDerivAt (fun y' => fderiv ℝ τ y' (Pi.single j 1) a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).comp
        ((ContinuousLinearMap.apply ℝ R4 (Pi.single j (1:ℝ) : R4)).comp
          (fderiv ℝ (fderiv ℝ τ) y))) y := by
    intro a
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).hasFDerivAt.comp y
      ((ContinuousLinearMap.apply ℝ R4 (Pi.single j (1:ℝ) : R4)).hasFDerivAt.comp y h1)
  have h3 : ∀ a, HasFDerivAt (fun y' => f a (τ y')) ((fderiv ℝ (f a) (τ y)).comp (fderiv ℝ τ y)) y :=
    fun a => (hf a).hasFDerivAt.comp y hτ1
  have h4 := HasFDerivAt.fun_sum (u := Finset.univ) fun a _ => (h2 a).mul (h3 a)
  have h5 := h4.fderiv
  simp only [Pi.mul_apply] at h5
  rw [pd, Filter.EventuallyEq.fderiv_eq h, h5]
  simp only [← fderiv_eq_sum_pd]
  simp
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The exterior derivative of a one-form commutes with pull-back, in components. -/
lemma curl_pullback (f f' : Fin 4 → R4 → ℝ) (τ : R4 → R4) (y : R4)
    (hτ : ContDiffAt ℝ 2 τ y) (hf : ∀ a, DifferentiableAt ℝ (f a) (τ y))
    (h : ∀ j, ∀ᶠ y' in 𝓝 y, f' j y' = ∑ a, fderiv ℝ τ y' (Pi.single j 1) a * f a (τ y'))
    (i j : Fin 4) :
    pd i (f' j) y - pd j (f' i) y = ∑ b, ∑ a, fderiv ℝ τ y (Pi.single i 1) a *
      (pd a (f b) (τ y) - pd b (f a) (τ y)) * fderiv ℝ τ y (Pi.single j 1) b := by
  rw [pd_pullback f (f' j) τ y j hτ hf (h j) i, pd_pullback f (f' i) τ y i hτ hf (h i) j]
  have hs : ∀ a, fderiv ℝ (fderiv ℝ τ) y (Pi.single i 1) (Pi.single j 1) a
      = fderiv ℝ (fderiv ℝ τ) y (Pi.single j 1) (Pi.single i 1) a := by
    intro a
    rw [(hτ.isSymmSndFDerivAt (by simp)).eq]
  simp only [hs, Finset.sum_add_distrib]
  simp only [Fin.sum_univ_four]
  ring

lemma dFlat_pullback (g g' : R4 → Mat4) (ξ ξ' : R4 → R4) (τ : R4 → R4) (y : R4)
    (hτ : ContDiffAt ℝ 2 τ y) (hf : ∀ a, DifferentiableAt ℝ (flat g ξ a) (τ y))
    (h : ∀ j, ∀ᶠ y' in 𝓝 y, flat g' ξ' j y'
      = ∑ a, fderiv ℝ τ y' (Pi.single j 1) a * flat g ξ a (τ y')) :
    dFlat g' ξ' y = (LinearMap.toMatrix' (fderiv ℝ τ y).toLinearMap)ᵀ * dFlat g ξ (τ y)
      * LinearMap.toMatrix' (fderiv ℝ τ y).toLinearMap := by
  ext i j
  have := curl_pullback (flat g ξ) (flat g' ξ') τ y hτ hf h i j
  simp only [dFlat, Matrix.of_apply, this, Matrix.mul_apply, Matrix.transpose_apply,
    LinearMap.toMatrix'_apply, Finset.sum_mul]
  rfl


/-- Two two-forms that agree on all pairs are equal. -/
lemma twoForm_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α β : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ u v, α ![u, v] = β ![u, v]) : α = β := by
  ext m
  have : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  rw [this]; exact h _ _

lemma contDiffAt_pullback {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ∞ω} {x : E}
    {K : E → F [⋀^Fin 2]→L[ℝ] ℝ} {D : E → G →L[ℝ] F}
    (hK : ContDiffAt ℝ k K x) (hD : ContDiffAt ℝ k D x) :
    ContDiffAt ℝ k (fun x => (K x).compContinuousLinearMap (D x)) x := by
  have h0 := ContinuousAlternatingMap.cpolynomialAt_compContinuousLinearMapCLM (𝕜 := ℝ)
    (ι := Fin 2) (G := ℝ) (D x)
  have h1 := (h0.contDiffAt (n := k)).comp x hD
  exact h1.clm_apply hK

lemma compContinuousLinearMap_pair {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : F [⋀^Fin 2]→L[ℝ] ℝ) (D : E →L[ℝ] F) (u v : E) :
    K.compContinuousLinearMap D ![u, v] = K ![D u, D v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  ext i; fin_cases i <;> rfl

lemma continuous_twoForm_apply {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β : X → E [⋀^Fin 2]→L[ℝ] ℝ} {u v : X → E} (hβ : Continuous β)
    (hu : Continuous u) (hv : Continuous v) : Continuous fun x => β x ![u x, v x] := by
  have h1 : Continuous fun p : (E [⋀^Fin 2]→L[ℝ] ℝ) × (Fin 2 → E) => p.1 p.2 :=
    continuous_iff_continuousAt.mpr fun p =>
      (ContinuousAlternatingMap.analyticAt_apply (𝕜 := ℝ) (f := p)).continuousAt
  refine h1.comp (hβ.prodMk (continuous_pi fun i => ?_))
  fin_cases i
  · exact hu
  · exact hv

end Smarr.Mfd
