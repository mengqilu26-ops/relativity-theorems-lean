import TrappedSurfaceFormation.Regularity

/-!
# A consistency check: the Minkowski light cone as characteristic data

The conditions of `CharDatum` are satisfied by the outgoing light cone of Minkowski space,
`γ_v = (r₀ + v)² γ̊`. Its shear vanishes, so it satisfies the short pulse bounds with every constant.
-/

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace Matrix

noncomputable section

namespace ShortPulse

/-- The Euclidean inner product of `ℝ³` as a bilinear form. -/
def ip : E3 →L[ℝ] E3 →L[ℝ] ℝ := innerSL ℝ (E := E3)

theorem ip_apply (y z : E3) : ip y z = ⟪y, z⟫ := rfl

/-- The form `⟨y, z⟩ - ⟨x, y⟩ ⟨x, z⟩ / |x|²` on `ℝ³`, the round metric of `S²` extended by
homogeneity. -/
def roundForm (x : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  ip - (‖x‖ ^ 2)⁻¹ • (ip x).smulRight (ip x)

theorem roundForm_apply (x y z : E3) :
    roundForm x y z = ⟪y, z⟫ - (‖x‖ ^ 2)⁻¹ * (⟪x, y⟫ * ⟪x, z⟫) := rfl

theorem inner_dincl (θ : S2) (w : TangentSpace (𝓡 2) θ) : ⟪(θ : E3), dincl θ w⟫ = 0 := by
  have hr := range_mvfderiv_subtypeVal (n := 2) θ
  have h : mvfderiv (𝓡 2) ((↑) : S2 → E3) θ w ∈ (ℝ ∙ (θ : E3))ᗮ := by
    rw [← hr]
    exact LinearMap.mem_range_self _ w
  convert! (Submodule.mem_orthogonal_singleton_iff_inner_right).mp h

theorem dincl_injective (θ : S2) : Function.Injective (dincl θ) := by
  convert! injective_mvfderiv_subtypeVal_sphere (n := 2) θ

theorem roundForm_dincl (θ : S2) (w w' : TangentSpace (𝓡 2) θ) :
    roundForm θ (dincl θ w) (dincl θ w') = round θ w w' := by
  rw [roundForm_apply, inner_dincl]
  simp [round]

theorem round_pos (θ : S2) {w : TangentSpace (𝓡 2) θ} (hw : w ≠ 0) : 0 < round θ w w := by
  rw [round, real_inner_self_pos]
  exact fun h ↦ hw (dincl_injective θ (h.trans (map_zero _).symm))

theorem roundForm_radial (x y : E3) : roundForm x x y = 0 := by
  rw [roundForm_apply, real_inner_self_eq_norm_sq]
  by_cases hx : x = 0
  · simp [hx]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp
    ring

theorem roundForm_smul (x : E3) {t : ℝ} (ht : 0 < t) : roundForm (t • x) = roundForm x := by
  ext1 y
  ext1 z
  rw [roundForm_apply, roundForm_apply]
  simp only [real_inner_smul_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  by_cases hx : x = 0
  · simp [hx]
  · have : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp

/-- The Gram matrix of the round metric. -/
def roundGram (θ : S2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ round θ (bas θ i) (bas θ j)

theorem contDiffOn_smul_aux {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : X → ℝ} {g : X → W} {s : Set X}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x ↦ f x • g x) s := hf.smul hg

theorem contDiffOn_roundForm : ContDiffOn ℝ ∞ roundForm {x | x ≠ 0} := by
  have h1 : ContDiffOn ℝ ∞ (fun x : E3 ↦ (‖x‖ ^ 2)⁻¹) {x | x ≠ 0} :=
    ContDiffOn.inv (contDiff_norm_sq ℝ).contDiffOn fun x hx ↦ by simpa using hx
  have h2 : ContDiff ℝ ∞ (fun x : E3 ↦ (ip x).smulRight (ip x)) :=
    ContDiff.smulRight ip.contDiff ip.contDiff
  exact contDiffOn_const.sub (contDiffOn_smul_aux h1 h2.contDiffOn)

theorem roundGram_det_ne_zero (θ : S2) : (roundGram θ).det ≠ 0 := by
  have h : (roundGram θ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · ext i j
      simp [roundGram, round, real_inner_comm]
    · intro x hx
      have h := round_pos θ (bas_sum_ne_zero θ hx)
      simp only [round, map_add, map_smul, Fin.sum_univ_two, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right] at h
      simp only [dotProduct, Matrix.mulVec, roundGram, round, Matrix.of_apply, Fin.sum_univ_two,
        Pi.star_apply, star_trivial]
      linarith
  exact h.det_pos.ne'

theorem gTr_smul_smul (θ : S2) {c d : ℝ} (hc : c ≠ 0) :
    gTr (c • roundGram θ) (d • roundGram θ) = 2 * d / c := by
  have hdet := roundGram_det_ne_zero θ
  rw [gTr_eq]
  simp only [Matrix.det_smul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
  rw [Matrix.det_fin_two] at hdet ⊢
  field_simp
  ring

theorem gShearSq_smul_smul (θ : S2) {c d : ℝ} (hc : c ≠ 0) :
    gShearSq (c • roundGram θ) (d • roundGram θ) = 0 := by
  have hdet := roundGram_det_ne_zero θ
  rw [gShearSq_eq, gTr_smul_smul θ hc]
  simp only [Matrix.det_smul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
  rw [Matrix.det_fin_two] at hdet ⊢
  field_simp
  ring

variable {r₀ δ : ℝ}

theorem minkowski_gram (r₀ v : ℝ) (θ : S2) :
    (Matrix.of fun i j ↦ ((r₀ + v) ^ 2 • roundForm θ) (dincl θ (bas θ i)) (dincl θ (bas θ j)) :
      Matrix (Fin 2) (Fin 2) ℝ) = (r₀ + v) ^ 2 • roundGram θ := by
  ext i j
  change (r₀ + v) ^ 2 * roundForm θ (dincl θ (bas θ i)) (dincl θ (bas θ j)) = _
  rw [roundForm_dincl]
  rfl

theorem minkowski_chi (r₀ v : ℝ) (θ : S2) :
    (Matrix.of fun i j ↦ deriv (fun s ↦ ((r₀ + s) ^ 2 • roundGram θ) i j) v / 2 :
      Matrix (Fin 2) (Fin 2) ℝ) = (r₀ + v) • roundGram θ := by
  ext i j
  have h : HasDerivAt (fun s : ℝ ↦ (r₀ + s) ^ 2 * roundGram θ i j)
      (2 * (r₀ + v) * roundGram θ i j) v := by
    have h1 : HasDerivAt (fun s : ℝ ↦ r₀ + s) 1 v := (hasDerivAt_id v).const_add r₀
    simpa using (h1.pow 2).mul_const (roundGram θ i j)
  change deriv (fun s : ℝ ↦ (r₀ + s) ^ 2 * roundGram θ i j) v / 2 = (r₀ + v) * roundGram θ i j
  rw [h.deriv]
  ring

/-- **The Minkowski light cone as characteristic data.** -/
def minkowskiDatum (hr : 0 < r₀) : CharDatum r₀ δ where
  h v x := (r₀ + v) ^ 2 • roundForm x
  smooth := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × E3 ↦ roundForm z.2) {z | z.2 ≠ 0} :=
      contDiffOn_roundForm.comp contDiff_snd.contDiffOn fun z hz ↦ hz
    have h2 : ContDiff ℝ ∞ (fun z : ℝ × E3 ↦ (r₀ + z.1) ^ 2) :=
      (contDiff_const.add contDiff_fst).pow 2
    exact contDiffOn_smul_aux h2.contDiffOn h1
  homogeneous v x t ht := by rw [roundForm_smul x ht]
  radial v x y := by
    change (r₀ + v) ^ 2 * roundForm x x y = 0
    rw [roundForm_radial, mul_zero]
  symm v x y z := by
    change (r₀ + v) ^ 2 * roundForm x y z = (r₀ + v) ^ 2 * roundForm x z y
    rw [roundForm_apply, roundForm_apply, real_inner_comm, mul_comm ⟪x, y⟫]
  pos v hv θ w hw := by
    change 0 < (r₀ + v) ^ 2 * roundForm θ (dincl θ w) (dincl θ w)
    rw [roundForm_dincl]
    have : 0 < r₀ + v := by linarith [hv.1]
    have := round_pos θ hw
    positivity
  minkowski v _ θ w w' := by
    change (r₀ + v) ^ 2 * roundForm θ (dincl θ w) (dincl θ w') = _
    rw [roundForm_dincl]
  constraint v hv θ := by
    have hpos : 0 < r₀ + v := by linarith [hv.1]
    simp only [minkowski_gram, minkowski_chi]
    have h0 : (r₀ + v) ^ 2 ≠ 0 := by positivity
    rw [gTr_smul_smul θ h0, gShearSq_smul_smul θ h0]
    have he : (fun s ↦ gTr ((r₀ + s) ^ 2 • roundGram θ) ((r₀ + s) • roundGram θ)) =ᶠ[𝓝 v]
        fun s ↦ 2 * (r₀ + s)⁻¹ := by
      have hn : ∀ᶠ s in 𝓝 v, 0 < r₀ + s :=
        (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hpos)
      filter_upwards [hn] with s hs
      rw [gTr_smul_smul θ (pow_ne_zero 2 hs.ne')]
      field_simp
    rw [he.deriv_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (r₀ + s)⁻¹) (2 * (-1 / (r₀ + v) ^ 2)) v :=
      (((hasDerivAt_id v).const_add r₀).inv hpos.ne').const_mul 2
    rw [h1.deriv]
    field_simp
    ring

theorem minkowskiDatum_trChi (hr : 0 < r₀) {v : ℝ} (hv : 0 < r₀ + v) (θ : S2) :
    (minkowskiDatum hr : CharDatum r₀ δ).trChi v θ = 2 / (r₀ + v) := by
  have h1 : (minkowskiDatum hr : CharDatum r₀ δ).gram v θ = (r₀ + v) ^ 2 • roundGram θ :=
    minkowski_gram r₀ v θ
  have h2 : (minkowskiDatum hr : CharDatum r₀ δ).chi v θ = (r₀ + v) • roundGram θ := by
    rw [← minkowski_chi r₀ v θ]
    ext i j
    change deriv (fun s ↦ (minkowskiDatum hr : CharDatum r₀ δ).gram s θ i j) v / 2 = _
    have : (fun s ↦ (minkowskiDatum hr : CharDatum r₀ δ).gram s θ i j) =
        fun s ↦ ((r₀ + s) ^ 2 • roundGram θ) i j := by
      funext s
      exact congrFun (congrFun (minkowski_gram r₀ s θ) i) j
    rw [this]
    rfl
  rw [CharDatum.trChi, h1, h2, gTr_smul_smul θ (pow_ne_zero 2 hv.ne')]
  field_simp

theorem deriv_smul_aux {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (r v : ℝ) (w : W) :
    deriv (fun s : ℝ ↦ (r + s) ^ 2 • w) v = (2 * (r + v)) • w := by
  have h1 : HasDerivAt (fun s : ℝ ↦ r + s) 1 v := (hasDerivAt_id v).const_add r
  have h2 : HasDerivAt (fun s : ℝ ↦ (r + s) ^ 2) (2 * (r + v)) v := by
    refine (h1.fun_pow 2).congr_deriv ?_
    simp
  exact (h2.smul_const w).deriv

/-- The shear of the Minkowski light cone vanishes. -/
theorem minkowskiDatum_shear (hr : 0 < r₀) {v : ℝ} (hv : 0 < r₀ + v) (x : E3) :
    (minkowskiDatum hr : CharDatum r₀ δ).shear v x = 0 := by
  have h : deriv (fun s : ℝ ↦ (r₀ + s) ^ 2 • roundForm x) v = (2 * (r₀ + v)) • roundForm x :=
    deriv_smul_aux r₀ v (roundForm x)
  rw [CharDatum.shear, minkowskiDatum_trChi hr hv]
  change (1 / 2 : ℝ) • deriv (fun s : ℝ ↦ (r₀ + s) ^ 2 • roundForm x) v -
    (2 / (r₀ + v) / 2) • ((r₀ + v) ^ 2 • roundForm x) = 0
  have e : 2 / (r₀ + v) / 2 * (r₀ + v) ^ 2 = 1 / 2 * (2 * (r₀ + v)) := by
    field_simp
  rw [h, smul_smul, smul_smul, e]
  ext y z
  exact sub_self ((1 / 2 * (2 * (r₀ + v))) * roundForm x y z)

theorem norm_iteratedFDeriv_zero_aux {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (k : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ k (fun _ : X ↦ (0 : W)) x‖ = 0 := by
  have h : iteratedFDeriv ℝ k (fun _ : X ↦ (0 : W)) = 0 := iteratedFDeriv_fun_zero
  rw [h, Pi.zero_apply, norm_zero]

/-- The Minkowski light cone satisfies the short pulse bounds of every order. -/
theorem minkowskiDatum_shortPulseBounds (hr : 0 < r₀) (hδ : 0 < δ) (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    (minkowskiDatum hr : CharDatum r₀ δ).ShortPulseBounds m C := by
  intro j k _ v hv θ
  have hpos : 0 < r₀ + v := by linarith [hv.1]
  have h1 : (fun x : E3 ↦
      iteratedDeriv j (fun s ↦ (minkowskiDatum hr : CharDatum r₀ δ).shear s x) v) = fun _ ↦ 0 := by
    funext x
    have he : (fun s ↦ (minkowskiDatum hr : CharDatum r₀ δ).shear s x) =ᶠ[𝓝 v] fun _ ↦ 0 := by
      have hn : ∀ᶠ s in 𝓝 v, 0 < r₀ + s :=
        (continuous_const.add continuous_id).continuousAt.eventually (lt_mem_nhds hpos)
      filter_upwards [hn] with s hs using minkowskiDatum_shear hr hs x
    rw [he.iteratedDeriv_eq]
    simp
  rw [h1]
  have h2 : ‖iteratedFDeriv ℝ k (fun _ : E3 ↦ (0 : E3 →L[ℝ] E3 →L[ℝ] ℝ)) (θ : E3)‖ = 0 :=
    norm_iteratedFDeriv_zero_aux k (θ : E3)
  rw [h2, mul_zero]
  positivity

end ShortPulse
