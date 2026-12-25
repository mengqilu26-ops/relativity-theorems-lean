import BDNK.Frame

/-!
# Nonlinear causality
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix

/-! ### Linear algebra of the rest-frame symbol, over any field -/

section Kernel

variable {K : Type*} [Field K] [Algebra ℝ K]

omit [Algebra ℝ K] in
theorem det_two_eq_zero {a b c d x w : K} (h1 : a * x + b * w = 0) (h2 : c * x + d * w = 0)
    (hne : x ≠ 0 ∨ w ≠ 0) : a * d - b * c = 0 := by
  rcases hne with hx | hw
  · refine (mul_eq_zero.1 (?_ : (a * d - b * c) * x = 0)).resolve_right hx
    linear_combination d * h1 - b * h2
  · refine (mul_eq_zero.1 (?_ : (a * d - b * c) * w = 0)).resolve_right hw
    linear_combination a * h2 - c * h1

omit [Algebra ℝ K] in
theorem exists_ker_two {a b c d : K} (h : a * d - b * c = 0) :
    ∃ x w : K, (x ≠ 0 ∨ w ≠ 0) ∧ a * x + b * w = 0 ∧ c * x + d * w = 0 := by
  by_cases h1 : a = 0 ∧ b = 0
  · by_cases h2 : c = 0 ∧ d = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.1], by simp [h2.1]⟩
    · refine ⟨d, -c, ?_, by simp [h1.1, h1.2], by ring⟩
      by_contra hc
      push Not at hc
      exact h2 ⟨neg_eq_zero.1 hc.2, hc.1⟩
  · refine ⟨b, -a, ?_, by ring, by linear_combination -h⟩
    by_contra hc
    push Not at hc
    exact h1 ⟨neg_eq_zero.1 hc.2, hc.1⟩

theorem algebraMap_four_thirds : algebraMap ℝ K (4 / 3) = 1 + algebraMap ℝ K 1 / 3 := by
  have h3 : algebraMap ℝ K 3 = 3 := map_ofNat _ 3
  have h30 : (3 : K) ≠ 0 := by
    rw [← h3]; exact (map_ne_zero _).2 (by norm_num)
  have h4 : algebraMap ℝ K 4 = 4 := map_ofNat _ 4
  rw [map_div₀, h3, h4, map_one]
  field_simp
  norm_num

/-- The determinant of the sound channel. -/
theorem sound_eq_det (c : Coef) (b y : K) :
    (algebraMap ℝ K c.τε * b ^ 2 + algebraMap ℝ K c.βε * y) *
        ((algebraMap ℝ K c.ρ * algebraMap ℝ K c.τP - algebraMap ℝ K c.ζ - algebraMap ℝ K c.η / 3) * y
          + (algebraMap ℝ K c.ρ * algebraMap ℝ K c.τQ * b ^ 2 - algebraMap ℝ K c.η * y))
      - (algebraMap ℝ K c.ρ * (algebraMap ℝ K c.τε + algebraMap ℝ K c.τQ) * b) *
        ((algebraMap ℝ K c.τP + algebraMap ℝ K c.βε) * b * y) = c.sound b y := by
  simp only [Coef.sound, Coef.quadA, Coef.quadB, Coef.quadD, Coef.visc, map_add, map_sub, map_mul,
    algebraMap_four_thirds, map_one]
  ring

theorem sum_restX (c : Coef) (b : K) (κ : Fin 3 → K) (E : K) (U : Fin 3 → K) :
    ∑ i, κ i * c.restX b κ E U i =
      ((algebraMap ℝ K c.τP + algebraMap ℝ K c.βε) * b * ∑ j, κ j ^ 2) * E
      + ((algebraMap ℝ K c.ρ * algebraMap ℝ K c.τP - algebraMap ℝ K c.ζ - algebraMap ℝ K c.η / 3)
            * ∑ j, κ j ^ 2
          + (algebraMap ℝ K c.ρ * algebraMap ℝ K c.τQ * b ^ 2 - algebraMap ℝ K c.η * ∑ j, κ j ^ 2))
        * ∑ j, κ j * U j := by
  simp only [Coef.restX]
  simp only [Fin.sum_univ_three]
  ring

/-- A kernel vector exists only on the shear cone or on the sound cones. -/
theorem rest_ker_imp (c : Coef) {b : K} {κ : Fin 3 → K} {E : K} {W : Fin 3 → K}
    (hne : E ≠ 0 ∨ W ≠ 0) (hT : c.restT b κ E W = 0) (hX : c.restX b κ E W = 0) :
    c.shearForm b (∑ j, κ j ^ 2) = 0 ∨ c.sound b (∑ j, κ j ^ 2) = 0 := by
  by_cases h : E ≠ 0 ∨ ∑ j, κ j * W j ≠ 0
  · right
    rw [← sound_eq_det]
    refine det_two_eq_zero (x := E) (w := ∑ j, κ j * W j) (by simpa only [Coef.restT] using hT) ?_ h
    rw [← sum_restX, hX]
    simp
  · left
    push Not at h
    obtain ⟨hE, hw⟩ := h
    have hW : W ≠ 0 := hne.resolve_left (by simp [hE])
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hW
    have := congrFun hX i
    simp only [Coef.restX, hE, hw, mul_zero, zero_mul, add_zero, zero_add, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_right hi

omit [Algebra ℝ K] in
theorem exists_orthogonal (κ : Fin 3 → K) : ∃ W : Fin 3 → K, W ≠ 0 ∧ ∑ j, κ j * W j = 0 := by
  by_cases h : κ 0 = 0 ∧ κ 1 = 0
  · refine ⟨![1, 0, 0], fun h0 => one_ne_zero (congrFun h0 0), ?_⟩
    simp [Fin.sum_univ_three, h.1]
  · refine ⟨![-κ 1, κ 0, 0], fun h0 => h ⟨congrFun h0 1, neg_eq_zero.1 (congrFun h0 0)⟩, ?_⟩
    simp [Fin.sum_univ_three]
    ring

theorem rest_ker_shear (c : Coef) {b : K} {κ : Fin 3 → K}
    (h : c.shearForm b (∑ j, κ j ^ 2) = 0) :
    ∃ (E : K) (W : Fin 3 → K), (E ≠ 0 ∨ W ≠ 0) ∧ c.restT b κ E W = 0 ∧ c.restX b κ E W = 0 := by
  obtain ⟨W, hW, hw⟩ := exists_orthogonal κ
  refine ⟨0, W, Or.inr hW, by simp [Coef.restT, hw], ?_⟩
  funext i
  simp only [Coef.shearForm] at h
  simp [Coef.restX, hw, h]

theorem rest_ker_sound (c : Coef) {b : K} {κ : Fin 3 → K} (hy : ∑ j, κ j ^ 2 ≠ 0)
    (h : c.sound b (∑ j, κ j ^ 2) = 0) :
    ∃ (E : K) (W : Fin 3 → K), (E ≠ 0 ∨ W ≠ 0) ∧ c.restT b κ E W = 0 ∧ c.restX b κ E W = 0 := by
  rw [← sound_eq_det] at h
  obtain ⟨E, w, hne, h1, h2⟩ := exists_ker_two h
  set y := ∑ j, κ j ^ 2 with hydef
  have hw : ∑ j, κ j * (w / y * κ j) = w := by
    have : ∑ j, κ j * (w / y * κ j) = w / y * y := by
      rw [hydef, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, div_mul_cancel₀ _ hy]
  refine ⟨E, fun j => w / y * κ j, ?_, ?_, ?_⟩
  · refine hne.imp id fun hw0 h0 => hw0 ?_
    rw [← hw]
    simp [show ∀ j, w / y * κ j = 0 from congrFun h0]
  · rw [Coef.restT, hw]; exact h1
  · funext i
    rw [Coef.restX, hw, ← hydef, Pi.zero_apply]
    refine (mul_eq_zero.1 (?_ : y * _ = 0)).resolve_left hy
    have hwy : w / y * y = w := div_mul_cancel₀ _ hy
    linear_combination κ i * h2 + (algebraMap ℝ K c.ρ * algebraMap ℝ K c.τQ * b ^ 2
      - algebraMap ℝ K c.η * y) * κ i * hwy

end Kernel


/-! ### Characteristic covectors and complex roots in the frame -/

theorem frameT_add (e : Matrix (Fin 4) (Fin 4) ℝ) (n k : Cov) :
    frameT e (n + k) = frameT e n + frameT e k := by
  simp [frameT, Matrix.mulVec_add]

theorem frameX_add (e : Matrix (Fin 4) (Fin 4) ℝ) (n k : Cov) :
    frameX e (n + k) = frameX e n + frameX e k := by
  funext j
  simp [frameX, Matrix.mulVec_add]

theorem liftVec_zero (e : Matrix (Fin 4) (Fin 4) ℝ) : liftVec e 0 = 0 := by
  funext n; simp [liftVec_apply]

theorem amp_ne_zero_iff {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (E : ℝ) (W : Fin 3 → ℝ) :
    ((E, liftVec e W) : FluidAmp) ≠ 0 ↔ (E ≠ 0 ∨ W ≠ 0) := by
  have h : liftVec e W = 0 ↔ W = 0 :=
    ⟨fun h => liftVec_injective he (h.trans (liftVec_zero e).symm), fun h => h ▸ liftVec_zero e⟩
  rw [Ne, Prod.mk_eq_zero, h]
  tauto

theorem fluid_char_iff_ker {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov) :
    IsCharacteristic (fluidSymbol C φ p) (fluidTangent φ p) ξ ↔
      ∃ (E : ℝ) (W : Fin 3 → ℝ), (E ≠ 0 ∨ W ≠ 0) ∧
        (C.coef (φ.ε p)).restT (frameT e ξ) (frameX e ξ) E W = 0 ∧
        (C.coef (φ.ε p)).restX (frameT e ξ) (frameX e ξ) E W = 0 := by
  constructor
  · rintro ⟨⟨E, U⟩, hT, hne, hS⟩
    obtain ⟨W, rfl⟩ := (mem_fluidTangent_iff he E U).1 hT
    exact ⟨E, W, (amp_ne_zero_iff he E W).1 hne, (fluidSymbol_eq_zero_iff h he ξ E W).1 hS⟩
  · rintro ⟨E, W, hne, hS⟩
    exact ⟨(E, liftVec e W), (mem_fluidTangent_iff he E _).2 ⟨W, rfl⟩,
      (amp_ne_zero_iff he E W).2 hne, (fluidSymbol_eq_zero_iff h he ξ E W).2 hS⟩

theorem fluid_char_iff_frame {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov) :
    IsCharacteristic (fluidSymbol C φ p) (fluidTangent φ p) ξ ↔
      (C.coef (φ.ε p)).shearForm (frameT e ξ) (∑ j, frameX e ξ j ^ 2) = 0 ∨
      (C.coef (φ.ε p)).sound (frameT e ξ) (∑ j, frameX e ξ j ^ 2) = 0 := by
  rw [fluid_char_iff_ker h he]
  constructor
  · rintro ⟨E, W, hne, h1, h2⟩
    exact rest_ker_imp _ hne h1 h2
  · rintro (h1 | h1)
    · exact rest_ker_shear _ h1
    · by_cases hy : ∑ j, frameX e ξ j ^ 2 = 0
      · apply rest_ker_shear
        have hA : 0 < (C.coef (φ.ε p)).quadA := mul_pos (mul_pos hb.ρ_pos hb.τε_pos) hb.τQ_pos
        rw [hy] at h1 ⊢
        simp only [Coef.sound, Algebra.algebraMap_self, RingHom.id_apply] at h1
        have h4 : frameT e ξ ^ 4 = 0 :=
          (mul_eq_zero.1 (by linear_combination h1 :
            (C.coef (φ.ε p)).quadA * frameT e ξ ^ 4 = 0)).resolve_left hA.ne'
        have h0 : frameT e ξ = 0 := by simpa using h4
        simp [Coef.shearForm, h0]
      · exact rest_ker_sound _ hy h1

/-- The characteristic covectors of the fluid equations are exactly those on the shear cone or on
the sound cones (`b = u·ξ`, `y = Δ^{ab} ξ_a ξ_b`). -/
theorem fluid_isCharacteristic_iff {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (ξ : Cov) :
    IsCharacteristic (fluidSymbol C φ p) (fluidTangent φ p) ξ ↔
      (C.coef (φ.ε p)).shearForm (∑ a, φ.u p a * ξ a)
          (∑ a, ∑ b, φ.projUp a b p * ξ a * ξ b) = 0 ∨
      (C.coef (φ.ε p)).sound (∑ a, φ.u p a * ξ a)
          (∑ a, ∑ b, φ.projUp a b p * ξ a * ξ b) = 0 := by
  obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
  rw [frameT_eq he, projUp_quad_frame he]
  exact fluid_char_iff_frame h hb he ξ

/-- The frame components of the symbol, as a vector. -/
def restVec (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ) (E : ℝ) (W : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons (c.restT b κ E W) (c.restX b κ E W)

/-- The complex frame components of the symbol, as a vector. -/
def restVecC (c : Coef) (b : ℂ) (κ : Fin 3 → ℂ) (E : ℂ) (W : Fin 3 → ℂ) : Fin 4 → ℂ :=
  Fin.cons (c.restT b κ E W) (c.restX b κ E W)

theorem restVecC_eq_zero_iff (c : Coef) (b : ℂ) (κ : Fin 3 → ℂ) (E : ℂ) (W : Fin 3 → ℂ) :
    restVecC c b κ E W = 0 ↔ c.restT b κ E W = 0 ∧ c.restX b κ E W = 0 := by
  constructor
  · intro h
    refine ⟨by simpa [restVecC] using congrFun h 0, ?_⟩
    funext j
    simpa [restVecC] using congrFun h j.succ
  · rintro ⟨h1, h2⟩
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [restVecC] using h1
    · simpa [restVecC] using congrFun h2 i

/-- The complexified symbol is quadratic in the covector and complex-linear in the amplitude. -/
theorem restVecC_expand (c : Coef) (z : ℂ) (bn bk : ℝ) (κn κk : Fin 3 → ℝ) (E₁ E₂ : ℝ)
    (W₁ W₂ : Fin 3 → ℝ) (m : Fin 4) :
    restVecC c (z * bn + bk) (fun j => z * κn j + κk j) (E₁ + Complex.I * E₂)
        (fun j => W₁ j + Complex.I * W₂ j) m
      = z ^ 2 * (restVec c bn κn E₁ W₁ m + Complex.I * restVec c bn κn E₂ W₂ m)
        + z * ((restVec c (bn + bk) (κn + κk) E₁ W₁ m - restVec c bn κn E₁ W₁ m
              - restVec c bk κk E₁ W₁ m : ℝ)
            + Complex.I * (restVec c (bn + bk) (κn + κk) E₂ W₂ m - restVec c bn κn E₂ W₂ m
              - restVec c bk κk E₂ W₂ m : ℝ))
        + (restVec c bk κk E₁ W₁ m + Complex.I * restVec c bk κk E₂ W₂ m) := by
  refine Fin.cases ?_ (fun i => ?_) m
  · simp only [restVecC, restVec, Fin.cons_zero, Coef.restT, Complex.coe_algebraMap,
      Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, Fin.sum_univ_three]
    push_cast
    ring
  · simp only [restVecC, restVec, Fin.cons_succ, Coef.restX, Complex.coe_algebraMap,
      Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, Fin.sum_univ_three]
    push_cast
    ring

/-- Real and imaginary parts of a complexified quadratic pencil. -/
theorem complex_pencil_iff (z : ℂ) (N₁ N₂ M₁ M₂ K₁ K₂ : ℝ) :
    z ^ 2 * (N₁ + Complex.I * N₂) + z * ((M₁ : ℂ) + Complex.I * (M₂ : ℂ)) + (K₁ + Complex.I * K₂) = 0
      ↔ (z ^ 2).re * N₁ - (z ^ 2).im * N₂ + z.re * M₁ - z.im * M₂ + K₁ = 0 ∧
        (z ^ 2).re * N₂ + (z ^ 2).im * N₁ + z.re * M₂ + z.im * M₁ + K₂ = 0 := by
  generalize z ^ 2 = q
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linear_combination h1, by linear_combination h2⟩

theorem fluidSymbol_restVec {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov) (E : ℝ)
    (W : Fin 3 → ℝ) :
    fluidSymbol C φ p ξ (E, liftVec e W) =
      e *ᵥ restVec (C.coef (φ.ε p)) (frameT e ξ) (frameX e ξ) E W :=
  fluidSymbol_frame h he ξ E W

theorem frame_mulVec_eq_zero {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (v : Fin 4 → ℝ) :
    e *ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h => frame_mulVec_injective he (by simpa using h), fun h => by rw [h, Matrix.mulVec_zero]⟩

/-- The pencil in `IsComplexRoot` is the complexified symbol. -/
theorem fluid_pencil_iff {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (n k : Cov) (z : ℂ)
    (E₁ E₂ : ℝ) (W₁ W₂ : Fin 3 → ℝ) (S : Cov → FluidAmp → Fin 4 → ℝ) (hS : S = fluidSymbol C φ p) :
    ((z ^ 2).re • S n (E₁, liftVec e W₁) - (z ^ 2).im • S n (E₂, liftVec e W₂)
        + z.re • (S (n + k) (E₁, liftVec e W₁) - S n (E₁, liftVec e W₁) - S k (E₁, liftVec e W₁))
        - z.im • (S (n + k) (E₂, liftVec e W₂) - S n (E₂, liftVec e W₂) - S k (E₂, liftVec e W₂))
        + S k (E₁, liftVec e W₁) = 0 ∧
      (z ^ 2).re • S n (E₂, liftVec e W₂) + (z ^ 2).im • S n (E₁, liftVec e W₁)
        + z.re • (S (n + k) (E₂, liftVec e W₂) - S n (E₂, liftVec e W₂) - S k (E₂, liftVec e W₂))
        + z.im • (S (n + k) (E₁, liftVec e W₁) - S n (E₁, liftVec e W₁) - S k (E₁, liftVec e W₁))
        + S k (E₂, liftVec e W₂) = 0) ↔
    restVecC (C.coef (φ.ε p)) (z * frameT e n + frameT e k)
      (fun j => z * frameX e n j + frameX e k j) (E₁ + Complex.I * E₂)
        (fun j => W₁ j + Complex.I * W₂ j) = 0 := by
  subst hS
  simp only [fluidSymbol_restVec h he, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
    ← Matrix.mulVec_add, frame_mulVec_eq_zero he, funext_iff, ← forall_and]
  refine forall_congr' fun m => ?_
  rw [restVecC_expand, Pi.zero_apply, Pi.zero_apply, complex_pencil_iff, frameT_add, frameX_add]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

theorem fluid_complexRoot_iff {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (n k : Cov) (z : ℂ) :
    IsComplexRoot (fluidSymbol C φ p) (fluidTangent φ p) n k z ↔
      ∃ (E : ℂ) (W : Fin 3 → ℂ), (E ≠ 0 ∨ W ≠ 0) ∧
        (C.coef (φ.ε p)).restT (z * frameT e n + frameT e k)
          (fun j => z * frameX e n j + frameX e k j) E W = 0 ∧
        (C.coef (φ.ε p)).restX (z * frameT e n + frameT e k)
          (fun j => z * frameX e n j + frameX e k j) E W = 0 := by
  constructor
  · rintro ⟨⟨E₁, U₁⟩, hT₁, ⟨E₂, U₂⟩, hT₂, hne, hS⟩
    obtain ⟨W₁, rfl⟩ := (mem_fluidTangent_iff he E₁ U₁).1 hT₁
    obtain ⟨W₂, rfl⟩ := (mem_fluidTangent_iff he E₂ U₂).1 hT₂
    rw [fluid_pencil_iff h he n k z E₁ E₂ W₁ W₂ _ rfl, restVecC_eq_zero_iff] at hS
    refine ⟨_, _, ?_, hS⟩
    rw [amp_ne_zero_iff he, amp_ne_zero_iff he] at hne
    by_contra hc
    push Not at hc
    obtain ⟨hE, hW⟩ := hc
    have hE1 : E₁ = 0 := by simpa using congrArg Complex.re hE
    have hE2 : E₂ = 0 := by simpa using congrArg Complex.im hE
    have hW1 : W₁ = 0 := by funext j; simpa using congrArg Complex.re (congrFun hW j)
    have hW2 : W₂ = 0 := by funext j; simpa using congrArg Complex.im (congrFun hW j)
    simp [hE1, hE2, hW1, hW2] at hne
  · rintro ⟨E, W, hne, hS⟩
    have hE : E = (E.re : ℂ) + Complex.I * (E.im : ℂ) := by
      rw [mul_comm]; exact (Complex.re_add_im E).symm
    have hW : W = fun j => ((W j).re : ℂ) + Complex.I * ((W j).im : ℂ) := by
      funext j; rw [mul_comm]; exact (Complex.re_add_im (W j)).symm
    rw [← restVecC_eq_zero_iff, hE, hW] at hS
    refine ⟨(E.re, liftVec e fun j => (W j).re), (mem_fluidTangent_iff he _ _).2 ⟨_, rfl⟩,
      (E.im, liftVec e fun j => (W j).im), (mem_fluidTangent_iff he _ _).2 ⟨_, rfl⟩, ?_,
      (fluid_pencil_iff h he n k z E.re E.im _ _ _ rfl).2 hS⟩
    rw [amp_ne_zero_iff he, amp_ne_zero_iff he]
    by_contra hc
    push Not at hc
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    rcases hne with hne | hne
    · exact hne (Complex.ext h1 h3)
    · exact hne (funext fun j => Complex.ext (congrFun h2 j) (congrFun h4 j))

/-! ### Real quadratics -/

/-- A real quadratic with nonnegative discriminant has only real roots. -/
theorem im_eq_zero_of_quadratic {α β γ : ℝ} (hα : 0 < α) (hd : 0 ≤ β ^ 2 - α * γ) {z : ℂ}
    (hz : (α : ℂ) * z ^ 2 + 2 * β * z + γ = 0) : z.im = 0 := by
  obtain ⟨x, y⟩ := z
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im, Complex.re_ofNat,
    Complex.im_ofNat] at hre him
  change y = 0
  by_contra hy
  have h1 : α * x + β = 0 := by
    refine (mul_eq_zero.1 (?_ : (2 * y) * (α * x + β) = 0)).resolve_left (by positivity)
    linear_combination him
  have h2 : α ^ 2 * y ^ 2 = -(β ^ 2 - α * γ) := by
    linear_combination (-α) * hre + (α * x + β) * h1
  have h3 : 0 < α ^ 2 * y ^ 2 := by positivity
  linarith

/-- The two roots of the sound channel, from the inequalities. -/
theorem exists_sound_roots {A B D : ℝ} (hA : 0 < A) (disc : 4 * A * D ≤ B ^ 2) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hB1 : B ≤ 2 * A) (hB2 : B ≤ A + D) :
    ∃ r s : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ B = A * (r + s) ∧ D = A * (r * s) := by
  set q := √(B ^ 2 - 4 * A * D) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = B ^ 2 - 4 * A * D := Real.sq_sqrt (by linarith)
  have hqB : q ≤ B := by
    refine abs_le_of_sq_le_sq' ?_ hB |>.2
    have : 0 ≤ A * D := by positivity
    linarith
  have hqA : q ≤ 2 * A - B := by
    refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
    have : 0 ≤ A * (A + D - B) := mul_nonneg hA.le (by linarith)
    nlinarith
  refine ⟨(B + q) / (2 * A), (B - q) / (2 * A), by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_one (by positivity)]; linarith
  · field_simp; ring
  · field_simp; linear_combination hq2

/-- Conversely, roots in `[0,1]` give the inequalities. -/
theorem ineq_of_roots {A B D : ℝ} (hA : 0 < A)
    (h : ∀ x : ℂ, (A : ℂ) * x ^ 2 - B * x + D = 0 → ∃ r : ℝ, x = r ∧ 0 ≤ r ∧ r ≤ 1) :
    4 * A * D ≤ B ^ 2 ∧ 0 ≤ D ∧ 0 ≤ B ∧ B ≤ 2 * A ∧ B ≤ A + D := by
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
  have disc : 4 * A * D ≤ B ^ 2 := by
    by_contra hlt
    push Not at hlt
    set q := √(4 * A * D - B ^ 2) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
    have hq2 : q ^ 2 = 4 * A * D - B ^ 2 := Real.sq_sqrt (by linarith)
    have hq2' : (q : ℂ) ^ 2 = 4 * A * D - B ^ 2 := by exact_mod_cast hq2
    obtain ⟨r, hr, -⟩ := h ((B + q * Complex.I) / (2 * A)) (by
      field_simp
      linear_combination -hq2' + (q : ℂ) ^ 2 * Complex.I_sq)
    rw [div_eq_iff (by simpa using hAC)] at hr
    have := congrArg Complex.im hr
    simp at this
    exact hq0.ne' this
  set q := √(B ^ 2 - 4 * A * D) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = B ^ 2 - 4 * A * D := Real.sq_sqrt (by linarith)
  have hq2' : (q : ℂ) ^ 2 = B ^ 2 - 4 * A * D := by exact_mod_cast hq2
  obtain ⟨r, hr, hr0, hr1⟩ := h ((B + q) / (2 * A)) (by
    field_simp; linear_combination hq2')
  obtain ⟨s, hs, hs0, hs1⟩ := h ((B - q) / (2 * A)) (by
    field_simp; linear_combination hq2')
  have hr' : B + q = r * (2 * A) := by
    rw [div_eq_iff (by simpa using hAC)] at hr
    exact_mod_cast hr
  have hs' : B - q = s * (2 * A) := by
    rw [div_eq_iff (by simpa using hAC)] at hs
    exact_mod_cast hs
  have hBe : B = A * (r + s) := by linear_combination (hr' + hs') / 2
  have hqe : q = A * (r - s) := by linear_combination (hr' - hs') / 2
  have hDe : D = A * (r * s) := by
    refine mul_left_cancel₀ (show 4 * A ≠ 0 by positivity) ?_
    rw [hqe, hBe] at hq2
    linear_combination hq2
  refine ⟨disc, ?_, ?_, ?_, ?_⟩
  · rw [hDe]; positivity
  · rw [hBe]; positivity
  · rw [hBe]; nlinarith
  · rw [hBe, hDe]
    nlinarith [mul_nonneg hA.le (mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hs1))]

/-- Cauchy–Schwarz in `ℝ³`. -/
theorem cs_three (a c : Fin 3 → ℝ) :
    (∑ j, a j * c j) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, c j ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The discriminant of the cone `b² = r y` restricted to a line in a timelike direction. -/
theorem cone_disc {r b₁ b₂ p q s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hcs : s ^ 2 ≤ p * q) (hb : p < b₁ ^ 2) :
    0 ≤ (b₁ * b₂ - r * s) ^ 2 - (b₁ ^ 2 - r * p) * (b₂ ^ 2 - r * q) := by
  have key : p * q - s ^ 2 ≤ p * b₂ ^ 2 - 2 * b₁ * b₂ * s + b₁ ^ 2 * q := by
    rcases hp.eq_or_lt with hp0 | hp0
    · have hs : s = 0 := by
        have : s ^ 2 ≤ 0 := by rw [← hp0] at hcs; linarith
        exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      rw [← hp0, hs]
      have : 0 ≤ b₁ ^ 2 * q := by positivity
      linarith
    · refine le_of_mul_le_mul_left ?_ hp0
      have h1 : 0 ≤ (b₁ ^ 2 - p) * (p * q - s ^ 2) := mul_nonneg (by linarith) (by linarith)
      linarith [sq_nonneg (p * b₂ - b₁ * s),
        (by ring : p * (p * b₂ ^ 2 - 2 * b₁ * b₂ * s + b₁ ^ 2 * q) - p * (p * q - s ^ 2)
          = (p * b₂ - b₁ * s) ^ 2 + (b₁ ^ 2 - p) * (p * q - s ^ 2))]
  have h2 : r * (p * q - s ^ 2) ≤ p * q - s ^ 2 := by
    have := mul_nonneg (sub_nonneg.2 hr1) (sub_nonneg.2 hcs)
    linarith
  have h3 := mul_nonneg hr0 (sub_nonneg.2 (h2.trans key))
  linarith

/-- If `b² = r y` for the complexified covector `z n + k`, `n` timelike, `0 ≤ r ≤ 1`, then `z` is
real. -/
theorem im_eq_zero_of_cone {r bn bk : ℝ} {κn κk : Fin 3 → ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hn : ∑ j, κn j ^ 2 < bn ^ 2) {z : ℂ}
    (hz : (z * bn + bk) ^ 2 - r * ∑ j, (z * κn j + κk j) ^ 2 = 0) : z.im = 0 := by
  have hp : 0 ≤ ∑ j, κn j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ ∑ j, κk j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine im_eq_zero_of_quadratic (α := bn ^ 2 - r * ∑ j, κn j ^ 2)
    (β := bn * bk - r * ∑ j, κn j * κk j) (γ := bk ^ 2 - r * ∑ j, κk j ^ 2) ?_
    (cone_disc hr0 hr1 hp hq (cs_three κn κk) hn) ?_
  · have := mul_le_mul_of_nonneg_right hr1 hp
    linarith
  · rw [← hz]
    simp only [Fin.sum_univ_three]
    push_cast
    ring

/-! ### Causality of the fluid -/

theorem Coef.CausalIneq.exists_roots {c : Coef} (hc : c.CausalIneq) (hb : c.Basic) :
    0 < c.quadA ∧ 0 < c.ρ * c.τQ ∧ (∃ r₀, 0 ≤ r₀ ∧ r₀ ≤ 1 ∧ c.η = c.ρ * c.τQ * r₀) ∧
    ∃ r s : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ c.quadB = c.quadA * (r + s) ∧
      c.quadD = c.quadA * (r * s) := by
  have hA : 0 < c.quadA := mul_pos (mul_pos hb.ρ_pos hb.τε_pos) hb.τQ_pos
  have hS : 0 < c.ρ * c.τQ := mul_pos hb.ρ_pos hb.τQ_pos
  refine ⟨hA, hS, ⟨c.η / (c.ρ * c.τQ), div_nonneg hb.η_nonneg hS.le,
    (div_le_one hS).2 hc.shear, (mul_div_cancel₀ _ hS.ne').symm⟩,
    exists_sound_roots hA hc.disc hc.D_nonneg hc.B_nonneg hc.B_le hc.B_le'⟩

/-- Under the inequalities, the characteristic set over any field is a union of cones
`b² = r y` with `0 ≤ r ≤ 1`. -/
theorem Coef.CausalIneq.cone {c : Coef} (hc : c.CausalIneq) (hb : c.Basic)
    {K : Type*} [Field K] [Algebra ℝ K] {b y : K} (h : c.shearForm b y = 0 ∨ c.sound b y = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ b ^ 2 - algebraMap ℝ K r * y = 0 := by
  obtain ⟨hA, hS, ⟨r₀, h0, h1, hη⟩, r, s, hr0, hr1, hs0, hs1, hB, hD⟩ := hc.exists_roots hb
  rcases h with h | h
  · refine ⟨r₀, h0, h1, ?_⟩
    rw [Coef.shearForm, hη, ← map_mul, map_mul _ (c.ρ * c.τQ) r₀] at h
    have hS' : algebraMap ℝ K (c.ρ * c.τQ) ≠ 0 := (map_ne_zero _).2 hS.ne'
    refine (mul_eq_zero.1 (?_ : algebraMap ℝ K (c.ρ * c.τQ) * _ = 0)).resolve_left hS'
    linear_combination h
  · rw [Coef.sound, hB, hD] at h
    simp only [map_mul, map_add] at h
    have hA' : algebraMap ℝ K c.quadA ≠ 0 := (map_ne_zero _).2 hA.ne'
    have h2 : (b ^ 2 - algebraMap ℝ K r * y) * (b ^ 2 - algebraMap ℝ K s * y) = 0 := by
      refine (mul_eq_zero.1 (?_ : algebraMap ℝ K c.quadA * _ = 0)).resolve_left hA'
      linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact ⟨r, hr0, hr1, h3⟩
    · exact ⟨s, hs0, hs1, h3⟩

theorem fluid_causal_of_ineq {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hc : (C.coef (φ.ε p)).CausalIneq) :
    Causal (φ.g p) (fluidSymbol C φ p) (fluidTangent φ p) := by
  obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
  constructor
  · intro n k hn z hz
    rw [cometric_eq he] at hn
    obtain ⟨E, W, hne, h1, h2⟩ := (fluid_complexRoot_iff h he n k z).1 hz
    obtain ⟨r, hr0, hr1, hr⟩ := hc.cone hb (rest_ker_imp _ hne h1 h2)
    exact im_eq_zero_of_cone hr0 hr1 (by linarith) hr
  · intro ξ hξ
    obtain ⟨r, hr0, hr1, hr⟩ := hc.cone hb ((fluid_char_iff_frame h hb he ξ).1 hξ)
    rw [cometric_eq he]
    have hy : 0 ≤ ∑ j, frameX e ξ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_right hr1 hy
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hr
    linarith

/-- The unit covector `(1,0,0)` in the rest space. -/
def unitX : Fin 3 → ℝ := ![1, 0, 0]

theorem sum_unitX_sq : ∑ j, unitX j ^ 2 = 1 := by simp [unitX, Fin.sum_univ_three]

theorem ineq_of_fluid_causal {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic)
    (hc : Causal (φ.g p) (fluidSymbol C φ p) (fluidTangent φ p)) :
    (C.coef (φ.ε p)).CausalIneq := by
  obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
  obtain ⟨hC1, hC2⟩ := hc
  have hS : 0 < (C.coef (φ.ε p)).ρ * (C.coef (φ.ε p)).τQ := mul_pos hb.ρ_pos hb.τQ_pos
  have hA : 0 < (C.coef (φ.ε p)).quadA := mul_pos (mul_pos hb.ρ_pos hb.τε_pos) hb.τQ_pos
  -- real characteristic speeds are at most one
  have hle : ∀ b : ℝ, ((C.coef (φ.ε p)).shearForm b (1 : ℝ) = 0 ∨
      (C.coef (φ.ε p)).sound b (1 : ℝ) = 0) → b ^ 2 ≤ 1 := by
    intro b hb1
    obtain ⟨ξ, h0, h1⟩ := exists_covector he b unitX
    have := hC2 ξ ((fluid_char_iff_frame h hb he ξ).2 (by rw [h0, h1, sum_unitX_sq]; exact hb1))
    rw [cometric_eq he, h0, h1, sum_unitX_sq] at this
    linarith
  -- complex characteristic speeds are real
  have hreal : ∀ z : ℂ, (C.coef (φ.ε p)).sound z (1 : ℂ) = 0 → z.im = 0 := by
    intro z hz
    obtain ⟨n, hn0, hn1⟩ := exists_covector he 1 0
    obtain ⟨k, hk0, hk1⟩ := exists_covector he 0 unitX
    refine hC1 n k ?_ z ((fluid_complexRoot_iff h he n k z).2 ?_)
    · rw [cometric_eq he, hn0, hn1]; simp
    · rw [hn0, hn1, hk0, hk1]
      have hy : ∑ j, (z * ((0 : Fin 3 → ℝ) j : ℂ) + (unitX j : ℂ)) ^ 2 = 1 := by
        simp [unitX, Fin.sum_univ_three]
      have hbz : z * ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) = z := by simp
      rw [hbz]
      exact rest_ker_sound _ (by rw [hy]; exact one_ne_zero) (by rw [hy]; exact hz)
  have hroots := ineq_of_roots (A := (C.coef (φ.ε p)).quadA) (B := (C.coef (φ.ε p)).quadB)
    (D := (C.coef (φ.ε p)).quadD) hA (by
      intro x hx
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by norm_num)
      have hs : (C.coef (φ.ε p)).sound z (1 : ℂ) = 0 := by
        simp only [Coef.sound, Complex.coe_algebraMap]
        rw [← hz] at hx
        linear_combination hx
      have him := hreal z hs
      have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      refine ⟨z.re ^ 2, ?_, sq_nonneg _, hle z.re (Or.inr ?_)⟩
      · rw [← hz]; nth_rewrite 1 [hzr]; push_cast; rfl
      · rw [hzr] at hs
        simp only [Coef.sound, Complex.coe_algebraMap] at hs
        simp only [Coef.sound, Algebra.algebraMap_self, RingHom.id_apply]
        exact_mod_cast hs)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hroots
  refine ⟨?_, h1, h2, h3, h4, h5⟩
  have hq : √((C.coef (φ.ε p)).η / ((C.coef (φ.ε p)).ρ * (C.coef (φ.ε p)).τQ)) ^ 2 = _ :=
    Real.sq_sqrt (div_nonneg hb.η_nonneg hS.le)
  have := hle _ (Or.inl (show _ from by
    simp only [Coef.shearForm, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hq, mul_div_cancel₀ _ hS.ne']; ring))
  rw [hq] at this
  exact (div_le_one hS).1 this

/-- **Nonlinear causality on a fixed background**: the explicit inequalities are necessary and
sufficient. -/
theorem fluid_causal_iff {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) :
    Causal (φ.g p) (fluidSymbol C φ p) (fluidTangent φ p) ↔ (C.coef (φ.ε p)).CausalIneq :=
  ⟨ineq_of_fluid_causal h hb, fluid_causal_of_ineq h hb⟩

/-! ### Coupling to Einstein's equations -/

theorem fluidTangent_of_coupled {φ : Fields} {p : Pt} {E : ℝ} {U : Fin 4 → ℝ} :
    ((E, U, 0) : CoupledAmp) ∈ coupledTangent φ p ↔ (E, U) ∈ fluidTangent φ p := by
  change ((0 : Matrix (Fin 4) (Fin 4) ℝ).IsSymm ∧ 2 * (∑ a, ∑ b, φ.g p a b * φ.u p a * U b)
      + ∑ a, ∑ b, (0 : Matrix (Fin 4) (Fin 4) ℝ) a b * φ.u p a * φ.u p b = 0) ↔
    ∑ a, ∑ b, φ.g p a b * φ.u p a * U b = 0
  simp [Matrix.isSymm_zero]

theorem coupledSymbol_fluid {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p) (ξ : Cov)
    (E : ℝ) (U : Fin 4 → ℝ) :
    coupledSymbol C φ p ξ (E, U, 0) = (fluidSymbol C φ p ξ (E, U), 0) := by
  have h2 : einsteinSymbol C φ p ξ (E, U, 0) = 0 := by
    rw [einsteinSymbol_eq h ξ _ Matrix.isSymm_zero, smul_zero]
  rw [coupledSymbol, h2]
  rfl

theorem coupled_char_of_fluid {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p) {ξ : Cov}
    (hξ : IsCharacteristic (fluidSymbol C φ p) (fluidTangent φ p) ξ) :
    IsCharacteristic (coupledSymbol C φ p) (coupledTangent φ p) ξ := by
  obtain ⟨⟨E, U⟩, hT, hne, hS⟩ := hξ
  refine ⟨(E, U, 0), fluidTangent_of_coupled.2 hT, fun h0 => hne ?_, ?_⟩
  · simpa using h0
  · rw [coupledSymbol_fluid h, hS]; rfl

theorem coupled_root_of_fluid {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p) {n k : Cov}
    {z : ℂ} (hz : IsComplexRoot (fluidSymbol C φ p) (fluidTangent φ p) n k z) :
    IsComplexRoot (coupledSymbol C φ p) (coupledTangent φ p) n k z := by
  obtain ⟨⟨E₁, U₁⟩, hT₁, ⟨E₂, U₂⟩, hT₂, hne, h1, h2⟩ := hz
  refine ⟨(E₁, U₁, 0), fluidTangent_of_coupled.2 hT₁, (E₂, U₂, 0),
    fluidTangent_of_coupled.2 hT₂, ?_, ?_, ?_⟩
  · simpa using hne
  · simp only [coupledSymbol_fluid h]
    exact Prod.ext h1 (by simp)
  · simp only [coupledSymbol_fluid h]
    exact Prod.ext h2 (by simp)

/-- The complexified light-cone form is that of `b² = y`. -/
theorem cometric_pencil {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) (n k : Cov) (z : ℂ) :
    z ^ 2 * (cometric G n : ℂ)
        + z * ((cometric G (n + k) - cometric G n - cometric G k : ℝ) : ℂ) + (cometric G k : ℂ)
      = -((z * frameT e n + frameT e k) ^ 2
          - ((1 : ℝ) : ℂ) * ∑ j, (z * frameX e n j + frameX e k j) ^ 2) := by
  simp only [cometric_eq he, frameT_add, frameX_add, Pi.add_apply, Fin.sum_univ_three]
  push_cast
  ring

/-- **Nonlinear causality coupled to Einstein's equations in harmonic gauge**. -/
theorem coupled_causal_iff {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) :
    Causal (φ.g p) (coupledSymbol C φ p) (coupledTangent φ p) ↔ (C.coef (φ.ε p)).CausalIneq := by
  rw [← fluid_causal_iff h hb]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun n k hn z hz => h1 n k hn z (coupled_root_of_fluid h hz),
      fun ξ hξ => h2 ξ (coupled_char_of_fluid h hξ)⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
    constructor
    · rintro n k hn z ⟨⟨E₁, U₁, h₁⟩, hT₁, ⟨E₂, U₂, h₂⟩, hT₂, hne, hS₁, hS₂⟩
      by_cases h0 : h₁ = 0 ∧ h₂ = 0
      · obtain ⟨rfl, rfl⟩ := h0
        simp only [coupledSymbol_fluid h] at hS₁ hS₂
        refine h1 n k hn z ⟨(E₁, U₁), fluidTangent_of_coupled.1 hT₁, (E₂, U₂),
          fluidTangent_of_coupled.1 hT₂, by simpa using hne, ?_, ?_⟩
        · exact congrArg Prod.fst hS₁
        · exact congrArg Prod.fst hS₂
      · have hG₁ := congrArg Prod.snd hS₁
        have hG₂ := congrArg Prod.snd hS₂
        simp only [coupledSymbol, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Prod.snd_zero] at hG₁ hG₂
        simp only [einsteinSymbol_eq h _ (E₁, U₁, h₁) hT₁.1,
          einsteinSymbol_eq h _ (E₂, U₂, h₂) hT₂.1] at hG₁ hG₂
        obtain ⟨a, b, hab⟩ : ∃ a b, h₁ a b ≠ 0 ∨ h₂ a b ≠ 0 := by
          by_contra hc
          push Not at hc
          exact h0 ⟨by ext a b; exact (hc a b).1, by ext a b; exact (hc a b).2⟩
        have e₁ := congrFun (congrFun hG₁ a) b
        have e₂ := congrFun (congrFun hG₂ a) b
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply] at e₁ e₂
        have key := (complex_pencil_iff z (cometric (φ.g p) n * h₁ a b) (cometric (φ.g p) n * h₂ a b)
          ((cometric (φ.g p) (n + k) - cometric (φ.g p) n - cometric (φ.g p) k) * h₁ a b)
          ((cometric (φ.g p) (n + k) - cometric (φ.g p) n - cometric (φ.g p) k) * h₂ a b)
          (cometric (φ.g p) k * h₁ a b) (cometric (φ.g p) k * h₂ a b)).2
          ⟨by linear_combination (-2) * e₁, by linear_combination (-2) * e₂⟩
        have hH : (h₁ a b : ℂ) + Complex.I * (h₂ a b : ℂ) ≠ 0 := by
          intro hc
          have hr := congrArg Complex.re hc
          have hi := congrArg Complex.im hc
          simp at hr hi
          rcases hab with hab | hab
          · exact hab hr
          · exact hab hi
        have hpen := cometric_pencil he n k z
        rw [cometric_eq he] at hn
        have hn' : ∑ j, frameX e n j ^ 2 < frameT e n ^ 2 := by linarith
        refine im_eq_zero_of_cone (r := 1) (bk := frameT e k) (κk := frameX e k) zero_le_one le_rfl
          hn' (z := z) ?_
        rw [← neg_eq_zero, ← hpen]
        refine (mul_eq_zero.1 (?_ : _ * ((h₁ a b : ℂ) + Complex.I * (h₂ a b : ℂ)) = 0)).resolve_right hH
        push_cast at key ⊢
        linear_combination key
    · rintro ξ ⟨⟨E, U, η⟩, hT, hne, hS⟩
      by_cases h0 : η = 0
      · subst h0
        rw [coupledSymbol_fluid h] at hS
        exact h2 ξ ⟨(E, U), fluidTangent_of_coupled.1 hT, by simpa using hne,
          congrArg Prod.fst hS⟩
      · have hG := congrArg Prod.snd hS
        simp only [coupledSymbol] at hG
        rw [einsteinSymbol_eq h _ _ hT.1] at hG
        have := (smul_eq_zero.1 hG).resolve_right h0
        linarith

/-! ### Comparison with the 2019 paper, and Landau-frame Navier–Stokes -/

/-- The inequalities of the 2019 paper imply `CausalIneq`.  The 2019 constitutive relations are
those of `Fields.stress` with `λ = ρ τ_Q`, `χ₁ = χ₂ = ρ τ_ε`, `χ₃ = ρ τ_P`, `χ₄ = ρ τ_P - ζ` and
`β_ε = c_s² τ_Q`. -/
theorem causalIneq_of_BDN2019 (c : Coef) (hb : c.Basic) (hζ : 0 ≤ c.ζ) (h0 : 0 < c.c2)
    (h1 : c.c2 < 1) (hβ : c.βε = c.c2 * c.τQ)
    (h : BDN2019 (c.ρ * c.τQ) (c.ρ * c.τε) (c.ρ * c.τε) (c.ρ * c.τP) (c.ρ * c.τP - c.ζ) c.η c.c2) :
    c.CausalIneq := by
  obtain ⟨hρ, hε, hQ, hη⟩ := hb
  have hV : 0 ≤ c.visc := by rw [Coef.visc]; positivity
  have hDf : 0 ≤ c.ρ * c.τP - c.visc := by
    refine le_of_mul_le_mul_left ?_ h0
    rw [Coef.visc]
    linarith [h.eq7b]
  have hB0 : 0 ≤ c.quadB := by
    refine le_of_mul_le_mul_left ?_ hρ
    simp only [Coef.quadB, Coef.visc, hβ]
    linarith [h.eq7c_right]
  have hD0 : 0 ≤ c.quadD := by
    rw [Coef.quadD, hβ]
    exact mul_nonneg (mul_pos h0 hQ).le hDf
  have hB' : c.quadB ≤ c.quadA + c.quadD := by
    refine le_of_mul_le_mul_left ?_ hρ
    simp only [Coef.quadA, Coef.quadB, Coef.quadD, Coef.visc, hβ]
    linarith [h.eq7c_left]
  have hP : 0 ≤ c.τP := by
    refine le_of_mul_le_mul_left ?_ hρ
    linarith
  have hPE : c.τP ≤ c.τε := by
    have h3 : (c.ρ * c.τQ * (1 - c.c2)) * c.τP ≤ (c.ρ * c.τQ * (1 - c.c2)) * c.τε := by
      have h4 : 0 ≤ (c.τε + c.c2 * c.τQ) * c.visc := by positivity
      simp only [Coef.quadA, Coef.quadB, Coef.quadD, hβ] at hB'
      linarith
    exact le_of_mul_le_mul_left h3 (mul_pos (mul_pos hρ hQ) (by linarith))
  have hDA : c.quadD ≤ c.quadA := by
    have h3 : c.c2 * c.τP ≤ c.τε :=
      (mul_le_of_le_one_left hP h1.le).trans hPE
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hρ hQ).le
    have h5 : 0 ≤ c.c2 * c.τQ * c.visc := by positivity
    simp only [Coef.quadA, Coef.quadD, hβ]
    linarith
  refine ⟨h.eq7a, ?_, hD0, hB0, by linarith, hB'⟩
  have h6 := h.eq6
  have hρ2 : 0 < 9 * c.ρ ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hρ2
  simp only [Coef.quadA, Coef.quadB, Coef.quadD, Coef.visc, hβ]
  linarith

/-- For the 2019 paper's own general family (`χ₁ ≠ χ₂` allowed) inequalities (6), (7a)–(7c) alone do
not force the squared sound speeds `τ_±`, the roots of
`λχ₁ τ² - (c²λχ₂ + λχ₃ + χ₂χ₃ - χ₁(χ₄ - 4η/3)) τ + c²λ(χ₄ - 4η/3)`, to be at most one:
the extra inequality `B ≤ 2A` (present in the 2022 paper) is needed. -/
theorem BDN2019_general_needs_extra :
    ∃ lam χ₁ χ₂ χ₃ χ₄ η c2 τ : ℝ, BDN2019 lam χ₁ χ₂ χ₃ χ₄ η c2 ∧ 0 < c2 ∧ c2 < 1 ∧ 1 < τ ∧
      lam * χ₁ * τ ^ 2 - (c2 * lam * χ₂ + lam * χ₃ + χ₂ * χ₃ - χ₁ * (χ₄ - 4 / 3 * η)) * τ
        + c2 * lam * (χ₄ - 4 / 3 * η) = 0 := by
  refine ⟨1, 1, 2, 11 / 3, 8, 0, 1 / 2, 2, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  constructor <;> norm_num

/-- If `τ_ε = β_ε = 0`, in particular for the Landau-frame relativistic Navier–Stokes equations
(`τ_ε = τ_P = τ_Q = β_ε = 0`), some timelike covector is characteristic: the equations are
acausal. -/
theorem landau_not_causal {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (h1 : C.τε (φ.ε p) = 0) (h4 : C.βε (φ.ε p) = 0) :
    ¬ Causal (φ.g p) (fluidSymbol C φ p) (fluidTangent φ p) := by
  rintro ⟨-, hC2⟩
  obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
  obtain ⟨ξ, h0, hX⟩ := exists_covector he 1 0
  have := hC2 ξ ((fluid_char_iff_ker h he ξ).2 ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩)
  · rw [cometric_eq he, h0, hX] at this
    norm_num at this
  · simp [Coef.restT, Fluid.coef, h1, h4, hX]
  · funext i
    simp [Coef.restX, hX]

end BDNK
