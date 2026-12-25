import BDNK.Frame

/-!
# Strong hyperbolicity
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix
open Module

/-- Independence of eigenvectors of a quadratic pencil, by the recursion for the moments. -/
lemma pencil_indep {V ι : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (A B C : V →ₗ[ℝ] V) (hA : ∀ v, A v = 0 → v = 0) (Λ : ι → ℝ) (hΛ : Function.Injective Λ)
    (f : ι → V) (hf : ∀ i, (Λ i ^ 2) • A (f i) + Λ i • B (f i) + C (f i) = 0)
    (h0 : ∑ i, f i = 0) (h1 : ∑ i, Λ i • f i = 0) : ∀ i, f i = 0 := by
  have hm : ∀ m : ℕ, ∑ i, Λ i ^ m • f i = 0 ∧ ∑ i, Λ i ^ (m + 1) • f i = 0 := by
    intro m
    induction m with
    | zero => simpa using ⟨h0, h1⟩
    | succ m ih =>
      refine ⟨ih.2, hA _ ?_⟩
      have h2 : ∑ i, Λ i ^ m • ((Λ i ^ 2) • A (f i) + Λ i • B (f i) + C (f i)) = 0 := by
        simp [hf]
      have h3 : A (∑ i, Λ i ^ (m + 1 + 1) • f i) + B (∑ i, Λ i ^ (m + 1) • f i)
          + C (∑ i, Λ i ^ m • f i) = 0 := by
        rw [← h2]
        simp only [map_sum, map_smul, smul_add, smul_smul, Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pow_add]
      rw [ih.1, ih.2] at h3
      simpa using h3
  have hp : ∀ q : Polynomial ℝ, ∑ i, q.eval (Λ i) • f i = 0 := by
    intro q
    simp only [Polynomial.eval_eq_sum_range, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [mul_smul, ← Finset.smul_sum, (hm m).1, smul_zero]
  intro i
  have := hp (Lagrange.basis Finset.univ Λ i)
  rw [Finset.sum_eq_single i] at this
  · rwa [Lagrange.eval_basis_self (hΛ.injOn) (Finset.mem_univ i), one_smul] at this
  · intro j _ hj
    rw [Lagrange.eval_basis_of_ne hj.symm (Finset.mem_univ j), zero_smul]
  · simp

lemma pencil_span {V ι : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    (A B C : V →ₗ[ℝ] V) (hA : ∀ v, A v = 0 → v = 0) (Λ : ι → ℝ) (hΛ : Function.Injective Λ)
    (d : ι → ℕ) (hd : ∀ i, d i ≤ finrank ℝ (LinearMap.ker ((Λ i ^ 2) • A + Λ i • B + C)))
    (hs : 2 * finrank ℝ V ≤ ∑ i, d i) (x : V × V) :
    x ∈ Submodule.span ℝ {q : V × V | ∃ i, ∃ ψ, ((Λ i ^ 2) • A + Λ i • B + C) ψ = 0 ∧
      q = (ψ, Λ i • ψ)} := by
  let N : ι → Submodule ℝ V := fun i => LinearMap.ker ((Λ i ^ 2) • A + Λ i • B + C)
  let Φ : (∀ i, N i) →ₗ[ℝ] V × V :=
    { toFun := fun f => ∑ i, ((f i : V), Λ i • (f i : V))
      map_add' := by
        intro f g
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
      map_smul' := by
        intro r f
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [smul_comm r] }
  have hΦ : ∀ f, Φ f = ∑ i, ((f i : V), Λ i • (f i : V)) := fun f => rfl
  have hinj : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    rw [hΦ, Prod.ext_iff] at hf
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] at hf
    have := pencil_indep A B C hA Λ hΛ (fun i => (f i : V)) (fun i => by
      have := LinearMap.mem_ker.mp (f i).2
      simpa only [LinearMap.add_apply, LinearMap.smul_apply] using this) hf.1 hf.2
    funext i
    exact Subtype.ext (this i)
  have htop : LinearMap.range Φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hinj), finrank_prod,
      finrank_pi_fintype]
    calc _ = 2 * finrank ℝ V := by ring
      _ ≤ _ := hs
      _ ≤ _ := Finset.sum_le_sum fun i _ => hd i
  have hx : x ∈ LinearMap.range Φ := by rw [htop]; trivial
  obtain ⟨f, rfl⟩ := hx
  rw [hΦ]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, f i, ?_, rfl⟩
  exact (f i).2

/-! ### The symbol in the rest frame as a linear map -/

/-- The rest-frame symbol as an endomorphism of `ℝ × ℝ³`. -/
def restMap (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ) : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] (ℝ × (Fin 3 → ℝ)) where
  toFun ψ := (c.restT b κ ψ.1 ψ.2, c.restX b κ ψ.1 ψ.2)
  map_add' ψ ψ' := by
    ext i
    · simp only [Coef.restT, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
    · simp only [Coef.restX, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' r ψ := by
    ext i
    · simp only [Coef.restT, Fin.sum_univ_three, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring
    · simp only [Coef.restX, Fin.sum_univ_three, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring

lemma restMap_apply (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ) (ψ : ℝ × (Fin 3 → ℝ)) :
    restMap c b κ ψ = (c.restT b κ ψ.1 ψ.2, c.restX b κ ψ.1 ψ.2) := rfl

lemma restMap_pencil (c : Coef) (b₁ b₂ : ℝ) (κ₁ κ₂ : Fin 3 → ℝ) (Λ : ℝ) :
    restMap c (Λ * b₁ + b₂) (Λ • κ₁ + κ₂) = (Λ ^ 2) • restMap c b₁ κ₁
      + Λ • (restMap c (b₁ + b₂) (κ₁ + κ₂) - restMap c b₁ κ₁ - restMap c b₂ κ₂)
      + restMap c b₂ κ₂ := by
  refine LinearMap.ext fun ψ => ?_
  ext i
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, restMap_apply,
      Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Coef.restT, Fin.sum_univ_three, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, restMap_apply,
      Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Coef.restX, Fin.sum_univ_three, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

lemma dot_restX (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ) (E : ℝ) (W : Fin 3 → ℝ) :
    ∑ j, κ j * c.restX b κ E W j = (c.τP + c.βε) * b * (∑ j, κ j ^ 2) * E
      + ((c.ρ * c.τP - c.ζ - c.η / 3) * (∑ j, κ j ^ 2) + c.shearForm b (∑ j, κ j ^ 2))
        * ∑ j, κ j * W j := by
  simp only [Coef.restX, Coef.shearForm, Fin.sum_univ_three, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

lemma sound_det (c : Coef) (b y : ℝ) :
    c.sound b y = (c.τε * b ^ 2 + c.βε * y) * ((c.ρ * c.τP - c.ζ - c.η / 3) * y + c.shearForm b y)
      - c.ρ * (c.τε + c.τQ) * b * ((c.τP + c.βε) * b * y) := by
  simp only [Coef.sound, Coef.shearForm, Coef.quadA, Coef.quadB, Coef.quadD, Coef.visc,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- Off the characteristic cones the symbol is injective. -/
lemma restMap_injective (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ)
    (h1 : c.shearForm b (∑ j, κ j ^ 2) ≠ 0) (h2 : c.sound b (∑ j, κ j ^ 2) ≠ 0)
    (ψ : ℝ × (Fin 3 → ℝ)) (h : restMap c b κ ψ = 0) : ψ = 0 := by
  obtain ⟨E, W⟩ := ψ
  rw [restMap_apply, Prod.ext_iff] at h
  obtain ⟨hT, hX⟩ := h
  simp only [Prod.fst_zero, Prod.snd_zero] at hT hX
  have hd := dot_restX c b κ E W
  have hs := sound_det c b (∑ j, κ j ^ 2)
  simp only [hX, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hd
  have hT' : (c.τε * b ^ 2 + c.βε * ∑ j, κ j ^ 2) * E
      + c.ρ * (c.τε + c.τQ) * b * ∑ j, κ j * W j = 0 := hT
  have hE : E = 0 := by
    refine (mul_eq_zero.mp (?_ : c.sound b (∑ j, κ j ^ 2) * E = 0)).resolve_left h2
    rw [hs]
    linear_combination ((c.ρ * c.τP - c.ζ - c.η / 3) * (∑ j, κ j ^ 2)
      + c.shearForm b (∑ j, κ j ^ 2)) * hT' + c.ρ * (c.τε + c.τQ) * b * hd
  have hw : ∑ j, κ j * W j = 0 := by
    refine (mul_eq_zero.mp (?_ : c.sound b (∑ j, κ j ^ 2) * _ = 0)).resolve_left h2
    rw [hs]
    linear_combination (-(c.τP + c.βε) * b * (∑ j, κ j ^ 2)) * hT'
      - (c.τε * b ^ 2 + c.βε * ∑ j, κ j ^ 2) * hd
  have hW : W = 0 := by
    funext i
    have hi := congrFun hX i
    simp only [Coef.restX, hE, hw, mul_zero, add_zero, zero_mul, zero_add, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left h1
  rw [hE, hW]; rfl

/-! ### Kernels on the cones -/

lemma finrank_V : finrank ℝ (ℝ × (Fin 3 → ℝ)) = 4 := by simp

/-- Shear cone: two transverse amplitudes. -/
lemma two_le_finrank_ker (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ)
    (h1 : c.shearForm b (∑ j, κ j ^ 2) = 0) :
    2 ≤ finrank ℝ (LinearMap.ker (restMap c b κ)) := by
  let f : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun ψ => (ψ.1, ∑ j, κ j * ψ.2 j)
      map_add' := by
        intro x y
        ext
        · simp
        · simp only [Fin.sum_univ_three, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := by
        intro r x
        ext
        · simp
        · simp only [Fin.sum_univ_three, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
  have hle : LinearMap.ker f ≤ LinearMap.ker (restMap c b κ) := by
    rintro ⟨E, W⟩ h
    rw [LinearMap.mem_ker] at h ⊢
    have hE : E = 0 := congrArg Prod.fst h
    have hw : ∑ j, κ j * W j = 0 := congrArg Prod.snd h
    have h1' : c.ρ * c.τQ * b ^ 2 - c.η * ∑ j, κ j ^ 2 = 0 := h1
    rw [restMap_apply]
    ext i
    · simp [Coef.restT, hE, hw]
    · simp [Coef.restX, hE, hw, h1']
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 := Submodule.finrank_le (LinearMap.range f)
  have h5 := Submodule.finrank_mono hle
  rw [finrank_V] at h3
  simp only [finrank_prod, finrank_self] at h4
  omega

/-- Common point of the shear and sound cones: a three-dimensional kernel. -/
lemma three_le_finrank_ker (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ)
    (h1 : c.shearForm b (∑ j, κ j ^ 2) = 0) (h2 : c.sound b (∑ j, κ j ^ 2) = 0)
    (hy : ∑ j, κ j ^ 2 ≠ 0) (hβ : c.ρ * (c.τε + c.τQ) * b ≠ 0) :
    3 ≤ finrank ℝ (LinearMap.ker (restMap c b κ)) := by
  let f : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _ ∘ₗ restMap c b κ
  have hle : LinearMap.ker f ≤ LinearMap.ker (restMap c b κ) := by
    rintro ⟨E, W⟩ h
    rw [LinearMap.mem_ker] at h ⊢
    have hT : (c.τε * b ^ 2 + c.βε * ∑ j, κ j ^ 2) * E
      + c.ρ * (c.τε + c.τQ) * b * ∑ j, κ j * W j = 0 := h
    have h1' : c.ρ * c.τQ * b ^ 2 - c.η * ∑ j, κ j ^ 2 = 0 := h1
    have hs := sound_det c b (∑ j, κ j ^ 2)
    rw [h1, h2, add_zero] at hs
    have hd : (c.τP + c.βε) * b * E + (c.ρ * c.τP - c.ζ - c.η / 3) * ∑ j, κ j * W j = 0 := by
      refine (mul_eq_zero.mp (?_ : (c.ρ * (c.τε + c.τQ) * b * ∑ j, κ j ^ 2) * _ = 0)).resolve_left
        (mul_ne_zero hβ hy)
      linear_combination (c.ρ * c.τP - c.ζ - c.η / 3) * (∑ j, κ j ^ 2) * hT + E * hs
    rw [restMap_apply]
    ext i
    · exact hT
    · change ((c.τP + c.βε) * b * E + (c.ρ * c.τP - c.ζ - c.η / 3) * ∑ j, κ j * W j) * κ i
        + (c.ρ * c.τQ * b ^ 2 - c.η * ∑ j, κ j ^ 2) * W i = 0
      rw [hd, h1']; ring
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 := Submodule.finrank_le (LinearMap.range f)
  have h5 := Submodule.finrank_mono hle
  rw [finrank_V] at h3
  simp only [finrank_self] at h4
  omega

/-- Sound cone: at least one longitudinal amplitude. -/
lemma one_le_finrank_ker (c : Coef) (b : ℝ) (κ : Fin 3 → ℝ)
    (h2 : c.sound b (∑ j, κ j ^ 2) = 0)
    (hy : ∑ j, κ j ^ 2 ≠ 0) (hβ : c.ρ * (c.τε + c.τQ) * b ≠ 0) :
    1 ≤ finrank ℝ (LinearMap.ker (restMap c b κ)) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro hall
  have hs := sound_det c b (∑ j, κ j ^ 2)
  rw [h2] at hs
  set y := ∑ j, κ j ^ 2 with hydef
  have hw : ∑ j, κ j * ((c.τε * b ^ 2 + c.βε * y) • κ) j = (c.τε * b ^ 2 + c.βε * y) * y := by
    simp only [hydef, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring
  have h0 := hall (-(c.ρ * (c.τε + c.τQ) * b * y), (c.τε * b ^ 2 + c.βε * y) • κ) (by
    rw [LinearMap.mem_ker, restMap_apply]
    ext i
    · change (c.τε * b ^ 2 + c.βε * y) * -(c.ρ * (c.τε + c.τQ) * b * y)
        + c.ρ * (c.τε + c.τQ) * b * ∑ j, κ j * ((c.τε * b ^ 2 + c.βε * y) • κ) j = 0
      rw [hw]; ring
    · change ((c.τP + c.βε) * b * -(c.ρ * (c.τε + c.τQ) * b * y)
          + (c.ρ * c.τP - c.ζ - c.η / 3) * ∑ j, κ j * ((c.τε * b ^ 2 + c.βε * y) • κ) j) * κ i
        + (c.shearForm b y) * ((c.τε * b ^ 2 + c.βε * y) * κ i) = 0
      rw [hw]
      linear_combination (-κ i) * hs)
  have h1 : -(c.ρ * (c.τε + c.τQ) * b * y) = 0 := congrArg Prod.fst h0
  exact mul_ne_zero hβ hy (neg_eq_zero.mp h1)

/-! ### Characteristic roots along a timelike direction -/

/-- A real quadratic with positive leading coefficient and a negative value has two real roots. -/
private lemma two_roots {a β γ t : ℝ} (ha : 0 < a) (ht : a * t ^ 2 + 2 * β * t + γ < 0) :
    ∃ L : Fin 2 → ℝ, Function.Injective L ∧ ∀ i, a * L i ^ 2 + 2 * β * L i + γ = 0 := by
  have hd : 0 < β ^ 2 - a * γ := by nlinarith [sq_nonneg (a * t + β), mul_neg_of_pos_of_neg ha ht]
  set s := Real.sqrt (β ^ 2 - a * γ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hd
  have hs2 : s ^ 2 = β ^ 2 - a * γ := Real.sq_sqrt hd.le
  have key : ∀ σ : ℝ, σ ^ 2 = 1 →
      a * ((-β + σ * s) / a) ^ 2 + 2 * β * ((-β + σ * s) / a) + γ = 0 := by
    intro σ hσ
    field_simp
    linear_combination s ^ 2 * hσ + hs2
  have hne : (-β + 1 * s) / a ≠ (-β + (-1) * s) / a := by
    intro h
    rw [div_left_inj' ha.ne'] at h
    linarith
  refine ⟨![(-β + 1 * s) / a, (-β + (-1) * s) / a], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij hne.symm
    · rfl
  · intro i
    fin_cases i
    · exact key 1 (by norm_num)
    · exact key (-1) (by norm_num)

/-- Along `Λ n + k`, `n` timelike and `k` not parallel to `n`, each cone `b² = r |κ|²` with
`0 < r ≤ 1` is met at two distinct real points. -/
lemma exists_cone_roots {b₁ b₂ : ℝ} {κ₁ κ₂ : Fin 3 → ℝ} (hn : ∑ j, κ₁ j ^ 2 < b₁ ^ 2)
    (hk : ∀ c : ℝ, ¬ (b₂ = c * b₁ ∧ κ₂ = c • κ₁)) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ L : Fin 2 → ℝ, Function.Injective L ∧
      ∀ i, (L i * b₁ + b₂) ^ 2 = r * ∑ j, (L i • κ₁ + κ₂) j ^ 2 := by
  have hy : 0 ≤ ∑ j, κ₁ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hb : b₁ ≠ 0 := by
    rintro rfl
    norm_num at hn
    linarith
  have ha : 0 < b₁ ^ 2 - r * ∑ j, κ₁ j ^ 2 := by nlinarith
  have hexp : ∀ x : ℝ, (b₁ ^ 2 - r * ∑ j, κ₁ j ^ 2) * x ^ 2
      + 2 * (b₁ * b₂ - r * ∑ j, κ₁ j * κ₂ j) * x + (b₂ ^ 2 - r * ∑ j, κ₂ j ^ 2)
      = (x * b₁ + b₂) ^ 2 - r * ∑ j, (x • κ₁ + κ₂) j ^ 2 := by
    intro x
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨L, hL, hL'⟩ := two_roots (t := -(b₂ / b₁)) ha (by
    rw [hexp]
    have h0 : -(b₂ / b₁) * b₁ + b₂ = 0 := by field_simp; ring
    rw [h0]
    have hpos : 0 < ∑ j, (-(b₂ / b₁) • κ₁ + κ₂) j ^ 2 := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h => ?_
      rw [eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at h
      refine hk (b₂ / b₁) ⟨by field_simp, funext fun j => ?_⟩
      have := pow_eq_zero_iff (two_ne_zero) |>.mp (h j (Finset.mem_univ j))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    nlinarith)
  refine ⟨L, hL, fun i => ?_⟩
  have := hL' i
  rw [hexp] at this
  linarith

/-- On a line not through the origin a covector on a cone `b² = r |κ|²` has `κ ≠ 0`. -/
lemma cone_ne_zero {b₁ b₂ : ℝ} {κ₁ κ₂ : Fin 3 → ℝ}
    (hk : ∀ c : ℝ, ¬ (b₂ = c * b₁ ∧ κ₂ = c • κ₁)) {r x : ℝ}
    (h : (x * b₁ + b₂) ^ 2 = r * ∑ j, (x • κ₁ + κ₂) j ^ 2) :
    ∑ j, (x • κ₁ + κ₂) j ^ 2 ≠ 0 := by
  intro h0
  rw [h0, mul_zero] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at h0
  refine hk (-x) ⟨?_, funext fun j => ?_⟩
  · have := pow_eq_zero_iff (two_ne_zero) |>.mp h
    linarith
  · have := pow_eq_zero_iff (two_ne_zero) |>.mp (h0 j (Finset.mem_univ j))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith

/-- Counting: if the cones with parameters `R i` carry kernels of total dimension `4`, then the
eigen-pairs along `Λ n + k` span everything. -/
private lemma rest_span_of_cones (c : Coef) {b₁ b₂ : ℝ} {κ₁ κ₂ : Fin 3 → ℝ}
    (hn : ∑ j, κ₁ j ^ 2 < b₁ ^ 2)
    (hk : ∀ c : ℝ, ¬ (b₂ = c * b₁ ∧ κ₂ = c • κ₁))
    (hA : ∀ ψ, restMap c b₁ κ₁ ψ = 0 → ψ = 0)
    {m : ℕ} (R : Fin m → ℝ) (hR : Function.Injective R) (hR0 : ∀ i, 0 < R i) (hR1 : ∀ i, R i ≤ 1)
    (d : Fin m → ℕ) (hd : ∀ i b κ, b ^ 2 = R i * ∑ j, κ j ^ 2 → ∑ j, κ j ^ 2 ≠ 0 →
      d i ≤ finrank ℝ (LinearMap.ker (restMap c b κ))) (hs : 4 ≤ ∑ i, d i)
    (x : (ℝ × (Fin 3 → ℝ)) × (ℝ × (Fin 3 → ℝ))) :
    x ∈ Submodule.span ℝ {q : (ℝ × (Fin 3 → ℝ)) × (ℝ × (Fin 3 → ℝ)) | ∃ Λ : ℝ, ∃ ψ,
      restMap c (Λ * b₁ + b₂) (Λ • κ₁ + κ₂) ψ = 0 ∧ q = (ψ, Λ • ψ)} := by
  choose L hL hL' using fun i => exists_cone_roots hn hk (hR0 i) (hR1 i)
  have hinj : Function.Injective fun z : Fin 2 × Fin m => L z.2 z.1 := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ h
    simp only at h
    have h1 := hL' i s
    have h2 := hL' i' s'
    rw [← h] at h2
    have h3 := cone_ne_zero hk h1
    have h4 : i = i' := hR (mul_right_cancel₀ h3 (h1.symm.trans h2))
    subst h4
    rw [hL i h]
  have := pencil_span (restMap c b₁ κ₁)
    (restMap c (b₁ + b₂) (κ₁ + κ₂) - restMap c b₁ κ₁ - restMap c b₂ κ₂) (restMap c b₂ κ₂) hA
    (fun z : Fin 2 × Fin m => L z.2 z.1) hinj (fun z => d z.2) (fun z => by
      rw [← restMap_pencil]
      exact hd _ _ _ (hL' _ _) (cone_ne_zero hk (hL' _ _))) (by
      rw [finrank_V, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega) x
  refine Submodule.span_mono ?_ this
  rintro q ⟨z, ψ, h1, h2⟩
  exact ⟨L z.2 z.1, ψ, by rw [restMap_pencil]; exact h1, h2⟩

/-! ### The strict inequalities -/

lemma shearForm_pos {c : Coef} (hs : c.StrictIneq) {b y : ℝ} (hby : y ≤ b ^ 2)
    (hb : 0 < b ^ 2) : 0 < c.shearForm b y := by
  change 0 < c.ρ * c.τQ * b ^ 2 - c.η * y
  nlinarith [mul_le_mul_of_nonneg_left hby hs.η_pos.le, mul_pos (sub_pos.mpr hs.shear) hb]

lemma sound_pos {c : Coef} (hb' : c.Basic) (hs : c.StrictIneq) {b y : ℝ} (hy : 0 ≤ y)
    (hby : y ≤ b ^ 2) (hb : 0 < b ^ 2) : 0 < c.sound b y := by
  have hA : 0 < c.quadA := mul_pos (mul_pos hb'.ρ_pos hb'.τε_pos) hb'.τQ_pos
  have h1 : c.sound b y = c.quadA * (b ^ 2 - y) ^ 2 + (2 * c.quadA - c.quadB) * ((b ^ 2 - y) * y)
      + (c.quadA + c.quadD - c.quadB) * y ^ 2 := by
    simp only [Coef.sound, Algebra.algebraMap_self, RingHom.id_apply]; ring
  rw [h1]
  have h2 : 0 ≤ (2 * c.quadA - c.quadB) * ((b ^ 2 - y) * y) :=
    mul_nonneg (sub_nonneg.mpr hs.B_lt.le) (mul_nonneg (sub_nonneg.mpr hby) hy)
  have h3 : 0 < c.quadA + c.quadD - c.quadB := sub_pos.mpr hs.B_lt'
  rcases hy.eq_or_lt with h | h
  · subst h
    have : 0 < c.quadA * (b ^ 2 - 0) ^ 2 := mul_pos hA (by rw [sub_zero]; positivity)
    linarith [mul_nonneg h3.le (sq_nonneg (0:ℝ))]
  · have := mul_pos h3 (pow_pos h 2)
    have := mul_nonneg hA.le (sq_nonneg (b ^ 2 - y))
    linarith

/-- The two sound speeds squared are real, distinct and lie strictly between `0` and `1`. -/
lemma exists_sound_speeds {c : Coef} (hb' : c.Basic) (hs : c.StrictIneq) :
    ∃ r : Fin 2 → ℝ, Function.Injective r ∧ ∀ i, 0 < r i ∧ r i < 1 ∧
      c.quadA * r i ^ 2 - c.quadB * r i + c.quadD = 0 := by
  have hA : 0 < c.quadA := mul_pos (mul_pos hb'.ρ_pos hb'.τε_pos) hb'.τQ_pos
  have hneg : c.quadA * (c.quadB / (2 * c.quadA)) ^ 2
      + 2 * (-c.quadB / 2) * (c.quadB / (2 * c.quadA)) + c.quadD < 0 := by
    have : c.quadA * (c.quadB / (2 * c.quadA)) ^ 2
      + 2 * (-c.quadB / 2) * (c.quadB / (2 * c.quadA)) + c.quadD
      = (4 * c.quadA * c.quadD - c.quadB ^ 2) / (4 * c.quadA) := by field_simp; ring
    rw [this]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hs.disc) (by linarith)
  obtain ⟨r, hr, hr'⟩ := two_roots hA hneg
  refine ⟨r, hr, fun i => ?_⟩
  have h := hr' i
  have h0 : c.quadA * r i ^ 2 - c.quadB * r i + c.quadD = 0 := by linarith
  refine ⟨?_, ?_, h0⟩
  · by_contra hle
    push Not at hle
    nlinarith [mul_nonneg hA.le (sq_nonneg (r i)), mul_nonneg hs.B_nonneg (neg_nonneg.mpr hle),
      hs.D_pos]
  · by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hA.le (sq_nonneg (r i - 1)), hs.B_lt',
      mul_nonneg (sub_nonneg.mpr hs.B_lt.le) (sub_nonneg.mpr hge)]

/-- Spanning in the rest frame. -/
theorem rest_span {c : Coef} (hb' : c.Basic) (hs : c.StrictIneq) {b₁ b₂ : ℝ} {κ₁ κ₂ : Fin 3 → ℝ}
    (hn : ∑ j, κ₁ j ^ 2 < b₁ ^ 2)
    (hk : ∀ c : ℝ, ¬ (b₂ = c * b₁ ∧ κ₂ = c • κ₁))
    (x : (ℝ × (Fin 3 → ℝ)) × (ℝ × (Fin 3 → ℝ))) :
    x ∈ Submodule.span ℝ {q : (ℝ × (Fin 3 → ℝ)) × (ℝ × (Fin 3 → ℝ)) | ∃ Λ : ℝ, ∃ ψ,
      restMap c (Λ * b₁ + b₂) (Λ • κ₁ + κ₂) ψ = 0 ∧ q = (ψ, Λ • ψ)} := by
  have hy : 0 ≤ ∑ j, κ₁ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA : ∀ ψ, restMap c b₁ κ₁ ψ = 0 → ψ = 0 :=
    restMap_injective c b₁ κ₁ (shearForm_pos hs hn.le (hy.trans_lt hn)).ne'
      (sound_pos hb' hs hy hn.le (hy.trans_lt hn)).ne'
  have hρQ : 0 < c.ρ * c.τQ := mul_pos hb'.ρ_pos hb'.τQ_pos
  obtain ⟨r, hr, hr'⟩ := exists_sound_speeds hb' hs
  have hshear : ∀ (b : ℝ) (κ : Fin 3 → ℝ), b ^ 2 = c.η / (c.ρ * c.τQ) * ∑ j, κ j ^ 2 →
      c.shearForm b (∑ j, κ j ^ 2) = 0 := by
    intro b κ h
    change c.ρ * c.τQ * b ^ 2 - c.η * _ = 0
    have h' : c.ρ * c.τQ * (c.η / (c.ρ * c.τQ)) = c.η := by rw [mul_comm, div_mul_cancel₀ _ hρQ.ne']
    rw [h, ← mul_assoc, h', sub_self]
  have hsound : ∀ i (b : ℝ) (κ : Fin 3 → ℝ), b ^ 2 = r i * ∑ j, κ j ^ 2 →
      c.sound b (∑ j, κ j ^ 2) = 0 := by
    intro i b κ h
    have : c.sound b (∑ j, κ j ^ 2) = c.quadA * (b ^ 2) ^ 2 - c.quadB * b ^ 2 * (∑ j, κ j ^ 2)
        + c.quadD * (∑ j, κ j ^ 2) ^ 2 := by
      simp only [Coef.sound, Algebra.algebraMap_self, RingHom.id_apply]; ring
    rw [this, h]
    linear_combination (∑ j, κ j ^ 2) ^ 2 * (hr' i).2.2
  have hβ : ∀ i (b : ℝ) (κ : Fin 3 → ℝ), b ^ 2 = r i * ∑ j, κ j ^ 2 → ∑ j, κ j ^ 2 ≠ 0 →
      c.ρ * (c.τε + c.τQ) * b ≠ 0 := by
    intro i b κ h h0
    refine mul_ne_zero (mul_pos hb'.ρ_pos (add_pos hb'.τε_pos hb'.τQ_pos)).ne' ?_
    rintro rfl
    exact mul_ne_zero (hr' i).1.ne' h0 (by rw [← h]; norm_num)
  have h10 : 0 < c.η / (c.ρ * c.τQ) := div_pos hs.η_pos hρQ
  have h11 : c.η / (c.ρ * c.τQ) ≤ 1 := (div_le_one hρQ).mpr hs.shear.le
  by_cases hc : ∃ i, r i = c.η / (c.ρ * c.τQ)
  · obtain ⟨i, hi⟩ := hc
    refine rest_span_of_cones c hn hk hA r hr (fun i => (hr' i).1) (fun i => (hr' i).2.1.le)
      (fun j => if j = i then 3 else 1) ?_ ?_ x
    · intro j b κ h h0
      split_ifs with hj
      · subst hj
        exact three_le_finrank_ker c b κ (hshear b κ (hi ▸ h)) (hsound j b κ h) h0 (hβ j b κ h h0)
      · exact one_le_finrank_ker c b κ (hsound j b κ h) h0 (hβ j b κ h h0)
    · fin_cases i <;> simp [Fin.sum_univ_two]
  · push Not at hc
    refine rest_span_of_cones c hn hk hA (Fin.cons (c.η / (c.ρ * c.τQ)) r)
      (Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => hc i hi, hr⟩) ?_ ?_ (Fin.cons 2 fun _ => 1) ?_ ?_ x
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h10
      · simpa using (hr' i).1
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using h11
      · simpa using (hr' i).2.1.le
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro b κ h h0
        exact two_le_finrank_ker c b κ (hshear b κ (by simpa using h))
      · intro b κ h h0
        rw [Fin.cons_succ] at h ⊢
        exact one_le_finrank_ker c b κ (hsound i b κ h) h0 (hβ i b κ h h0)
    · simp [Fin.sum_univ_succ]

/-! ### Transfer to the chart -/

/-- `liftVec` as a linear map. -/
def liftLin (e : Matrix (Fin 4) (Fin 4) ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := liftVec e
  map_add' U V := by
    rw [liftVec, liftVec, liftVec, ← Matrix.mulVec_add]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' r U := by
    rw [liftVec, liftVec, RingHom.id_apply, ← Matrix.mulVec_smul]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

lemma frameT_line (e : Matrix (Fin 4) (Fin 4) ℝ) (Λ : ℝ) (n k : Cov) :
    frameT e (Λ • n + k) = Λ * frameT e n + frameT e k := by
  simp [frameT, Matrix.mulVec_add, Matrix.mulVec_smul]

lemma frameX_line (e : Matrix (Fin 4) (Fin 4) ℝ) (Λ : ℝ) (n k : Cov) :
    frameX e (Λ • n + k) = Λ • frameX e n + frameX e k := by
  funext j
  simp [frameX, Matrix.mulVec_add, Matrix.mulVec_smul]

lemma not_parallel_frame {G : Matrix (Fin 4) (Fin 4) ℝ} {u : Fin 4 → ℝ}
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame G u e) {n k : Cov}
    (hk : ∀ c : ℝ, k ≠ c • n) (c : ℝ) :
    ¬ (frameT e k = c * frameT e n ∧ frameX e k = c • frameX e n) := by
  rintro ⟨h0, h1⟩
  refine hk c (covector_ext he ?_ ?_)
  · rw [h0]; simp [frameT, Matrix.mulVec_smul]
  · rw [h1]; funext j; simp [frameX, Matrix.mulVec_smul]

lemma fluidSymbol_eq_zero_iff_restMap {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov)
    (ψ : ℝ × (Fin 3 → ℝ)) :
    fluidSymbol C φ p ξ (ψ.1, liftVec e ψ.2) = 0 ↔
      restMap (C.coef (φ.ε p)) (frameT e ξ) (frameX e ξ) ψ = 0 := by
  rw [fluidSymbol_eq_zero_iff h he, restMap_apply, Prod.ext_iff]
  rfl

lemma fluidSymbol_injective {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hs : (C.coef (φ.ε p)).StrictIneq) (n : Cov)
    (hn : cometric (φ.g p) n < 0) (ψ : FluidAmp) (hψ : ψ ∈ fluidTangent φ p)
    (h0 : fluidSymbol C φ p n ψ = 0) : ψ = 0 := by
  obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
  rw [cometric_eq he] at hn
  have hy : 0 ≤ ∑ j, frameX e n j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨E, U⟩ := ψ
  obtain ⟨W, rfl⟩ := (mem_fluidTangent_iff he E U).mp hψ
  have h1 := (fluidSymbol_eq_zero_iff_restMap h he n (E, W)).mp h0
  have h2 := restMap_injective _ _ _ (shearForm_pos hs (by linarith) (by linarith)).ne'
    (sound_pos hb hs hy (by linarith) (by linarith)).ne' _ h1
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h2
  exact Prod.ext rfl (map_zero (liftLin e))

/-- At a nonzero null covector the fluid symbol maps the tangent amplitudes onto `ℝ⁴`. -/
lemma fluidSymbol_surjective {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hs : (C.coef (φ.ε p)).StrictIneq)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov)
    (hξ : frameT e ξ ^ 2 = ∑ j, frameX e ξ j ^ 2) (hξ0 : ∑ j, frameX e ξ j ^ 2 ≠ 0)
    (F : Fin 4 → ℝ) : ∃ ψ ∈ fluidTangent φ p, fluidSymbol C φ p ξ ψ = F := by
  have hy : 0 ≤ ∑ j, frameX e ξ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hy' := lt_of_le_of_ne hy hξ0.symm
  have hinj : Function.Injective (restMap (C.coef (φ.ε p)) (frameT e ξ) (frameX e ξ)) :=
    (injective_iff_map_eq_zero _).mpr <| restMap_injective _ _ _
      (shearForm_pos hs hξ.ge (by linarith)).ne' (sound_pos hb hs hy hξ.ge (by linarith)).ne'
  obtain ⟨⟨E, W⟩, hψ⟩ := LinearMap.injective_iff_surjective.mp hinj
    ((e⁻¹ *ᵥ F) 0, fun j => (e⁻¹ *ᵥ F) j.succ)
  refine ⟨(E, liftVec e W), (mem_fluidTangent_iff he _ _).mpr ⟨W, rfl⟩, ?_⟩
  rw [fluidSymbol_frame h he]
  rw [restMap_apply, Prod.ext_iff] at hψ
  obtain ⟨h0, h1⟩ := hψ
  simp only at h0 h1
  rw [h0, h1]
  have h2 : (Fin.cons ((e⁻¹ *ᵥ F) 0) fun j => (e⁻¹ *ᵥ F) j.succ : Fin 4 → ℝ) = e⁻¹ *ᵥ F :=
    Fin.cons_self_tail _
  rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ he.unit, Matrix.one_mulVec]

/-- **Strong hyperbolicity on a fixed background**, in every timelike direction. -/
theorem fluid_stronglyHyperbolic {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hs : (C.coef (φ.ε p)).StrictIneq) (n : Cov)
    (hn : cometric (φ.g p) n < 0) :
    StronglyHyperbolic (fluidSymbol C φ p) (fluidTangent φ p) n := by
  refine ⟨fluidSymbol_injective h hb hs n hn, ?_⟩
  rintro k hk ⟨E₀, U₀⟩ h₀ ⟨E₁, U₁⟩ h₁
  obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
  rw [cometric_eq he] at hn
  obtain ⟨W₀, rfl⟩ := (mem_fluidTangent_iff he E₀ U₀).mp h₀
  obtain ⟨W₁, rfl⟩ := (mem_fluidTangent_iff he E₁ U₁).mp h₁
  have hspan := rest_span hb hs (by linarith) (not_parallel_frame he hk) ((E₀, W₀), (E₁, W₁))
  let J : (ℝ × (Fin 3 → ℝ)) →ₗ[ℝ] FluidAmp := LinearMap.prodMap LinearMap.id (liftLin e)
  have hm := Submodule.mem_map_of_mem (f := LinearMap.prodMap J J) hspan
  rw [Submodule.map_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨_, ⟨Λ, ψ, hψ, rfl⟩, rfl⟩
  refine ⟨Λ, J ψ, (mem_fluidTangent_iff he _ _).mpr ⟨ψ.2, rfl⟩, ?_, ?_⟩
  · rw [← frameT_line, ← frameX_line] at hψ
    exact (fluidSymbol_eq_zero_iff_restMap h he _ ψ).mpr hψ
  · rw [LinearMap.prodMap_apply, map_smul]

/-! ### Coupling to gravity -/

/-- Every symmetric metric amplitude extends to a kernel vector at a nonzero null covector. -/
lemma exists_metric_mode {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hs : (C.coef (φ.ε p)).StrictIneq)
    {e : Matrix (Fin 4) (Fin 4) ℝ} (he : AdaptedFrame (φ.g p) (φ.u p) e) (ξ : Cov)
    (hξ : frameT e ξ ^ 2 = ∑ j, frameX e ξ j ^ 2) (hξ0 : ∑ j, frameX e ξ j ^ 2 ≠ 0)
    (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : H.IsSymm) :
    ∃ ψ ∈ coupledTangent φ p, coupledSymbol C φ p ξ ψ = 0 ∧ ψ.2.2 = H := by
  obtain ⟨L, hL⟩ := fluidSymbolFull_linear h ξ
  set s : ℝ := ∑ a, ∑ b, H a b * φ.u p a * φ.u p b with hsdef
  obtain ⟨ψ, hψ, hψ'⟩ := fluidSymbol_surjective h hb hs he ξ hξ hξ0
    (-L (0, (1 / 2 * s) • φ.u p, H))
  have hψ0 : ∑ a, ∑ b, φ.g p a b * φ.u p a * ψ.2 b = 0 := hψ
  refine ⟨(ψ.1, ψ.2 + (1 / 2 * s) • φ.u p, H), ⟨hH, ?_⟩, ?_, rfl⟩
  · change 2 * (∑ a, ∑ b, φ.g p a b * φ.u p a * (ψ.2 + (1 / 2 * s) • φ.u p) b) + s = 0
    have h1 : ∑ a, ∑ b, φ.g p a b * φ.u p a * (ψ.2 + (1 / 2 * s) • φ.u p) b
        = ∑ a, ∑ b, φ.g p a b * φ.u p a * ψ.2 b
          + (1 / 2 * s) * ∑ a, ∑ b, φ.g p a b * φ.u p a * φ.u p b := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h1, hψ0, h.u_unit]; ring
  · refine Prod.ext ?_ ?_
    · change fluidSymbolFull C φ p ξ _ = 0
      have h2 : fluidSymbolFull C φ p ξ (ψ.1, ψ.2, 0) = -L (0, (1 / 2 * s) • φ.u p, H) := hψ'
      rw [hL] at h2 ⊢
      have h3 : ((ψ.1, ψ.2 + (1 / 2 * s) • φ.u p, H) : CoupledAmp)
          = (ψ.1, ψ.2, 0) + (0, (1 / 2 * s) • φ.u p, H) := by simp
      rw [h3, map_add, h2, neg_add_cancel]
    · change einsteinSymbol C φ p ξ _ = 0
      rw [einsteinSymbol_eq h ξ _ hH, cometric_eq he, hξ]
      simp

/-- Fluid amplitudes embedded in the coupled ones. -/
def fluidEmb : FluidAmp →ₗ[ℝ] CoupledAmp :=
  LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin 4 → ℝ) (Matrix (Fin 4) (Fin 4) ℝ))

lemma fluidEmb_apply (ψ : FluidAmp) : fluidEmb ψ = (ψ.1, ψ.2, 0) := rfl

lemma fluidEmb_mem {φ : Fields} {p : Pt} {ψ : FluidAmp} :
    fluidEmb ψ ∈ coupledTangent φ p ↔ ψ ∈ fluidTangent φ p := by
  change ((0 : Matrix (Fin 4) (Fin 4) ℝ).IsSymm ∧
    2 * (∑ a, ∑ b, φ.g p a b * φ.u p a * ψ.2 b)
      + ∑ a, ∑ b, (0 : Matrix (Fin 4) (Fin 4) ℝ) a b * φ.u p a * φ.u p b = 0) ↔
    ∑ a, ∑ b, φ.g p a b * φ.u p a * ψ.2 b = 0
  simp [Matrix.isSymm_zero]

lemma coupledSymbol_fluidEmb {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p) (ξ : Cov)
    (ψ : FluidAmp) : coupledSymbol C φ p ξ (fluidEmb ψ) = (fluidSymbol C φ p ξ ψ, 0) := by
  refine Prod.ext rfl ?_
  change einsteinSymbol C φ p ξ _ = 0
  rw [einsteinSymbol_eq h ξ _ (Matrix.isSymm_zero)]
  exact smul_zero _

lemma eq_fluidEmb {ψ : CoupledAmp} (h : ψ.2.2 = 0) : ψ = fluidEmb (ψ.1, ψ.2.1) := by
  rw [fluidEmb_apply, ← h]

/-- **Strong hyperbolicity coupled to Einstein's equations in harmonic gauge**. -/
theorem coupled_stronglyHyperbolic {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hs : (C.coef (φ.ε p)).StrictIneq) (n : Cov)
    (hn : cometric (φ.g p) n < 0) :
    StronglyHyperbolic (coupledSymbol C φ p) (coupledTangent φ p) n := by
  constructor
  · intro ψ hψ h0
    have h1 : einsteinSymbol C φ p n ψ = 0 := congrArg Prod.snd h0
    rw [einsteinSymbol_eq h n ψ hψ.1] at h1
    have h2 : ψ.2.2 = 0 := (smul_eq_zero.mp h1).resolve_left
      (mul_ne_zero (by norm_num) hn.ne)
    have h3 := eq_fluidEmb h2
    rw [h3] at hψ h0 ⊢
    rw [coupledSymbol_fluidEmb h] at h0
    rw [fluidSymbol_injective h hb hs n hn _ (fluidEmb_mem.mp hψ) (congrArg Prod.fst h0), map_zero]
  · intro k hk χ₀ h₀ χ₁ h₁
    obtain ⟨e, he⟩ := exists_adaptedFrame h.g_lorentz h.u_unit
    have hn' := hn
    rw [cometric_eq he] at hn'
    have hk' := not_parallel_frame he hk
    obtain ⟨Λ, hΛ, hroot⟩ := exists_cone_roots (by linarith) hk' one_pos le_rfl
    have hne : Λ 0 - Λ 1 ≠ 0 := sub_ne_zero.mpr fun h => by simpa using hΛ h
    have hmode : ∀ i, ∀ H : Matrix (Fin 4) (Fin 4) ℝ, H.IsSymm → ∃ ψ ∈ coupledTangent φ p,
        coupledSymbol C φ p (Λ i • n + k) ψ = 0 ∧ ψ.2.2 = H := by
      intro i H hH
      refine exists_metric_mode h hb hs he _ ?_ ?_ H hH
      · rw [frameT_line, frameX_line, hroot i, one_mul]
      · rw [frameX_line]; exact cone_ne_zero hk' (hroot i)
    obtain ⟨ψ, hψ, hψS, hψH⟩ := hmode 0 ((Λ 0 - Λ 1)⁻¹ • (χ₁.2.2 - Λ 1 • χ₀.2.2))
      ((h₁.1.sub (h₀.1.smul _)).smul _)
    obtain ⟨ψ', hψ', hψS', hψH'⟩ := hmode 1 ((Λ 0 - Λ 1)⁻¹ • (Λ 0 • χ₀.2.2 - χ₁.2.2))
      (((h₀.1.smul _).sub h₁.1).smul _)
    set N := Submodule.span ℝ {q : CoupledAmp × CoupledAmp | ∃ Λ : ℝ, ∃ ψ ∈ coupledTangent φ p,
      coupledSymbol C φ p (Λ • n + k) ψ = 0 ∧ q = (ψ, Λ • ψ)} with hN
    have hq : (ψ, Λ 0 • ψ) ∈ N := Submodule.subset_span ⟨_, ψ, hψ, hψS, rfl⟩
    have hq' : (ψ', Λ 1 • ψ') ∈ N := Submodule.subset_span ⟨_, ψ', hψ', hψS', rfl⟩
    have e0 : (χ₀ - ψ - ψ').2.2 = 0 := by
      change χ₀.2.2 - ψ.2.2 - ψ'.2.2 = 0
      rw [hψH, hψH']
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      field_simp; ring
    have e1 : (χ₁ - Λ 0 • ψ - Λ 1 • ψ').2.2 = 0 := by
      change χ₁.2.2 - Λ 0 • ψ.2.2 - Λ 1 • ψ'.2.2 = 0
      rw [hψH, hψH']
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      field_simp; ring
    have m0 : χ₀ - ψ - ψ' ∈ coupledTangent φ p := sub_mem (sub_mem h₀ hψ) hψ'
    have m1 : χ₁ - Λ 0 • ψ - Λ 1 • ψ' ∈ coupledTangent φ p :=
      sub_mem (sub_mem h₁ (Submodule.smul_mem _ _ hψ)) (Submodule.smul_mem _ _ hψ')
    have f0 := eq_fluidEmb e0
    have f1 := eq_fluidEmb e1
    rw [f0] at m0
    rw [f1] at m1
    have hfl := (fluid_stronglyHyperbolic h hb hs n hn).2 k hk _ (fluidEmb_mem.mp m0) _
      (fluidEmb_mem.mp m1)
    have hm := Submodule.mem_map_of_mem (f := LinearMap.prodMap fluidEmb fluidEmb) hfl
    rw [Submodule.map_span, LinearMap.prodMap_apply, ← f0, ← f1] at hm
    have hm' : (χ₀ - ψ - ψ', χ₁ - Λ 0 • ψ - Λ 1 • ψ') ∈ N := by
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨_, ⟨μ, θ, hθ, hθS, rfl⟩, rfl⟩
      refine ⟨μ, fluidEmb θ, fluidEmb_mem.mpr hθ, ?_, ?_⟩
      · rw [coupledSymbol_fluidEmb h, hθS]; rfl
      · rw [LinearMap.prodMap_apply, map_smul]
    have : (χ₀, χ₁) = (χ₀ - ψ - ψ', χ₁ - Λ 0 • ψ - Λ 1 • ψ') + (ψ, Λ 0 • ψ) + (ψ', Λ 1 • ψ') := by
      refine Prod.ext ?_ ?_
      · change χ₀ = χ₀ - ψ - ψ' + ψ + ψ'; abel
      · change χ₁ = χ₁ - Λ 0 • ψ - Λ 1 • ψ' + Λ 0 • ψ + Λ 1 • ψ'; abel
    rw [this]
    exact add_mem (add_mem hm' hq) hq'

end BDNK
