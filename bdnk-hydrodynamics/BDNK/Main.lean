import BDNK.Causality
import BDNK.Strong
import BDNK.Linearize
import BDNK.Stability
import BDNK.WellPosed

/-!
# Bemfica–Disconzi–Noronha: main statements

* `bdnk_causality` – nonlinear causality, on a fixed background and coupled to Einstein.
* `bdnk_characteristic_hypersurface` – characteristic hypersurfaces are never spacelike.
* `bdnk_causality_of_BDN2019` – the same from the literal inequalities of the 2019 paper.
* `bdnk_stronglyHyperbolic` – strong hyperbolicity, the algebraic hypothesis of local
  well-posedness in Sobolev spaces.
* `bdnk_linear_wellPosed` – the Cauchy problem *linearized about a constant state at rest* is
  well-posed in `H^{s+1} × H^s` for every `s` (Fourier side).
* `bdnk_mode_equation` – the mode equations used there are the linearized field equations.
* `bdnk_linear_stability` – mode stability of constant states in every inertial frame.
* `bdnk_nonvacuous` – all the inequalities hold together for an explicit fluid.

NOT proved: local well-posedness of the full *nonlinear* equations (in Gevrey or Sobolev classes,
with or without Einstein's equations), propagation of the harmonic gauge, and the
domain-of-dependence property of nonlinear solutions.
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix

/-- **Part (a), nonlinear causality.**  At any point of any sufficiently regular state (no symmetry
or smallness assumption, and the state need not even solve the equations), the explicit inequalities
hold if and only if the BDNK system is causal, both on a fixed background and coupled to Einstein's
equations in harmonic gauge. -/
theorem bdnk_causality {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) :
    (Causal (φ.g p) (fluidSymbol C φ p) (fluidTangent φ p) ↔ (C.coef (φ.ε p)).CausalIneq) ∧
    (Causal (φ.g p) (coupledSymbol C φ p) (coupledTangent φ p) ↔ (C.coef (φ.ε p)).CausalIneq) :=
  ⟨fluid_causal_iff h hb, coupled_causal_iff h hb⟩

/-- **Part (a), hypersurface form.**  If the level set of `Φ` through `p` is characteristic for the
fluid equations or for the coupled system, its conormal `dΦ` is not timelike: the hypersurface is
timelike or null at `p`, never spacelike. -/
theorem bdnk_characteristic_hypersurface {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hc : (C.coef (φ.ε p)).CausalIneq) (Φ : Pt → ℝ)
    (hΦ : IsCharacteristic (fluidSymbol C φ p) (fluidTangent φ p) (fun i => pd i Φ p) ∨
      IsCharacteristic (coupledSymbol C φ p) (coupledTangent φ p) (fun i => pd i Φ p)) :
    0 ≤ cometric (φ.g p) (fun i => pd i Φ p) := by
  rcases hΦ with hΦ | hΦ
  · exact ((fluid_causal_iff h hb).2 hc).2 _ hΦ
  · exact ((coupled_causal_iff h hb).2 hc).2 _ hΦ

/-- **Part (a) from the 2019 inequalities.**  If the coefficients at a point satisfy inequalities
(6), (7a)–(7c) of the 2019 paper, with that paper's relation `β_ε = c_s² τ_Q`, `0 < c_s² < 1` and
`ζ ≥ 0`, the system is causal there, with and without Einstein's equations. -/
theorem bdnk_causality_of_BDN2019 {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (c : Coef) (hc : c = C.coef (φ.ε p)) (hb : c.Basic) (hζ : 0 ≤ c.ζ) (h0 : 0 < c.c2)
    (h1 : c.c2 < 1) (hβ : c.βε = c.c2 * c.τQ)
    (h19 : BDN2019 (c.ρ * c.τQ) (c.ρ * c.τε) (c.ρ * c.τε) (c.ρ * c.τP) (c.ρ * c.τP - c.ζ)
      c.η c.c2) :
    Causal (φ.g p) (fluidSymbol C φ p) (fluidTangent φ p) ∧
    Causal (φ.g p) (coupledSymbol C φ p) (coupledTangent φ p) := by
  subst hc
  have := causalIneq_of_BDN2019 _ hb hζ h0 h1 hβ h19
  exact ⟨(fluid_causal_iff h hb).2 this, (coupled_causal_iff h hb).2 this⟩

/-- **Part (b), the hyperbolicity statement behind it.** -/
theorem bdnk_stronglyHyperbolic {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hb : (C.coef (φ.ε p)).Basic) (hs : (C.coef (φ.ε p)).StrictIneq) (n : Cov)
    (hn : cometric (φ.g p) n < 0) :
    StronglyHyperbolic (fluidSymbol C φ p) (fluidTangent φ p) n ∧
    StronglyHyperbolic (coupledSymbol C φ p) (coupledTangent φ p) n :=
  ⟨fluid_stronglyHyperbolic h hb hs n hn, coupled_stronglyHyperbolic h hb hs n hn⟩

/-- **Part (b), linearized version.**  See `linear_cauchy_wellPosed`. -/
theorem bdnk_linear_wellPosed {C : Fluid} {ε₀ : ℝ} (hb : (C.coef ε₀).Basic)
    (hs : (C.coef ε₀).StrictIneq) :
    ∃ M ν : ℝ, 0 ≤ M ∧ 0 ≤ ν ∧ ∀ (s : ℝ) (D : (Fin 3 → ℝ) → ModeData), Measurable D →
      sobolevSq s D < ⊤ →
      ∃ Ψ : ℝ → (Fin 3 → ℝ) → ModeData,
        Ψ 0 = D ∧ (∀ k, SolvesMode (C.coef ε₀) k fun t => Ψ t k) ∧ (∀ t, Measurable (Ψ t)) ∧
        (∀ t, 0 ≤ t →
          sobolevSq s (Ψ t) ≤ ENNReal.ofReal (M * Real.exp (ν * t)) * sobolevSq s D) ∧
        (∀ t, 0 ≤ t → sobolevSq s (Ψ t) < ⊤) ∧
        ∀ Ψ' : ℝ → (Fin 3 → ℝ) → ModeData, Ψ' 0 = D →
          (∀ k, SolvesMode (C.coef ε₀) k fun t => Ψ' t k) → ∀ t, 0 ≤ t → Ψ' t = Ψ t :=
  linear_cauchy_wellPosed hb hs

alias bdnk_mode_equation := fourier_linearized_iff

theorem frame_completeness {u : Fin 4 → ℝ} {e : Matrix (Fin 4) (Fin 4) ℝ}
    (he : AdaptedFrame mink u e) (n a : Fin 4) :
    -(u n * u a) + ∑ j : Fin 3, e n j.succ * e a j.succ = mink n a := by
  have hmm : mink * mink = 1 := by
    unfold mink; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; fin_cases i <;> simp
  have h1 : (mink * eᵀ * mink) * e = 1 := by
    have := he.orth
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc eᵀ, this, hmm]
  have h2 : e * (mink * eᵀ * mink) = 1 := mul_eq_one_comm.mp h1
  have h3 : e * mink * eᵀ = mink := by
    calc e * mink * eᵀ = e * (mink * eᵀ * mink) * mink := by
          simp only [Matrix.mul_assoc, hmm, Matrix.mul_one]
      _ = mink := by rw [h2, Matrix.one_mul]
  have h4 := congrFun (congrFun h3 n) a
  have hd : ∀ j : Fin 3, (![-1, 1, 1, 1] : Fin 4 → ℝ) j.succ = 1 := by
    intro j; fin_cases j <;> rfl
  rw [← h4, Matrix.mul_apply, Fin.sum_univ_succ (n := 3)]
  simp only [mink, Matrix.mul_diagonal, Matrix.transpose_apply, hd, ← he.time]
  simp

theorem frame_left_inverse {u : Fin 4 → ℝ} {e : Matrix (Fin 4) (Fin 4) ℝ}
    (he : AdaptedFrame mink u e) : ∃ d : Matrix (Fin 4) (Fin 4) ℝ, d * e = 1 :=
  ⟨e⁻¹, Matrix.nonsing_inv_mul e he.unit⟩

/-- **Part (c), linear stability of constant states.**  Let `(ε₀, u₀)` be a constant state in
Minkowski space with `u₀` any future-directed unit timelike vector.  Under the causality
inequalities and the further inequalities `StableIneq`, every plane-wave solution
`(E, U) exp(Γ t + i k·x)`, `k` real, of the linearized equations has `Re Γ ≤ 0`, and decays
(`Re Γ < 0`) when `k ≠ 0`.  Since `u₀` is arbitrary this is stability in every inertial frame. -/
theorem bdnk_linear_stability {C : Fluid} {ε₀ : ℝ} {u₀ : Fin 4 → ℝ}
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀)
    (hu : ∑ a, ∑ b, mink a b * u₀ a * u₀ b = -1) (hfut : 0 < u₀ 0)
    (hb : (C.coef ε₀).Basic) (hc : (C.coef ε₀).CausalIneq) (hs : (C.coef ε₀).StableIneq)
    (Γ : ℂ) (k : Fin 3 → ℝ) (E : ℂ) (U : Fin 4 → ℂ) (hne : E ≠ 0 ∨ U ≠ 0)
    (hsol : IsModeSolution C ε₀ u₀ Γ k E U) :
    Γ.re ≤ 0 ∧ (k ≠ 0 → Γ.re < 0) := by
  obtain ⟨hcon, heq⟩ := (isModeSolution_iff hP hη hζ hτε hτP hτQ hβ hu Γ k E U _ rfl _ rfl _ _ _ _
    rfl rfl rfl rfl).1 hsol
  obtain ⟨e, he⟩ := exists_adaptedFrame (G := mink) ⟨1, by simp, by simp⟩ hu
  have hcomp := frame_completeness he
  have hcompC : ∀ n a, -((u₀ n : ℂ) * u₀ a) + ∑ j : Fin 3, (e n j.succ : ℂ) * e a j.succ
      = (mink n a : ℂ) := by
    intro n a; rw [← hcomp n a]; push_cast; ring
  obtain ⟨d, hd⟩ := frame_left_inverse he
  set θ := modeCov Γ k with hθ
  set c := C.coef ε₀ with hcdef
  -- frame components
  set κ : Fin 3 → ℂ := fun j => ∑ a, (e a j.succ : ℂ) * θ a with hκ
  set Ul : Fin 4 → ℂ := fun a => ∑ b, (mink a b : ℂ) * U b with hUl
  set W : Fin 3 → ℂ := fun j => ∑ a, (e a j.succ : ℂ) * Ul a with hW
  have hUlow : ∑ a, (u₀ a : ℂ) * Ul a = 0 := by
    rw [← hcon]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hUl]; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    push_cast; ring
  have hmm : ∀ n, ∑ a, (mink n a : ℂ) * Ul a = U n := by
    intro n
    fin_cases n <;> simp [hUl, mink, Fin.sum_univ_four, Matrix.diagonal]
  have hv : ∀ n, ∑ a, ((mink n a + u₀ n * u₀ a : ℝ) : ℂ) * θ a
      = ∑ j : Fin 3, (e n j.succ : ℂ) * κ j := by
    intro n
    simp only [hκ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    rw [← hcompC n a]
    have : ∑ j : Fin 3, (e n j.succ : ℂ) * ((e a j.succ : ℂ) * θ a)
        = (∑ j : Fin 3, (e n j.succ : ℂ) * e a j.succ) * θ a := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have hU : ∀ n, U n = ∑ j : Fin 3, (e n j.succ : ℂ) * W j := by
    intro n
    rw [← hmm n]
    have h1 : ∀ a, (mink n a : ℂ) * Ul a = -(u₀ n : ℂ) * ((u₀ a : ℂ) * Ul a)
        + ∑ j : Fin 3, (e n j.succ : ℂ) * ((e a j.succ : ℂ) * Ul a) := by
      intro a
      rw [← hcompC n a, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hUlow, mul_zero, zero_add]
    rw [Finset.sum_comm]
    simp only [hW, Finset.mul_sum]
  have hy : ∑ a, θ a * (∑ j : Fin 3, (e a j.succ : ℂ) * κ j) = ∑ j, κ j ^ 2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : κ j ^ 2 = (∑ a, (e a j.succ : ℂ) * θ a) * κ j := by rw [sq]
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hw : ∑ a, θ a * U a = ∑ j, κ j * W j := by
    simp only [hU, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : κ j * W j = (∑ a, (e a j.succ : ℂ) * θ a) * W j := rfl
    rw [this, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [hv, hy, hw] at heq
  set b : ℂ := ∑ a, (u₀ a : ℂ) * θ a with hbdef
  have hu0 : ∀ n, (u₀ n : ℂ) = e n 0 := fun n => by rw [he.time]
  -- the equations in frame components
  set Z : Fin 4 → ℂ := Fin.cons
    (c.restT b κ E W + b * E + c.ρ * ∑ j, κ j * W j)
    (fun i => c.restX b κ E W i + c.c2 * E * κ i + c.ρ * b * W i) with hZ
  have hZ0 : ∀ n, ∑ i, (e n i : ℂ) * Z i = 0 := by
    intro n
    rw [← heq n, Fin.sum_univ_succ]
    simp only [hZ, Fin.cons_zero, Fin.cons_succ, hU n, hu0 n, Coef.restT, Coef.restX,
      Complex.coe_algebraMap, Fin.sum_univ_three]
    ring
  have hZz : ∀ i, Z i = 0 := by
    intro i
    have h1 : ∑ n, (d i n : ℂ) * ∑ j, (e n j : ℂ) * Z j = Z i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ n, (d i n : ℂ) * ((e n j : ℂ) * Z j)
          = ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j : ℂ) * Z j := by
        intro j
        rw [← hd, Matrix.mul_apply]; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ => by ring
      simp only [this]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Matrix.one_apply_ne (Ne.symm hj)]
      · simp
    rw [← h1]; simp [hZ0]
  -- the observer and the wave covector in the rest frame
  set kk : Fin 4 → ℝ := Fin.cons 0 k with hkk
  set q₀ : ℝ := ∑ a, u₀ a * kk a with hq0
  set q : Fin 3 → ℝ := fun j => ∑ a, e a j.succ * kk a with hqdef
  have hθk : ∀ a, θ a = Γ * (if a = 0 then 1 else 0) + Complex.I * (kk a : ℂ) := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [hθ, modeCov, hkk]
    · simp [hθ, modeCov, hkk, Fin.succ_ne_zero]
  have key := rest_mode_stable c hb hc hs (u₀ 0) (fun j => e 0 j.succ)
    (by
      have := hcomp 0 0
      have h00 : mink 0 0 = -1 := by simp [mink]
      rw [h00] at this
      simp only [pow_two]; linarith)
    hfut q₀ q
    (by
      have h0 : ∀ a, mink 0 a * kk a = 0 := by
        intro a; refine Fin.cases ?_ (fun j => ?_) a
        · simp [hkk]
        · simp [mink, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]
      have h1 : ∑ a, mink 0 a * kk a = 0 := by simp [h0]
      have h2 : ∀ a, mink 0 a * kk a = -(u₀ 0) * (u₀ a * kk a)
          + ∑ j : Fin 3, e 0 j.succ * (e a j.succ * kk a) := by
        intro a
        rw [← hcomp 0 a, add_mul, Finset.sum_mul]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      rw [Finset.sum_comm] at h1
      simp only [← Finset.mul_sum] at h1
      linarith)
    Γ E W
    (by
      rcases hne with h | h
      · exact Or.inl h
      · right; intro hW0; apply h; funext n; rw [hU n]; simp [hW0])
    b κ
    (by
      simp only [hbdef, hθk, hq0]
      simp [Fin.sum_univ_four]; ring)
    (by
      funext j
      simp only [hκ, hθk, hqdef]
      simp [Fin.sum_univ_four]; ring)
    (by simpa [hZ] using hZz 0)
    (fun i => by simpa [hZ] using hZz i.succ)
  refine ⟨key.1, fun hk => key.2 ?_⟩
  by_contra hcontra
  push Not at hcontra
  obtain ⟨h1, h2⟩ := hcontra
  apply hk
  have h3 : ∀ n, ∑ a, mink n a * kk a = 0 := by
    intro n
    have h4 : ∀ a, mink n a * kk a = -(u₀ n) * (u₀ a * kk a)
        + ∑ j : Fin 3, e n j.succ * (e a j.succ * kk a) := by
      intro a
      rw [← hcomp n a, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ => by ring
    simp only [h4, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have h5 : ∀ j : Fin 3, ∑ a, e a j.succ * kk a = 0 := fun j => congrFun h2 j
    rw [← hq0, h1]; simp [h5]
  funext j
  have hd : (![-1, 1, 1, 1] : Fin 4 → ℝ) j.succ = 1 := by fin_cases j <;> rfl
  have h6 := h3 j.succ
  rw [Finset.sum_eq_single j.succ (fun a _ ha => by
    rw [mink, Matrix.diagonal_apply_ne _ (Ne.symm ha), zero_mul]) (by simp)] at h6
  rw [mink, Matrix.diagonal_apply_eq, hd, one_mul, hkk, Fin.cons_succ] at h6
  exact h6

/-- Constant states in Minkowski space solve the fluid equations. -/
theorem constant_state_solves (C : Fluid) (ε₀ : ℝ) (u₀ : Fin 4 → ℝ) (n : Fin 4) (x : Pt) :
    Fields.divStress ⟨fun _ => mink, fun _ => ε₀, fun _ => u₀⟩ C n x = 0 := by
  have hpd : ∀ (i : Fin 4) (a : ℝ) (y : Pt), pd i (fun _ => a) y = 0 := by
    intro i a y; simp [pd]
  have hchr : ∀ l a b (y : Pt), christoffel (fun _ => mink) l a b y = 0 := by
    intro l a b y; simp [christoffel, hpd]
  have hstress : ∀ m, ∃ a : ℝ, Fields.stress ⟨fun _ => mink, fun _ => ε₀, fun _ => u₀⟩ C m n
      = fun _ => a := by
    intro m
    refine ⟨Fields.stress ⟨fun _ => mink, fun _ => ε₀, fun _ => u₀⟩ C m n 0, ?_⟩
    funext y
    simp [Fields.stress, Fields.corrA, Fields.corrPi, Fields.corrQ, Fields.shear, Fields.dotEps,
      Fields.expansion, Fields.accel, Fields.covU, Fields.covULow, Fields.projUp, Fields.projLow,
      Fields.uLow, hpd, hchr]
  unfold Fields.divStress
  have : ∀ m, pd m (Fields.stress ⟨fun _ => mink, fun _ => ε₀, fun _ => u₀⟩ C m n) x = 0 := by
    intro m; obtain ⟨a, ha⟩ := hstress m; rw [ha, hpd]
  simp [this, hchr]

/-! ### An explicit fluid -/

/-- `P = ε/3`, `η = 1`, `ζ = 0`, `τ_ε = τ_Q = 8`, `τ_P = 2`, `β_ε = c_s² τ_Q = 8/3`. -/
def exampleFluid : Fluid where
  P := fun e => e / 3
  η := fun _ => 1
  ζ := fun _ => 0
  τε := fun _ => 8
  τP := fun _ => 2
  τQ := fun _ => 8
  βε := fun _ => 8 / 3

/-- The fluid at rest in Minkowski space with `ε = 3/4`, so `ε + P = 1`. -/
def exampleState : Fields where
  g := fun _ => mink
  ε := fun _ => 3 / 4
  u := fun _ => ![1, 0, 0, 0]

theorem mink_lorentzian : Lorentzian mink := ⟨1, by simp, by simp⟩

theorem exampleState_regular (p : Pt) : RegularAt exampleFluid exampleState p where
  g_smooth := fun _ _ => contDiffAt_const
  ε_smooth := contDiffAt_const
  u_smooth := fun _ => contDiffAt_const
  g_symm := fun _ => by simp [exampleState, mink, Matrix.IsSymm]
  g_lorentz := mink_lorentzian
  u_unit := by
    simp [exampleState, mink, Fin.sum_univ_four, Matrix.diagonal]
  P_diff := by simp only [exampleFluid]; fun_prop
  η_diff := by simp only [exampleFluid]; fun_prop
  ζ_diff := by simp only [exampleFluid]; fun_prop
  τε_diff := by simp only [exampleFluid]; fun_prop
  τP_diff := by simp only [exampleFluid]; fun_prop
  τQ_diff := by simp only [exampleFluid]; fun_prop
  βε_diff := by simp only [exampleFluid]; fun_prop

theorem exampleCoef : exampleFluid.coef (3 / 4) = ⟨1, 1 / 3, 1, 0, 8, 2, 8, 8 / 3⟩ := by
  have : deriv (fun e : ℝ => e / 3) (3 / 4) = 1 / 3 := by
    simp [deriv_div_const]
  simp only [Fluid.coef, exampleFluid, this]
  norm_num

/-- The regularity conditions and the inequalities `Basic`, `CausalIneq`, `StrictIneq` and `StableIneq` hold together
for an explicit fluid and state. -/
theorem bdnk_nonvacuous (p : Pt) :
    RegularAt exampleFluid exampleState p ∧
    (exampleFluid.coef (exampleState.ε p)).Basic ∧
    (exampleFluid.coef (exampleState.ε p)).CausalIneq ∧
    (exampleFluid.coef (exampleState.ε p)).StrictIneq ∧
    (exampleFluid.coef (exampleState.ε p)).StableIneq := by
  have h : exampleState.ε p = 3 / 4 := rfl
  rw [h, exampleCoef]
  refine ⟨exampleState_regular p, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  norm_num [Coef.quadA, Coef.quadB, Coef.quadD, Coef.visc]

end BDNK
