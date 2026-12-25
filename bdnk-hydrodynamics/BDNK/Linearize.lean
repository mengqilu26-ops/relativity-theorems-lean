import BDNK.Rest

/-!
# Linearization about constant states in Minkowski space
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix Topology
open Filter

/-- `F_s = c + s f + o(s)` at `x₀`, together with its first coordinate derivatives. -/
structure HasLin (x₀ : Pt) (F : ℝ → Pt → ℝ) (c : ℝ) (f : Pt → ℝ) : Prop where
  zero : ∀ y, F 0 y = c
  val : HasDerivAt (fun s => F s x₀) (f x₀) 0
  diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (F s) x₀
  dpd : ∀ i, HasDerivAt (fun s => pd i (F s) x₀) (pd i f x₀) 0
  fdiff : DifferentiableAt ℝ f x₀

theorem pd_const (i : Fin 4) (c : ℝ) (x : Pt) : pd i (fun _ => c) x = 0 := by
  simp [pd]

theorem pd_add (i : Fin 4) {f g : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  unfold pd; rw [fderiv_fun_add hf hg]; rfl

theorem pd_mul (i : Fin 4) {f g : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = f x * pd i g x + pd i f x * g x := by
  unfold pd; rw [fderiv_fun_mul hf hg]; simp [mul_comm]

theorem pd_const_mul (i : Fin 4) (c : ℝ) {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => c * f y) x = c * pd i f x := by
  rw [pd_mul i (differentiableAt_const c) hf, pd_const]; ring

theorem hasDerivAt_mul_of_zero {g h : ℝ → ℝ} {d : ℝ} (hg : ContinuousAt g 0) (h0 : h 0 = 0)
    (hh : HasDerivAt h d 0) : HasDerivAt (fun s => g s * h s) (g 0 * d) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hh ⊢
  have := (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).mul hh
  refine this.congr fun s => ?_
  simp only [slope_def_field, h0]
  ring

namespace HasLin

variable {x₀ : Pt} {F G : ℝ → Pt → ℝ} {c d : ℝ} {f g : Pt → ℝ}

theorem congr (h : HasLin x₀ F c f) {F' : ℝ → Pt → ℝ} {c' : ℝ} {f' : Pt → ℝ}
    (hF : ∀ s y, F' s y = F s y) (hc : c' = c) (hf : ∀ y, f' y = f y) : HasLin x₀ F' c' f' := by
  have h1 : F' = F := by funext s y; exact hF s y
  have h2 : f' = f := funext hf
  subst h1 h2 hc
  exact h

theorem pd_zero (h : HasLin x₀ F c f) (i : Fin 4) : pd i (F 0) x₀ = 0 := by
  have : F 0 = fun _ => c := funext h.zero
  rw [this, pd_const]

theorem const (c : ℝ) : HasLin x₀ (fun _ _ => c) c (fun _ => 0) where
  zero _ := rfl
  val := hasDerivAt_const _ _
  diff := Eventually.of_forall fun _ => differentiableAt_const _
  dpd i := by simpa only [pd_const] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  fdiff := differentiableAt_const _

theorem add (hF : HasLin x₀ F c f) (hG : HasLin x₀ G d g) :
    HasLin x₀ (fun s y => F s y + G s y) (c + d) (fun y => f y + g y) where
  zero y := by rw [hF.zero, hG.zero]
  val := hF.val.add hG.val
  diff := by filter_upwards [hF.diff, hG.diff] with s h1 h2 using h1.add h2
  dpd i := by
    rw [pd_add i hF.fdiff hG.fdiff]
    refine ((hF.dpd i).add (hG.dpd i)).congr_of_eventuallyEq ?_
    filter_upwards [hF.diff, hG.diff] with s h1 h2 using pd_add i h1 h2
  fdiff := hF.fdiff.add hG.fdiff

theorem mul (hF : HasLin x₀ F c f) (hG : HasLin x₀ G d g) :
    HasLin x₀ (fun s y => F s y * G s y) (c * d) (fun y => c * g y + f y * d) where
  zero y := by rw [hF.zero, hG.zero]
  val := by
    have := hF.val.mul hG.val
    rw [hF.zero, hG.zero] at this
    convert this using 1; ring
  diff := by filter_upwards [hF.diff, hG.diff] with s h1 h2 using h1.mul h2
  dpd i := by
    have e : pd i (fun y => c * g y + f y * d) x₀ =
        f x₀ * pd i (G 0) x₀ + F 0 x₀ * pd i g x₀ + (pd i f x₀ * G 0 x₀ + pd i (F 0) x₀ * g x₀) := by
      rw [hF.pd_zero, hG.pd_zero, hF.zero, hG.zero,
        pd_add i (hG.fdiff.const_mul c) (hF.fdiff.mul_const d), pd_const_mul i c hG.fdiff,
        pd_mul i hF.fdiff (differentiableAt_const d), pd_const]
      ring
    rw [e]
    refine ((hF.val.mul (hG.dpd i)).add ((hF.dpd i).mul hG.val)).congr_of_eventuallyEq ?_
    filter_upwards [hF.diff, hG.diff] with s h1 h2 using pd_mul i h1 h2
  fdiff := (hG.fdiff.const_mul c).add (hF.fdiff.mul_const d)

theorem mul_zero (hF : HasLin x₀ F c f) (hG : HasLin x₀ G 0 g) :
    HasLin x₀ (fun s y => F s y * G s y) 0 (fun y => c * g y) :=
  (hF.mul hG).congr (fun _ _ => rfl) (by ring) (fun _ => by ring)

theorem const_mul (a : ℝ) (hG : HasLin x₀ G d g) :
    HasLin x₀ (fun s y => a * G s y) (a * d) (fun y => a * g y) :=
  ((const a).mul hG).congr (fun _ _ => rfl) rfl (fun _ => by ring)

theorem neg (hG : HasLin x₀ G d g) : HasLin x₀ (fun s y => -G s y) (-d) (fun y => -g y) :=
  (hG.const_mul (-1)).congr (fun _ _ => by ring) (by ring) (fun _ => by ring)

theorem sub (hF : HasLin x₀ F c f) (hG : HasLin x₀ G d g) :
    HasLin x₀ (fun s y => F s y - G s y) (c - d) (fun y => f y - g y) :=
  (hF.add hG.neg).congr (fun _ _ => by ring) (by ring) (fun _ => by ring)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → Pt → ℝ} {c : ι → ℝ} {f : ι → Pt → ℝ}
    (h : ∀ i, HasLin x₀ (F i) (c i) (f i)) :
    HasLin x₀ (fun t y => ∑ i ∈ s, F i t y) (∑ i ∈ s, c i) (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (x₀ := x₀) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem sum_zero {ι : Type*} (s : Finset ι) {F : ι → ℝ → Pt → ℝ} {f : ι → Pt → ℝ}
    (h : ∀ i, HasLin x₀ (F i) 0 (f i)) :
    HasLin x₀ (fun t y => ∑ i ∈ s, F i t y) 0 (fun y => ∑ i ∈ s, f i y) :=
  (sum s h).congr (fun _ _ => rfl) (by simp) (fun _ => rfl)

theorem comp {H : ℝ → ℝ} (hF : HasLin x₀ F c f) (hH : ContDiffAt ℝ 1 H c) :
    HasLin x₀ (fun s y => H (F s y)) (H c) (fun y => deriv H c * f y) := by
  have hcont : Tendsto (fun s => F s x₀) (𝓝 0) (𝓝 c) := by
    have := hF.val.continuousAt.tendsto
    rwa [hF.zero] at this
  have hev : ∀ᶠ z in 𝓝 c, DifferentiableAt ℝ H z := by
    filter_upwards [hH.eventually (by simp)] with z hz using hz.differentiableAt (by simp)
  have hev' := hcont.eventually hev
  have hd : ContinuousAt (deriv H) c := by
    have h2 : ContinuousAt (fderiv ℝ H) c :=
      (hH.fderiv_right (m := 0) (by simp)).continuousAt
    have : deriv H = fun z => fderiv ℝ H z 1 := by funext z; simp
    rw [this]
    exact h2.clm_apply continuousAt_const
  have hpd : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ),
      pd i (fun y => H (F s y)) x₀ = deriv H (F s x₀) * pd i (F s) x₀ := by
    intro i
    filter_upwards [hF.diff, hev'] with s h1 h2
    unfold pd
    have := (h2.hasDerivAt.comp_hasFDerivAt x₀ h1.hasFDerivAt).fderiv
    simp only [Function.comp_def] at this
    rw [this]; simp
  refine ⟨fun y => by rw [hF.zero], ?_, ?_, fun i => ?_, hF.fdiff.const_mul _⟩
  · have h1 : HasDerivAt H (deriv H c) (F 0 x₀) := by
      rw [hF.zero]; exact (hH.differentiableAt (by simp)).hasDerivAt
    exact h1.comp 0 hF.val
  · filter_upwards [hF.diff, hev'] with s h1 h2 using h2.comp x₀ h1
  · rw [pd_const_mul i _ hF.fdiff]
    have hg : ContinuousAt (fun s => deriv H (F s x₀)) 0 := by
      have : Tendsto (deriv H) (𝓝 c) (𝓝 (deriv H (F 0 x₀))) := by rw [hF.zero]; exact hd
      exact this.comp hcont
    have := hasDerivAt_mul_of_zero hg (hF.pd_zero i) (hF.dpd i)
    simp only [hF.zero] at this
    exact this.congr_of_eventuallyEq (hpd i)

/-- The basic family `c + s f`. -/
theorem line (c : ℝ) (hf : DifferentiableAt ℝ f x₀) :
    HasLin x₀ (fun s y => c + s * f y) c f where
  zero y := by ring
  val := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f x₀)).const_add c
  diff := Eventually.of_forall fun s => (hf.const_mul s).const_add c
  dpd i := by
    have : ∀ s : ℝ, pd i (fun y => c + s * f y) x₀ = s * pd i f x₀ := by
      intro s
      rw [pd_add i (differentiableAt_const c) (hf.const_mul s), pd_const, pd_const_mul i s hf,
        zero_add]
    simp only [this]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (pd i f x₀)
  fdiff := hf

/-- First derivatives of the basic family. -/
theorem pdLine (c : ℝ) (a : Fin 4) (hf : Differentiable ℝ f) (hf' : DifferentiableAt ℝ (pd a f) x₀) :
    HasLin x₀ (fun s y => pd a (fun z => c + s * f z) y) 0 (pd a f) := by
  refine (line 0 hf').congr (fun s y => ?_) rfl (fun _ => rfl)
  rw [pd_add a (differentiableAt_const c) ((hf y).const_mul s), pd_const, pd_const_mul a s (hf y)]

end HasLin

theorem pd_differentiable {f : Pt → ℝ} (hf : ContDiff ℝ 2 f) (a : Fin 4) :
    Differentiable ℝ (pd a f) := by
  have h : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 := h.differentiable (by simp)
  exact fun x => (h2 x).clm_apply (differentiableAt_const _)

theorem mink_inv : mink⁻¹ = mink := by
  apply Matrix.inv_eq_right_inv
  unfold mink
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

theorem christoffel_const (G : Matrix (Fin 4) (Fin 4) ℝ) (l a b : Fin 4) (x : Pt) :
    christoffel (fun _ => G) l a b x = 0 := by
  simp [christoffel, pd_const]

section LinOp

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Background projector `Δ₀^{mn}`. -/
def Dup (u : Fin 4 → ℝ) (m n : Fin 4) : ℝ := mink m n + u m * u n

/-- Background projector with lowered indices. -/
def Dlow (u : Fin 4 → ℝ) (a b : Fin 4) : ℝ :=
  mink a b + (∑ k, mink a k * u k) * ∑ k, mink b k * u k

/-- Linearized shear, as a function of the derivatives `dV a m = ∂_a v^m`. -/
def linShear (u : Fin 4 → ℝ) (dV : Fin 4 → Fin 4 → M) (m n : Fin 4) : M :=
  (1 / 2 : ℝ) • ∑ a, ∑ b, (Dup u m a * Dup u n b) •
    ((∑ k, mink b k • dV a k) + (∑ k, mink a k • dV b k) - (2 / 3 * Dlow u a b) • ∑ l, dV l l)

/-- Linearized `𝒬`. -/
def linQ (c : Coef) (u : Fin 4 → ℝ) (dE : Fin 4 → M) (dV : Fin 4 → Fin 4 → M) (m : Fin 4) : M :=
  (c.τQ * c.ρ) • (∑ a, u a • dV a m) + c.βε • ∑ n, Dup u m n • dE n

/-- Linearized `u^a ∇_a ε + (ε + P) ∇_a u^a`. -/
def linS (c : Coef) (u : Fin 4 → ℝ) (dE : Fin 4 → M) (dV : Fin 4 → Fin 4 → M) : M :=
  (∑ a, u a • dE a) + c.ρ • ∑ a, dV a a

/-- The first variation of the stress tensor, linear in the jet `(e, ∂e, v, ∂v)`. -/
def linT (c : Coef) (u : Fin 4 → ℝ) (E : M) (dE : Fin 4 → M) (V : Fin 4 → M)
    (dV : Fin 4 → Fin 4 → M) (m n : Fin 4) : M :=
  (u m * u n) • (E + c.τε • linS c u dE dV) + c.ρ • (u n • V m + u m • V n)
    + Dup u m n • (c.c2 • E - c.ζ • (∑ a, dV a a) + c.τP • linS c u dE dV)
    - (2 * c.η) • linShear u dV m n
    + u m • linQ c u dE dV n + u n • linQ c u dE dV m

theorem map_linT {N : Type*} [AddCommGroup N] [Module ℝ N] (L : M →ₗ[ℝ] N)
    (c : Coef) (u : Fin 4 → ℝ) (E : M) (dE : Fin 4 → M) (V : Fin 4 → M)
    (dV : Fin 4 → Fin 4 → M) (m n : Fin 4) :
    L (linT c u E dE V dV m n) =
      linT c u (L E) (fun a => L (dE a)) (fun a => L (V a)) (fun a b => L (dV a b)) m n := by
  simp only [linT, linS, linQ, linShear, map_add, map_sub, map_smul, map_sum]

end LinOp

section Variation

variable {C : Fluid} {ε₀ : ℝ} {u₀ : Fin 4 → ℝ} {e : Pt → ℝ} {v : Pt → Fin 4 → ℝ}

theorem line_covU (a m : Fin 4) (s : ℝ) (y : Pt) :
    (linePerturb ε₀ u₀ e v s).covU a m y = pd a (fun z => u₀ m + s * v z m) y := by
  simp only [Fields.covU, linePerturb, christoffel_const, zero_mul, Finset.sum_const_zero, add_zero]

theorem line_divStress (C : Fluid) (n : Fin 4) (s : ℝ) (y : Pt) :
    (linePerturb ε₀ u₀ e v s).divStress C n y =
      ∑ m, pd m ((linePerturb ε₀ u₀ e v s).stress C m n) y := by
  have : ∀ l a b x, christoffel (linePerturb ε₀ u₀ e v s).g l a b x = 0 :=
    fun l a b x => christoffel_const mink l a b x
  simp only [Fields.divStress, this, zero_mul, Finset.sum_const_zero, add_zero]

variable (he : ContDiff ℝ 2 e) (hv : ∀ a, ContDiff ℝ 2 (fun x => v x a)) (x₀ : Pt)
include hv

theorem hasLin_shear (m n : Fin 4) :
    HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).shear m n y) 0
      (fun y => linShear u₀ (fun a b => pd a (fun z => v z b) y) m n) := by
  have hU : ∀ a, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).u y a) (u₀ a) (fun y => v y a) :=
    fun a => HasLin.line _ ((hv a).differentiable (by norm_num) x₀)
  have hdU : ∀ a b, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).covU a b y) 0
      (pd a (fun z => v z b)) := fun a b => by
    simp only [line_covU]
    exact HasLin.pdLine _ a ((hv b).differentiable (by norm_num)) (pd_differentiable (hv b) a x₀)
  have hlow : ∀ a b, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).covULow a b y) 0 _ := fun a b =>
    HasLin.sum_zero Finset.univ fun k => (HasLin.const (mink b k)).mul_zero (hdU a k)
  have hexp : HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).expansion y) 0 _ :=
    HasLin.sum_zero Finset.univ fun a => hdU a a
  have hD : ∀ a b, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).projUp a b y) (Dup u₀ a b) _ :=
    fun a b => ((HasLin.const (mink a b)).add ((hU a).mul (hU b))).congr
      (fun s y => by simp only [Fields.projUp]; rw [show (linePerturb ε₀ u₀ e v s).g y = mink from rfl, mink_inv])
      rfl (fun _ => rfl)
  have hul : ∀ a, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).uLow a y)
      (∑ k, mink a k * u₀ k) _ :=
    fun a => HasLin.sum Finset.univ fun k => (HasLin.const (mink a k)).mul (hU k)
  have hDl : ∀ a b, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).projLow a b y) (Dlow u₀ a b) _ :=
    fun a b => (HasLin.const (mink a b)).add ((hul a).mul (hul b))
  have h := (HasLin.const (x₀ := x₀) (1 / 2)).mul_zero
    (HasLin.sum_zero Finset.univ fun a => HasLin.sum_zero Finset.univ fun b =>
      ((hD m a).mul (hD n b)).mul_zero
        ((((hlow a b).add (hlow b a)).sub
          (((HasLin.const (2 / 3)).mul (hDl a b)).mul_zero hexp)).congr (fun _ _ => rfl)
          (c' := 0) (by ring) (fun _ => rfl)))
  exact h.congr (fun _ _ => rfl) rfl (fun _ => rfl)

include he
theorem hasLin_stress
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀) (m n : Fin 4) :
    HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).stress C m n y)
      (ε₀ * u₀ m * u₀ n + C.P ε₀ * Dup u₀ m n)
      (fun y => linT (C.coef ε₀) u₀ (e y) (fun a => pd a e y) (v y)
        (fun a b => pd a (fun z => v z b) y) m n) := by
  have hE : HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).ε y) ε₀ e :=
    HasLin.line _ (he.differentiable (by norm_num) x₀)
  have hdE : ∀ a, HasLin x₀ (fun s y => pd a (linePerturb ε₀ u₀ e v s).ε y) 0 (pd a e) := fun a =>
    HasLin.pdLine _ a (he.differentiable (by norm_num)) (pd_differentiable he a x₀)
  have hU : ∀ a, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).u y a) (u₀ a) (fun y => v y a) :=
    fun a => HasLin.line _ ((hv a).differentiable (by norm_num) x₀)
  have hdU : ∀ a b, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).covU a b y) 0
      (pd a (fun z => v z b)) := fun a b => by
    simp only [line_covU]
    exact HasLin.pdLine _ a ((hv b).differentiable (by norm_num)) (pd_differentiable (hv b) a x₀)
  have hexp : HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).expansion y) 0 _ :=
    HasLin.sum_zero Finset.univ fun a => hdU a a
  have hD : ∀ a b, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).projUp a b y) (Dup u₀ a b) _ :=
    fun a b => ((HasLin.const (mink a b)).add ((hU a).mul (hU b))).congr
      (fun s y => by simp only [Fields.projUp]; rw [show (linePerturb ε₀ u₀ e v s).g y = mink from rfl, mink_inv])
      rfl (fun _ => rfl)
  have hdot : HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).dotEps y) 0 _ :=
    HasLin.sum_zero Finset.univ fun a => (hU a).mul_zero (hdE a)
  have hacc : ∀ m, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).accel m y) 0 _ :=
    fun m => HasLin.sum_zero Finset.univ fun a => (hU a).mul_zero (hdU a m)
  have hρ := hE.add (hE.comp hP)
  have hS := (hdot.add (hρ.mul_zero hexp)).congr (fun _ _ => rfl) (c' := 0) (by ring) (fun _ => rfl)
  have hA : HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).corrA C y) 0 _ :=
    (hE.comp hτε).mul_zero hS
  have hPi : HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).corrPi C y) 0 _ :=
    (((hE.comp hζ).neg.mul_zero hexp).add ((hE.comp hτP).mul_zero hS)).congr
      (fun _ _ => rfl) (by ring) (fun _ => rfl)
  have hQ : ∀ m, HasLin x₀ (fun s y => (linePerturb ε₀ u₀ e v s).corrQ C m y) 0 _ := fun m =>
    ((((hE.comp hτQ).mul hρ).mul_zero (hacc m)).add ((hE.comp hβ).mul_zero
      (HasLin.sum_zero Finset.univ fun n => (hD m n).mul_zero (hdE n)))).congr
      (fun _ _ => rfl) (by ring) (fun _ => rfl)
  have h := ((((((hE.add hA).mul (hU m)).mul (hU n)).add
    (((hE.comp hP).add hPi).mul (hD m n))).sub
    (((HasLin.const 2).mul (hE.comp hη)).mul_zero (hasLin_shear (ε₀ := ε₀) (u₀ := u₀) (e := e) hv x₀ m n))).add
    ((hU m).mul_zero (hQ n))).add ((hU n).mul_zero (hQ m))
  refine h.congr (fun _ _ => rfl) (by ring) (fun y => ?_)
  simp only [linT, linS, linQ, Fluid.coef, smul_eq_mul]
  ring

theorem hasDerivAt_divStress
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀) (n : Fin 4) :
    HasDerivAt (fun s => (linePerturb ε₀ u₀ e v s).divStress C n x₀)
      (∑ m, pd m (fun y => linT (C.coef ε₀) u₀ (e y) (fun a => pd a e y) (v y)
        (fun a b => pd a (fun z => v z b) y) m n) x₀) 0 := by
  simp only [line_divStress]
  exact HasDerivAt.fun_sum fun m _ => (hasLin_stress he hv x₀ hP hη hζ hτε hτP hτQ hβ m n).dpd m

end Variation

/-! ### The algebra of the symbol of a plane wave -/

theorem mink_mul_self_sum (n : Fin 4) (X : Fin 4 → ℂ) :
    ∑ b, ((mink n b : ℝ) : ℂ) * ∑ k, ((mink b k : ℝ) : ℂ) * X k = X n := by
  fin_cases n <;> simp [mink, Matrix.diagonal, Fin.sum_univ_four]

theorem dup_lower {u : Fin 4 → ℝ} {U : Fin 4 → ℂ}
    (hU : ∑ a, ∑ b, ((mink a b * u a : ℝ) : ℂ) * U b = 0) (n : Fin 4) :
    ∑ b, ((Dup u n b : ℝ) : ℂ) * ∑ k, ((mink b k : ℝ) : ℂ) * U k = U n := by
  have h1 : ∀ b, ((Dup u n b : ℝ) : ℂ) * ∑ k, ((mink b k : ℝ) : ℂ) * U k =
      ((mink n b : ℝ) : ℂ) * ∑ k, ((mink b k : ℝ) : ℂ) * U k
        + (u n : ℂ) * ∑ k, ((mink b k * u b : ℝ) : ℂ) * U k := by
    intro b
    have h2 : ∑ k, ((mink b k * u b : ℝ) : ℂ) * U k =
        (u b : ℂ) * ∑ k, ((mink b k : ℝ) : ℂ) * U k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [h2, Dup]; push_cast; ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hU, mink_mul_self_sum, mul_zero,
    add_zero]

theorem dup_symm (u : Fin 4 → ℝ) (m n : Fin 4) : Dup u m n = Dup u n m := by
  have : mink m n = mink n m := by
    have h : minkᵀ = mink := Matrix.diagonal_transpose _
    rw [← Matrix.transpose_apply mink, h]
  rw [Dup, Dup, this, mul_comm (u m)]

theorem unit_expand {u : Fin 4 → ℝ} (hu : ∑ a, ∑ b, mink a b * u a * u b = -1) :
    -u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = -1 := by
  rw [← hu]
  simp [mink, Matrix.diagonal, Fin.sum_univ_four]
  ring

theorem dup_dlow {u : Fin 4 → ℝ} (hu : ∑ a, ∑ b, mink a b * u a * u b = -1) (n a : Fin 4) :
    ∑ b, Dup u n b * Dlow u a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) n a
      + u n * ∑ k, mink a k * u k := by
  have h := unit_expand hu
  have hlow : ∀ b, ∑ k, mink b k * u k = (![-1, 1, 1, 1] : Fin 4 → ℝ) b * u b := by
    intro b
    fin_cases b <;> simp [mink, Matrix.diagonal]
  have h1 : ∑ b, u b * ((![-1, 1, 1, 1] : Fin 4 → ℝ) b * u b) = -1 := by
    simp only [Fin.sum_univ_four, Matrix.cons_val]; linear_combination h
  have h2 : ∑ b, mink n b * mink a b = (1 : Matrix (Fin 4) (Fin 4) ℝ) n a := by
    fin_cases n <;> fin_cases a <;> simp [mink, Matrix.diagonal]
  have h3 : ∑ b, mink n b * ((![-1, 1, 1, 1] : Fin 4 → ℝ) b * u b) = u n := by
    fin_cases n <;> simp [mink, Matrix.diagonal]
  have h4 : ∑ b, u b * mink a b = (![-1, 1, 1, 1] : Fin 4 → ℝ) a * u a := by
    rw [← hlow]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [Dup, Dlow, hlow]
  have h5 : ∀ b, (mink n b + u n * u b) * (mink a b + (![-1, 1, 1, 1] : Fin 4 → ℝ) a * u a *
      ((![-1, 1, 1, 1] : Fin 4 → ℝ) b * u b)) = mink n b * mink a b
      + (![-1, 1, 1, 1] : Fin 4 → ℝ) a * u a * (mink n b * ((![-1, 1, 1, 1] : Fin 4 → ℝ) b * u b))
      + u n * (u b * mink a b)
      + u n * ((![-1, 1, 1, 1] : Fin 4 → ℝ) a * u a) *
        (u b * ((![-1, 1, 1, 1] : Fin 4 → ℝ) b * u b)) := fun b => by ring
  simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3, h4]
  ring

theorem dup_low {u : Fin 4 → ℝ} (hu : ∑ a, ∑ b, mink a b * u a * u b = -1) (m : Fin 4) :
    ∑ a, Dup u m a * ∑ k, mink a k * u k = 0 := by
  have h := unit_expand hu
  fin_cases m <;>
    simp [Dup, mink, Matrix.diagonal, Fin.sum_univ_four] 
  · linear_combination u 0 * h
  · linear_combination u 1 * h
  · linear_combination u 2 * h
  · linear_combination u 3 * h

theorem dup_dup_dlow {u : Fin 4 → ℝ} (hu : ∑ a, ∑ b, mink a b * u a * u b = -1) (m n : Fin 4) :
    ∑ a, ∑ b, Dup u m a * Dup u n b * Dlow u a b = Dup u m n := by
  have h1 : ∀ a, ∑ b, Dup u m a * Dup u n b * Dlow u a b =
      Dup u m a * (1 : Matrix (Fin 4) (Fin 4) ℝ) n a
        + u n * (Dup u m a * ∑ k, mink a k * u k) := by
    intro a
    simp only [mul_assoc, ← Finset.mul_sum, dup_dlow hu]
    ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, dup_low hu, mul_zero, add_zero]
  simp [Matrix.one_apply]

theorem shear_split (P Q θ X : Fin 4 → ℂ) (D : Fin 4 → Fin 4 → ℂ) (W : ℂ) :
    ∑ a, ∑ b, (P a * Q b) * (θ a * X b + θ b * X a - (2 / 3 * D a b) * W) =
      (∑ a, P a * θ a) * (∑ b, Q b * X b) + (∑ a, P a * X a) * (∑ b, Q b * θ b)
        - 2 / 3 * W * ∑ a, ∑ b, P a * Q b * D a b := by
  simp only [Fin.sum_univ_four]
  ring

theorem linShear_mode {u : Fin 4 → ℝ} (hu : ∑ a, ∑ b, mink a b * u a * u b = -1)
    {U : Fin 4 → ℂ} (hU : ∑ a, ∑ b, ((mink a b * u a : ℝ) : ℂ) * U b = 0) (θ : Fin 4 → ℂ)
    (m n : Fin 4) :
    linShear u (fun a b => θ a * U b) m n =
      1 / 2 * ((∑ a, (Dup u m a : ℂ) * θ a) * U n + (∑ a, (Dup u n a : ℂ) * θ a) * U m
        - 2 / 3 * (Dup u m n : ℂ) * ∑ a, θ a * U a) := by
  have hl : ∀ a b, (∑ k, mink b k • (θ a * U k)) = θ a * ∑ k, ((mink b k : ℝ) : ℂ) * U k := by
    intro a b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.real_smul]; ring
  have hD : ∑ a, ∑ b, (Dup u m a : ℂ) * (Dup u n b : ℂ) * (Dlow u a b : ℂ) = (Dup u m n : ℂ) := by
    rw [← dup_dup_dlow hu m n]; push_cast; rfl
  have hs := shear_split (fun a => (Dup u m a : ℂ)) (fun a => (Dup u n a : ℂ)) θ
    (fun b => ∑ k, ((mink b k : ℝ) : ℂ) * U k) (fun a b => (Dlow u a b : ℂ)) (∑ a, θ a * U a)
  simp only [hD, dup_lower hU] at hs
  simp only [linShear, hl]
  simp only [Complex.real_smul]
  push_cast
  rw [hs]
  ring

/-- Contraction of the linearized stress of a plane wave with its covector. -/
theorem linT_mode {u : Fin 4 → ℝ} (hu : ∑ a, ∑ b, mink a b * u a * u b = -1)
    {U : Fin 4 → ℂ} (hU : ∑ a, ∑ b, ((mink a b * u a : ℝ) : ℂ) * U b = 0) (c : Coef)
    (E : ℂ) (θ : Fin 4 → ℂ) (b y w : ℂ) (v : Fin 4 → ℂ)
    (hb : ∑ a, (u a : ℂ) * θ a = b) (hv : ∀ n, ∑ a, (Dup u n a : ℂ) * θ a = v n)
    (hy : ∑ a, θ a * v a = y) (hw : ∑ a, θ a * U a = w) (n : Fin 4) :
    ∑ m, θ m * linT c u E (fun a => θ a * E) U (fun a b => θ a * U b) m n =
      (((c.τε : ℂ) * b ^ 2 + c.βε * y) * E + c.ρ * (c.τε + c.τQ) * b * w
              + b * E + c.ρ * w) * u n
          + ((((c.τP : ℂ) + c.βε) * b + c.c2) * E + (c.ρ * c.τP - c.ζ - c.η / 3) * w) * v n
          + ((c.ρ : ℂ) * c.τQ * b ^ 2 - c.η * y + c.ρ * b) * U n := by
  have hS : linS c u (fun a => θ a * E) (fun a b => θ a * U b) = b * E + c.ρ * w := by
    simp only [linS, Complex.real_smul, ← mul_assoc, ← Finset.sum_mul, hb, hw]
  have hQ : ∀ m, linQ c u (fun a => θ a * E) (fun a b => θ a * U b) m
      = c.τQ * c.ρ * (b * U m) + c.βε * (v m * E) := by
    intro m
    simp only [linQ, Complex.real_smul, ← mul_assoc, ← Finset.sum_mul, hb, hv]
    push_cast; ring
  have hv' : ∑ m, θ m * (Dup u m n : ℂ) = v n := by
    rw [← hv n]
    exact Finset.sum_congr rfl fun m _ => by rw [dup_symm]; ring
  have hb' : ∑ m, θ m * (u m : ℂ) = b := by
    rw [← hb]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have key : ∀ m, θ m * linT c u E (fun a => θ a * E) U (fun a b => θ a * U b) m n =
      (θ m * (u m : ℂ)) * (u n * (E + c.τε * (b * E + c.ρ * w)) + c.ρ * U n
          + (c.τQ * c.ρ * (b * U n) + c.βε * (v n * E)))
        + (θ m * U m) * (c.ρ * u n - c.η * v n + u n * (c.τQ * c.ρ * b))
        + (θ m * (Dup u m n : ℂ)) * (c.c2 * E - c.ζ * w + c.τP * (b * E + c.ρ * w)
          + 2 / 3 * c.η * w)
        + (θ m * v m) * (- c.η * U n + u n * (c.βε * E)) := by
    intro m
    simp only [linT, hS, hQ, linShear_mode hu hU, hv, hw]
    simp only [Complex.real_smul]
    push_cast
    ring
  simp only [key, Finset.sum_add_distrib, ← Finset.sum_mul, hv', hb', hw, hy]
  ring

/-! ### Plane waves -/

/-- The complex covector `(Γ, i k)` of the mode `exp(Γ t + i k·x)`. -/
def modeCov (Γ : ℂ) (k : Fin 3 → ℝ) : Fin 4 → ℂ :=
  Fin.cons Γ (fun j => Complex.I * (k j : ℂ))

/-- The phase `Γ t + i k·x` as a linear map. -/
def phase (θ : Fin 4 → ℂ) : Pt →L[ℝ] ℂ :=
  ∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).smulRight (θ a)

theorem phase_single (θ : Fin 4 → ℂ) (a : Fin 4) : phase θ (Pi.single a 1) = θ a := by
  simp [phase, Pi.single_apply]

theorem mode_eq (Γ : ℂ) (k : Fin 3 → ℝ) (x : Pt) :
    mode Γ k x = Complex.exp (phase (modeCov Γ k) x) := by
  have h : phase (modeCov Γ k) x = ∑ a, (x a : ℂ) * modeCov Γ k a := by
    simp [phase]
  have h0 : modeCov Γ k 0 = Γ := rfl
  have hs : ∀ j : Fin 3, modeCov Γ k j.succ = Complex.I * (k j : ℂ) := fun _ => rfl
  rw [h, Fin.sum_univ_succ (fun a => (x a : ℂ) * modeCov Γ k a), mode, Finset.mul_sum]
  simp only [h0, hs]
  congr 2
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem mode_ne_zero (Γ : ℂ) (k : Fin 3 → ℝ) (x : Pt) : mode Γ k x ≠ 0 := Complex.exp_ne_zero _

theorem contDiff_mode (L : ℂ →L[ℝ] ℝ) (z Γ : ℂ) (k : Fin 3 → ℝ) :
    ContDiff ℝ 2 (fun x => L (z * mode Γ k x)) := by
  simp only [mode_eq]
  exact L.contDiff.comp (contDiff_const.mul (phase _).contDiff.cexp)

theorem pd_mode (L : ℂ →L[ℝ] ℝ) (z Γ : ℂ) (k : Fin 3 → ℝ) (a : Fin 4) (x : Pt) :
    pd a (fun x => L (z * mode Γ k x)) x = L (modeCov Γ k a * z * mode Γ k x) := by
  simp only [mode_eq]
  have h1 := ((phase (modeCov Γ k)).hasFDerivAt (x := x)).cexp.const_mul z
  have h2 := (L.hasFDerivAt.comp x h1).fderiv
  simp only [Function.comp_def] at h2
  unfold pd
  rw [h2]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, phase_single,
    smul_eq_mul]
  congr 1
  ring

theorem linT_mode_real (L : ℂ →L[ℝ] ℝ) (c : Coef) (u : Fin 4 → ℝ) (Γ : ℂ) (k : Fin 3 → ℝ)
    (E : ℂ) (U : Fin 4 → ℂ) (m n : Fin 4) (y : Pt) :
    linT c u (L (E * mode Γ k y)) (fun a => pd a (fun x => L (E * mode Γ k x)) y)
        (fun a => L (U a * mode Γ k y)) (fun a b => pd a (fun x => L (U b * mode Γ k x)) y) m n =
      L (linT c u E (fun a => modeCov Γ k a * E) U (fun a b => modeCov Γ k a * U b) m n
        * mode Γ k y) := by
  have := map_linT ((L : ℂ →ₗ[ℝ] ℝ).comp (LinearMap.mulRight ℝ (mode Γ k y))) c u E
    (fun a => modeCov Γ k a * E) U (fun a b => modeCov Γ k a * U b) m n
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ContinuousLinearMap.coe_coe] at this
  simp only [pd_mode, this]

/-- The first variation of the fluid equations along a (real or imaginary part of a) plane wave. -/
theorem hasDerivAt_mode {C : Fluid} {ε₀ : ℝ} {u₀ : Fin 4 → ℝ}
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀) (L : ℂ →L[ℝ] ℝ) (Γ : ℂ) (k : Fin 3 → ℝ) (E : ℂ) (U : Fin 4 → ℂ)
    (x : Pt) (n : Fin 4) :
    HasDerivAt (fun s => (linePerturb ε₀ u₀ (fun x => L (E * mode Γ k x))
        (fun x a => L (U a * mode Γ k x)) s).divStress C n x)
      (L ((∑ m, modeCov Γ k m * linT (C.coef ε₀) u₀ E (fun a => modeCov Γ k a * E) U
        (fun a b => modeCov Γ k a * U b) m n) * mode Γ k x)) 0 := by
  have h := hasDerivAt_divStress (u₀ := u₀) (contDiff_mode L E Γ k)
    (v := fun x a => L (U a * mode Γ k x))
    (fun a => contDiff_mode L (U a) Γ k) x hP hη hζ hτε hτP hτQ hβ n
  simp only [linT_mode_real] at h
  simp only [pd_mode] at h
  rwa [Finset.sum_mul, map_sum]

theorem isLinearizedSolution_mode {C : Fluid} {ε₀ : ℝ} {u₀ : Fin 4 → ℝ}
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀) (L : ℂ →L[ℝ] ℝ) (Γ : ℂ) (k : Fin 3 → ℝ) (E : ℂ)
    (U : Fin 4 → ℂ) :
    IsLinearizedSolution C ε₀ u₀ (fun x => L (E * mode Γ k x)) (fun x a => L (U a * mode Γ k x)) ↔
      (∀ x, L ((∑ a, ∑ b, ((mink a b * u₀ a : ℝ) : ℂ) * U b) * mode Γ k x) = 0) ∧
      ∀ x n, L ((∑ m, modeCov Γ k m * linT (C.coef ε₀) u₀ E (fun a => modeCov Γ k a * E) U
        (fun a b => modeCov Γ k a * U b) m n) * mode Γ k x) = 0 := by
  unfold IsLinearizedSolution
  refine and_congr (forall_congr' fun x => ?_) (forall_congr' fun x => forall_congr' fun n => ?_)
  · have : ∑ a, ∑ b, mink a b * u₀ a * L (U b * mode Γ k x) =
        L ((∑ a, ∑ b, ((mink a b * u₀ a : ℝ) : ℂ) * U b) * mode Γ k x) := by
      simp only [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [mul_assoc (_ : ℂ), ← Complex.real_smul, map_smul, smul_eq_mul]
    rw [this]
  · have h := hasDerivAt_mode (u₀ := u₀) hP hη hζ hτε hτP hτQ hβ L Γ k E U x n
    exact ⟨fun h0 => h.unique h0, fun h0 => by rw [h0] at h; exact h⟩

theorem forall_re_im_mode_iff (z Γ : ℂ) (k : Fin 3 → ℝ) :
    ((∀ x, Complex.reCLM (z * mode Γ k x) = 0) ∧ (∀ x, Complex.imCLM (z * mode Γ k x) = 0)) ↔
      z = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have : z * mode Γ k 0 = 0 := Complex.ext (h1 0) (h2 0)
    exact (mul_eq_zero.mp this).resolve_right (mode_ne_zero Γ k 0)
  · rintro rfl
    simp

/-- The linearized equations for a plane wave are the algebraic equations obtained from the full
(not only principal) symbol.  `b = u₀^a θ_a`, `v^n = Δ₀^{na} θ_a`, `y = θ_a v^a`, `w = θ_a U^a`,
with `θ = (Γ, i k)`. -/
theorem isModeSolution_iff {C : Fluid} {ε₀ : ℝ} {u₀ : Fin 4 → ℝ}
    (hP : ContDiffAt ℝ 1 C.P ε₀) (hη : ContDiffAt ℝ 1 C.η ε₀) (hζ : ContDiffAt ℝ 1 C.ζ ε₀)
    (hτε : ContDiffAt ℝ 1 C.τε ε₀) (hτP : ContDiffAt ℝ 1 C.τP ε₀) (hτQ : ContDiffAt ℝ 1 C.τQ ε₀)
    (hβ : ContDiffAt ℝ 1 C.βε ε₀)
    (hu : ∑ a, ∑ b, mink a b * u₀ a * u₀ b = -1)
    (Γ : ℂ) (k : Fin 3 → ℝ) (E : ℂ) (U : Fin 4 → ℂ)
    (c : Coef) (hc : c = C.coef ε₀) (θ : Fin 4 → ℂ) (hθ : θ = modeCov Γ k)
    (b y w : ℂ) (v : Fin 4 → ℂ)
    (hb : b = ∑ a, (u₀ a : ℂ) * θ a)
    (hv : v = fun n => ∑ a, ((mink n a + u₀ n * u₀ a : ℝ) : ℂ) * θ a)
    (hy : y = ∑ a, θ a * v a) (hw : w = ∑ a, θ a * U a) :
    IsModeSolution C ε₀ u₀ Γ k E U ↔
      (∑ a, ∑ b, ((mink a b * u₀ a : ℝ) : ℂ) * U b = 0) ∧
      ∀ n, (((c.τε : ℂ) * b ^ 2 + c.βε * y) * E + c.ρ * (c.τε + c.τQ) * b * w
              + b * E + c.ρ * w) * u₀ n
          + ((((c.τP : ℂ) + c.βε) * b + c.c2) * E + (c.ρ * c.τP - c.ζ - c.η / 3) * w) * v n
          + ((c.ρ : ℂ) * c.τQ * b ^ 2 - c.η * y + c.ρ * b) * U n = 0 := by
  have hre := isLinearizedSolution_mode (u₀ := u₀) hP hη hζ hτε hτP hτQ hβ Complex.reCLM Γ k E U
  have him := isLinearizedSolution_mode (u₀ := u₀) hP hη hζ hτε hτP hτQ hβ Complex.imCLM Γ k E U
  have hmain : IsModeSolution C ε₀ u₀ Γ k E U ↔
      (∑ a, ∑ b, ((mink a b * u₀ a : ℝ) : ℂ) * U b = 0) ∧
      ∀ n, ∑ m, modeCov Γ k m * linT (C.coef ε₀) u₀ E (fun a => modeCov Γ k a * E) U
        (fun a b => modeCov Γ k a * U b) m n = 0 := by
    refine (and_congr hre him).trans ?_
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨(forall_re_im_mode_iff _ Γ k).1 ⟨h1, h3⟩,
        fun n => (forall_re_im_mode_iff _ Γ k).1 ⟨fun x => h2 x n, fun x => h4 x n⟩⟩
    · rintro ⟨h1, h2⟩
      have h5 := (forall_re_im_mode_iff _ Γ k).2 h1
      have h6 := fun n => (forall_re_im_mode_iff _ Γ k).2 (h2 n)
      exact ⟨⟨h5.1, fun x n => (h6 n).1 x⟩, h5.2, fun x n => (h6 n).2 x⟩
  rw [hmain]
  refine and_congr_right fun hU => forall_congr' fun n => ?_
  subst hc hθ
  rw [linT_mode hu hU (C.coef ε₀) E (modeCov Γ k) b y w v hb.symm
    (fun n => by rw [hv]; rfl) hy.symm hw.symm n]

end BDNK
