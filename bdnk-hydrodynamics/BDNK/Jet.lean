import BDNK.Defs

/-!
# The principal symbols, computed from the operators
-/

noncomputable section

namespace BDNK

open scoped BigOperators Matrix

/-! ### Rules for `pd` -/

namespace JetAux

theorem pd_congr {f g : Pt → ℝ} {p : Pt} (h : f =ᶠ[nhds p] g) (i : Fin 4) : pd i f p = pd i g p := by
  unfold pd; rw [h.fderiv_eq]

theorem pd_const (i : Fin 4) (c : ℝ) (p : Pt) : pd i (fun _ => c) p = 0 := by
  simp [pd]

theorem pd_add {f g : Pt → ℝ} {p : Pt} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (i : Fin 4) : pd i (fun x => f x + g x) p = pd i f p + pd i g p := by
  unfold pd; rw [fderiv_fun_add hf hg]; rfl

theorem pd_neg {f : Pt → ℝ} {p : Pt} (i : Fin 4) : pd i (fun x => - f x) p = - pd i f p := by
  unfold pd; rw [fderiv_fun_neg]; rfl

theorem pd_mul {f g : Pt → ℝ} {p : Pt} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (i : Fin 4) : pd i (fun x => f x * g x) p = f p * pd i g p + g p * pd i f p := by
  unfold pd; rw [fderiv_fun_mul hf hg]; simp

theorem pd_sum {ι : Type*} (s : Finset ι) {f : ι → Pt → ℝ} {p : Pt}
    (hf : ∀ j, DifferentiableAt ℝ (f j) p) (i : Fin 4) :
    pd i (fun x => ∑ j ∈ s, f j x) p = ∑ j ∈ s, pd i (f j) p := by
  unfold pd; rw [fderiv_fun_sum (fun j _ => hf j)]; simp

theorem pd_comp {G : ℝ → ℝ} {f : Pt → ℝ} {p : Pt} (hG : DifferentiableAt ℝ G (f p))
    (hf : DifferentiableAt ℝ f p) (i : Fin 4) :
    pd i (fun x => G (f x)) p = deriv G (f p) * pd i f p := by
  unfold pd
  have := (hG.hasDerivAt.comp_hasFDerivAt p hf.hasFDerivAt).fderiv
  rw [show (fun x => G (f x)) = G ∘ f from rfl, this]; simp

/-! ### Comparison of 1-jets at `p` -/

/-- The functions `F ψ` have the same value at `p` as `f`, and their first derivatives at `p`
differ from those of `f` by `ξ_i c(ψ)`, where `c` is linear in the amplitude `ψ`. -/
structure J (p : Pt) (ξ : Cov) (F : CoupledAmp → Pt → ℝ) (f : Pt → ℝ) (c : CoupledAmp → ℝ) :
    Prop where
  lin : IsLinearMap ℝ c
  diff : DifferentiableAt ℝ f p
  val : ∀ ψ, F ψ p = f p
  diff' : ∀ ψ, DifferentiableAt ℝ (F ψ) p
  deriv : ∀ ψ i, pd i (F ψ) p = pd i f p + ξ i * c ψ

namespace J

variable {p : Pt} {ξ : Cov} {F G : CoupledAmp → Pt → ℝ} {f g : Pt → ℝ} {c d : CoupledAmp → ℝ}

theorem congr (h : J p ξ F f c) (hc : ∀ ψ, c ψ = d ψ) : J p ξ F f d := by
  obtain rfl : c = d := funext hc
  exact h

theorem const (r : ℝ) : J p ξ (fun _ _ => r) (fun _ => r) (fun _ => 0) where
  lin := ⟨by simp, by simp⟩
  diff := differentiableAt_const _
  val _ := rfl
  diff' _ := differentiableAt_const _
  deriv _ i := by simp

theorem add (hf : J p ξ F f c) (hg : J p ξ G g d) :
    J p ξ (fun ψ x => F ψ x + G ψ x) (fun x => f x + g x) (fun ψ => c ψ + d ψ) where
  lin := ⟨fun x y => by rw [hf.lin.map_add, hg.lin.map_add]; ring,
    fun r x => by rw [hf.lin.map_smul, hg.lin.map_smul, smul_add]⟩
  diff := hf.diff.fun_add hg.diff
  val ψ := by rw [hf.val, hg.val]
  diff' ψ := (hf.diff' ψ).fun_add (hg.diff' ψ)
  deriv ψ i := by
    rw [pd_add (hf.diff' ψ) (hg.diff' ψ), pd_add hf.diff hg.diff, hf.deriv, hg.deriv]; ring

theorem neg (hf : J p ξ F f c) :
    J p ξ (fun ψ x => - F ψ x) (fun x => - f x) (fun ψ => - c ψ) where
  lin := ⟨fun x y => by rw [hf.lin.map_add]; ring,
    fun r x => by rw [hf.lin.map_smul, smul_neg]⟩
  diff := hf.diff.fun_neg
  val ψ := by rw [hf.val]
  diff' ψ := (hf.diff' ψ).fun_neg
  deriv ψ i := by rw [pd_neg, pd_neg, hf.deriv]; ring

theorem sub (hf : J p ξ F f c) (hg : J p ξ G g d) :
    J p ξ (fun ψ x => F ψ x - G ψ x) (fun x => f x - g x) (fun ψ => c ψ - d ψ) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : J p ξ F f c) (hg : J p ξ G g d) :
    J p ξ (fun ψ x => F ψ x * G ψ x) (fun x => f x * g x) (fun ψ => f p * d ψ + g p * c ψ) where
  lin := ⟨fun x y => by rw [hf.lin.map_add, hg.lin.map_add]; ring,
    fun r x => by rw [hf.lin.map_smul, hg.lin.map_smul]; simp only [smul_eq_mul]; ring⟩
  diff := hf.diff.fun_mul hg.diff
  val ψ := by rw [hf.val, hg.val]
  diff' ψ := (hf.diff' ψ).fun_mul (hg.diff' ψ)
  deriv ψ i := by
    rw [pd_mul (hf.diff' ψ) (hg.diff' ψ), pd_mul hf.diff hg.diff, hf.deriv, hg.deriv, hf.val,
      hg.val]; ring

theorem const_mul (r : ℝ) (hf : J p ξ F f c) :
    J p ξ (fun ψ x => r * F ψ x) (fun x => r * f x) (fun ψ => r * c ψ) :=
  ((const r).mul hf).congr fun ψ => by ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → CoupledAmp → Pt → ℝ} {f : ι → Pt → ℝ}
    {c : ι → CoupledAmp → ℝ} (h : ∀ j, J p ξ (F j) (f j) (c j)) :
    J p ξ (fun ψ x => ∑ j ∈ s, F j ψ x) (fun x => ∑ j ∈ s, f j x) (fun ψ => ∑ j ∈ s, c j ψ) where
  lin := ⟨fun x y => by simp only [(h _).lin.map_add, Finset.sum_add_distrib],
    fun r x => by simp only [(h _).lin.map_smul, Finset.smul_sum]⟩
  diff := DifferentiableAt.fun_sum fun j _ => (h j).diff
  val ψ := by simp only [(h _).val]
  diff' ψ := DifferentiableAt.fun_sum fun j _ => (h j).diff' ψ
  deriv ψ i := by
    rw [pd_sum s (fun j => (h j).diff' ψ), pd_sum s (fun j => (h j).diff)]
    simp only [(h _).deriv, Finset.sum_add_distrib, Finset.mul_sum]

theorem comp {K : ℝ → ℝ} (hK : DifferentiableAt ℝ K (f p)) (hf : J p ξ F f c) :
    J p ξ (fun ψ x => K (F ψ x)) (fun x => K (f x)) (fun ψ => _root_.deriv K (f p) * c ψ) where
  lin := ⟨fun x y => by rw [hf.lin.map_add]; ring,
    fun r x => by rw [hf.lin.map_smul]; simp only [smul_eq_mul]; ring⟩
  diff := DifferentiableAt.comp p hK hf.diff
  val ψ := by rw [hf.val]
  diff' ψ := DifferentiableAt.comp p (by rw [hf.val]; exact hK) (hf.diff' ψ)
  deriv ψ i := by
    rw [pd_comp (by rw [hf.val]; exact hK) (hf.diff' ψ), pd_comp hK hf.diff, hf.deriv, hf.val]
    ring

/-- `J` with no change of the first derivative. -/
theorem mul0 (hf : J p ξ F f (fun _ => 0)) (hg : J p ξ G g (fun _ => 0)) :
    J p ξ (fun ψ x => F ψ x * G ψ x) (fun x => f x * g x) (fun _ => 0) :=
  (hf.mul hg).congr fun ψ => by ring

theorem prod0 {ι : Type*} [DecidableEq ι] (s : Finset ι) {F : ι → CoupledAmp → Pt → ℝ}
    {f : ι → Pt → ℝ} (h : ∀ j, J p ξ (F j) (f j) (fun _ => 0)) :
    J p ξ (fun ψ x => ∏ j ∈ s, F j ψ x) (fun x => ∏ j ∈ s, f j x) (fun _ => 0) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul0 ih

theorem det0 {M : CoupledAmp → Pt → Matrix (Fin 4) (Fin 4) ℝ} {m : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ a b, J p ξ (fun ψ x => M ψ x a b) (fun x => m x a b) (fun _ => 0)) :
    J p ξ (fun ψ x => (M ψ x).det) (fun x => (m x).det) (fun _ => 0) := by
  simp only [Matrix.det_apply']
  exact (sum _ fun σ => (const _).mul0 (prod0 _ fun i => h _ _)).congr fun ψ => by simp

theorem inv0 {M : CoupledAmp → Pt → Matrix (Fin 4) (Fin 4) ℝ} {m : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ a b, J p ξ (fun ψ x => M ψ x a b) (fun x => m x a b) (fun _ => 0))
    (hm : (m p).det ≠ 0) (a b : Fin 4) :
    J p ξ (fun ψ x => (M ψ x)⁻¹ a b) (fun x => (m x)⁻¹ a b) (fun _ => 0) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine J.mul0 (((det0 h).comp (K := fun t => t⁻¹) (differentiableAt_inv hm)).congr
    fun ψ => by ring) (det0 fun i j => ?_)
  by_cases hi : i = b
  · subst hi
    simpa using const _
  · simpa [Matrix.updateRow_ne hi] using h i j

end J

/-! ### The bump function -/

/-- `ξ·(x-p)`. -/
def lin (p : Pt) (ξ : Cov) (x : Pt) : ℝ := ∑ i, ξ i * (x i - p i)

theorem lin_self (p : Pt) (ξ : Cov) : lin p ξ p = 0 := by simp [lin]

theorem bump_self (p : Pt) (ξ : Cov) : bump p ξ p = 0 := by simp [bump]

theorem hasFDerivAt_lin (p : Pt) (ξ : Cov) (x : Pt) :
    HasFDerivAt (lin p ξ) (∑ i, ξ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i)
      x := by
  unfold lin
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.sub_const
    (p i)).const_mul (ξ i)

theorem differentiable_lin (p : Pt) (ξ : Cov) (x : Pt) : DifferentiableAt ℝ (lin p ξ) x :=
  (hasFDerivAt_lin p ξ x).differentiableAt

theorem pd_lin (p : Pt) (ξ : Cov) (i : Fin 4) (x : Pt) : pd i (lin p ξ) x = ξ i := by
  unfold pd
  rw [(hasFDerivAt_lin p ξ x).fderiv]
  simp [Pi.single_apply]

theorem bump_eq (p : Pt) (ξ : Cov) : bump p ξ = fun x => 1 / 2 * (lin p ξ x * lin p ξ x) := by
  funext x; simp only [bump, lin]; ring

theorem differentiable_bump (p : Pt) (ξ : Cov) (x : Pt) : DifferentiableAt ℝ (bump p ξ) x := by
  rw [bump_eq]
  exact (differentiableAt_const _).fun_mul
    ((differentiable_lin p ξ x).fun_mul (differentiable_lin p ξ x))

theorem pd_bump (p : Pt) (ξ : Cov) (i : Fin 4) (x : Pt) :
    pd i (bump p ξ) x = lin p ξ x * ξ i := by
  have hl := differentiable_lin p ξ x
  rw [bump_eq, pd_mul (differentiableAt_const _) (hl.fun_mul hl), pd_mul hl hl, pd_lin, pd_const]
  ring

/-- A field perturbed by the bump function: the 1-jet at `p` is unchanged. -/
theorem J_field {p : Pt} {f : Pt → ℝ} (hf : DifferentiableAt ℝ f p) (ξ : Cov) (e : CoupledAmp → ℝ) :
    J p ξ (fun ψ x => f x + bump p ξ x * e ψ) f (fun _ => 0) where
  lin := ⟨by simp, by simp⟩
  diff := hf
  val ψ := by simp [bump_self]
  diff' ψ := hf.fun_add ((differentiable_bump p ξ p).fun_mul (differentiableAt_const _))
  deriv ψ i := by
    rw [pd_add hf ((differentiable_bump p ξ p).fun_mul (differentiableAt_const _)),
      pd_mul (differentiable_bump p ξ p) (differentiableAt_const _), pd_bump, pd_const, lin_self]
    ring

/-- A field perturbed by the bump function: the first derivatives. -/
theorem J_dfield {p : Pt} {f : Pt → ℝ} (hf : ContDiffAt ℝ 2 f p) (ξ : Cov) {e : CoupledAmp → ℝ}
    (he : IsLinearMap ℝ e) (i : Fin 4) :
    J p ξ (fun ψ x => pd i (fun y => f y + bump p ξ y * e ψ) x) (fun x => pd i f x)
      (fun ψ => ξ i * e ψ) := by
  have hd : DifferentiableAt ℝ (fun x => pd i f x) p := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  have hev : ∀ ψ, (fun x => pd i (fun y => f y + bump p ξ y * e ψ) x) =ᶠ[nhds p]
      fun x => pd i f x + lin p ξ x * (ξ i * e ψ) := by
    intro ψ
    filter_upwards [hf.eventually (by simp)] with x hx
    have hx' : DifferentiableAt ℝ f x := hx.differentiableAt (by norm_num)
    rw [pd_add hx' ((differentiable_bump p ξ x).fun_mul (differentiableAt_const _)),
      pd_mul (differentiable_bump p ξ x) (differentiableAt_const _), pd_bump, pd_const]
    ring
  have hl := differentiable_lin p ξ p
  refine ⟨⟨fun x y => by rw [he.map_add]; ring,
    fun r x => by rw [he.map_smul]; simp only [smul_eq_mul]; ring⟩, hd, fun ψ => ?_, fun ψ => ?_,
    fun ψ k => ?_⟩
  · rw [(hev ψ).eq_of_nhds, lin_self]; ring
  · exact (hev ψ).differentiableAt_iff.mpr (hd.fun_add (hl.fun_mul (differentiableAt_const _)))
  · rw [pd_congr (hev ψ), pd_add hd (hl.fun_mul (differentiableAt_const _)),
      pd_mul hl (differentiableAt_const _), pd_lin, pd_const]
    ring

/-! ### The jets of the geometric and fluid quantities

For each quantity `X` we define `cX`, the linear functional of `ψ` such that the first derivative of
`X` at `p` changes by `ξ_i cX(ψ)` when `½ S² ψ` is added to the fields. -/

theorem det_ne_zero_of_lorentzian {G : Matrix (Fin 4) (Fin 4) ℝ} (h : Lorentzian G) :
    G.det ≠ 0 := by
  obtain ⟨e, -, h2⟩ := h
  intro h0
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul, mink, Matrix.det_diagonal] at h3
  simp [Fin.prod_univ_four] at h3

section Jets

variable (C : Fluid) (φ : Fields) (p : Pt) (ξ : Cov) (ψ : CoupledAmp)

def cGam (l a b : Fin 4) : ℝ :=
  1 / 2 * ∑ k, (φ.g p)⁻¹ l k * (ξ a * ψ.2.2 b k + ξ b * ψ.2.2 a k - ξ k * ψ.2.2 a b)

def cCovU (a m : Fin 4) : ℝ := ξ a * ψ.2.1 m + ∑ l, φ.u p l * cGam φ p ξ ψ m a l

def cCovULow (a b : Fin 4) : ℝ := ∑ k, φ.g p b k * cCovU φ p ξ ψ a k

def cExp : ℝ := ∑ a, cCovU φ p ξ ψ a a

def cDotEps : ℝ := ∑ a, φ.u p a * (ξ a * ψ.1)

def cAccel (m : Fin 4) : ℝ := ∑ a, φ.u p a * cCovU φ p ξ ψ a m

def cShear (m n : Fin 4) : ℝ :=
  1 / 2 * ∑ a, ∑ b, φ.projUp m a p * φ.projUp n b p *
    (cCovULow φ p ξ ψ a b + cCovULow φ p ξ ψ b a - 2 / 3 * φ.projLow a b p * cExp φ p ξ ψ)

def cA : ℝ :=
  C.τε (φ.ε p) * (cDotEps φ p ξ ψ + (φ.ε p + C.P (φ.ε p)) * cExp φ p ξ ψ)

def cPi : ℝ :=
  -(C.ζ (φ.ε p)) * cExp φ p ξ ψ
    + C.τP (φ.ε p) * (cDotEps φ p ξ ψ + (φ.ε p + C.P (φ.ε p)) * cExp φ p ξ ψ)

def cQ (m : Fin 4) : ℝ :=
  C.τQ (φ.ε p) * (φ.ε p + C.P (φ.ε p)) * cAccel φ p ξ ψ m
    + C.βε (φ.ε p) * ∑ n, φ.projUp m n p * (ξ n * ψ.1)

def cStress (m n : Fin 4) : ℝ :=
  cA C φ p ξ ψ * φ.u p m * φ.u p n + cPi C φ p ξ ψ * φ.projUp m n p
    - 2 * C.η (φ.ε p) * cShear φ p ξ ψ m n
    + φ.u p m * cQ C φ p ξ ψ n + φ.u p n * cQ C φ p ξ ψ m

end Jets

variable {C : Fluid} {φ : Fields} {p : Pt}

theorem J_g (h : RegularAt C φ p) (ξ : Cov) (a b : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).g x a b) (fun x => φ.g x a b) (fun _ => 0) :=
  J_field ((h.g_smooth a b).differentiableAt (by norm_num)) ξ (fun ψ => ψ.2.2 a b)

theorem J_eps (h : RegularAt C φ p) (ξ : Cov) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).ε x) (fun x => φ.ε x) (fun _ => 0) :=
  J_field (h.ε_smooth.differentiableAt (by norm_num)) ξ (fun ψ => ψ.1)

theorem J_u (h : RegularAt C φ p) (ξ : Cov) (a : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).u x a) (fun x => φ.u x a) (fun _ => 0) :=
  J_field ((h.u_smooth a).differentiableAt (by norm_num)) ξ (fun ψ => ψ.2.1 a)

theorem J_dg (h : RegularAt C φ p) (ξ : Cov) (k a b : Fin 4) :
    J p ξ (fun ψ x => pd k (fun y => (φ.perturb p ξ ψ).g y a b) x)
      (fun x => pd k (fun y => φ.g y a b) x) (fun ψ => ξ k * ψ.2.2 a b) :=
  J_dfield (h.g_smooth a b) ξ (e := fun ψ => ψ.2.2 a b) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ k

theorem J_deps (h : RegularAt C φ p) (ξ : Cov) (k : Fin 4) :
    J p ξ (fun ψ x => pd k (φ.perturb p ξ ψ).ε x) (fun x => pd k φ.ε x) (fun ψ => ξ k * ψ.1) :=
  J_dfield h.ε_smooth ξ (e := fun ψ => ψ.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ k

theorem J_du (h : RegularAt C φ p) (ξ : Cov) (k a : Fin 4) :
    J p ξ (fun ψ x => pd k (fun y => (φ.perturb p ξ ψ).u y a) x)
      (fun x => pd k (fun y => φ.u y a) x) (fun ψ => ξ k * ψ.2.1 a) :=
  J_dfield (h.u_smooth a) ξ (e := fun ψ => ψ.2.1 a) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ k

theorem J_ginv (h : RegularAt C φ p) (ξ : Cov) (a b : Fin 4) :
    J p ξ (fun ψ x => ((φ.perturb p ξ ψ).g x)⁻¹ a b) (fun x => (φ.g x)⁻¹ a b) (fun _ => 0) :=
  J.inv0 (fun a b => J_g h ξ a b) (det_ne_zero_of_lorentzian h.g_lorentz) a b

theorem J_christoffel (h : RegularAt C φ p) (ξ : Cov) (l a b : Fin 4) :
    J p ξ (fun ψ x => christoffel (φ.perturb p ξ ψ).g l a b x) (fun x => christoffel φ.g l a b x)
      (fun ψ => cGam φ p ξ ψ l a b) := by
  unfold christoffel
  refine (J.const_mul (1 / 2) (J.sum _ fun k => (J_ginv h ξ l k).mul
    (((J_dg h ξ a b k).add (J_dg h ξ b a k)).sub (J_dg h ξ k a b)))).congr fun ψ => ?_
  simp only [cGam, mul_zero, add_zero]

theorem J_covU (h : RegularAt C φ p) (ξ : Cov) (a m : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).covU a m x) (fun x => φ.covU a m x)
      (fun ψ => cCovU φ p ξ ψ a m) := by
  unfold Fields.covU
  refine ((J_du h ξ a m).add (J.sum _ fun l =>
    (J_christoffel h ξ m a l).mul (J_u h ξ l))).congr fun ψ => ?_
  simp only [cCovU, mul_zero, zero_add]

theorem J_covULow (h : RegularAt C φ p) (ξ : Cov) (a b : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).covULow a b x) (fun x => φ.covULow a b x)
      (fun ψ => cCovULow φ p ξ ψ a b) := by
  unfold Fields.covULow
  refine (J.sum _ fun k => (J_g h ξ b k).mul (J_covU h ξ a k)).congr fun ψ => ?_
  simp only [cCovULow, mul_zero, add_zero]

theorem J_uLow (h : RegularAt C φ p) (ξ : Cov) (a : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).uLow a x) (fun x => φ.uLow a x) (fun _ => 0) := by
  unfold Fields.uLow
  exact (J.sum _ fun k => (J_g h ξ a k).mul0 (J_u h ξ k)).congr fun _ => by simp

theorem J_projUp (h : RegularAt C φ p) (ξ : Cov) (a b : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).projUp a b x) (fun x => φ.projUp a b x) (fun _ => 0) := by
  unfold Fields.projUp
  exact ((J_ginv h ξ a b).add ((J_u h ξ a).mul0 (J_u h ξ b))).congr fun _ => by simp

theorem J_projLow (h : RegularAt C φ p) (ξ : Cov) (a b : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).projLow a b x) (fun x => φ.projLow a b x)
      (fun _ => 0) := by
  unfold Fields.projLow
  exact ((J_g h ξ a b).add ((J_uLow h ξ a).mul0 (J_uLow h ξ b))).congr fun _ => by simp

theorem J_expansion (h : RegularAt C φ p) (ξ : Cov) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).expansion x) (fun x => φ.expansion x)
      (fun ψ => cExp φ p ξ ψ) := by
  unfold Fields.expansion
  exact J.sum _ fun a => J_covU h ξ a a

theorem J_dotEps (h : RegularAt C φ p) (ξ : Cov) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).dotEps x) (fun x => φ.dotEps x)
      (fun ψ => cDotEps φ p ξ ψ) := by
  unfold Fields.dotEps
  refine (J.sum _ fun a => (J_u h ξ a).mul (J_deps h ξ a)).congr fun ψ => ?_
  simp only [cDotEps, mul_zero, add_zero]

theorem J_accel (h : RegularAt C φ p) (ξ : Cov) (m : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).accel m x) (fun x => φ.accel m x)
      (fun ψ => cAccel φ p ξ ψ m) := by
  unfold Fields.accel
  refine (J.sum _ fun a => (J_u h ξ a).mul (J_covU h ξ a m)).congr fun ψ => ?_
  simp only [cAccel, mul_zero, add_zero]

theorem J_shear (h : RegularAt C φ p) (ξ : Cov) (m n : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).shear m n x) (fun x => φ.shear m n x)
      (fun ψ => cShear φ p ξ ψ m n) := by
  unfold Fields.shear
  refine (J.const_mul (1 / 2) (J.sum _ fun a => J.sum _ fun b =>
    ((J_projUp h ξ m a).mul0 (J_projUp h ξ n b)).mul
      (((J_covULow h ξ a b).add (J_covULow h ξ b a)).sub
        ((J.const_mul (2 / 3) (J_projLow h ξ a b)).mul (J_expansion h ξ))))).congr fun ψ => ?_
  simp only [cShear, mul_zero, add_zero]

/-- A constitutive function of the energy density. -/
theorem J_fun (h : RegularAt C φ p) (ξ : Cov) {K : ℝ → ℝ} (hK : DifferentiableAt ℝ K (φ.ε p)) :
    J p ξ (fun ψ x => K ((φ.perturb p ξ ψ).ε x)) (fun x => K (φ.ε x)) (fun _ => 0) :=
  (J.comp (f := fun x => φ.ε x) hK (J_eps h ξ)).congr fun _ => mul_zero _

theorem J_enthalpy (h : RegularAt C φ p) (ξ : Cov) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).ε x + C.P ((φ.perturb p ξ ψ).ε x))
      (fun x => φ.ε x + C.P (φ.ε x)) (fun _ => 0) :=
  ((J_eps h ξ).add (J_fun h ξ h.P_diff)).congr fun _ => add_zero _

theorem J_corrA (h : RegularAt C φ p) (ξ : Cov) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).corrA C x) (fun x => φ.corrA C x)
      (fun ψ => cA C φ p ξ ψ) := by
  unfold Fields.corrA
  refine ((J_fun h ξ h.τε_diff).mul ((J_dotEps h ξ).add
    ((J_enthalpy h ξ).mul (J_expansion h ξ)))).congr fun ψ => ?_
  simp only [cA, mul_zero, add_zero]

theorem J_corrPi (h : RegularAt C φ p) (ξ : Cov) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).corrPi C x) (fun x => φ.corrPi C x)
      (fun ψ => cPi C φ p ξ ψ) := by
  unfold Fields.corrPi
  refine (((J_fun h ξ h.ζ_diff).neg.mul (J_expansion h ξ)).add
    ((J_fun h ξ h.τP_diff).mul ((J_dotEps h ξ).add
      ((J_enthalpy h ξ).mul (J_expansion h ξ))))).congr fun ψ => ?_
  simp only [cPi, mul_zero, add_zero, neg_zero]

theorem J_corrQ (h : RegularAt C φ p) (ξ : Cov) (m : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).corrQ C m x) (fun x => φ.corrQ C m x)
      (fun ψ => cQ C φ p ξ ψ m) := by
  unfold Fields.corrQ
  refine ((((J_fun h ξ h.τQ_diff).mul0 (J_enthalpy h ξ)).mul (J_accel h ξ m)).add
    ((J_fun h ξ h.βε_diff).mul
      (J.sum _ fun n => (J_projUp h ξ m n).mul (J_deps h ξ n)))).congr fun ψ => ?_
  simp only [cQ, mul_zero, add_zero]

theorem J_stress (h : RegularAt C φ p) (ξ : Cov) (m n : Fin 4) :
    J p ξ (fun ψ x => (φ.perturb p ξ ψ).stress C m n x) (fun x => φ.stress C m n x)
      (fun ψ => cStress C φ p ξ ψ m n) := by
  unfold Fields.stress
  refine (((((((J_eps h ξ).add (J_corrA h ξ)).mul (J_u h ξ m)).mul (J_u h ξ n)).add
    (((J_fun h ξ h.P_diff).add (J_corrPi h ξ)).mul (J_projUp h ξ m n))).sub
    ((J.const_mul 2 (J_fun h ξ h.η_diff)).mul (J_shear h ξ m n))).add
    ((J_u h ξ m).mul (J_corrQ h ξ n)) |>.add ((J_u h ξ n).mul (J_corrQ h ξ m))).congr fun ψ => ?_
  simp only [cStress, mul_zero, add_zero, zero_add]
  ring

/-- The principal symbol of the fluid equations is `ξ_m cT^{mn}`. -/
theorem fluidSymbolFull_eq (h : RegularAt C φ p) (ξ : Cov) (ψ : CoupledAmp) (n : Fin 4) :
    fluidSymbolFull C φ p ξ ψ n = ∑ m, ξ m * cStress C φ p ξ ψ m n := by
  have h1 : ∀ m, pd m ((φ.perturb p ξ ψ).stress C m n) p
      = pd m (φ.stress C m n) p + ξ m * cStress C φ p ξ ψ m n :=
    fun m => (J_stress h ξ m n).deriv ψ m
  have h2 : ∀ m l, (φ.perturb p ξ ψ).stress C m l p = φ.stress C m l p :=
    fun m l => (J_stress h ξ m l).val ψ
  have h3 : ∀ l a b, christoffel (φ.perturb p ξ ψ).g l a b p = christoffel φ.g l a b p :=
    fun l a b => (J_christoffel h ξ l a b).val ψ
  simp only [fluidSymbolFull, Fields.divStress, h1, h2, h3, Finset.sum_add_distrib]
  ring
/-! ### Index contractions at `p` -/

section Contractions

variable {C : Fluid} {φ : Fields} {p : Pt}

/-- `g^{nb} g_{bk} X^k = X^n`. -/
theorem contr_mulVec {G g : Matrix (Fin 4) (Fin 4) ℝ} (h : G * g = 1) (X : Fin 4 → ℝ) (n : Fin 4) :
    ∑ b, G n b * ∑ k, g b k * X k = X n := by
  have := congrFun (Matrix.mulVec_mulVec X G g) n
  rw [h, Matrix.one_mulVec] at this
  exact this

theorem ginv_mul (h : RegularAt C φ p) : (φ.g p)⁻¹ * φ.g p = 1 :=
  Matrix.nonsing_inv_mul _ (det_ne_zero_of_lorentzian h.g_lorentz).isUnit

theorem mul_ginv (h : RegularAt C φ p) : φ.g p * (φ.g p)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (det_ne_zero_of_lorentzian h.g_lorentz).isUnit

theorem g_symm' (h : RegularAt C φ p) (a b : Fin 4) : φ.g p a b = φ.g p b a :=
  (h.g_symm p).apply b a

theorem ginv_symm (h : RegularAt C φ p) (a b : Fin 4) : (φ.g p)⁻¹ a b = (φ.g p)⁻¹ b a := by
  have h1 : ((φ.g p)⁻¹)ᵀ = (φ.g p)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (h.g_symm p).eq]
  exact congrFun (congrFun h1 b) a

theorem projUp_symm (h : RegularAt C φ p) (a b : Fin 4) : φ.projUp a b p = φ.projUp b a p := by
  simp only [Fields.projUp, ginv_symm h a b, mul_comm (φ.u p a)]

/-- `u_a u^a = -1`. -/
theorem uLow_u (h : RegularAt C φ p) : ∑ a, φ.uLow a p * φ.u p a = -1 := by
  rw [← h.u_unit]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fields.uLow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- `Δ^{nb} X_b = X^n + u^n u_b X^b`. -/
theorem projUp_contr (h : RegularAt C φ p) (X : Fin 4 → ℝ) (n : Fin 4) :
    ∑ b, φ.projUp n b p * ∑ k, φ.g p b k * X k = X n + φ.u p n * ∑ k, φ.uLow k p * X k := by
  have h1 : ∑ b, φ.u p b * ∑ k, φ.g p b k * X k = ∑ k, φ.uLow k p * X k := by
    simp only [Fields.uLow, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [g_symm' h b a]; ring
  simp only [Fields.projUp, add_mul, Finset.sum_add_distrib, contr_mulVec (ginv_mul h),
    mul_assoc, ← Finset.mul_sum, h1]

/-- `Δ^{nb} u_b = 0`. -/
theorem projUp_uLow (h : RegularAt C φ p) (n : Fin 4) :
    ∑ b, φ.projUp n b p * φ.uLow b p = 0 := by
  have := projUp_contr h (φ.u p) n
  rw [uLow_u h] at this
  simp only [Fields.uLow] at this ⊢
  rw [this]; ring

/-- `Δ^{nb} Δ_{ab} X^a = X^n + u^n u_a X^a`. -/
theorem projUp_projLow (h : RegularAt C φ p) (X : Fin 4 → ℝ) (n : Fin 4) :
    ∑ b, φ.projUp n b p * ∑ a, φ.projLow a b p * X a
      = X n + φ.u p n * ∑ k, φ.uLow k p * X k := by
  rw [← projUp_contr h X n]
  have h1 : ∀ b, ∑ a, φ.projLow a b p * X a
      = (∑ k, φ.g p b k * X k) + φ.uLow b p * ∑ a, φ.uLow a p * X a := by
    intro b
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fields.projLow, g_symm' h a b]; ring
  simp only [h1, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, projUp_uLow h,
    zero_mul, add_zero]

theorem cGam_zero (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ) (l a b : Fin 4) :
    cGam φ p ξ (E, U, 0) l a b = 0 := by
  simp [cGam]

theorem cCovU_zero (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ) (a m : Fin 4) :
    cCovU φ p ξ (E, U, 0) a m = ξ a * U m := by
  simp [cCovU, cGam_zero]

/-- `U_b`. -/
theorem cCovULow_zero (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ) (a b : Fin 4) :
    cCovULow φ p ξ (E, U, 0) a b = ξ a * ∑ k, φ.g p b k * U k := by
  simp only [cCovULow, cCovU_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem cExp_zero (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ) :
    cExp φ p ξ (E, U, 0) = ∑ a, ξ a * U a := by
  simp only [cExp, cCovU_zero]

theorem cDotEps_zero (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ) :
    cDotEps φ p ξ (E, U, 0) = (∑ a, φ.u p a * ξ a) * E := by
  simp only [cDotEps, Finset.sum_mul, mul_assoc]

theorem cAccel_zero (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ) (m : Fin 4) :
    cAccel φ p ξ (E, U, 0) m = (∑ a, φ.u p a * ξ a) * U m := by
  simp only [cAccel, cCovU_zero, Finset.sum_mul, mul_assoc]

theorem cQ_zero (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ) (m : Fin 4) :
    cQ C φ p ξ (E, U, 0) m =
      C.τQ (φ.ε p) * (φ.ε p + C.P (φ.ε p)) * ((∑ a, φ.u p a * ξ a) * U m)
        + C.βε (φ.ε p) * ((∑ a, φ.projUp m a p * ξ a) * E) := by
  simp only [cQ, cAccel_zero, Finset.sum_mul, mul_assoc]

theorem shear_swap (ξ d : Fin 4 → ℝ) (D K : Fin 4 → Fin 4 → ℝ) :
    ∑ m, ξ m * (1 / 2 * ∑ a, ∑ b, D m a * d b * K a b)
      = 1 / 2 * ∑ a, ∑ b, (∑ m, ξ m * D m a) * d b * K a b := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => by ring

theorem shear_split (v d ξ W : Fin 4 → ℝ) (L : Fin 4 → Fin 4 → ℝ) (w : ℝ) :
    ∑ a, ∑ b, v a * d b * (ξ a * W b + ξ b * W a - 2 / 3 * L a b * w)
      = (∑ a, ξ a * v a) * (∑ b, d b * W b) + (∑ a, v a * W a) * (∑ b, d b * ξ b)
        - 2 / 3 * w * ∑ b, d b * ∑ a, L a b * v a := by
  simp only [Fin.sum_univ_four]
  ring

/-- The shear part of the symbol: `ξ_m cσ^{mn} = ½ y U^n + (1/6) w v^n`. -/
theorem shear_contr (h : RegularAt C φ p) (ξ : Cov) (E : ℝ) (U : Fin 4 → ℝ)
    (hU : ∑ k, φ.uLow k p * U k = 0) (y w : ℝ) (v : Fin 4 → ℝ)
    (hv : ∀ n, v n = ∑ a, φ.projUp n a p * ξ a)
    (hy : y = ∑ a, ξ a * v a) (hw : w = ∑ a, ξ a * U a) (n : Fin 4) :
    ∑ m, ξ m * cShear φ p ξ (E, U, 0) m n = 1 / 2 * y * U n + 1 / 6 * w * v n := by
  have hv' : ∀ a, ∑ m, ξ m * φ.projUp m a p = v a := by
    intro a
    rw [hv]
    exact Finset.sum_congr rfl fun m _ => by rw [projUp_symm h m a, mul_comm]
  -- `v^a U_a = w`
  have h1 : ∑ a, v a * ∑ k, φ.g p a k * U k = w := by
    have e : ∀ m, ξ m * ∑ a, φ.projUp m a p * ∑ k, φ.g p a k * U k = ξ m * U m := by
      intro m; rw [projUp_contr h U m, hU]; ring
    rw [hw, ← Finset.sum_congr rfl fun m _ => e m]
    simp only [← hv', Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  -- `u_a v^a = 0`
  have h2 : ∑ a, φ.uLow a p * v a = 0 := by
    have e : ∀ m, ξ m * ∑ a, φ.projUp m a p * φ.uLow a p = 0 := by
      intro m; rw [projUp_uLow h m, mul_zero]
    rw [← Finset.sum_eq_zero fun m (_ : m ∈ Finset.univ) => e m]
    simp only [← hv', Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ b, φ.projUp n b p * ∑ k, φ.g p b k * U k = U n := by
    rw [projUp_contr h U n, hU]; ring
  have h4 : ∑ b, φ.projUp n b p * ∑ a, φ.projLow a b p * v a = v n := by
    rw [projUp_projLow h v n, h2]; ring
  simp only [cShear, cCovULow_zero, cExp_zero, ← hw]
  rw [shear_swap, shear_split]
  simp only [hv', h1, h3, h4, ← hy, ← hv]
  ring

end Contractions

/-! ### The Einstein equations -/

section Einstein

variable {C : Fluid} {φ : Fields} {p : Pt}

def cGauge (φ : Fields) (p : Pt) (ξ : Cov) (ψ : CoupledAmp) (n : Fin 4) : ℝ :=
  ∑ l, φ.g p n l * ∑ a, ∑ b, (φ.g p)⁻¹ a b * cGam φ p ξ ψ l a b

theorem J_gaugeLow (h : RegularAt C φ p) (ξ : Cov) (n : Fin 4) :
    J p ξ (fun ψ x => gaugeLow (φ.perturb p ξ ψ).g n x) (fun x => gaugeLow φ.g n x)
      (fun ψ => cGauge φ p ξ ψ n) := by
  unfold gaugeLow
  refine (J.sum _ fun l => (J_g h ξ n l).mul (J.sum _ fun a => J.sum _ fun b =>
    (J_ginv h ξ a b).mul (J_christoffel h ξ l a b))).congr fun ψ => ?_
  simp only [cGauge, mul_zero, add_zero]

theorem ricci_perturb (h : RegularAt C φ p) (ξ : Cov) (ψ : CoupledAmp) (a b : Fin 4) :
    ricci (φ.perturb p ξ ψ).g a b p = ricci φ.g a b p
      + (∑ l, ξ l * cGam φ p ξ ψ l a b - ξ b * ∑ l, cGam φ p ξ ψ l a l) := by
  have h1 : ∀ i l a b, pd i (christoffel (φ.perturb p ξ ψ).g l a b) p
      = pd i (christoffel φ.g l a b) p + ξ i * cGam φ p ξ ψ l a b :=
    fun i l a b => (J_christoffel h ξ l a b).deriv ψ i
  have h3 : ∀ l a b, christoffel (φ.perturb p ξ ψ).g l a b p = christoffel φ.g l a b p :=
    fun l a b => (J_christoffel h ξ l a b).val ψ
  simp only [ricci, h1, h3, Finset.sum_add_distrib, Finset.mul_sum]
  ring

theorem reducedEinstein_perturb (h : RegularAt C φ p) (ξ : Cov) (ψ : CoupledAmp) (a b : Fin 4) :
    (φ.perturb p ξ ψ).reducedEinsteinEq C a b p - φ.reducedEinsteinEq C a b p
      = ∑ l, ξ l * cGam φ p ξ ψ l a b - ξ b * ∑ l, cGam φ p ξ ψ l a l
        - 1 / 2 * (ξ a * cGauge φ p ξ ψ b + ξ b * cGauge φ p ξ ψ a) := by
  have h1 : ∀ i n, pd i (gaugeLow (φ.perturb p ξ ψ).g n) p
      = pd i (gaugeLow φ.g n) p + ξ i * cGauge φ p ξ ψ n :=
    fun i n => (J_gaugeLow h ξ n).deriv ψ i
  have h2 : ∀ m l, (φ.perturb p ξ ψ).stress C m l p = φ.stress C m l p :=
    fun m l => (J_stress h ξ m l).val ψ
  have h3 : ∀ a b, (φ.perturb p ξ ψ).g p a b = φ.g p a b := fun a b => (J_g h ξ a b).val ψ
  simp only [Fields.reducedEinsteinEq, reducedRicci, Fields.stressLow, Fields.stressTrace, h1, h2,
    h3, ricci_perturb h]
  ring

/-- `H_b = g^{lk} ξ_l h_{bk}`. -/
def hξ (G h : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Cov) (b : Fin 4) : ℝ :=
  ∑ l, ∑ k, G l k * ξ l * h b k

/-- `g^{lk} h_{lk}`. -/
def trh (G h : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ l, ∑ k, G l k * h l k

theorem hξ_symm {G : Matrix (Fin 4) (Fin 4) ℝ} (hG : ∀ a b, G a b = G b a)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (ξ : Cov) (b : Fin 4) :
    ∑ l, ∑ k, G l k * ξ k * h b l = hξ G h ξ b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [hG k l]

theorem cGam_contr1 (ξ : Cov) (ψ : CoupledAmp) (a b : Fin 4) :
    ∑ l, ξ l * cGam φ p ξ ψ l a b
      = 1 / 2 * (ξ a * hξ (φ.g p)⁻¹ ψ.2.2 ξ b + ξ b * hξ (φ.g p)⁻¹ ψ.2.2 ξ a
          - cometric (φ.g p) ξ * ψ.2.2 a b) := by
  simp only [cGam, hξ, cometric, Fin.sum_univ_four]
  ring

theorem cGam_contr2 (h : RegularAt C φ p) (ξ : Cov) (ψ : CoupledAmp) (a : Fin 4) :
    ∑ l, cGam φ p ξ ψ l a l = 1 / 2 * (ξ a * trh (φ.g p)⁻¹ ψ.2.2) := by
  have e : ∑ l, cGam φ p ξ ψ l a l
      = 1 / 2 * (ξ a * trh (φ.g p)⁻¹ ψ.2.2 + hξ (φ.g p)⁻¹ ψ.2.2 ξ a
          - ∑ l, ∑ k, (φ.g p)⁻¹ l k * ξ k * ψ.2.2 a l) := by
    simp only [cGam, hξ, trh, Fin.sum_univ_four]
    ring
  rw [e, hξ_symm (ginv_symm h)]
  ring

theorem cGauge_eq (h : RegularAt C φ p) (ξ : Cov) (ψ : CoupledAmp) (hψ : ψ.2.2.IsSymm)
    (n : Fin 4) :
    cGauge φ p ξ ψ n
      = hξ (φ.g p)⁻¹ ψ.2.2 ξ n - 1 / 2 * (ξ n * trh (φ.g p)⁻¹ ψ.2.2) := by
  have e : ∀ l, ∑ a, ∑ b, (φ.g p)⁻¹ a b * cGam φ p ξ ψ l a b
      = ∑ k, (φ.g p)⁻¹ l k * (1 / 2 * ∑ a, ∑ b, (φ.g p)⁻¹ a b *
          (ξ a * ψ.2.2 b k + ξ b * ψ.2.2 a k - ξ k * ψ.2.2 a b)) := by
    intro l
    simp only [cGam, Finset.mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  have hs : ∀ a b, ψ.2.2 a b = ψ.2.2 b a := fun a b => hψ.apply b a
  simp only [cGauge, e, contr_mulVec (mul_ginv h)]
  have e2 : ∑ a, ∑ b, (φ.g p)⁻¹ a b *
          (ξ a * ψ.2.2 b n + ξ b * ψ.2.2 a n - ξ n * ψ.2.2 a b)
      = hξ (φ.g p)⁻¹ ψ.2.2 ξ n + (∑ l, ∑ k, (φ.g p)⁻¹ l k * ξ k * ψ.2.2 n l)
        - ξ n * trh (φ.g p)⁻¹ ψ.2.2 := by
    simp only [hξ, trh, hs _ n, Fin.sum_univ_four]
    ring
  rw [e2, hξ_symm (ginv_symm h)]
  ring

theorem trace_g (h : RegularAt C φ p) : ∑ a, ∑ b, (φ.g p)⁻¹ a b * φ.g p a b = 4 := by
  have e : ∀ a, ∑ b, (φ.g p)⁻¹ a b * φ.g p a b = 1 := by
    intro a
    have := congrFun (congrFun (ginv_mul h) a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => by rw [g_symm' h a b]
  simp only [e]; norm_num

theorem trace_stressLow (h : RegularAt C φ p) :
    ∑ a, ∑ b, (φ.g p)⁻¹ a b * φ.stressLow C a b p = φ.stressTrace C p := by
  have e : ∀ a, ∑ b, (φ.g p)⁻¹ a b * φ.stressLow C a b p
      = ∑ m, φ.g p a m * φ.stress C m a p := by
    intro a
    have e1 : ∀ m, φ.g p a m * φ.stress C m a p
        = φ.g p a m * ∑ b, (φ.g p)⁻¹ a b * ∑ n, φ.g p b n * φ.stress C m n p := by
      intro m; rw [contr_mulVec (ginv_mul h) (fun n => φ.stress C m n p) a]
    simp only [e1, Fields.stressLow, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun n _ => by ring
  simp only [e, Fields.stressTrace]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by rw [g_symm' h a m]

/-- Trace reversal. -/
theorem trace_comb (h : RegularAt C φ p) (X : Fin 4 → Fin 4 → ℝ) (r s : ℝ)
    (hX : ∀ a b, X a b = r * φ.g p a b + s * φ.stressLow C a b p) :
    ∑ a, ∑ b, (φ.g p)⁻¹ a b * X a b = r * 4 + s * φ.stressTrace C p := by
  rw [← trace_g h, ← trace_stressLow h]
  simp only [hX, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Einstein

end JetAux
/-- The principal symbol of the fluid equations is linear in the amplitude. -/
theorem fluidSymbolFull_linear {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p) (ξ : Cov) :
    ∃ L : CoupledAmp →ₗ[ℝ] (Fin 4 → ℝ), ∀ ψ, fluidSymbolFull C φ p ξ ψ = L ψ := by
  have hl : IsLinearMap ℝ (fluidSymbolFull C φ p ξ) := by
    constructor
    · intro x y
      funext n
      simp only [JetAux.fluidSymbolFull_eq h, Pi.add_apply, (JetAux.J_stress h ξ _ n).lin.map_add, mul_add,
        Finset.sum_add_distrib]
    · intro r x
      funext n
      simp only [JetAux.fluidSymbolFull_eq h, Pi.smul_apply, (JetAux.J_stress h ξ _ n).lin.map_smul,
        Finset.smul_sum, mul_smul_comm]
  exact ⟨hl.mk', fun ψ => rfl⟩

/-- The principal symbol of the fluid equations on a fixed background, in covariant form.
`b = u^a ξ_a`, `v^n = Δ^{na} ξ_a`, `y = ξ_a v^a`, `w = ξ_a U^a`. -/
theorem fluidSymbol_eq {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p) (ξ : Cov)
    (E : ℝ) (U : Fin 4 → ℝ) (hU : (E, U) ∈ fluidTangent φ p)
    (c : Coef) (hc : c = C.coef (φ.ε p))
    (b y w : ℝ) (v : Fin 4 → ℝ)
    (hb : b = ∑ a, φ.u p a * ξ a) (hv : v = fun n => ∑ a, φ.projUp n a p * ξ a)
    (hy : y = ∑ a, ξ a * v a) (hw : w = ∑ a, ξ a * U a) (n : Fin 4) :
    fluidSymbol C φ p ξ (E, U) n =
      ((c.τε * b ^ 2 + c.βε * y) * E + c.ρ * (c.τε + c.τQ) * b * w) * φ.u p n
      + ((c.τP + c.βε) * b * E + (c.ρ * c.τP - c.ζ - c.η / 3) * w) * v n
      + (c.ρ * c.τQ * b ^ 2 - c.η * y) * U n := by
  have hU' : ∑ k, φ.uLow k p * U k = 0 := by
    have hU2 : ∑ a, ∑ b, φ.g p a b * φ.u p a * U b = 0 := hU
    rw [← hU2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fields.uLow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by rw [JetAux.g_symm' h k a]
  have hvn : ∀ n, v n = ∑ a, φ.projUp n a p * ξ a := fun n => congrFun hv n
  have hS := JetAux.shear_contr h ξ E U hU' y w v hvn hy hw n
  have hP : ∑ m, ξ m * φ.projUp m n p = v n := by
    rw [hvn]
    exact Finset.sum_congr rfl fun m _ => by rw [JetAux.projUp_symm h m n, mul_comm]
  have hQ : ∑ m, ξ m * JetAux.cQ C φ p ξ (E, U, 0) m
      = C.τQ (φ.ε p) * (φ.ε p + C.P (φ.ε p)) * b * w + C.βε (φ.ε p) * y * E := by
    simp only [JetAux.cQ_zero, ← hb, ← hvn]
    rw [hy, hw]
    simp only [Fin.sum_univ_four]
    ring
  have hb' : ∑ m, ξ m * φ.u p m = b := by
    rw [hb]; exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have key : ∑ m, ξ m * JetAux.cStress C φ p ξ (E, U, 0) m n
      = JetAux.cA C φ p ξ (E, U, 0) * (∑ m, ξ m * φ.u p m) * φ.u p n
        + JetAux.cPi C φ p ξ (E, U, 0) * (∑ m, ξ m * φ.projUp m n p)
        - 2 * C.η (φ.ε p) * (∑ m, ξ m * JetAux.cShear φ p ξ (E, U, 0) m n)
        + (∑ m, ξ m * φ.u p m) * JetAux.cQ C φ p ξ (E, U, 0) n
        + φ.u p n * ∑ m, ξ m * JetAux.cQ C φ p ξ (E, U, 0) m := by
    simp only [JetAux.cStress, Fin.sum_univ_four]
    ring
  rw [fluidSymbol, JetAux.fluidSymbolFull_eq h, key, hS, hP, hQ, hb', JetAux.cQ_zero, JetAux.cA,
    JetAux.cPi, JetAux.cExp_zero, JetAux.cDotEps_zero, ← hb, ← hw, ← hvn]
  subst hc
  simp only [Fluid.coef]
  ring

/-- In harmonic gauge the principal symbol of Einstein's equations is `-½ g^{ab} ξ_a ξ_b`. -/
theorem einsteinSymbol_eq {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p) (ξ : Cov)
    (ψ : CoupledAmp) (hψ : ψ.2.2.IsSymm) :
    einsteinSymbol C φ p ξ ψ = (-(1 / 2) * cometric (φ.g p) ξ) • ψ.2.2 := by
  ext a b
  rw [einsteinSymbol, Matrix.of_apply, JetAux.reducedEinstein_perturb h, JetAux.cGam_contr1,
    JetAux.cGam_contr2 h, JetAux.cGauge_eq h ξ ψ hψ, JetAux.cGauge_eq h ξ ψ hψ, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- When the harmonic gauge condition holds near `p`, the reduced equations at `p` are Einstein's
equations at `p`. -/
theorem reducedEinstein_iff {C : Fluid} {φ : Fields} {p : Pt} (h : RegularAt C φ p)
    (hgauge : ∀ n, ∀ᶠ x in nhds p, gaugeLow φ.g n x = 0) :
    (∀ a b, φ.reducedEinsteinEq C a b p = 0) ↔ (∀ a b, φ.einsteinEq C a b p = 0) := by
  have h0 : ∀ i n, pd i (gaugeLow φ.g n) p = 0 := by
    intro i n
    have e : gaugeLow φ.g n =ᶠ[nhds p] fun _ => 0 := hgauge n
    rw [JetAux.pd_congr e, JetAux.pd_const]
  simp only [Fields.reducedEinsteinEq, Fields.einsteinEq, reducedRicci, einsteinTensor, h0]
  constructor
  · intro H
    have hR : scalarCurv φ.g p = _ := JetAux.trace_comb h (fun a b => ricci φ.g a b p)
      (-(4 * Real.pi * φ.stressTrace C p)) (8 * Real.pi) (fun a b => by linear_combination H a b)
    intro a b
    rw [hR]
    linear_combination H a b
  · intro H
    have hR : scalarCurv φ.g p = _ := JetAux.trace_comb h (fun a b => ricci φ.g a b p)
      (1 / 2 * scalarCurv φ.g p) (8 * Real.pi) (fun a b => by linear_combination H a b)
    intro a b
    linear_combination H a b - 1 / 2 * φ.g p a b * hR

end BDNK
