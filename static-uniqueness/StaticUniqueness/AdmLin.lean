import StaticUniqueness.Conformal

/-!
# Linearisation of the Ricci tensor at infinity
-/

open Set Filter Bundle MeasureTheory Asymptotics
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace StaticUniqueness

/-- `f = O(|x|⁻ᵃ)` at infinity. -/
def AdmO (a : ℕ) (f : E3 → ℝ) : Prop :=
  f =O[Bornology.cobounded E3] fun x => (‖x‖⁻¹) ^ a

theorem AdmO.add {a : ℕ} {f g : E3 → ℝ} (hf : AdmO a f) (hg : AdmO a g) :
    AdmO a (fun x => f x + g x) := IsBigO.add hf hg

theorem AdmO.sub {a : ℕ} {f g : E3 → ℝ} (hf : AdmO a f) (hg : AdmO a g) :
    AdmO a (fun x => f x - g x) := IsBigO.sub hf hg

theorem AdmO.neg {a : ℕ} {f : E3 → ℝ} (hf : AdmO a f) : AdmO a (fun x => - f x) :=
  IsBigO.neg_left hf

theorem AdmO.mul {a b : ℕ} {f g : E3 → ℝ} (hf : AdmO a f) (hg : AdmO b g) :
    AdmO (a + b) (fun x => f x * g x) := by
  have h := IsBigO.mul hf hg
  simp only [← pow_add] at h
  exact h

theorem AdmO.const_mul {a : ℕ} {f : E3 → ℝ} (c : ℝ) (hf : AdmO a f) :
    AdmO a (fun x => c * f x) := IsBigO.const_mul_left hf c

theorem AdmO.sum {a : ℕ} {f : Fin 3 → E3 → ℝ} (hf : ∀ i, AdmO a (f i)) :
    AdmO a (fun x => ∑ i, f i x) := by
  exact IsBigO.fun_sum fun i _ => hf i

theorem AdmO.congr {a : ℕ} {f g : E3 → ℝ} (hf : AdmO a f)
    (h : ∀ᶠ x in Bornology.cobounded E3, f x = g x) : AdmO a g :=
  IsBigO.congr' hf h EventuallyEq.rfl

theorem admO_iff {a : ℕ} {f : E3 → ℝ} :
    AdmO a f ↔ ∃ C R : ℝ, ∀ x : E3, R < ‖x‖ → |f x| ≤ C / ‖x‖ ^ a := by
  unfold AdmO
  rw [isBigO_iff]
  refine exists_congr fun C => ?_
  rw [(atTop_basis_Ioi.cobounded_of_norm (E := E3)).eventually_iff]
  simp only [true_and, mem_preimage, mem_Ioi, Real.norm_eq_abs, abs_pow, abs_inv, abs_norm,
    inv_pow, div_eq_mul_inv]

theorem adm_eventually {p : E3 → Prop} {R : ℝ} (h : ∀ x : E3, R < ‖x‖ → p x) :
    ∀ᶠ x in Bornology.cobounded E3, p x :=
  (atTop_basis_Ioi.cobounded_of_norm (E := E3)).eventually_iff.2 ⟨R, trivial, fun _ hx => h _ hx⟩

theorem adm_exists_of_eventually {p : E3 → Prop} (h : ∀ᶠ x in Bornology.cobounded E3, p x) :
    ∃ R : ℝ, ∀ x : E3, R < ‖x‖ → p x := by
  obtain ⟨R, -, hR⟩ := (atTop_basis_Ioi.cobounded_of_norm (E := E3)).eventually_iff.1 h
  exact ⟨R, fun _ hx => hR hx⟩

theorem AdmO.tendsto {a : ℕ} (ha : a ≠ 0) {f : E3 → ℝ} (hf : AdmO a f) :
    Tendsto f (Bornology.cobounded E3) (𝓝 0) := by
  refine IsBigO.trans_tendsto hf ?_
  have h : Tendsto (fun x : E3 => ‖x‖⁻¹) (Bornology.cobounded E3) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  simpa [ha] using h.pow a

theorem admO_zero_of_tendsto {f : E3 → ℝ} {c : ℝ}
    (hf : Tendsto f (Bornology.cobounded E3) (𝓝 c)) : AdmO 0 f := by
  unfold AdmO
  simpa using hf.isBigO_one ℝ

/-! ### Derivative rules for `pd univ` -/

theorem adm_pd_add {f g : E3 → ℝ} {x : E3} (i : Fin 3) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd univ i (fun y => f y + g y) x = pd univ i f x + pd univ i g x := by
  simp only [pd, fderivWithin_univ]
  rw [fderiv_fun_add hf hg]; rfl

theorem adm_pd_sub {f g : E3 → ℝ} {x : E3} (i : Fin 3) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd univ i (fun y => f y - g y) x = pd univ i f x - pd univ i g x := by
  simp only [pd, fderivWithin_univ]
  rw [fderiv_fun_sub hf hg]; rfl

theorem adm_pd_mul {f g : E3 → ℝ} {x : E3} (i : Fin 3) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd univ i (fun y => f y * g y) x = pd univ i f x * g x + f x * pd univ i g x := by
  simp only [pd, fderivWithin_univ]
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem adm_pd_const_mul {f : E3 → ℝ} {x : E3} (i : Fin 3) (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    pd univ i (fun y => c * f y) x = c * pd univ i f x := by
  simp only [pd, fderivWithin_univ]
  rw [fderiv_const_mul hf]; rfl

theorem adm_pd_sum {f : Fin 3 → E3 → ℝ} {x : E3} (i : Fin 3)
    (hf : ∀ l, DifferentiableAt ℝ (f l) x) :
    pd univ i (fun y => ∑ l, f l y) x = ∑ l, pd univ i (f l) x := by
  simp only [pd, fderivWithin_univ]
  rw [fderiv_fun_sum fun l _ => hf l]
  simp

theorem adm_pd_sub_const {f : E3 → ℝ} (i : Fin 3) (c : ℝ) :
    pd univ i (fun y => f y - c) = pd univ i f := by
  funext x
  simp only [pd, fderivWithin_univ, fderiv_sub_const]

theorem adm_pd_const {x : E3} (i : Fin 3) (c : ℝ) : pd univ i (fun _ => c) x = 0 := by
  simp [pd]

theorem adm_pd_coord {x : E3} (i j : Fin 3) :
    pd univ i (fun y : E3 => y j) x = if i = j then 1 else 0 := by
  have h : HasFDerivAt (fun y : E3 => y j) (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
  simp only [pd, fderivWithin_univ, h.fderiv]
  simp [eq_comm]

theorem adm_pd_congr {f g : E3 → ℝ} {x : E3} (i : Fin 3) (h : f =ᶠ[𝓝 x] g) :
    pd univ i f x = pd univ i g x := by
  simp only [pd, fderivWithin_univ, h.fderiv_eq]

theorem adm_pd_contDiffAt {f : E3 → ℝ} {x : E3} (i : Fin 3) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (pd univ i f) x := by
  have : pd univ i f = fun y => fderiv ℝ f y (bv i) := by
    funext y; simp [pd]
  rw [this]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem adm_pd_comm {f : E3 → ℝ} {x : E3} (i j : Fin 3) (hf : ContDiffAt ℝ ∞ f x) :
    pd univ i (pd univ j f) x = pd univ j (pd univ i f) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ i j : Fin 3, pd univ i (pd univ j f) x = fderiv ℝ (fderiv ℝ f) x (bv i) (bv j) := by
    intro i j
    have : pd univ j f = fun y => fderiv ℝ f y (bv j) := by
      funext y; simp [pd]
    rw [this]
    simp only [pd, fderivWithin_univ]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-! ### Metric at infinity -/

/-- First derivatives `∂ₖ Gᵢⱼ`. -/
def admg1 (G : MetricField) (k i j : Fin 3) : E3 → ℝ := pd univ k (fun y => G y i j)

/-- Second derivatives `∂ₘ∂ₖ Gᵢⱼ`. -/
def admg2 (G : MetricField) (m k i j : Fin 3) : E3 → ℝ := pd univ m (admg1 G k i j)

/-- The derivative part of the Christoffel symbols. -/
def admT (G : MetricField) (l i j : Fin 3) (x : E3) : ℝ :=
  admg1 G i l j x + admg1 G j l i x - admg1 G l i j x

/-- Linearised Ricci tensor. -/
def admL (G : MetricField) (i j : Fin 3) (x : E3) : ℝ :=
  (1 / 2) * ∑ k, (admg2 G k i k j x + admg2 G k j k i x - admg2 G k k i j x - admg2 G j i k k x)

theorem adm_christoffel_eq (G : MetricField) (k i j : Fin 3) :
    christoffel univ G k i j = fun x => (1 / 2) * ∑ l, (G x)⁻¹ k l * admT G l i j x := rfl

section
variable {G : MetricField}

theorem adm_g0 (hAF : AsymptoticTo 1 G) (i j : Fin 3) :
    AdmO 1 (fun x => G x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  obtain ⟨C, R, h⟩ := hAF i j
  exact admO_iff.2 ⟨C, R, fun x hx => by simpa using (h x hx).1⟩

theorem adm_g1 (hAF : AsymptoticTo 1 G) (k i j : Fin 3) : AdmO 2 (admg1 G k i j) := by
  obtain ⟨C, R, h⟩ := hAF i j
  refine admO_iff.2 ⟨C, R, fun x hx => ?_⟩
  have := (h x hx).2.1 k
  rwa [adm_pd_sub_const] at this

theorem adm_g2 (hAF : AsymptoticTo 1 G) (m k i j : Fin 3) : AdmO 3 (admg2 G m k i j) := by
  obtain ⟨C, R, h⟩ := hAF i j
  refine admO_iff.2 ⟨C, R, fun x hx => ?_⟩
  have := (h x hx).2.2 m k
  rwa [adm_pd_sub_const] at this

theorem adm_G_tendsto (hAF : AsymptoticTo 1 G) :
    Tendsto G (Bornology.cobounded E3) (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h := ((adm_g0 hAF i j).tendsto one_ne_zero).add_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  simpa using h

theorem adm_H_tendsto (hAF : AsymptoticTo 1 G) (i j : Fin 3) :
    Tendsto (fun x => (G x)⁻¹ i j) (Bornology.cobounded E3)
      (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) := by
  have hG := adm_G_tendsto hAF
  have h1 : Tendsto (fun x => (G x).det) (Bornology.cobounded E3) (𝓝 1) := by
    have := ((continuous_id.matrix_det).tendsto (1 : Matrix (Fin 3) (Fin 3) ℝ)).comp hG
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun x => (G x).adjugate) (Bornology.cobounded E3) (𝓝 1) := by
    have := ((continuous_id.matrix_adjugate).tendsto (1 : Matrix (Fin 3) (Fin 3) ℝ)).comp hG
    simpa [Function.comp_def] using this
  have h3 : Tendsto (fun x => (G x).adjugate i j) (Bornology.cobounded E3)
      (𝓝 ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) :=
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 i)) j
  have h4 := (h1.inv₀ one_ne_zero).mul h3
  simpa [Matrix.inv_def, Ring.inverse_eq_inv] using h4

theorem adm_H0 (hAF : AsymptoticTo 1 G) (i j : Fin 3) : AdmO 0 (fun x => (G x)⁻¹ i j) :=
  admO_zero_of_tendsto (adm_H_tendsto hAF i j)

theorem adm_isUnit_det {x : E3} (h : (G x).PosDef) : IsUnit (G x).det := by
  exact h.det_pos.ne'.isUnit

theorem adm_H1 (hG : ∀ᶠ x in Bornology.cobounded E3, SmoothMetricAt G x)
    (hAF : AsymptoticTo 1 G) (i j : Fin 3) :
    AdmO 1 (fun x => (G x)⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
  have h : AdmO 1 (fun x => ∑ l, (G x)⁻¹ i l *
      (G x l j - (1 : Matrix (Fin 3) (Fin 3) ℝ) l j)) :=
    AdmO.sum fun l => (adm_H0 hAF i l).mul (adm_g0 hAF l j)
  refine h.neg.congr ?_
  filter_upwards [hG] with x hx
  have h1 : (G x)⁻¹ * (G x - 1) = 1 - (G x)⁻¹ := by
    rw [mul_sub, Matrix.nonsing_inv_mul _ (adm_isUnit_det hx.posDef.self_of_nhds), mul_one]
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.mul_apply] at h2
  simp only [Matrix.sub_apply] at h2
  rw [h2]; ring

theorem adm_H_contDiffAt {x : E3} (hx : SmoothMetricAt G x) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (fun y => (G y)⁻¹ i j) x := by
  have hs := hx.smooth
  have hdet : ContDiffAt ℝ ∞ (fun y => (G y).det) x := by
    simp only [Matrix.det_fin_three]
    fun_prop (disch := assumption)
  have hadj : ContDiffAt ℝ ∞ (fun y => (G y).adjugate i j) x := by
    simp only [Matrix.adjugate_fin_three]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (hdet.inv hx.posDef.self_of_nhds.det_pos.ne').mul hadj

theorem adm_dH_eq {x : E3} (hx : SmoothMetricAt G x) (m i j : Fin 3) :
    pd univ m (fun y => (G y)⁻¹ i j) x
      = - ∑ a, ∑ b, (G x)⁻¹ i a * admg1 G m a b x * (G x)⁻¹ b j := by
  have hu := adm_isUnit_det hx.posDef.self_of_nhds
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => admg1 G m a b x
  let D' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => pd univ m (fun y => (G y)⁻¹ a b) x
  have hG1 : ∀ a b, DifferentiableAt ℝ (fun y => G y a b) x := fun a b =>
    (hx.smooth a b).differentiableAt (by simp)
  have hH1 : ∀ a b, DifferentiableAt ℝ (fun y => (G y)⁻¹ a b) x := fun a b =>
    (adm_H_contDiffAt hx a b).differentiableAt (by simp)
  have h1 : D * (G x)⁻¹ + G x * D' = 0 := by
    ext a b
    have h2 : pd univ m (fun y => ∑ l, G y a l * (G y)⁻¹ l b) x = 0 := by
      rw [← adm_pd_const (x := x) m ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b)]
      refine adm_pd_congr m ?_
      filter_upwards [hx.posDef] with y hy
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ (adm_isUnit_det hy)]
    rw [adm_pd_sum m fun l => (hG1 a l).fun_mul (hH1 l b)] at h2
    simp only [adm_pd_mul m (hG1 _ _) (hH1 _ _), Finset.sum_add_distrib] at h2
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact h2
  have h3 : D' = -((G x)⁻¹ * D * (G x)⁻¹) := by
    have h4 : G x * D' = -(D * (G x)⁻¹) := (neg_eq_of_add_eq_zero_right h1).symm
    calc D' = (G x)⁻¹ * (G x * D') := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      _ = _ := by rw [h4, Matrix.mul_neg, Matrix.mul_assoc]
  have h5 := congrFun (congrFun h3 i) j
  rw [Matrix.neg_apply, Matrix.mul_apply] at h5
  simp only [Matrix.mul_apply, Finset.sum_mul] at h5
  rw [Finset.sum_comm] at h5
  exact h5

theorem adm_dH (hG : ∀ᶠ x in Bornology.cobounded E3, SmoothMetricAt G x)
    (hAF : AsymptoticTo 1 G) (m i j : Fin 3) :
    AdmO 2 (pd univ m (fun y => (G y)⁻¹ i j)) := by
  have h : AdmO 2 (fun x => ∑ a, ∑ b, (G x)⁻¹ i a * admg1 G m a b x * (G x)⁻¹ b j) :=
    AdmO.sum fun a => AdmO.sum fun b =>
      ((adm_H0 hAF i a).mul (adm_g1 hAF m a b)).mul (adm_H0 hAF b j)
  refine h.neg.congr ?_
  filter_upwards [hG] with x hx
  exact (adm_dH_eq hx m i j).symm

theorem adm_T (hAF : AsymptoticTo 1 G) (l i j : Fin 3) : AdmO 2 (admT G l i j) :=
  ((adm_g1 hAF i l j).add (adm_g1 hAF j l i)).sub (adm_g1 hAF l i j)

theorem adm_Gamma (hAF : AsymptoticTo 1 G) (k i j : Fin 3) :
    AdmO 2 (christoffel univ G k i j) := by
  rw [adm_christoffel_eq]
  exact (AdmO.sum fun l => (adm_H0 hAF k l).mul (adm_T hAF l i j)).const_mul _

theorem adm_g1_contDiffAt {x : E3} (hx : SmoothMetricAt G x) (k i j : Fin 3) :
    ContDiffAt ℝ ∞ (admg1 G k i j) x := adm_pd_contDiffAt k (hx.smooth i j)

theorem adm_g1_diff {x : E3} (hx : SmoothMetricAt G x) (k i j : Fin 3) :
    DifferentiableAt ℝ (admg1 G k i j) x := (adm_g1_contDiffAt hx k i j).differentiableAt (by simp)

theorem adm_g2_contDiffAt {x : E3} (hx : SmoothMetricAt G x) (m k i j : Fin 3) :
    ContDiffAt ℝ ∞ (admg2 G m k i j) x := adm_pd_contDiffAt m (adm_g1_contDiffAt hx k i j)

theorem adm_dT {x : E3} (hx : SmoothMetricAt G x) (m l i j : Fin 3) :
    pd univ m (admT G l i j) x
      = admg2 G m i l j x + admg2 G m j l i x - admg2 G m l i j x := by
  unfold admT
  rw [adm_pd_sub m ((adm_g1_diff hx _ _ _).fun_add (adm_g1_diff hx _ _ _)) (adm_g1_diff hx _ _ _),
    adm_pd_add m (adm_g1_diff hx _ _ _) (adm_g1_diff hx _ _ _)]
  rfl

theorem adm_dGamma_eq {x : E3} (hx : SmoothMetricAt G x) (m k i j : Fin 3) :
    pd univ m (christoffel univ G k i j) x
      = (1 / 2) * ∑ l, (pd univ m (fun y => (G y)⁻¹ k l) x * admT G l i j x
        + (G x)⁻¹ k l * (admg2 G m i l j x + admg2 G m j l i x - admg2 G m l i j x)) := by
  have hH1 : ∀ a b, DifferentiableAt ℝ (fun y => (G y)⁻¹ a b) x := fun a b =>
    (adm_H_contDiffAt hx a b).differentiableAt (by simp)
  have hT : ∀ l, DifferentiableAt ℝ (admT G l i j) x := fun l =>
    ((adm_g1_diff hx _ _ _).fun_add (adm_g1_diff hx _ _ _)).fun_sub (adm_g1_diff hx _ _ _)
  have hsum : DifferentiableAt ℝ (fun y => ∑ l, (G y)⁻¹ k l * admT G l i j y) x :=
    DifferentiableAt.fun_sum fun l _ => (hH1 k l).fun_mul (hT l)
  rw [adm_christoffel_eq, adm_pd_const_mul m _ hsum,
    adm_pd_sum m fun l => (hH1 k l).fun_mul (hT l)]
  simp only [adm_pd_mul m (hH1 k _) (hT _), adm_dT hx]

theorem adm_dGamma (hG : ∀ᶠ x in Bornology.cobounded E3, SmoothMetricAt G x)
    (hAF : AsymptoticTo 1 G) (m k i j : Fin 3) :
    AdmO 4 (fun x => pd univ m (christoffel univ G k i j) x
      - (1 / 2) * (admg2 G m i k j x + admg2 G m j k i x - admg2 G m k i j x)) := by
  have hS : ∀ l, AdmO 3 (fun x => admg2 G m i l j x + admg2 G m j l i x - admg2 G m l i j x) :=
    fun l => ((adm_g2 hAF m i l j).add (adm_g2 hAF m j l i)).sub (adm_g2 hAF m l i j)
  have h : AdmO 4 (fun x => (1 / 2) * ∑ l, (pd univ m (fun y => (G y)⁻¹ k l) x * admT G l i j x
        + ((G x)⁻¹ k l - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) *
          (admg2 G m i l j x + admg2 G m j l i x - admg2 G m l i j x))) :=
    (AdmO.sum fun l => ((adm_dH hG hAF m k l).mul (adm_T hAF l i j)).add
      ((adm_H1 hG hAF k l).mul (hS l))).const_mul _
  refine h.congr ?_
  filter_upwards [hG] with x hx
  rw [adm_dGamma_eq hx]
  simp only [sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem adm_symm {x : E3} (hx : SmoothMetricAt G x) (i j : Fin 3) :
    (fun y => G y i j) =ᶠ[𝓝 x] fun y => G y j i := by
  filter_upwards [hx.posDef] with y hy
  have := hy.isHermitian.apply i j
  simpa using this.symm

theorem adm_g1_symm {x : E3} (hx : SmoothMetricAt G x) (k i j : Fin 3) :
    admg1 G k i j x = admg1 G k j i x := adm_pd_congr k (adm_symm hx i j)

theorem adm_g2_symm {x : E3} (hx : ∀ᶠ y in 𝓝 x, SmoothMetricAt G y) (m k i j : Fin 3) :
    admg2 G m k i j x = admg2 G m k j i x := by
  refine adm_pd_congr m ?_
  filter_upwards [hx] with y hy
  exact adm_g1_symm hy k i j

theorem adm_g2_comm {x : E3} (hx : SmoothMetricAt G x) (m k i j : Fin 3) :
    admg2 G m k i j x = admg2 G k m i j x := adm_pd_comm m k (hx.smooth i j)

/-- `Ric = L + O(|x|⁻⁴)`. -/
theorem adm_ricci_lin (hG : ∀ᶠ x in Bornology.cobounded E3, SmoothMetricAt G x)
    (hG' : ∀ᶠ x in Bornology.cobounded E3, ∀ᶠ y in 𝓝 x, SmoothMetricAt G y)
    (hAF : AsymptoticTo 1 G) (i j : Fin 3) :
    AdmO 4 (fun x => ricci univ G i j x - admL G i j x) := by
  have h1 := AdmO.sum fun k => adm_dGamma hG hAF k k i j
  have h2 := AdmO.sum fun k => adm_dGamma hG hAF j k i k
  have h3 : AdmO 4 (fun x => ∑ k, ∑ l, (christoffel univ G k k l x * christoffel univ G l i j x
        - christoffel univ G k j l x * christoffel univ G l i k x)) :=
    AdmO.sum fun k => AdmO.sum fun l => ((adm_Gamma hAF k k l).mul (adm_Gamma hAF l i j)).sub
      ((adm_Gamma hAF k j l).mul (adm_Gamma hAF l i k))
  refine ((h1.sub h2).add h3).congr ?_
  filter_upwards [hG'] with x hx
  have hs : ∀ k, admg2 G j k k i x = admg2 G j k i k x := fun k => adm_g2_symm hx j k k i
  simp only [ricci, admL, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  ring

theorem adm_L (hG : ∀ᶠ x in Bornology.cobounded E3, SmoothMetricAt G x)
    (hG' : ∀ᶠ x in Bornology.cobounded E3, ∀ᶠ y in 𝓝 x, SmoothMetricAt G y)
    (hAF : AsymptoticTo 1 G) (i j : Fin 3) (hRic : AdmO 4 (ricci univ G i j)) :
    AdmO 4 (admL G i j) := by
  refine (hRic.sub (adm_ricci_lin hG hG' hAF i j)).congr (Eventually.of_forall fun x => ?_)
  ring

end

end StaticUniqueness
