import Birkhoff.Defs
/-! # Coordinate curvature: basic facts and covariance under diffeomorphisms -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsLorentzForm.nondegenerate {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) {u : E}
    (hu : ∀ w, B u w = 0) : u = 0 := by
  obtain ⟨v, hv, h⟩ := hB.exists_timelike
  by_contra hne
  have h1 := h u (by rw [hB.symm]; exact hu v) hne
  rw [hu u] at h1
  exact lt_irrefl _ h1

theorem isInvertible_of_nondegenerate {B : E →L[ℝ] E →L[ℝ] ℝ}
    (h : ∀ u, (∀ w, B u w = 0) → u = 0) : B.IsInvertible := by
  have hinj : Function.Injective (B : E →ₗ[ℝ] (E →L[ℝ] ℝ)) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    refine h u fun w ↦ ?_
    have : B u = 0 := hu
    rw [this]; rfl
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (B : E →ₗ[ℝ] (E →L[ℝ] ℝ)) hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext u w
  rfl

theorem IsLorentzForm.isInvertible {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) :
    B.IsInvertible := isInvertible_of_nondegenerate fun _ hu ↦ hB.nondegenerate hu

/-- In a Lorentzian form, the orthogonal complement of *every* timelike vector is positive. -/
theorem IsLorentzForm.pos_of_orthogonal {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) {v w : E}
    (hv : B v v < 0) (hvw : B v w = 0) (hw : w ≠ 0) : 0 < B w w := by
  obtain ⟨v₀, hv₀, h⟩ := hB.exists_timelike
  by_contra hle
  push Not at hle
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hb : B v₀ v ≠ 0 := fun h0 ↦ absurd (h v h0 hv0) (not_lt.2 hv.le)
  have hwv : B w v = 0 := by rw [hB.symm]; exact hvw
  have hz0 : B v₀ ((B v₀ w) • v - (B v₀ v) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]; ring
  have hzz : B ((B v₀ w) • v - (B v₀ v) • w) ((B v₀ w) • v - (B v₀ v) • w)
      = (B v₀ w) ^ 2 * B v v + (B v₀ v) ^ 2 * B w w := by
    simp only [map_sub, map_smul, smul_eq_mul, sub_apply,
      smul_apply, hvw, hwv]; ring
  have hz : (B v₀ w) • v - (B v₀ v) • w ≠ 0 := by
    intro hz
    have h1 : B v ((B v₀ w) • v - (B v₀ v) • w) = 0 := by rw [hz, map_zero]
    simp only [map_sub, map_smul, smul_eq_mul, hvw, mul_zero, sub_zero] at h1
    have h2 : B v₀ w = 0 := (mul_eq_zero.1 h1).resolve_right hv.ne
    rw [h2, zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at hz
    exact hz.elim hb hw
  have h3 := h _ hz0 hz
  rw [hzz] at h3
  nlinarith [mul_nonneg (sq_nonneg (B v₀ w)) (neg_nonneg.2 hv.le),
    mul_nonneg (sq_nonneg (B v₀ v)) (neg_nonneg.2 hle)]

/-- Being Lorentzian is an open condition among symmetric forms. -/
theorem IsLorentzForm.eventually {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : ContinuousAt G x)
    (hx : IsLorentzForm (G x)) (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) :
    ∀ᶠ y in 𝓝 x, IsLorentzForm (G y) := by
  obtain ⟨v₀, hv₀, h⟩ := hx.exists_timelike
  have hc : ∀ u : E × E → E, Continuous u → ∀ v : E × E → E, Continuous v → ∀ w : E,
      ContinuousAt (fun z : E × E ↦ G z.1 (u z) (v z)) (x, w) := by
    intro u hu v hv w
    have h1 : ContinuousAt (fun z : E × E ↦ G z.1) (x, w) :=
      ContinuousAt.comp (f := Prod.fst) (g := G) hG continuousAt_fst
    exact (h1.clm_apply hu.continuousAt).clm_apply hv.continuousAt
  have hc0 : ContinuousAt (fun y ↦ G y v₀ v₀) x :=
    (hG.clm_apply continuousAt_const).clm_apply continuousAt_const
  have h0 : ∀ᶠ y in 𝓝 x, G y v₀ v₀ < 0 := hc0.eventually_lt continuousAt_const hv₀
  have key : ∀ᶠ y in 𝓝 x, ∀ w ∈ Metric.sphere (0 : E) 1,
      0 < G y w w - 2 / G y v₀ v₀ * (G y v₀ w) ^ 2 := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hw0 : w ≠ 0 := by
      rintro rfl; simp at hw
    have hcont : ContinuousAt (fun z : E × E ↦
        G z.1 z.2 z.2 - 2 / G z.1 v₀ v₀ * (G z.1 v₀ z.2) ^ 2) (x, w) := by
      refine (hc _ continuous_snd _ continuous_snd w).sub (ContinuousAt.mul ?_ ?_)
      · exact continuousAt_const.div (hc _ continuous_const _ continuous_const w) hv₀.ne
      · exact (hc _ continuous_const _ continuous_snd w).pow 2
    refine ContinuousAt.eventually_lt (f := fun _ ↦ (0 : ℝ)) continuousAt_const hcont ?_
    show 0 < G x w w - 2 / G x v₀ v₀ * (G x v₀ w) ^ 2
    set a := G x v₀ v₀ with ha
    set b := G x v₀ w with hb
    have hwv : G x w v₀ = b := hx.symm _ _
    have e1 : G x v₀ (w - (b / a) • v₀) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul, ← ha, ← hb]
      field_simp [hv₀.ne]; ring
    have e2 : G x (w - (b / a) • v₀) (w - (b / a) • v₀) = G x w w - b ^ 2 / a := by
      simp only [map_sub, map_smul, smul_eq_mul, sub_apply,
        smul_apply, ← ha, ← hb, hwv]
      field_simp [hv₀.ne]; ring
    have e3 : 2 / a * b ^ 2 = b ^ 2 / a + b ^ 2 / a := by ring
    have e4 : b ^ 2 / a ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv₀.le
    rcases eq_or_ne (w - (b / a) • v₀) 0 with h5 | h5
    · rw [h5] at e2
      simp only [map_zero] at e2
      have h6 : b ≠ 0 := by
        rintro h6
        rw [h6, zero_div, zero_smul, sub_zero] at h5
        exact hw0 h5
      have h7 : b ^ 2 / a < 0 := div_neg_of_pos_of_neg (by positivity) hv₀
      rw [e3]; linarith
    · have h6 := h _ e1 h5
      rw [e2] at h6
      rw [e3]; linarith
  filter_upwards [hs, h0, key] with y hsy h0y hky
  refine ⟨hsy, v₀, h0y, fun w hvw hw ↦ ?_⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1 := hky (‖w‖⁻¹ • w) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, smul_eq_mul, smul_apply, hvw, mul_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
  have h2 : 0 < ‖w‖⁻¹ := inv_pos.2 hn
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 h2.le) h2.le

theorem apply_inverse {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B.IsInvertible) (φ : E →L[ℝ] ℝ) :
    B (B.inverse φ) = φ := hB.self_apply_inverse φ

theorem inverse_apply {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : B.IsInvertible) (u : E) :
    B.inverse (B u) = u := hB.inverse_apply_self u

theorem apply_christoffel {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : (G x).IsInvertible)
    (u v w : E) : G x (christoffel G x u v) w = koszul G x u v w := by
  rw [christoffel_apply, apply_inverse hG]

/-- The Christoffel symbols are characterised by the Koszul formula. -/
theorem christoffel_eq_of {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : (G x).IsInvertible)
    {u v z : E} (h : ∀ w, G x z w = koszul G x u v w) : christoffel G x u v = z := by
  rw [christoffel_apply, ← ContinuousLinearMap.ext h, inverse_apply hG]

namespace CoordAux

theorem fderiv_apply₂ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : F → E →L[ℝ] E →L[ℝ] W} {x : F} (hG : DifferentiableAt ℝ G x)
    (v w : E) (u : F) : fderiv ℝ (fun y ↦ G y v w) x u = fderiv ℝ G x u v w := by
  have h : HasFDerivAt G (fderiv ℝ G x) x := hG.hasFDerivAt
  have h1 := h.clm_apply (hasFDerivAt_const v x)
  have h2 := h1.clm_apply (hasFDerivAt_const w x)
  rw [h2.fderiv]; simp

theorem contDiffAt_clm {D V W : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ∞ω} {f : D → V →L[ℝ] W} {x : D}
    (h : ∀ y, ContDiffAt ℝ n (fun x ↦ f x y) x) : ContDiffAt ℝ n f x := by
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  exact fun y ↦ (h y).contDiffWithinAt

theorem koszul_symm {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : DifferentiableAt ℝ G x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) (u v : E) :
    koszul G x u v = koszul G x v u := by
  ext w
  have h1 : fderiv ℝ G x w u v = fderiv ℝ G x w v u := by
    rw [← fderiv_apply₂ hG, ← fderiv_apply₂ hG]
    have : (fun y ↦ G y u v) =ᶠ[𝓝 x] fun y ↦ G y v u := hs.mono fun y hy ↦ hy u v
    rw [this.fderiv_eq]
  rw [koszul_apply, koszul_apply, h1]; ring

theorem contDiffAt_koszul {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : ContDiffAt ℝ ∞ G x)
    (u : E) : ContDiffAt ℝ ∞ (fun y ↦ koszul G y u) x := by
  refine contDiffAt_clm fun v ↦ contDiffAt_clm fun w ↦ ?_
  have h1 : ∀ a b c : E, ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ G y a b c) x := by
    intro a b c
    have h2 : ContDiffAt ℝ ∞ (fun y ↦ fderiv ℝ G y a) x :=
      (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  simp only [koszul_apply]
  exact contDiffAt_const.mul (((h1 _ _ _).add (h1 _ _ _)).sub (h1 _ _ _))

end CoordAux

theorem christoffel_symm {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : DifferentiableAt ℝ G x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, G y u v = G y v u) (u v : E) :
    christoffel G x u v = christoffel G x v u := by
  rw [christoffel_apply, christoffel_apply, CoordAux.koszul_symm hG hs]

theorem contDiffAt_christoffel {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : ContDiffAt ℝ ∞ G x)
    (hi : (G x).IsInvertible) (u : E) : ContDiffAt ℝ ∞ (fun y ↦ christoffel G y u) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ (G y).inverse) x :=
    (hi.contDiffAt_map_inverse (n := ∞)).comp x hG
  exact h1.clm_comp (CoordAux.contDiffAt_koszul hG u)

theorem contDiffAt_christoffel_apply {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : ContDiffAt ℝ ∞ G x)
    (hi : (G x).IsInvertible) (u v : E) :
    ContDiffAt ℝ ∞ (fun y ↦ christoffel G y u v) x :=
  (contDiffAt_christoffel hG hi u).clm_apply contDiffAt_const

/-- The Ricci tensor only depends on the germ of the metric. -/
theorem ricci_congr {G G' : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (h : G =ᶠ[𝓝 x] G') (v w : E) :
    ricci G x v w = ricci G' x v w := by
  have h1 : ∀ᶠ y in 𝓝 x, ∀ u, christoffel G y u = christoffel G' y u := by
    filter_upwards [h.eventually_nhds] with y hy u
    have hd : fderiv ℝ G y = fderiv ℝ G' y := Filter.EventuallyEq.fderiv_eq hy
    have hk : koszul G y u = koszul G' y u := by
      ext v w; rw [koszul_apply, koszul_apply, hd]
    rw [christoffel, christoffel, hk, hy.self_of_nhds]
  have h2 : curvature G x v w = curvature G' x v w := by
    have e1 : (fun y ↦ christoffel G y v w) =ᶠ[𝓝 x] fun y ↦ christoffel G' y v w :=
      h1.mono fun y hy ↦ by simp only [hy]
    have e2 : (fun y ↦ christoffel G y w) =ᶠ[𝓝 x] fun y ↦ christoffel G' y w :=
      h1.mono fun y hy ↦ by simp only [hy]
    rw [curvature, curvature, e1.fderiv_eq, e2.fderiv_eq]
    simp only [h1.self_of_nhds]
  rw [ricci, ricci, h2]

namespace CoordAux

theorem hasFDerivAt_comp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : F → W}
    {ψ : E → F} {y : E} (hG : DifferentiableAt ℝ G (ψ y)) (hψ : DifferentiableAt ℝ ψ y) :
    HasFDerivAt (fun y ↦ G (ψ y)) (fderiv ℝ G (ψ y) ∘L fderiv ℝ ψ y) y :=
  hG.hasFDerivAt.comp y hψ.hasFDerivAt

/-- `hasFDerivAt_comp` for bilinear maps (spelled out because of a unification problem). -/
theorem hasFDerivAt_comp₂ {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : F → V →L[ℝ] V →L[ℝ] W}
    {ψ : E → F} {y : E} (hG : DifferentiableAt ℝ G (ψ y)) (hψ : DifferentiableAt ℝ ψ y) :
    HasFDerivAt (fun y ↦ G (ψ y)) (fderiv ℝ G (ψ y) ∘L fderiv ℝ ψ y) y := by
  have h := @hasFDerivAt_comp E _ _ _ F _ _ _ (V →L[ℝ] V →L[ℝ] W) _ _ G ψ y
  have h2 := h (by exact hG) hψ
  exact h2

/-- The derivative of `y ↦ (ψ^* G)_y(v, w)`. -/
theorem fderiv_comp_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : F → F →L[ℝ] F →L[ℝ] W} {ψ : E → F} {y : E}
    (hG : DifferentiableAt ℝ G (ψ y)) (hψ : DifferentiableAt ℝ ψ y)
    (hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) y) (u v w : E) :
    fderiv ℝ (fun y ↦ G (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y w)) y u =
      fderiv ℝ G (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) (fderiv ℝ ψ y w)
      + G (ψ y) (fderiv ℝ (fderiv ℝ ψ) y u v) (fderiv ℝ ψ y w)
      + G (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ (fderiv ℝ ψ) y u w) := by
  have h : HasFDerivAt (fun y ↦ G (ψ y)) (fderiv ℝ G (ψ y) ∘L fderiv ℝ ψ y) y :=
    hasFDerivAt_comp₂ hG hψ
  have hA : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) y) y := hψ2.hasFDerivAt
  have h1 := h.clm_apply (hA.clm_apply (hasFDerivAt_const v y))
  have h2 := h1.clm_apply (hA.clm_apply (hasFDerivAt_const w y))
  rw [h2.fderiv]
  simp
  abel

theorem contDiffAt_pullback {n : ℕ∞ω} {G : F → F →L[ℝ] F →L[ℝ] ℝ} {ψ : E → F} {y : E}
    (hG : ContDiffAt ℝ n G (ψ y)) (hψ : ContDiffAt ℝ (n + 1) ψ y) :
    ContDiffAt ℝ n (fun y ↦ (G (ψ y)).bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y)) y := by
  have hA : ContDiffAt ℝ n (fderiv ℝ ψ) y := hψ.fderiv_right le_rfl
  refine contDiffAt_clm fun a ↦ contDiffAt_clm fun b ↦ ?_
  show ContDiffAt ℝ n (fun y ↦ G (ψ y) (fderiv ℝ ψ y a) (fderiv ℝ ψ y b)) y
  exact ((hG.comp y (hψ.of_le le_self_add)).clm_apply (hA.clm_apply contDiffAt_const)).clm_apply
    (hA.clm_apply contDiffAt_const)

theorem isInvertible_pullback {B : F →L[ℝ] F →L[ℝ] ℝ} {A : E →L[ℝ] F} (hB : B.IsInvertible)
    (hA : A.IsInvertible) : (B.bilinearComp A A).IsInvertible := by
  refine isInvertible_of_nondegenerate fun a ha ↦ ?_
  have h1 : B (A a) = 0 := by
    ext w
    have h : B (A a) (A (A.inverse w)) = 0 := ha (A.inverse w)
    rw [hA.self_apply_inverse] at h
    exact h
  have h2 : A a = 0 := hB.injective (by rw [h1, map_zero])
  exact hA.injective (by rw [h2, map_zero])

/-- The transformation law of the Christoffel symbols. -/
theorem christoffel_comp {G : F → F →L[ℝ] F →L[ℝ] ℝ} {ψ : E → F} {y : E}
    (hG : ContDiffAt ℝ 1 G (ψ y)) (hs : ∀ᶠ z in 𝓝 (ψ y), ∀ u v, G z u v = G z v u)
    (hi : (G (ψ y)).IsInvertible) (hψ : ContDiffAt ℝ 2 ψ y)
    (hψ' : (fderiv ℝ ψ y).IsInvertible) (u v : E) :
    fderiv ℝ ψ y (christoffel
        (fun y ↦ (G (ψ y)).bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y)) y u v) =
      christoffel G (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) + fderiv ℝ (fderiv ℝ ψ) y u v := by
  set G' : E → E →L[ℝ] E →L[ℝ] ℝ :=
    fun y ↦ (G (ψ y)).bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y) with hG'
  have happ : ∀ y a b, G' y a b = G (ψ y) (fderiv ℝ ψ y a) (fderiv ℝ ψ y b) := fun _ _ _ ↦ rfl
  have hA : ContDiffAt ℝ 1 (fderiv ℝ ψ) y := hψ.fderiv_right (by norm_num)
  have hGd : DifferentiableAt ℝ G (ψ y) := hG.differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ y := hψ.differentiableAt (by simp)
  have hAd : DifferentiableAt ℝ (fderiv ℝ ψ) y := hA.differentiableAt (by simp)
  have hG'c : ContDiffAt ℝ 1 G' y := contDiffAt_pullback hG hψ
  have hG'd : DifferentiableAt ℝ G' y := hG'c.differentiableAt (by simp)
  have hsym : ∀ a b, fderiv ℝ (fderiv ℝ ψ) y a b = fderiv ℝ (fderiv ℝ ψ) y b a :=
    hψ.isSymmSndFDerivAt (by simp)
  have hi' : (G' y).IsInvertible := isInvertible_pullback hi hψ'
  have hsy : ∀ a b, G (ψ y) a b = G (ψ y) b a := hs.self_of_nhds
  have hD : ∀ a b c, fderiv ℝ G' y a b c =
      fderiv ℝ G (ψ y) (fderiv ℝ ψ y a) (fderiv ℝ ψ y b) (fderiv ℝ ψ y c)
      + G (ψ y) (fderiv ℝ (fderiv ℝ ψ) y a b) (fderiv ℝ ψ y c)
      + G (ψ y) (fderiv ℝ ψ y b) (fderiv ℝ (fderiv ℝ ψ) y a c) := by
    intro a b c
    rw [← fderiv_apply₂ hG'd]
    exact fderiv_comp_apply hGd hψd hAd a b c
  have hz : christoffel G' y u v = (fderiv ℝ ψ y).inverse
      (christoffel G (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) + fderiv ℝ (fderiv ℝ ψ) y u v) := by
    refine christoffel_eq_of hi' fun w ↦ ?_
    rw [happ, hψ'.self_apply_inverse, map_add, add_apply, apply_christoffel hi, koszul_apply,
      koszul_apply, hD, hD, hD, hsym w u, hsym w v, hsym v u,
      hsy (fderiv ℝ ψ y v) (fderiv ℝ (fderiv ℝ ψ) y u w),
      hsy (fderiv ℝ ψ y u) (fderiv ℝ (fderiv ℝ ψ) y v w)]
    ring
  rw [hz, hψ'.self_apply_inverse]

/-- The Christoffel symbols as a bilinear map. -/
def christoffelL (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := christoffel G x
      map_add' := fun u u' ↦ by
        ext v
        rw [add_apply, christoffel_apply, christoffel_apply, christoffel_apply, ← map_add]
        congr 1; ext w
        simp only [add_apply, koszul_apply, map_add]; ring
      map_smul' := fun c u ↦ by
        ext v
        rw [RingHom.id_apply, smul_apply, christoffel_apply, christoffel_apply, ← map_smul]
        congr 1; ext w
        simp only [smul_apply, koszul_apply, map_smul, smul_eq_mul]; ring }

theorem christoffelL_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) :
    christoffelL G x u v = christoffel G x u v := rfl

theorem contDiffAt_christoffelL {G : E → E →L[ℝ] E →L[ℝ] ℝ} {x : E} (hG : ContDiffAt ℝ ∞ G x)
    (hi : (G x).IsInvertible) : ContDiffAt ℝ ∞ (christoffelL G) x :=
  contDiffAt_clm fun u ↦ contDiffAt_christoffel hG hi u

theorem fderiv_clm_apply_const {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E → V →L[ℝ] W} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : V) (u : E) :
    fderiv ℝ (fun y ↦ f y v) x u = fderiv ℝ f x u v := by
  rw [(hf.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]; simp

/-- Symmetry of the third derivative (first two arguments). -/
theorem third_symm {ψ : E → F} {x : E} (hψ : ContDiffAt ℝ 3 ψ x) (t u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y u v) x t =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y t v) x u := by
  have hA : ContDiffAt ℝ 2 (fderiv ℝ ψ) x := hψ.fderiv_right (by norm_num)
  have hf : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ ψ y v) x := hA.clm_apply contDiffAt_const
  have hf' : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ fderiv ℝ ψ y v)) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have he : ∀ a, (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y a v) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y v) y a := by
    intro a
    filter_upwards [hA.eventually (by simp)] with y hy
    exact (fderiv_clm_apply_const (hy.differentiableAt (by simp)) v a).symm
  rw [(he u).fderiv_eq, (he t).fderiv_eq, fderiv_clm_apply_const hf', fderiv_clm_apply_const hf']
  exact hf.isSymmSndFDerivAt (by simp) t u

/-- Symmetry of the third derivative (last two arguments). -/
theorem third_symm' {ψ : E → F} {x : E} (hψ : ContDiffAt ℝ 3 ψ x) (t u v : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y u v) x t =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y v u) x t := by
  have he : (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y u v) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ ψ) y v u := by
    filter_upwards [hψ.eventually (by simp)] with y hy
    exact (hy.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).isSymmSndFDerivAt (by simp) u v
  rw [he.fderiv_eq]

/-- The derivative of the transformation law of the Christoffel symbols. -/
theorem fderiv_christoffel_comp {G : F → F →L[ℝ] F →L[ℝ] ℝ} {ψ : E → F} {x : E}
    (hG : ContDiffAt ℝ ∞ G (ψ x)) (hs : ∀ᶠ y in 𝓝 (ψ x), ∀ u v, G y u v = G y v u)
    (hi : (G (ψ x)).IsInvertible) (hψ : ContDiffAt ℝ ∞ ψ x)
    (hψ' : (fderiv ℝ ψ x).IsInvertible) {G' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG' : G' = fun y ↦ (G (ψ y)).bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y)) (t u v : E) :
    fderiv ℝ ψ x (fderiv ℝ (fun y ↦ christoffel G' y u v) x t) =
      fderiv ℝ (fun z ↦ christoffel G z (fderiv ℝ ψ x u) (fderiv ℝ ψ x v)) (ψ x) (fderiv ℝ ψ x t)
      + christoffel G (ψ x) (fderiv ℝ (fderiv ℝ ψ) x t u) (fderiv ℝ ψ x v)
      + christoffel G (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ (fderiv ℝ ψ) x t v)
      + fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y u v) x t
      - fderiv ℝ (fderiv ℝ ψ) x t (christoffel G' x u v) := by
  have hψ3 : ContDiffAt ℝ 3 ψ x := contDiffAt_infty.1 hψ 3
  have hA : ContDiffAt ℝ ∞ (fderiv ℝ ψ) x := hψ.fderiv_right (by simp)
  have hC : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) x := hA.fderiv_right (by simp)
  have hG1 : ContDiffAt ℝ 1 G (ψ x) := contDiffAt_infty.1 hG 1
  have hcψ : Filter.Tendsto ψ (𝓝 x) (𝓝 (ψ x)) := hψ.continuousAt
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hev : (fun y ↦ fderiv ℝ ψ y (christoffel G' y u v)) =ᶠ[𝓝 x] fun y ↦
      christoffelL G (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v) + fderiv ℝ (fderiv ℝ ψ) y u v := by
    have e1 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 G (ψ y) := hcψ.eventually (hG1.eventually (by simp))
    have e2 : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 (ψ y), ∀ u v, G z u v = G z v u :=
      hcψ.eventually hs.eventually_nhds
    have e3 : ∀ᶠ y in 𝓝 x, (G (ψ y)).IsInvertible :=
      hcψ.eventually (hG.continuousAt.eventually hi.eventually_nhds)
    have e4 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 ψ y := hψ3.eventually (by simp)
    have e5 : ∀ᶠ y in 𝓝 x, (fderiv ℝ ψ y).IsInvertible :=
      hA.continuousAt.eventually hψ'.eventually_nhds
    filter_upwards [e1, e2, e3, e4, e5] with y h1 h2 h3 h4 h5
    rw [hG', christoffelL_apply]
    exact christoffel_comp h1 h2 h3 (h4.of_le (by norm_num)) h5 u v
  have hG'c : ContDiffAt ℝ ∞ G' x := by
    rw [hG']; exact contDiffAt_pullback hG hψ
  have hG'i : (G' x).IsInvertible := by
    rw [hG']; exact isInvertible_pullback hi hψ'
  have hΓ' : DifferentiableAt ℝ (fun y ↦ christoffel G' y u v) x :=
    (contDiffAt_christoffel_apply hG'c hG'i u v).differentiableAt (by simp)
  have hΛ : DifferentiableAt ℝ (christoffelL G) (ψ x) :=
    (contDiffAt_christoffelL hG hi).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ x := hψ.differentiableAt (by simp)
  have hAd : DifferentiableAt ℝ (fderiv ℝ ψ) x := hA.differentiableAt (by simp)
  have hL : fderiv ℝ (fun y ↦ fderiv ℝ ψ y (christoffel G' y u v)) x t =
      fderiv ℝ (fderiv ℝ ψ) x t (christoffel G' x u v)
      + fderiv ℝ ψ x (fderiv ℝ (fun y ↦ christoffel G' y u v) x t) := by
    rw [(hAd.hasFDerivAt.clm_apply hΓ'.hasFDerivAt).fderiv]
    simp [add_comm]
  have hCd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y u v) x :=
    ((hC.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hΛd : DifferentiableAt ℝ
      (fun y ↦ christoffelL G (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v)) x :=
    (((hasFDerivAt_comp₂ hΛ hψd).clm_apply
      (hAd.hasFDerivAt.clm_apply (hasFDerivAt_const u x))).clm_apply
      (hAd.hasFDerivAt.clm_apply (hasFDerivAt_const v x))).differentiableAt
  have hR : fderiv ℝ (fun y ↦ christoffelL G (ψ y) (fderiv ℝ ψ y u) (fderiv ℝ ψ y v)
        + fderiv ℝ (fderiv ℝ ψ) y u v) x t =
      fderiv ℝ (christoffelL G) (ψ x) (fderiv ℝ ψ x t) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v)
      + christoffelL G (ψ x) (fderiv ℝ (fderiv ℝ ψ) x t u) (fderiv ℝ ψ x v)
      + christoffelL G (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ (fderiv ℝ ψ) x t v)
      + fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y u v) x t := by
    rw [fderiv_fun_add hΛd hCd, add_apply, fderiv_comp_apply hΛ hψd hAd]
  rw [hev.fderiv_eq, hR, ← fderiv_apply₂ hΛ] at hL
  simp only [christoffelL_apply] at hL
  rw [eq_sub_iff_add_eq, hL, add_comm]

/-- The transformation law of the curvature. -/
theorem curvature_comp {G : F → F →L[ℝ] F →L[ℝ] ℝ} {ψ : E → F} {x : E}
    (hG : ContDiffAt ℝ ∞ G (ψ x)) (hs : ∀ᶠ y in 𝓝 (ψ x), ∀ u v, G y u v = G y v u)
    (hi : (G (ψ x)).IsInvertible) (hψ : ContDiffAt ℝ ∞ ψ x)
    (hψ' : (fderiv ℝ ψ x).IsInvertible) {G' : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hG' : G' = fun y ↦ (G (ψ y)).bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y)) (u v w : E) :
    fderiv ℝ ψ x (curvature G' x v w u) =
      curvature G (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x w) (fderiv ℝ ψ x u) := by
  have hψ3 : ContDiffAt ℝ 3 ψ x := contDiffAt_infty.1 hψ 3
  have hψ2 : ContDiffAt ℝ 2 ψ x := contDiffAt_infty.1 hψ 2
  have hG1 : ContDiffAt ℝ 1 G (ψ x) := contDiffAt_infty.1 hG 1
  have hG'c : ContDiffAt ℝ ∞ G' x := by
    rw [hG']; exact contDiffAt_pullback hG hψ
  have hG'i : (G' x).IsInvertible := by
    rw [hG']; exact isInvertible_pullback hi hψ'
  have hB : ∀ a b, fderiv ℝ (fderiv ℝ ψ) x a b = fderiv ℝ (fderiv ℝ ψ) x b a :=
    hψ2.isSymmSndFDerivAt (by simp)
  have hΓ : ∀ a b, christoffel G (ψ x) a b = christoffel G (ψ x) b a :=
    christoffel_symm (hG.differentiableAt (by simp)) hs
  have hT : ∀ a b, fderiv ℝ ψ x (christoffel G' x a b) =
      christoffel G (ψ x) (fderiv ℝ ψ x a) (fderiv ℝ ψ x b) + fderiv ℝ (fderiv ℝ ψ) x a b := by
    intro a b
    rw [hG']; exact christoffel_comp hG1 hs hi hψ2 hψ' a b
  have hadd : ∀ a b c, christoffel G (ψ x) (a + b) c =
      christoffel G (ψ x) a c + christoffel G (ψ x) b c := by
    intro a b c
    simp only [← christoffelL_apply, map_add, add_apply]
  have hC : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y v w) x u =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ ψ) y w u) x v := by
    rw [third_symm hψ3, third_symm' hψ3]
  have hd' : DifferentiableAt ℝ (fun y ↦ christoffel G' y w) x :=
    (contDiffAt_christoffel hG'c hG'i w).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun y ↦ christoffel G y (fderiv ℝ ψ x w)) (ψ x) :=
    (contDiffAt_christoffel hG hi _).differentiableAt (by simp)
  rw [curvature_apply, curvature_apply, ← fderiv_clm_apply_const hd', ← fderiv_clm_apply_const hd,
    map_sub, map_add, map_sub, fderiv_christoffel_comp hG hs hi hψ hψ' hG',
    fderiv_christoffel_comp hG hs hi hψ hψ' hG', hT, hT, hT, hT, hadd, map_add, hC,
    hB (christoffel G' x v w) u, hB w u, hB v u,
    hΓ (fderiv ℝ (fderiv ℝ ψ) x u v) (fderiv ℝ ψ x w)]
  abel

end CoordAux

/-- **Covariance of the Ricci tensor** under a change of coordinates `ψ`. -/
theorem ricci_comp {G : F → F →L[ℝ] F →L[ℝ] ℝ} {ψ : E → F} {x : E}
    (hG : ContDiffAt ℝ ∞ G (ψ x)) (hs : ∀ᶠ y in 𝓝 (ψ x), ∀ u v, G y u v = G y v u)
    (hi : (G (ψ x)).IsInvertible) (hψ : ContDiffAt ℝ ∞ ψ x)
    (hψ' : (fderiv ℝ ψ x).IsInvertible) (u v : E) :
    ricci (fun y ↦ (G (ψ y)).bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y)) x u v =
      ricci G (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) := by
  obtain ⟨A, hA⟩ := id hψ'
  have key : (curvature G (ψ x) (fderiv ℝ ψ x u) (fderiv ℝ ψ x v) : F →ₗ[ℝ] F) =
      A.toLinearEquiv.conj (curvature
        (fun y ↦ (G (ψ y)).bilinearComp (fderiv ℝ ψ y) (fderiv ℝ ψ y)) x u v : E →ₗ[ℝ] E) := by
    ext z
    have h := CoordAux.curvature_comp hG hs hi hψ hψ' rfl (A.symm z) u v
    have hz : fderiv ℝ ψ x (A.symm z) = z := by rw [← hA]; exact A.apply_symm_apply z
    rw [hz] at h
    rw [LinearEquiv.conj_apply]
    refine h.symm.trans ?_
    rw [← hA]; rfl
  rw [ricci, ricci, key, LinearMap.trace_conj']

end Birkhoff
