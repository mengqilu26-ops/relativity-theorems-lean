import KerrCauchyHorizon.Tortoise

/-! # Boyer–Lindquist form, and the change of coordinates in the interior -/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

theorem kerrG_apply_interior (σ M a : ℝ) (p v w : E4) :
    kerrG σ M a p v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 +
      kerrH M a p * (σ * v 0 + kerrN σ a p 0 * v 1 + kerrN σ a p 1 * v 2 + kerrN σ a p 2 * v 3) *
        (σ * w 0 + kerrN σ a p 0 * w 1 + kerrN σ a p 1 * w 2 + kerrN σ a p 2 * w 3) := by
  simp only [kerrG, eta, kerrL, tens, dx, etaSign, Fin.sum_univ_four, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    PiLp.proj_apply, Matrix.cons_val]
  ring

/-- The pullback of the Kerr–Schild form by `(t, r, n) ↦ ksPt σ a t r n`, as a bilinear identity. -/
theorem kerrG_ksPt_apply {σ M a t r : ℝ} {n : E3} (hσ : σ ^ 2 = 1) (hr : 0 < r)
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {v w : E4} {dt dr d0 d1 d2 et er e0 e1 e2 : ℝ}
    (hd : n 0 * d0 + n 1 * d1 + n 2 * d2 = 0) (he : n 0 * e0 + n 1 * e1 + n 2 * e2 = 0)
    (v0 : v 0 = dt) (v1 : v 1 = dr * n 0 + r * d0 - σ * a * d1)
    (v2 : v 2 = dr * n 1 + r * d1 + σ * a * d0) (v3 : v 3 = dr * n 2 + r * d2)
    (w0 : w 0 = et) (w1 : w 1 = er * n 0 + r * e0 - σ * a * e1)
    (w2 : w 2 = er * n 1 + r * e1 + σ * a * e0) (w3 : w 3 = er * n 2 + r * e2) :
    kerrG σ M a (ksPt σ a t r n) v w =
      -(dt * et) + dr * er + r ^ 2 * (d0 * e0 + d1 * e1 + d2 * e2) + a ^ 2 * (d0 * e0 + d1 * e1)
      + σ * a * (dr * (n 1 * e0 - n 0 * e1) + er * (n 1 * d0 - n 0 * d1))
      + 2 * M * r / (r ^ 2 + a ^ 2 * n 2 ^ 2) *
        (σ * dt + dr + σ * a * (n 1 * d0 - n 0 * d1)) *
        (σ * et + er + σ * a * (n 1 * e0 - n 0 * e1)) := by
  have hR : kerrR a (ksPt σ a t r n) = r := kerrR_ksPt hσ hr hn
  have hN : kerrN σ a (ksPt σ a t r n) = n := kerrN_ksPt hσ hr hn
  have hH : kerrH M a (ksPt σ a t r n) = 2 * M * r / (r ^ 2 + a ^ 2 * n 2 ^ 2) := by
    have : (ksPt σ a t r n) 3 / r = n 2 := by simp [ksPt, hr.ne']
    rw [kerrH, kerrS, hR, this]; ring
  have L1 : n 0 * v 1 + n 1 * v 2 + n 2 * v 3 = dr + σ * a * (n 1 * d0 - n 0 * d1) := by
    rw [v1, v2, v3]; linear_combination dr * hn + r * hd
  have L2 : n 0 * w 1 + n 1 * w 2 + n 2 * w 3 = er + σ * a * (n 1 * e0 - n 0 * e1) := by
    rw [w1, w2, w3]; linear_combination er * hn + r * he
  rw [kerrG_apply_interior, hN, hH]
  have E1 : σ * v 0 + n 0 * v 1 + n 1 * v 2 + n 2 * v 3
      = σ * dt + dr + σ * a * (n 1 * d0 - n 0 * d1) := by rw [v0]; linear_combination L1
  have E2 : σ * w 0 + n 0 * w 1 + n 1 * w 2 + n 2 * w 3
      = σ * et + er + σ * a * (n 1 * e0 - n 0 * e1) := by rw [w0]; linear_combination L2
  rw [E1, E2, v0, v1, v2, v3, w0, w1, w2, w3]
  linear_combination dr * er * hn + dr * r * he + er * r * hd + a ^ 2 * (d0 * e0 + d1 * e1) * hσ

theorem hasFDerivAt_pi_interior {G : E4 → E4} {L : E4 →L[ℝ] E4} {q : E4} (h : HasFDerivAt G L q)
    (i : Fin 4) : HasFDerivAt (fun x ↦ G x i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q h

/-- Differentiation of `ksPt` composed with coordinate functions. -/
theorem fderiv_ksPt_comp {σ a : ℝ} {t r n0 n1 n2 : E4 → ℝ} {t' r' n0' n1' n2' : E4 →L[ℝ] ℝ}
    {q : E4} (ht : HasFDerivAt t t' q) (hr : HasFDerivAt r r' q) (h0 : HasFDerivAt n0 n0' q)
    (h1 : HasFDerivAt n1 n1' q) (h2 : HasFDerivAt n2 n2' q) {F : E4 → E4}
    (hF : F =ᶠ[𝓝 q] fun x ↦ ksPt σ a (t x) (r x) !₂[n0 x, n1 x, n2 x]) :
    DifferentiableAt ℝ F q ∧ ∀ v, fderiv ℝ F q v 0 = t' v ∧
      fderiv ℝ F q v 1 = r' v * n0 q + r q * n0' v - σ * a * n1' v ∧
      fderiv ℝ F q v 2 = r' v * n1 q + r q * n1' v + σ * a * n0' v ∧
      fderiv ℝ F q v 3 = r' v * n2 q + r q * n2' v := by
  set G : E4 → E4 := fun x ↦ ksPt σ a (t x) (r x) !₂[n0 x, n1 x, n2 x] with hG
  have g0 : HasFDerivAt (fun x ↦ G x 0) t' q := by simpa [hG, ksPt] using ht
  have g1 : HasFDerivAt (fun x ↦ G x 1) (r q • n0' + n0 q • r' - (σ * a) • n1') q := by
    convert (hr.mul h0).sub (h1.const_mul (σ * a)) using 1
    funext x; simp [hG, ksPt]
  have g2 : HasFDerivAt (fun x ↦ G x 2) (r q • n1' + n1 q • r' + (σ * a) • n0') q := by
    convert (hr.mul h1).add (h0.const_mul (σ * a)) using 1
    funext x; simp [hG, ksPt]
  have g3 : HasFDerivAt (fun x ↦ G x 3) (r q • n2' + n2 q • r') q := by
    convert (hr.mul h2) using 1
    funext x; simp [hG, ksPt]
  have hd : DifferentiableAt ℝ G q := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    exacts [g0.differentiableAt, g1.differentiableAt, g2.differentiableAt, g3.differentiableAt]
  have hc := hasFDerivAt_pi_interior hd.hasFDerivAt
  rw [hF.fderiv_eq]
  refine ⟨hd.congr_of_eventuallyEq hF, fun v ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa using DFunLike.congr_fun ((hc 0).unique g0) v
  · have := DFunLike.congr_fun ((hc 1).unique g1) v
    simp at this
    rw [this]; ring
  · have := DFunLike.congr_fun ((hc 2).unique g2) v
    simp at this
    rw [this]; ring
  · have := DFunLike.congr_fun ((hc 3).unique g3) v
    simp at this
    rw [this]; ring

theorem kerrBL_apply_interior (M a : ℝ) (q v w : E4) :
    kerrBL M a q v w =
      -(1 - 2 * M * q 1 / (q 1 ^ 2 + a ^ 2 * Real.cos (q 2) ^ 2)) * (v 0 * w 0)
      - (2 * M * a * q 1 * Real.sin (q 2) ^ 2 / (q 1 ^ 2 + a ^ 2 * Real.cos (q 2) ^ 2)) *
        (v 0 * w 3 + v 3 * w 0)
      + ((q 1 ^ 2 + a ^ 2 * Real.cos (q 2) ^ 2) / Delta M a (q 1)) * (v 1 * w 1)
      + (q 1 ^ 2 + a ^ 2 * Real.cos (q 2) ^ 2) * (v 2 * w 2)
      + ((q 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 * q 1 * Real.sin (q 2) ^ 2 /
          (q 1 ^ 2 + a ^ 2 * Real.cos (q 2) ^ 2)) * Real.sin (q 2) ^ 2) * (v 3 * w 3) := by
  simp only [kerrBL, tens, dx, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    PiLp.proj_apply]

/-! ### The transition maps in both directions -/

/-- The transition map from version `σ` to version `-σ` of the Kerr–Schild coordinates. -/
def ksTrans (σ M a : ℝ) (p : E4) : E4 :=
  ksPt (-σ) a (p 0 - 2 * σ * timeShift M a (kerrR a p)) (kerrR a p)
    !₂[Real.cos (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 0
        - Real.sin (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 1,
       Real.sin (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 0
        + Real.cos (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 1, kerrN σ a p 2]

theorem inToOut_eq_ksTrans (M a : ℝ) : inToOut M a = ksTrans 1 M a := by
  funext p
  simp only [inToOut, ksTrans, mul_one]

theorem rot_norm (ψ : ℝ) {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    (Real.cos ψ * x - Real.sin ψ * y) ^ 2 + (Real.sin ψ * x + Real.cos ψ * y) ^ 2 + z ^ 2 = 1 := by
  linear_combination h + (x ^ 2 + y ^ 2) * Real.sin_sq_add_cos_sq ψ

theorem neg_sq_one {σ : ℝ} (hσ : σ ^ 2 = 1) : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]

theorem kerrR_ksTrans {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    kerrR a (ksTrans σ M a p) = kerrR a p :=
  kerrR_ksPt (neg_sq_one hσ) hr (rot_norm (-2 * σ * angleShift M a (kerrR a p)) (kerrN_norm hσ hr))

theorem kerrN_ksTrans {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    kerrN (-σ) a (ksTrans σ M a p) =
      !₂[Real.cos (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 0
        - Real.sin (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 1,
       Real.sin (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 0
        + Real.cos (-2 * σ * angleShift M a (kerrR a p)) * kerrN σ a p 1, kerrN σ a p 2] :=
  kerrN_ksPt (neg_sq_one hσ) hr (rot_norm (-2 * σ * angleShift M a (kerrR a p)) (kerrN_norm hσ hr))

theorem ksTrans_zero (σ M a : ℝ) (p : E4) :
    ksTrans σ M a p 0 = p 0 - 2 * σ * timeShift M a (kerrR a p) := by
  simp [ksTrans, ksPt]

theorem ksTrans_ksTrans {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (hr : 0 < kerrR a p) :
    ksTrans (-σ) M a (ksTrans σ M a p) = p := by
  conv_lhs => rw [ksTrans]
  rw [kerrN_ksTrans hσ hr, kerrR_ksTrans hσ hr, ksTrans_zero, neg_neg]
  conv_rhs => rw [← ksPt_kerrN hσ hr]
  have hψ : -2 * -σ * angleShift M a (kerrR a p) = -(-2 * σ * angleShift M a (kerrR a p)) := by ring
  rw [hψ, Real.cos_neg, Real.sin_neg]
  set ψ := -2 * σ * angleShift M a (kerrR a p)
  have hsc := Real.sin_sq_add_cos_sq ψ
  congr 1
  · ring
  · ext i
    fin_cases i
    · simp
      linear_combination kerrN σ a p 0 * hsc
    · simp
      linear_combination kerrN σ a p 1 * hsc
    · simp

theorem ksTrans_mem {σ M a : ℝ} {p : E4} (hσ : σ ^ 2 = 1) (ha : 0 < |a|) (haM : |a| < M)
    (hp : p ∈ interior M a) : ksTrans σ M a p ∈ interior M a := by
  have hr : 0 < kerrR a p := interior_subset_kerrDomain ha haM hp
  change rMinus M a < kerrR a (ksTrans σ M a p) ∧ kerrR a (ksTrans σ M a p) < rPlus M a
  rw [kerrR_ksTrans hσ hr]
  exact hp

theorem kerrR_inToOut {M a : ℝ} {p : E4} (hr : 0 < kerrR a p) :
    kerrR a (inToOut M a p) = kerrR a p := by
  rw [inToOut_eq_ksTrans]
  exact kerrR_ksTrans (one_pow 2) hr

theorem Delta_ne_zero_of_mem {M a : ℝ} {p : E4} (haM : |a| < M) (hp : p ∈ interior M a) :
    Delta M a (kerrR a p) ≠ 0 := (Delta_neg haM hp).ne

theorem contDiffOn_timeShift {M a : ℝ} :
    ContDiffOn ℝ ∞ (timeShift M a) (Ioo (rMinus M a) (rPlus M a)) := by
  unfold timeShift
  refine contDiffOn_const.mul ((contDiffOn_const.mul (ContDiffOn.log ?_ ?_)).sub
    (contDiffOn_const.mul (ContDiffOn.log ?_ ?_)))
  · exact contDiffOn_id.sub contDiffOn_const
  · exact fun x hx ↦ (sub_neg.2 hx.2).ne
  · exact contDiffOn_id.sub contDiffOn_const
  · exact fun x hx ↦ (sub_pos.2 hx.1).ne'

theorem contDiffOn_angleShift {M a : ℝ} :
    ContDiffOn ℝ ∞ (angleShift M a) (Ioo (rMinus M a) (rPlus M a)) := by
  unfold angleShift
  refine contDiffOn_const.mul ((ContDiffOn.log ?_ ?_).sub (ContDiffOn.log ?_ ?_))
  · exact contDiffOn_id.sub contDiffOn_const
  · exact fun x hx ↦ (sub_neg.2 hx.2).ne
  · exact contDiffOn_id.sub contDiffOn_const
  · exact fun x hx ↦ (sub_pos.2 hx.1).ne'

theorem contDiffOn_ksPt_comp {σ a : ℝ} {t r n0 n1 n2 : E4 → ℝ} {s : Set E4}
    (ht : ContDiffOn ℝ ∞ t s) (hr : ContDiffOn ℝ ∞ r s) (h0 : ContDiffOn ℝ ∞ n0 s)
    (h1 : ContDiffOn ℝ ∞ n1 s) (h2 : ContDiffOn ℝ ∞ n2 s) :
    ContDiffOn ℝ ∞ (fun x ↦ ksPt σ a (t x) (r x) !₂[n0 x, n1 x, n2 x]) s := by
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa [ksPt] using ht
  · simpa [ksPt] using (hr.mul h0).sub (contDiffOn_const.mul h1)
  · simpa [ksPt] using (hr.mul h1).add (contDiffOn_const.mul h0)
  · simpa [ksPt] using hr.mul h2

theorem contDiffOn_inToOut {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    ContDiffOn ℝ ∞ (inToOut M a) (interior M a) := by
  rw [inToOut_eq_ksTrans]
  have hsub := interior_subset_kerrDomain ha haM
  have hR : ContDiffOn ℝ ∞ (kerrR a) (interior M a) := (contDiffOn_kerrR a).mono hsub
  have hN := fun i ↦ (contDiffOn_kerrN 1 a i).mono hsub
  have hT : ContDiffOn ℝ ∞ (fun p ↦ timeShift M a (kerrR a p)) (interior M a) :=
    contDiffOn_timeShift.comp hR fun p hp ↦ hp
  have hA : ContDiffOn ℝ ∞ (fun p ↦ -2 * 1 * angleShift M a (kerrR a p)) (interior M a) :=
    contDiffOn_const.mul (contDiffOn_angleShift.comp hR fun p hp ↦ hp)
  have h0 : ContDiffOn ℝ ∞ (fun p : E4 ↦ p 0) (interior M a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn
  exact contDiffOn_ksPt_comp (h0.sub (contDiffOn_const.mul hT)) hR
    ((hA.cos.mul (hN 0)).sub (hA.sin.mul (hN 1))) ((hA.sin.mul (hN 0)).add (hA.cos.mul (hN 1)))
    (hN 2)

theorem injOn_inToOut {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    InjOn (inToOut M a) (interior M a) := by
  rw [inToOut_eq_ksTrans]
  exact LeftInvOn.injOn (f₁' := ksTrans (-1) M a) fun p hp ↦
    ksTrans_ksTrans (one_pow 2) (interior_subset_kerrDomain ha haM hp)

theorem image_inToOut {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) :
    inToOut M a '' interior M a = interior M a := by
  rw [inToOut_eq_ksTrans]
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ksTrans_mem (one_pow 2) ha haM hp
  · intro p hp
    have h1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    refine ⟨ksTrans (-1) M a p, ksTrans_mem h1 ha haM hp, ?_⟩
    have := ksTrans_ksTrans (M := M) h1 (interior_subset_kerrDomain ha haM hp)
    rwa [neg_neg] at this

/-- Points of the interior that approach the Cauchy horizon in outgoing coordinates have
advanced time tending to infinity: this is the component of the Cauchy horizon that emanates from
future timelike infinity. -/
theorem tendsto_advancedTime {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) {q : E4}
    (hq : q ∈ cauchyHorizon M a) :
    Tendsto (advancedTime a) (comap (inToOut M a) (𝓝 q) ⊓ 𝓟 (interior M a)) atTop := by
  set l := comap (inToOut M a) (𝓝 q) ⊓ 𝓟 (interior M a) with hl
  have hF : Tendsto (inToOut M a) l (𝓝 q) := tendsto_comap.mono_left inf_le_left
  have hI : ∀ᶠ p in l, p ∈ interior M a := mem_inf_of_right (mem_principal_self _)
  have h0 : Tendsto (fun p ↦ inToOut M a p 0) l (𝓝 (q 0)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.tendsto q).comp hF
  have hR : Tendsto (kerrR a) l (𝓝 (rMinus M a)) := by
    have h1 := ((continuous_kerrR a).tendsto q).comp hF
    rw [show kerrR a q = rMinus M a from hq] at h1
    refine h1.congr' ?_
    filter_upwards [hI] with p hp
    exact kerrR_inToOut (interior_subset_kerrDomain ha haM hp)
  have hR' : Tendsto (kerrR a) l (𝓝[>] (rMinus M a)) :=
    tendsto_nhdsWithin_iff.2 ⟨hR, hI.mono fun p hp ↦ hp.1⟩
  have hT : Tendsto (fun p ↦ 2 * tortoise M a (kerrR a p)) l atTop :=
    ((tendsto_tortoise_rMinus ha haM).comp hR').const_mul_atTop two_pos
  refine ((h0.sub hR).add_atTop hT).congr fun p ↦ ?_
  rw [inToOut_eq_ksTrans, ksTrans_zero, advancedTime, tortoise]
  ring

/-- The algebraic identity behind `kerrG_blToKS`. -/
private theorem bl_algebra {σ M a r D s c sf cf v0 v1 v2 v3 w0 w1 w2 w3 : ℝ} (hσ : σ ^ 2 = 1) (hr : 0 < r)
    (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hD0 : D ≠ 0)
    (hθ : s ^ 2 + c ^ 2 = 1) (hf : sf ^ 2 + cf ^ 2 = 1) {F G : ℝ} (hF : F = v3 + σ * (a / D * v1))
    (hG : G = w3 + σ * (a / D * w1)) :
    -((v0 + σ * (2 * M * r / D * v1)) * (w0 + σ * (2 * M * r / D * w1))) + v1 * w1
      + r ^ 2 * ((c * cf * v2 - s * sf * F) * (c * cf * w2 - s * sf * G)
        + (c * sf * v2 + s * cf * F) * (c * sf * w2 + s * cf * G) + (-s * v2) * (-s * w2))
      + a ^ 2 * ((c * cf * v2 - s * sf * F) * (c * cf * w2 - s * sf * G)
        + (c * sf * v2 + s * cf * F) * (c * sf * w2 + s * cf * G))
      + σ * a * (v1 * (s * sf * (c * cf * w2 - s * sf * G) - s * cf * (c * sf * w2 + s * cf * G))
        + w1 * (s * sf * (c * cf * v2 - s * sf * F) - s * cf * (c * sf * v2 + s * cf * F)))
      + 2 * M * r / (r ^ 2 + a ^ 2 * c ^ 2) *
        (σ * (v0 + σ * (2 * M * r / D * v1)) + v1
          + σ * a * (s * sf * (c * cf * v2 - s * sf * F) - s * cf * (c * sf * v2 + s * cf * F))) *
        (σ * (w0 + σ * (2 * M * r / D * w1)) + w1
          + σ * a * (s * sf * (c * cf * w2 - s * sf * G) - s * cf * (c * sf * w2 + s * cf * G)))
      = -(1 - 2 * M * r / (r ^ 2 + a ^ 2 * c ^ 2)) * (v0 * w0)
      - (2 * M * a * r * s ^ 2 / (r ^ 2 + a ^ 2 * c ^ 2)) * (v0 * w3 + v3 * w0)
      + ((r ^ 2 + a ^ 2 * c ^ 2) / D) * (v1 * w1)
      + (r ^ 2 + a ^ 2 * c ^ 2) * (v2 * w2)
      + ((r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * s ^ 2 / (r ^ 2 + a ^ 2 * c ^ 2)) * s ^ 2)
        * (v3 * w3) := by
  have P1 : (c * cf * v2 - s * sf * F) * (c * cf * w2 - s * sf * G)
        + (c * sf * v2 + s * cf * F) * (c * sf * w2 + s * cf * G)
      = c ^ 2 * v2 * w2 + s ^ 2 * F * G := by
    linear_combination (c ^ 2 * v2 * w2 + s ^ 2 * F * G) * hf
  have P2 : s * sf * (c * cf * v2 - s * sf * F) - s * cf * (c * sf * v2 + s * cf * F)
      = -(s ^ 2 * F) := by linear_combination -(s ^ 2 * F) * hf
  have P3 : s * sf * (c * cf * w2 - s * sf * G) - s * cf * (c * sf * w2 + s * cf * G)
      = -(s ^ 2 * G) := by linear_combination -(s ^ 2 * G) * hf
  have P4 : (-s * v2) * (-s * w2) = s ^ 2 * v2 * w2 := by ring
  rw [P1, P2, P3, P4, hF, hG]
  have hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := by positivity
  have hs : s ^ 2 = 1 - c ^ 2 := by linear_combination hθ
  rw [hs]
  clear P1 P2 P3 P4 hF hG hs hθ hf
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * M * r := ⟨_, rfl⟩
  have e1 : 2 * M * a * r = K * a := by rw [hK]; ring
  have e2 : 2 * M * a ^ 2 * r = K * a ^ 2 := by rw [hK]; ring
  rw [e1, e2, ← hK]
  have hD' : D = r ^ 2 - K + a ^ 2 := by rw [hD, hK]
  have hK' : K = r ^ 2 + a ^ 2 - D := by rw [hD']; ring
  clear hD hK hD' e1 e2
  subst hK'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hσ.trans (one_pow 2).symm) with h | h <;> subst h <;> field_simp <;> ring

/-- The algebraic identity behind `inToOut_isometry`. -/
private theorem io_algebra {M a r D C S x y z dt dr dx dy dz et ex ey ez er : ℝ} (hr : 0 < r)
    (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hD0 : D ≠ 0)
    (hψ : S ^ 2 + C ^ 2 = 1) (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) {F G m0 m1 T U : ℝ}
    (hT : T = dt - 2 * (2 * M * r / D * dr)) (hU : U = et - 2 * (2 * M * r / D * er))
    (hF : F = -2 * (a / D * dr)) (hG : G = -2 * (a / D * er))
    (h0 : m0 = C * x - S * y) (h1 : m1 = S * x + C * y) :
    -(T * U) + dr * er
      + r ^ 2 * ((C * dx - S * dy - m1 * F) * (C * ex - S * ey - m1 * G)
        + (S * dx + C * dy + m0 * F) * (S * ex + C * ey + m0 * G) + dz * ez)
      + a ^ 2 * ((C * dx - S * dy - m1 * F) * (C * ex - S * ey - m1 * G)
        + (S * dx + C * dy + m0 * F) * (S * ex + C * ey + m0 * G))
      + -1 * a * (dr * (m1 * (C * ex - S * ey - m1 * G) - m0 * (S * ex + C * ey + m0 * G))
        + er * (m1 * (C * dx - S * dy - m1 * F) - m0 * (S * dx + C * dy + m0 * F)))
      + 2 * M * r / (r ^ 2 + a ^ 2 * z ^ 2) *
        (-1 * T + dr
          + -1 * a * (m1 * (C * dx - S * dy - m1 * F) - m0 * (S * dx + C * dy + m0 * F))) *
        (-1 * U + er
          + -1 * a * (m1 * (C * ex - S * ey - m1 * G) - m0 * (S * ex + C * ey + m0 * G)))
      = -(dt * et) + dr * er + r ^ 2 * (dx * ex + dy * ey + dz * ez) + a ^ 2 * (dx * ex + dy * ey)
      + 1 * a * (dr * (y * ex - x * ey) + er * (y * dx - x * dy))
      + 2 * M * r / (r ^ 2 + a ^ 2 * z ^ 2) * (1 * dt + dr + 1 * a * (y * dx - x * dy)) *
        (1 * et + er + 1 * a * (y * ex - x * ey)) := by
  have hm : m0 ^ 2 + m1 ^ 2 = 1 - z ^ 2 := by
    rw [h0, h1]; linear_combination hn + (x ^ 2 + y ^ 2) * hψ
  have Q : ∀ ex ey, m1 * (C * ex - S * ey) - m0 * (S * ex + C * ey) = y * ex - x * ey := by
    intro ex ey
    rw [h0, h1]; linear_combination (y * ex - x * ey) * hψ
  have P1 : (C * dx - S * dy - m1 * F) * (C * ex - S * ey - m1 * G)
        + (S * dx + C * dy + m0 * F) * (S * ex + C * ey + m0 * G)
      = dx * ex + dy * ey - F * (y * ex - x * ey) - G * (y * dx - x * dy)
        + F * G * (1 - z ^ 2) := by
    linear_combination (dx * ex + dy * ey) * hψ + F * G * hm - F * Q ex ey - G * Q dx dy
  have P2 : m1 * (C * dx - S * dy - m1 * F) - m0 * (S * dx + C * dy + m0 * F)
      = (y * dx - x * dy) - F * (1 - z ^ 2) := by linear_combination Q dx dy - F * hm
  have P3 : m1 * (C * ex - S * ey - m1 * G) - m0 * (S * ex + C * ey + m0 * G)
      = (y * ex - x * ey) - G * (1 - z ^ 2) := by linear_combination Q ex ey - G * hm
  rw [P1, P2, P3]
  generalize y * dx - x * dy = o
  generalize y * ex - x * ey = o'
  have hS : r ^ 2 + a ^ 2 * z ^ 2 ≠ 0 := by positivity
  clear P1 P2 P3 Q hm h0 h1 hn hψ
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * M * r := ⟨_, rfl⟩
  rw [← hK] at hT hU ⊢
  have hK' : K = r ^ 2 + a ^ 2 - D := by rw [hD, hK]; ring
  clear hD hK
  subst hK' hT hU hF hG
  field_simp
  ring

/-- The map from Boyer–Lindquist to Kerr–Schild coordinates pulls `kerrG` back to the
Boyer–Lindquist form of the Kerr metric, in every block `Δ ≠ 0` of `r > 0`. So `kerrG` *is* the Kerr
metric. -/
theorem kerrG_blToKS {σ M a : ℝ} {q : E4} (hσ : σ ^ 2 = 1) (haM : |a| < M) (hr : 0 < q 1)
    (hΔ : Delta M a (q 1) ≠ 0) :
    DifferentiableAt ℝ (blToKS σ M a) q ∧
    ∀ v w, kerrG σ M a (blToKS σ M a q) (fderiv ℝ (blToKS σ M a) q v)
      (fderiv ℝ (blToKS σ M a) q w) = kerrBL M a q v w := by
  have hx : ∀ i : Fin 4, HasFDerivAt (fun x : E4 ↦ x i) (EuclideanSpace.proj (𝕜 := ℝ) i) q :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hT := (hasDerivAt_timeShift haM hΔ).comp_hasFDerivAt q (hx 1)
  have hA := (hasDerivAt_angleShift haM hΔ).comp_hasFDerivAt q (hx 1)
  have ht := (hx 0).add (hT.const_mul σ)
  have hφ := (hx 3).add (hA.const_mul σ)
  have h0 := (hx 2).sin.mul hφ.cos
  have h1 := (hx 2).sin.mul hφ.sin
  obtain ⟨hd, hv⟩ := fderiv_ksPt_comp (σ := σ) (a := a) (F := blToKS σ M a) ht (hx 1) h0 h1
    (hx 2).cos (Eventually.of_forall fun x ↦ rfl)
  refine ⟨hd, fun v w ↦ ?_⟩
  obtain ⟨v0, v1, v2, v3⟩ := hv v
  obtain ⟨w0, w1, w2, w3⟩ := hv w
  have hθ := Real.sin_sq_add_cos_sq (q 2)
  have hf := Real.sin_sq_add_cos_sq (q 3 + σ * angleShift M a (q 1))
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, PiLp.proj_apply] at v0 v1 v2 v3 w0 w1 w2 w3
  rw [blToKS]
  set f := q 3 + σ * angleShift M a (q 1) with hfdef
  set θ := q 2 with hθdef
  have hn : (!₂[Real.sin θ * Real.cos f, Real.sin θ * Real.sin f, Real.cos θ] : E3) 0 ^ 2
      + (!₂[Real.sin θ * Real.cos f, Real.sin θ * Real.sin f, Real.cos θ] : E3) 1 ^ 2
      + (!₂[Real.sin θ * Real.cos f, Real.sin θ * Real.sin f, Real.cos θ] : E3) 2 ^ 2 = 1 := by
    simp
    linear_combination hθ + Real.sin θ ^ 2 * hf
  rw [kerrG_ksPt_apply hσ hr hn (dt := v 0 + σ * (2 * M * q 1 / Delta M a (q 1) * v 1))
    (dr := v 1)
    (d0 := Real.cos θ * Real.cos f * v 2
      - Real.sin θ * Real.sin f * (v 3 + σ * (a / Delta M a (q 1) * v 1)))
    (d1 := Real.cos θ * Real.sin f * v 2
      + Real.sin θ * Real.cos f * (v 3 + σ * (a / Delta M a (q 1) * v 1)))
    (d2 := -Real.sin θ * v 2)
    (et := w 0 + σ * (2 * M * q 1 / Delta M a (q 1) * w 1)) (er := w 1)
    (e0 := Real.cos θ * Real.cos f * w 2
      - Real.sin θ * Real.sin f * (w 3 + σ * (a / Delta M a (q 1) * w 1)))
    (e1 := Real.cos θ * Real.sin f * w 2
      + Real.sin θ * Real.cos f * (w 3 + σ * (a / Delta M a (q 1) * w 1)))
    (e2 := -Real.sin θ * w 2) ?_ ?_ v0 ?_ ?_ ?_ w0 ?_ ?_ ?_, kerrBL_apply_interior]
  · exact bl_algebra (D := Delta M a (q 1)) hσ hr rfl hΔ hθ hf rfl rfl
  · simp
    linear_combination Real.sin θ * Real.cos θ * v 2 * hf
  · simp
    linear_combination Real.sin θ * Real.cos θ * w 2 * hf
  · rw [v1]; simp; ring
  · rw [v2]; simp; ring
  · rw [v3]; simp
  · rw [w1]; simp; ring
  · rw [w2]; simp; ring
  · rw [w3]; simp

set_option maxHeartbeats 400000 in
/-- The transition map is an isometry from the ingoing to the outgoing form of the Kerr metric. -/
theorem inToOut_isometry {M a : ℝ} (ha : 0 < |a|) (haM : |a| < M) {p : E4}
    (hp : p ∈ interior M a) (v w : E4) :
    kerrG (-1) M a (inToOut M a p) (fderiv ℝ (inToOut M a) p v) (fderiv ℝ (inToOut M a) p w)
      = kerrG 1 M a p v w := by
  have hr : 0 < kerrR a p := interior_subset_kerrDomain ha haM hp
  have hΔ := Delta_ne_zero_of_mem haM hp
  have hD : kerrDomain a ∈ 𝓝 p := (isOpen_kerrDomain a).mem_nhds hr
  have hR : HasFDerivAt (kerrR a) (fderiv ℝ (kerrR a) p) p :=
    (((contDiffOn_kerrR a).contDiffAt hD).differentiableAt (by simp)).hasFDerivAt
  have hN : ∀ i, HasFDerivAt (fun p ↦ kerrN 1 a p i) (fderiv ℝ (fun p ↦ kerrN 1 a p i) p) p :=
    fun i ↦ (((contDiffOn_kerrN 1 a i).contDiffAt hD).differentiableAt (by simp)).hasFDerivAt
  have hx : HasFDerivAt (fun x : E4 ↦ x 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  have hn : kerrN 1 a p 0 ^ 2 + kerrN 1 a p 1 ^ 2 + kerrN 1 a p 2 ^ 2 = 1 :=
    kerrN_norm (one_pow 2) hr
  -- the derivative of `|n|² = 1`
  have hdn : ∀ u, kerrN 1 a p 0 * fderiv ℝ (fun p ↦ kerrN 1 a p 0) p u
      + kerrN 1 a p 1 * fderiv ℝ (fun p ↦ kerrN 1 a p 1) p u
      + kerrN 1 a p 2 * fderiv ℝ (fun p ↦ kerrN 1 a p 2) p u = 0 := by
    intro u
    have h1 := (((hN 0).mul (hN 0)).add ((hN 1).mul (hN 1))).add ((hN 2).mul (hN 2))
    have h2 : HasFDerivAt (fun _ : E4 ↦ (1 : ℝ)) (0 : E4 →L[ℝ] ℝ) p := hasFDerivAt_const _ _
    have h3 := h1.unique (h2.congr_of_eventuallyEq (by
      filter_upwards [hD] with x hx
      have := kerrN_norm (σ := 1) (one_pow 2) hx
      simp only [Pi.add_apply, Pi.mul_apply]
      linear_combination this))
    have h4 := DFunLike.congr_fun h3 u
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply] at h4
    linear_combination h4 / 2
  -- the source, written in coordinates `(t, r, n)`
  have hid := (fderiv_ksPt_comp (σ := 1) (a := a) (F := fun x ↦ x) hx hR (hN 0) (hN 1) (hN 2) (by
    filter_upwards [hD] with x hx
    have h : (!₂[kerrN 1 a x 0, kerrN 1 a x 1, kerrN 1 a x 2] : E3) = kerrN 1 a x := by
      ext i; fin_cases i <;> simp
    rw [h, ksPt_kerrN (one_pow 2) hx])).2
  simp only [fderiv_fun_id, ContinuousLinearMap.id_apply] at hid
  obtain ⟨v0, v1, v2, v3⟩ := hid v
  obtain ⟨w0, w1, w2, w3⟩ := hid w
  have key := kerrG_ksPt_apply (M := M) (t := p 0) (one_pow 2) hr hn (hdn v) (hdn w) v0
    (by rw [v1]) (by rw [v2]) (by rw [v3]) w0 (by rw [w1]) (by rw [w2]) (by rw [w3])
  rw [ksPt_kerrN (one_pow 2) hr] at key
  rw [key]
  clear key v0 v1 v2 v3 w0 w1 w2 w3 hid
  -- the image
  have hT := (hasDerivAt_timeShift haM hΔ).comp_hasFDerivAt p hR
  have hA := (hasDerivAt_angleShift haM hΔ).comp_hasFDerivAt p hR
  have ht := hx.sub (hT.const_mul 2)
  have hψ := hA.const_mul (-2)
  have h0 := (hψ.cos.mul (hN 0)).sub (hψ.sin.mul (hN 1))
  have h1 := (hψ.sin.mul (hN 0)).add (hψ.cos.mul (hN 1))
  have hv := (fderiv_ksPt_comp (σ := -1) (a := a) (F := inToOut M a) ht hR h0 h1
    (hN 2) (Eventually.of_forall fun x ↦ rfl)).2
  obtain ⟨v0, v1, v2, v3⟩ := hv v
  obtain ⟨w0, w1, w2, w3⟩ := hv w
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, _root_.add_apply,
    _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul, PiLp.proj_apply] at v0 v1 v2 v3 w0 w1 w2 w3
  have hsc := Real.sin_sq_add_cos_sq (-2 * angleShift M a (kerrR a p))
  rw [show inToOut M a p = ksPt (-1) a (p 0 - 2 * timeShift M a (kerrR a p)) (kerrR a p)
    !₂[Real.cos (-2 * angleShift M a (kerrR a p)) * kerrN 1 a p 0
        - Real.sin (-2 * angleShift M a (kerrR a p)) * kerrN 1 a p 1,
       Real.sin (-2 * angleShift M a (kerrR a p)) * kerrN 1 a p 0
        + Real.cos (-2 * angleShift M a (kerrR a p)) * kerrN 1 a p 1, kerrN 1 a p 2] from rfl]
  generalize Real.cos (-2 * angleShift M a (kerrR a p)) = C at *
  generalize Real.sin (-2 * angleShift M a (kerrR a p)) = S at *
  set dr := fderiv ℝ (kerrR a) p with hdr
  set dx := fderiv ℝ (fun p ↦ kerrN 1 a p 0) p with hdx
  set dy := fderiv ℝ (fun p ↦ kerrN 1 a p 1) p with hdy
  set dz := fderiv ℝ (fun p ↦ kerrN 1 a p 2) p with hdz
  have hdn' : ∀ u, (C * kerrN 1 a p 0 - S * kerrN 1 a p 1) * (C * dx u - S * dy u
        - (S * kerrN 1 a p 0 + C * kerrN 1 a p 1) * (-2 * (a / Delta M a (kerrR a p) * dr u)))
      + (S * kerrN 1 a p 0 + C * kerrN 1 a p 1) * (S * dx u + C * dy u
        + (C * kerrN 1 a p 0 - S * kerrN 1 a p 1) * (-2 * (a / Delta M a (kerrR a p) * dr u)))
      + kerrN 1 a p 2 * dz u = 0 := by
    intro u
    linear_combination hdn u + (kerrN 1 a p 0 * dx u + kerrN 1 a p 1 * dy u) * hsc
  have hn' : (!₂[C * kerrN 1 a p 0 - S * kerrN 1 a p 1, S * kerrN 1 a p 0 + C * kerrN 1 a p 1,
        kerrN 1 a p 2] : E3) 0 ^ 2
      + (!₂[C * kerrN 1 a p 0 - S * kerrN 1 a p 1, S * kerrN 1 a p 0 + C * kerrN 1 a p 1,
        kerrN 1 a p 2] : E3) 1 ^ 2
      + (!₂[C * kerrN 1 a p 0 - S * kerrN 1 a p 1, S * kerrN 1 a p 0 + C * kerrN 1 a p 1,
        kerrN 1 a p 2] : E3) 2 ^ 2 = 1 := by
    simp
    linear_combination hn + (kerrN 1 a p 0 ^ 2 + kerrN 1 a p 1 ^ 2) * hsc
  rw [kerrG_ksPt_apply (σ := -1) (by norm_num) hr hn' (dr := dr v) (er := dr w)
    (d0 := C * dx v - S * dy v
      - (S * kerrN 1 a p 0 + C * kerrN 1 a p 1) * (-2 * (a / Delta M a (kerrR a p) * dr v)))
    (d1 := S * dx v + C * dy v
      + (C * kerrN 1 a p 0 - S * kerrN 1 a p 1) * (-2 * (a / Delta M a (kerrR a p) * dr v)))
    (d2 := dz v)
    (e0 := C * dx w - S * dy w
      - (S * kerrN 1 a p 0 + C * kerrN 1 a p 1) * (-2 * (a / Delta M a (kerrR a p) * dr w)))
    (e1 := S * dx w + C * dy w
      + (C * kerrN 1 a p 0 - S * kerrN 1 a p 1) * (-2 * (a / Delta M a (kerrR a p) * dr w)))
    (e2 := dz w) ?_ ?_ v0 ?_ ?_ ?_ w0 ?_ ?_ ?_]
  · simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact io_algebra (D := Delta M a (kerrR a p)) (dt := v 0) (et := w 0) (dr := dr v)
      (er := dr w) (dx := dx v) (dy := dy v) (dz := dz v) (ex := dx w) (ey := dy w) (ez := dz w)
      hr rfl hΔ hsc hn rfl rfl rfl rfl rfl rfl
  · simpa using hdn' v
  · simpa using hdn' w
  · rw [v1]; simp; ring
  · rw [v2]; simp; ring
  · rw [v3]; simp
  · rw [w1]; simp; ring
  · rw [w2]; simp; ring
  · rw [w3]; simp

end KerrCH
