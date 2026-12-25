/- Geodesics, part 2: the metric in terms of `A, D, M`, its derivatives, the Hamiltonian. -/
import EV.GeodesicAux1

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Geo

/-- phase space `(t, x, P)` with `P` the covariant spatial momentum -/
abbrev Ph := ℝ × E3 × E3
/-- base point -/
def pt (y : Ph) : ℝ × E3 := (y.1, y.2.1)
/-- bounded part of the region -/
def SR (R : ℝ) : Set (ℝ × E3) := {p | 0 ≤ p.1 ∧ ‖p‖ ≤ R}

theorem uniqueDiff_region : UniqueDiffOn ℝ region := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

/-- the information on the background needed for the geodesic equation -/
structure Bg (lam mu : ℝ → ℝ → ℝ) where
  M : ℝ × E3 → ℝ
  D : ℝ × E3 → ℝ
  A : ℝ × E3 → ℝ
  ρ : ℝ × E3 → ℝ
  Pv : ℝ × E3 → E3
  c : ℝ
  cA : ℝ
  M_c1 : ContDiffOn ℝ 1 M region
  D_c1 : ContDiffOn ℝ 1 D region
  A_c1 : ContDiffOn ℝ 1 A region
  D_eq : ∀ p ∈ region, D p = 1 - 2 * ‖p.2‖ ^ 2 * M p
  M_nonneg : ∀ p ∈ region, 0 ≤ M p
  D_ge : ∀ p ∈ region, 1 / 2 ≤ D p
  cA_pos : 0 < cA
  A_ge : ∀ p ∈ region, cA ≤ A p
  A_le : ∀ p ∈ region, A p ≤ 1
  dM_x : ∀ p ∈ region, p.2 ≠ 0 → ∀ y : E3, fderivWithin ℝ M region p (0, y)
    = (4 * π * ρ p - 3 * M p) * ⟪p.2, y⟫ / ‖p.2‖ ^ 2
  dD_x : ∀ p ∈ region, ∀ y : E3, fderivWithin ℝ D region p (0, y)
    = (2 * M p - 8 * π * ρ p) * ⟪p.2, y⟫
  dA_x : ∀ p ∈ region, ∀ y : E3, fderivWithin ℝ A region p (0, y)
    = 4 * π * A p / D p * (ρ p * ⟪p.2, y⟫ + ⟪Pv p, y⟫)
  bl_ρ : ∀ R, BL (SR R) ρ
  bl_Pv : ∀ R, BL (SR R) Pv
  c_nonneg : 0 ≤ c
  decM : ∀ p ∈ region, ‖p.2‖ * M p ≤ c / (1 + p.1) ^ 2
  decρ : ∀ p ∈ region, ‖p.2‖ * |ρ p| ≤ c / (1 + p.1) ^ 2
  decPv : ∀ p ∈ region, ‖Pv p‖ ≤ c / (1 + p.1) ^ 2
  metric_eq : ∀ p ∈ region, ∀ u w : ℝ × E3, metric lam mu p u w
    = -(A p ^ 2 * D p) * u.1 * w.1 + ⟪u.2, w.2⟫ + (2 * M p / D p) * ⟪p.2, u.2⟫ * ⟪p.2, w.2⟫

namespace Bg
variable {lam mu : ℝ → ℝ → ℝ} (B : Bg lam mu)

theorem D_pos {p : ℝ × E3} (hp : p ∈ region) : 0 < B.D p := by linarith [B.D_ge p hp]
theorem A_pos {p : ℝ × E3} (hp : p ∈ region) : 0 < B.A p := B.cA_pos.trans_le (B.A_ge p hp)

/-- frame momentum -/
def SS (y : Ph) : E3 :=
  y.2.2 - (2 * B.M (pt y) / (1 + √(B.D (pt y))) * ⟪y.2.1, y.2.2⟫) • y.2.1
/-- energy -/
def VV (k : ℝ) (y : Ph) : ℝ := √(k + ‖B.SS y‖ ^ 2)
/-- contravariant spatial momentum -/
def XX (y : Ph) : E3 := y.2.2 - (2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫) • y.2.1
/-- force -/
def GG (k : ℝ) (y : Ph) : E3 :=
  -((B.VV k y ^ 2 / B.D (pt y)) • (B.M (pt y) • y.2.1 + (4 * π) • B.Pv (pt y)))
    + ((4 * π * B.ρ (pt y) - 3 * B.M (pt y)) • QQ y.2.1 y.2.2
      + (2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫) • y.2.2)
/-- the first order system -/
def FF (k : ℝ) (y : Ph) : Ph := (B.VV k y / (B.A (pt y) * √(B.D (pt y))), B.XX y, B.GG k y)

/-! ### pointwise algebra -/

theorem norm_SS_sq {y : Ph} (hy : pt y ∈ region) :
    ‖B.SS y‖ ^ 2 = ‖y.2.2‖ ^ 2 - 2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫ ^ 2 := by
  have hD := B.D_eq _ hy
  have hD0 := B.D_pos hy
  have hs := Real.sq_sqrt hD0.le
  have hs0 := Real.sqrt_nonneg (B.D (pt y))
  rw [SS, @norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_comm y.2.1 y.2.2]
  have e : (pt y).2 = y.2.1 := rfl
  rw [e] at hD
  generalize √(B.D (pt y)) = σ at *
  generalize B.D (pt y) = d at *
  generalize B.M (pt y) = m at *
  generalize ⟪y.2.1, y.2.2⟫ = a at *
  generalize ‖y.2.1‖ = r at *
  have h1 : 1 + σ ≠ 0 := by positivity
  have h2 : 2 * m * r ^ 2 = (1 - σ) * (1 + σ) := by linear_combination hD + hs
  field_simp
  linear_combination (2 * m * a ^ 2) * h2

theorem VV_sq {k : ℝ} (hk : 0 ≤ k) {y : Ph} (hy : pt y ∈ region) :
    B.VV k y ^ 2 = k + (‖y.2.2‖ ^ 2 - 2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫ ^ 2) := by
  rw [VV, Real.sq_sqrt (by positivity), B.norm_SS_sq hy]

theorem VV_nonneg (k : ℝ) (y : Ph) : 0 ≤ B.VV k y := Real.sqrt_nonneg _

theorem inner_XX {y : Ph} (hy : pt y ∈ region) :
    ⟪y.2.1, B.XX y⟫ = B.D (pt y) * ⟪y.2.1, y.2.2⟫ := by
  rw [XX, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, B.D_eq _ hy]
  change _ = (1 - 2 * ‖y.2.1‖ ^ 2 * B.M (pt y)) * _
  ring

theorem mom_XX {y : Ph} (hy : pt y ∈ region) :
    B.XX y + (2 * B.M (pt y) / B.D (pt y) * ⟪y.2.1, B.XX y⟫) • y.2.1 = y.2.2 := by
  have h0 := (B.D_pos hy).ne'
  have : 2 * B.M (pt y) / B.D (pt y) * ⟪y.2.1, B.XX y⟫ = 2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫ := by
    rw [B.inner_XX hy]; field_simp
  rw [this, XX]; abel

/-- the momentum of a velocity -/
def mom (p u : ℝ × E3) : E3 := u.2 + (2 * B.M p / B.D p * ⟪p.2, u.2⟫) • p.2

theorem inner_mom {p u : ℝ × E3} (hp : p ∈ region) : B.D p * ⟪p.2, B.mom p u⟫ = ⟪p.2, u.2⟫ := by
  have h0 := (B.D_pos hp).ne'
  rw [mom, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h := B.D_eq _ hp
  field_simp
  linear_combination ⟪p.2, u.2⟫ * h

theorem XX_mom {p u : ℝ × E3} (hp : p ∈ region) : B.XX (p.1, p.2, B.mom p u) = u.2 := by
  have h0 := (B.D_pos hp).ne'
  have h := B.inner_mom (u := u) hp
  have e : pt (p.1, p.2, B.mom p u) = p := rfl
  rw [XX, e]
  have : 2 * B.M p * ⟪p.2, B.mom p u⟫ = 2 * B.M p / B.D p * ⟪p.2, u.2⟫ := by
    rw [← h]; field_simp
  simp only [this]
  rw [mom]; abel

theorem XX_sq {y : Ph} (hy : pt y ∈ region) :
    ‖B.XX y‖ ^ 2 + 2 * B.M (pt y) / B.D (pt y) * ⟪y.2.1, B.XX y⟫ ^ 2
      = ‖y.2.2‖ ^ 2 - 2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫ ^ 2 := by
  have h0 := (B.D_pos hy).ne'
  rw [B.inner_XX hy, XX, @norm_sub_sq_real, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_comm y.2.1 y.2.2]
  have hD := B.D_eq _ hy
  have e : (pt y).2 = y.2.1 := rfl
  rw [e] at hD
  field_simp
  rw [hD]; ring

theorem metric_self {p : ℝ × E3} (hp : p ∈ region) (u : ℝ × E3) : metric lam mu p u u
    = -(B.A p ^ 2 * B.D p) * u.1 ^ 2 + ‖u.2‖ ^ 2 + (2 * B.M p / B.D p) * ⟪p.2, u.2⟫ ^ 2 := by
  rw [B.metric_eq p hp, real_inner_self_eq_norm_sq]; ring

/-- energy of a velocity -/
theorem VV_mom {p u : ℝ × E3} (hp : p ∈ region) {k : ℝ} (hk : 0 ≤ k) (hu : metric lam mu p u u = -k) :
    B.VV k (p.1, p.2, B.mom p u) ^ 2 = B.A p ^ 2 * B.D p * u.1 ^ 2 := by
  have e : pt (p.1, p.2, B.mom p u) = p := rfl
  have h1 := B.XX_sq (y := (p.1, p.2, B.mom p u)) (by rw [e]; exact hp)
  rw [B.VV_sq hk (by rw [e]; exact hp), ← h1, B.XX_mom hp, e]
  rw [B.metric_self hp] at hu
  simp only
  linarith

theorem VV_mom' {p u : ℝ × E3} (hp : p ∈ region) {k : ℝ} (hk : 0 ≤ k) (hu : metric lam mu p u u = -k)
    (h0 : 0 ≤ u.1) : B.VV k (p.1, p.2, B.mom p u) = B.A p * √(B.D p) * u.1 := by
  have h1 := B.VV_mom hp hk hu
  have hA := B.A_pos hp
  have hD := B.D_pos hp
  have h2 : B.A p ^ 2 * B.D p * u.1 ^ 2 = (B.A p * √(B.D p) * u.1) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hD.le]
  rw [h2] at h1
  exact (sq_eq_sq₀ (B.VV_nonneg _ _) (by positivity)).1 h1

/-! ### derivatives of the metric -/

theorem hM {p : ℝ × E3} (hp : p ∈ region) : HasFDerivWithinAt B.M (fderivWithin ℝ B.M region p) region p :=
  (B.M_c1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
theorem hD {p : ℝ × E3} (hp : p ∈ region) : HasFDerivWithinAt B.D (fderivWithin ℝ B.D region p) region p :=
  (B.D_c1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
theorem hA {p : ℝ × E3} (hp : p ∈ region) : HasFDerivWithinAt B.A (fderivWithin ℝ B.A region p) region p :=
  (B.A_c1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt

theorem dD_eq {p : ℝ × E3} (hp : p ∈ region) (w : ℝ × E3) :
    fderivWithin ℝ B.D region p w
      = -(4 * ⟪p.2, w.2⟫ * B.M p + 2 * ‖p.2‖ ^ 2 * fderivWithin ℝ B.M region p w) := by
  have h1 : HasFDerivWithinAt (fun p : ℝ × E3 => ‖p.2‖ ^ 2)
      ((2 • innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E3)) region p :=
    ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd).hasFDerivWithinAt
  have h2 := (((h1.const_mul 2).mul (B.hM hp)).const_sub 1).congr (fun q hq => B.D_eq q hq) (B.D_eq p hp)
  rw [h2.fderivWithin (uniqueDiff_region p hp)]
  simp
  ring

include B in
theorem metric_c1 (u w : ℝ × E3) : ContDiffOn ℝ 1 (fun p => metric lam mu p u w) region := by
  have h0 : ∀ p ∈ region, B.D p ≠ 0 := fun p hp => (B.D_pos hp).ne'
  have i1 : ContDiffOn ℝ 1 (fun p : ℝ × E3 => ⟪p.2, u.2⟫) region :=
    (contDiff_snd.inner ℝ contDiff_const).contDiffOn
  have i2 : ContDiffOn ℝ 1 (fun p : ℝ × E3 => ⟪p.2, w.2⟫) region :=
    (contDiff_snd.inner ℝ contDiff_const).contDiffOn
  refine ContDiffOn.congr ?_ (fun p hp => B.metric_eq p hp u w)
  exact ((((((B.A_c1.pow 2).mul B.D_c1).neg.mul contDiffOn_const).mul contDiffOn_const).add contDiffOn_const).add
    ((((contDiffOn_const.mul B.M_c1).div B.D_c1 h0).mul i1).mul i2))

/-- derivative of `g(u,u)` in direction `w` -/
def dG (lam mu : ℝ → ℝ → ℝ) (p u w : ℝ × E3) : ℝ :=
  fderivWithin ℝ (fun p => metric lam mu p u u) region p w

theorem dG_eq {p : ℝ × E3} (hp : p ∈ region) (u w : ℝ × E3) : dG lam mu p u w
    = -(2 * B.A p * fderivWithin ℝ B.A region p w * B.D p + B.A p ^ 2 * fderivWithin ℝ B.D region p w) * u.1 ^ 2
      + (2 * fderivWithin ℝ B.M region p w * B.D p - 2 * B.M p * fderivWithin ℝ B.D region p w) / B.D p ^ 2
          * ⟪p.2, u.2⟫ ^ 2
      + 2 * (2 * B.M p / B.D p) * ⟪p.2, u.2⟫ * ⟪w.2, u.2⟫ := by
  have h0 := (B.D_pos hp).ne'
  have h1 : HasFDerivWithinAt (fun p : ℝ × E3 => ⟪p.2, u.2⟫)
      ((innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ ℝ E3)) region p := by
    have := ((innerSL ℝ u.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E3))).hasFDerivWithinAt
      (s := region)
    refine this.congr (fun q _ => ?_) ?_ <;> simp [real_inner_comm]
  have hdiv := (B.hM hp).const_mul 2 |>.mul ((hasDerivAt_inv h0).comp_hasFDerivWithinAt p (B.hD hp))
  have h2 := ((((B.hA hp).pow 2).mul (B.hD hp)).neg.mul_const (u.1 ^ 2)).add_const (‖u.2‖ ^ 2) |>.add
    (hdiv.mul (h1.pow 2))
  have h3 := h2.congr (f₁ := fun p => metric lam mu p u u) (fun q hq => by
      beta_reduce; rw [B.metric_self hq]; simp [div_eq_mul_inv]) (by beta_reduce; rw [B.metric_self hp]; simp [div_eq_mul_inv])
  rw [dG, h3.fderivWithin (uniqueDiff_region p hp)]
  simp [real_inner_comm]
  field_simp
  ring

theorem dG_lin (p u w : ℝ × E3) : dG lam mu p u w = w.1 * dG lam mu p u (1, 0) + dG lam mu p u (0, w.2) := by
  have : w = w.1 • ((1:ℝ), (0:E3)) + ((0:ℝ), w.2) := by ext <;> simp
  conv_lhs => rw [this]
  rw [dG, map_add, map_smul]; rfl

/-- the spatial force -/
theorem dG_space {k : ℝ} {y : Ph} (hy : pt y ∈ region) {u : ℝ × E3} (hu : u.2 = B.XX y)
    (hV : B.VV k y ^ 2 = B.A (pt y) ^ 2 * B.D (pt y) * u.1 ^ 2) (w : E3) :
    dG lam mu (pt y) u (0, w) = 2 * ⟪B.GG k y, w⟫ := by
  have h0 := (B.D_pos hy).ne'
  have hA0 := (B.A_pos hy).ne'
  have hD := B.D_eq _ hy
  rw [B.dG_eq hy, B.dA_x _ hy, B.dD_x _ hy, hu]
  have e : (pt y).2 = y.2.1 := rfl
  rw [e] at hD ⊢
  rw [B.inner_XX hy, GG, hV, XX]
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right, QQ]
  rw [real_inner_comm y.2.2 w, real_inner_comm y.2.1 w]
  rcases eq_or_ne y.2.1 0 with hx | hx
  · simp only [hx, inner_zero_left, norm_zero]
    field_simp
    ring
  · have hx' : ‖y.2.1‖ ≠ 0 := norm_ne_zero_iff.2 hx
    rw [B.dM_x _ hy (by rw [e]; exact hx), e]
    generalize B.D (pt y) = d at *
    generalize B.A (pt y) = a at *
    generalize B.M (pt y) = m at *
    generalize B.ρ (pt y) = ρ at *
    generalize ⟪B.Pv (pt y), w⟫ = q at *
    generalize ⟪y.2.1, y.2.2⟫ = b at *
    generalize ⟪y.2.1, w⟫ = z at *
    generalize ⟪y.2.2, w⟫ = zz at *
    generalize ‖y.2.1‖ = r at *
    field_simp
    rw [hD]
    ring

/-- derivative of the Hamiltonian along a curve -/
theorem ham_deriv {J : Set ℝ} {s : ℝ} {γ : ℝ → ℝ × E3} {P : ℝ → E3} {p0 : ℝ → ℝ} {u : ℝ × E3} {P' : E3}
    {p0' : ℝ} (hs : s ∈ J) (hJ : ∀ σ ∈ J, γ σ ∈ region) (hγ : HasDerivWithinAt γ u J s)
    (hP : HasDerivWithinAt P P' J s) (hp : HasDerivWithinAt p0 p0' J s)
    (h1 : p0 s = -(B.A (γ s) ^ 2 * B.D (γ s)) * u.1)
    (h2 : u.2 = B.XX ((γ s).1, (γ s).2, P s)) :
    HasDerivWithinAt (fun σ => -(p0 σ ^ 2 / (B.A (γ σ) ^ 2 * B.D (γ σ)))
        + (‖P σ‖ ^ 2 - 2 * B.M (γ σ) * ⟪(γ σ).2, P σ⟫ ^ 2))
      (2 * p0' * u.1 + 2 * ⟪P', u.2⟫ - dG lam mu (γ s) u u) J s := by
  have hreg := hJ s hs
  have hm : MapsTo γ J region := hJ
  have h0 := (B.D_pos hreg).ne'
  have hA0 := (B.A_pos hreg).ne'
  have hD := B.D_eq _ hreg
  have dM := (B.hM hreg).comp_hasDerivWithinAt s hγ hm
  have dD := (B.hD hreg).comp_hasDerivWithinAt s hγ hm
  have dA := (B.hA hreg).comp_hasDerivWithinAt s hγ hm
  have hx : HasDerivWithinAt (fun σ => (γ σ).2) u.2 J s :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E3) (p := γ s)).comp_hasDerivWithinAt s hγ
  have hin := hx.inner ℝ hP
  have hAD : B.A (γ s) ^ 2 * B.D (γ s) ≠ 0 := by positivity
  have hfin := ((hp.pow 2).div ((dA.pow 2).mul dD) hAD).neg.add
    (hP.norm_sq.sub ((dM.const_mul 2).mul (hin.pow 2)))
  refine hfin.congr_deriv ?_
  have hpt : pt ((γ s).1, (γ s).2, P s) = γ s := rfl
  have i1 := B.inner_XX (y := ((γ s).1, (γ s).2, P s)) hreg
  rw [← h2, hpt] at i1
  simp only at i1
  have i2 : ⟪u.2, P s⟫ = ‖P s‖ ^ 2 - 2 * B.M (γ s) * ⟪(γ s).2, P s⟫ ^ 2 := by
    rw [h2, XX, hpt, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; simp only; ring
  have i3 : ⟪P', u.2⟫ = ⟪P s, P'⟫ - 2 * B.M (γ s) * ⟪(γ s).2, P s⟫ * ⟪(γ s).2, P'⟫ := by
    rw [h2, XX, hpt, inner_sub_right, real_inner_smul_right, real_inner_comm P' (P s),
      real_inner_comm P' (γ s).2]
  have i4 := B.XX_sq (y := ((γ s).1, (γ s).2, P s)) hreg
  rw [← h2, hpt] at i4
  simp only at i4
  rw [i1] at i4
  have i4' : ‖u.2‖ ^ 2 = ‖P s‖ ^ 2 - 2 * B.M (γ s) * ⟪(γ s).2, P s⟫ ^ 2
      - 2 * B.M (γ s) * B.D (γ s) * ⟪(γ s).2, P s⟫ ^ 2 := by
    rw [← i4]; field_simp; ring
  rw [B.dG_eq hreg, real_inner_self_eq_norm_sq, i4', i3, i1]
  simp only [Function.comp_apply, Pi.pow_apply, Pi.mul_apply]
  rw [h1, i2, B.dD_eq hreg, i1]
  generalize fderivWithin ℝ B.M region (γ s) u = m' at *
  generalize fderivWithin ℝ B.A region (γ s) u = a' at *
  generalize B.D (γ s) = d at *
  generalize B.A (γ s) = a at *
  generalize B.M (γ s) = m at *
  generalize ⟪(γ s).2, P s⟫ = b at *
  generalize ⟪(γ s).2, P'⟫ = b' at *
  generalize ⟪P s, P'⟫ = c' at *
  generalize ‖(γ s).2‖ = r at *
  generalize ‖P s‖ = pp at *
  clear hfin i1 i2 i3 i4 i4' h1 h2 hin hx dM dD dA hP hp hγ
  field_simp
  rw [hD]
  ring

end Bg
end Geo
end EV
