/- Geodesics, part 3: the first order system: Lipschitz property, a priori bounds, global existence. -/
import EV.GeodesicAux2

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV
namespace Geo

/-- phase space over `t ≥ 0` -/
def S0 : Set Ph := {y | 0 ≤ y.1}
/-- bounded part of it -/
def SY (R : ℝ) : Set Ph := {y | 0 ≤ y.1 ∧ ‖y‖ ≤ R}

theorem pt_mem {y : Ph} (hy : y ∈ S0) : pt y ∈ region := ⟨hy, mem_univ _⟩

theorem norm_pt_le (y : Ph) : ‖pt y‖ ≤ ‖y‖ :=
  max_le (norm_fst_le y) ((norm_fst_le y.2).trans (norm_snd_le y))

theorem pt_sub (y y' : Ph) : pt y - pt y' = pt (y - y') := rfl

theorem dist_pt_le (y y' : Ph) : dist (pt y) (pt y') ≤ dist y y' := by
  rw [dist_eq_norm, dist_eq_norm, pt_sub]; exact norm_pt_le _

theorem SR_eq (R : ℝ) : SR R = region ∩ Metric.closedBall 0 R := by
  ext p
  simp only [SR, region, mem_setOf_eq, mem_inter_iff, mem_prod, mem_Ici, mem_univ, and_true,
    mem_closedBall_zero_iff]

theorem SR_subset (R : ℝ) : SR R ⊆ region := fun _ hp => ⟨hp.1, mem_univ _⟩

theorem convex_region : Convex ℝ region := (convex_Ici 0).prod convex_univ
theorem isClosed_region : IsClosed region := isClosed_Ici.prod isClosed_univ

theorem convex_SR (R : ℝ) : Convex ℝ (SR R) := by
  rw [SR_eq]; exact convex_region.inter (convex_closedBall 0 R)
theorem isCompact_SR (R : ℝ) : IsCompact (SR R) := by
  rw [SR_eq]; exact (isCompact_closedBall 0 R).inter_left isClosed_region

namespace Bg
variable {lam mu : ℝ → ℝ → ℝ} (B : Bg lam mu)

theorem bl_pt {V : Type*} [NormedAddCommGroup V] {R : ℝ} {f : ℝ × E3 → V} (hf : BL (SR R) f) :
    BL (SY R) (fun y => f (pt y)) :=
  hf.precomp pt (fun y hy => ⟨hy.1, (norm_pt_le y).trans hy.2⟩) dist_pt_le

theorem bl_x (R : ℝ) (hR : 0 ≤ R) : BL (SY R) (fun y : Ph => y.2.1) := by
  refine ⟨R + 1, by positivity, fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · have := (norm_fst_le y.2).trans (norm_snd_le y); linarith [hy.2]
  · have h1 := (norm_fst_le (y - y').2).trans (norm_snd_le (y - y'))
    rw [← dist_eq_norm] at h1
    refine h1.trans ?_
    nlinarith [dist_nonneg (x := y) (y := y')]

theorem bl_P (R : ℝ) (hR : 0 ≤ R) : BL (SY R) (fun y : Ph => y.2.2) := by
  refine ⟨R + 1, by positivity, fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · have := (norm_snd_le y.2).trans (norm_snd_le y); linarith [hy.2]
  · have h1 := (norm_snd_le (y - y').2).trans (norm_snd_le (y - y'))
    rw [← dist_eq_norm] at h1
    refine h1.trans ?_
    nlinarith [dist_nonneg (x := y) (y := y')]

theorem bl_FF {k : ℝ} (hk : 0 ≤ k) (R : ℝ) (hR : 0 ≤ R) : BL (SY R) (B.FF k) := by
  have hM := bl_pt (BL.of_contDiffOn (B.M_c1.mono (SR_subset R)) (convex_SR R) (isCompact_SR R))
  have hD := bl_pt (BL.of_contDiffOn (B.D_c1.mono (SR_subset R)) (convex_SR R) (isCompact_SR R))
  have hA := bl_pt (BL.of_contDiffOn (B.A_c1.mono (SR_subset R)) (convex_SR R) (isCompact_SR R))
  have hρ := bl_pt (B.bl_ρ R)
  have hPv := bl_pt (B.bl_Pv R)
  have hx := bl_x R hR
  have hP := bl_P R hR
  have hreg : ∀ y ∈ SY R, pt y ∈ region := fun y hy => pt_mem hy.1
  have hD2 : ∀ y ∈ SY R, 1 / 2 ≤ B.D (pt y) := fun y hy => B.D_ge _ (hreg y hy)
  have hsD := hD.sqrt (1 / 2) (by norm_num) hD2
  have hin := hx.inner hP
  have h2M := (BL.const (s := SY R) (2:ℝ)).mul hM
  have hS : BL (SY R) B.SS := by
    refine hP.sub (BL.smul ((h2M.div ((BL.const (s := SY R) (1:ℝ)).add hsD) 1 one_pos ?_).mul hin) hx)
    intro y _; linarith [Real.sqrt_nonneg (B.D (pt y))]
  have hV : BL (SY R) (B.VV k) := hS.sqrt_add_sq k hk
  have hX : BL (SY R) B.XX := hP.sub ((h2M.mul hin).smul hx)
  have hG : BL (SY R) (B.GG k) := by
    refine BL.add (BL.neg (BL.smul (hV.pow_two.div hD (1/2) (by norm_num) hD2)
      ((hM.smul hx).add ((BL.const (s := SY R) (4 * π)).smul hPv)))) (BL.add ?_ ?_)
    · exact (((BL.const (s := SY R) (4 * π)).mul hρ).sub ((BL.const (s := SY R) (3:ℝ)).mul hM)).smul
        (hx.QQ hP)
    · exact (h2M.mul hin).smul hP
  have h1 : BL (SY R) (fun y => B.VV k y / (B.A (pt y) * √(B.D (pt y)))) := by
    refine hV.div (hA.mul hsD) (B.cA * √(1/2)) (mul_pos B.cA_pos (by positivity)) (fun y hy => ?_)
    exact mul_le_mul (B.A_ge _ (hreg y hy)) (Real.sqrt_le_sqrt (hD2 y hy)) (by positivity)
      (B.A_pos (hreg y hy)).le
  exact h1.prodMk (hX.prodMk hG)

theorem FF_fst_nonneg (k : ℝ) {y : Ph} (hy : y ∈ S0) : 0 ≤ (B.FF k y).1 :=
  div_nonneg (B.VV_nonneg k y) (mul_nonneg (B.A_pos (pt_mem hy)).le (Real.sqrt_nonneg _))

theorem locExt {k : ℝ} (hk : 0 ≤ k) : LocExt S0 (B.FF k) := by
  intro R
  obtain ⟨K, hK⟩ := (B.bl_FF hk (max R 0) (le_max_right _ _)).lipschitzOnWith
  obtain ⟨g, hg, hgF⟩ := hK.extend_finite_dimension
  have hmax : LipschitzWith 1 (fun z : Ph => (max 0 z.1, z.2)) := by
    refine LipschitzWith.of_dist_le_mul fun z z' => ?_
    rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
    refine max_le_max ?_ le_rfl
    simp only [Real.dist_eq]
    have := abs_max_sub_max_le_max (0:ℝ) z.1 0 z'.1
    simpa using this
  refine ⟨_, fun y => (max 0 (g y).1, (g y).2), hmax.comp hg, fun y hy hyR => ?_, fun γ hγ h0 s hs => ?_⟩
  · have := hgF (x := y) ⟨hy, hyR.trans (le_max_left _ _)⟩
    simp only [← this]
    rw [max_eq_right (B.FF_fst_nonneg k hy)]
  · have h1 : ∀ s, HasDerivAt (fun s => (γ s).1) (max 0 (g (γ s)).1) s := fun s =>
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E3 × E3) (p := γ s)).comp_hasDerivAt s (hγ s)
    have hmono : Monotone (fun s => (γ s).1) :=
      monotone_of_deriv_nonneg (fun s => (h1 s).differentiableAt) fun s => by
        rw [(h1 s).deriv]; exact le_max_left _ _
    exact le_trans (show 0 ≤ (γ 0).1 from h0) (hmono hs)

/-! ### a priori bounds -/

theorem two_M_sq {y : Ph} (hy : y ∈ S0) : 2 * ‖y.2.1‖ ^ 2 * B.M (pt y) ≤ 1 / 2 := by
  have h1 := B.D_eq _ (pt_mem hy)
  have h2 := B.D_ge _ (pt_mem hy)
  change _ = 1 - 2 * ‖y.2.1‖ ^ 2 * B.M (pt y) at h1
  linarith

theorem inner_sq_le (x P : E3) : ⟪x, P⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖P‖ ^ 2 := by
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x P) 2

theorem P_sq_le {k : ℝ} (hk : 0 ≤ k) {y : Ph} (hy : y ∈ S0) : ‖y.2.2‖ ^ 2 ≤ 2 * B.VV k y ^ 2 := by
  rw [B.VV_sq hk (pt_mem hy)]
  have h1 := B.two_M_sq hy
  have h2 := mul_le_mul_of_nonneg_left (inner_sq_le y.2.1 y.2.2) (B.M_nonneg _ (pt_mem hy))
  have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y.2.2‖)
  nlinarith

theorem VV_sq_le {k : ℝ} (hk : 0 ≤ k) {y : Ph} (hy : y ∈ S0) : B.VV k y ^ 2 ≤ k + ‖y.2.2‖ ^ 2 := by
  rw [B.VV_sq hk (pt_mem hy)]
  have := mul_nonneg (B.M_nonneg _ (pt_mem hy)) (sq_nonneg ⟪y.2.1, y.2.2⟫)
  linarith

theorem norm_XX_le {y : Ph} (hy : y ∈ S0) : ‖B.XX y‖ ≤ 2 * ‖y.2.2‖ := by
  have h1 := B.two_M_sq hy
  have h0 := B.M_nonneg _ (pt_mem hy)
  have h2 : ‖(2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫) • y.2.1‖ ≤ 2 * ‖y.2.1‖ ^ 2 * B.M (pt y) * ‖y.2.2‖ := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) y.2.1 y.2.2)
      (show 0 ≤ 2 * B.M (pt y) * ‖y.2.1‖ by positivity)
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg y.2.2)
  rw [XX]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_nonneg y.2.2]

theorem norm_GG_le {k : ℝ} (hk : 0 ≤ k) {y : Ph} (hy : y ∈ S0) :
    ‖B.GG k y‖ ≤ (7 + 12 * π) * (B.c / (1 + y.1) ^ 2) * (1 + k + ‖y.2.2‖ ^ 2) := by
  have hreg := pt_mem hy
  have hm1 := B.decM _ hreg
  have hm2 := B.decρ _ hreg
  have hm3 := B.decPv _ hreg
  change ‖y.2.1‖ * B.M (pt y) ≤ B.c / (1 + y.1) ^ 2 at hm1
  change ‖y.2.1‖ * |B.ρ (pt y)| ≤ B.c / (1 + y.1) ^ 2 at hm2
  change ‖B.Pv (pt y)‖ ≤ B.c / (1 + y.1) ^ 2 at hm3
  have hV := B.VV_sq_le hk hy
  have hM0 := B.M_nonneg _ hreg
  have hD := B.D_ge _ hreg
  have hD0 := B.D_pos hreg
  have hπ := Real.pi_pos
  set m := B.c / (1 + y.1) ^ 2
  have hm0 : 0 ≤ m := (mul_nonneg (norm_nonneg _) hM0).trans hm1
  set W := 1 + k + ‖y.2.2‖ ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  have hPW : ‖y.2.2‖ ^ 2 ≤ W := by linarith
  have e1 : ‖(B.VV k y ^ 2 / B.D (pt y)) • (B.M (pt y) • y.2.1 + (4 * π) • B.Pv (pt y))‖
      ≤ 2 * W * (m + 4 * π * m) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [div_le_iff₀ hD0]; nlinarith
    · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg hM0, mul_comm]; exact hm1
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hm3 (by positivity)
  have e2 : ‖(4 * π * B.ρ (pt y) - 3 * B.M (pt y)) • QQ y.2.1 y.2.2‖ ≤ (4 * π * m + 3 * m) * W := by
    rw [norm_smul]
    have a1 : ‖4 * π * B.ρ (pt y) - 3 * B.M (pt y)‖ ≤ 4 * π * |B.ρ (pt y)| + 3 * B.M (pt y) := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 4 * π by positivity),
        Real.norm_of_nonneg (show 0 ≤ 3 * B.M (pt y) by positivity), Real.norm_eq_abs]
    calc _ ≤ (4 * π * |B.ρ (pt y)| + 3 * B.M (pt y)) * (‖y.2.2‖ ^ 2 * ‖y.2.1‖) :=
          mul_le_mul a1 (norm_QQ_le _ _) (norm_nonneg _) (by positivity)
      _ = (4 * π * (‖y.2.1‖ * |B.ρ (pt y)|) + 3 * (‖y.2.1‖ * B.M (pt y))) * ‖y.2.2‖ ^ 2 := by ring
      _ ≤ _ := by
          refine mul_le_mul ?_ hPW (by positivity) (by positivity)
          have := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 4 * π by positivity)
          linarith
  have e3 : ‖(2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫) • y.2.2‖ ≤ 2 * m * W := by
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * B.M (pt y) by positivity)]
    calc _ ≤ 2 * B.M (pt y) * (‖y.2.1‖ * ‖y.2.2‖) * ‖y.2.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) y.2.1 y.2.2)
            (by positivity)) (norm_nonneg _)
      _ = 2 * (‖y.2.1‖ * B.M (pt y)) * ‖y.2.2‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul (by linarith) hPW (by positivity) (by positivity)
  rw [GG]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have := norm_add_le ((4 * π * B.ρ (pt y) - 3 * B.M (pt y)) • QQ y.2.1 y.2.2)
    ((2 * B.M (pt y) * ⟪y.2.1, y.2.2⟫) • y.2.2)
  nlinarith

theorem VV_le_fst (k : ℝ) {y : Ph} (hy : y ∈ S0) : B.VV k y ≤ (B.FF k y).1 := by
  have hreg := pt_mem hy
  have hA := B.A_pos hreg
  have hsD := Real.sqrt_pos.2 (B.D_pos hreg)
  have hD1 : B.D (pt y) ≤ 1 := by
    rw [B.D_eq _ hreg]; have := B.M_nonneg _ hreg; nlinarith [mul_nonneg (sq_nonneg ‖(pt y).2‖) this]
  have h1 : √(B.D (pt y)) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD1
  have h2 : B.A (pt y) * √(B.D (pt y)) ≤ 1 := by nlinarith [B.A_le _ hreg]
  rw [FF, le_div_iff₀ (by positivity)]
  nlinarith [B.VV_nonneg k y]

theorem fst_le (k : ℝ) {y : Ph} (hy : y ∈ S0) : (B.FF k y).1 ≤ 2 * B.VV k y / B.cA := by
  have hreg := pt_mem hy
  have hA := B.A_pos hreg
  have hsD := Real.sqrt_pos.2 (B.D_pos hreg)
  have h1 : 1 / 2 ≤ √(B.D (pt y)) := Real.le_sqrt_of_sq_le (by linarith [B.D_ge _ hreg])
  have h2 : B.cA * (1 / 2) ≤ B.A (pt y) * √(B.D (pt y)) :=
    mul_le_mul (B.A_ge _ hreg) h1 (by norm_num) hA.le
  have h3 := B.cA_pos
  rw [FF, div_le_div_iff₀ (by positivity) h3]
  have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * B.VV k y by linarith [B.VV_nonneg k y])
  linarith

theorem apriori {k : ℝ} (hk : 0 ≤ k) (y0 : Ph) : ∃ b : ℝ → ℝ, Monotone b ∧
    ∀ T, 0 ≤ T → ∀ γ : ℝ → Ph, (∀ s ∈ Icc 0 T, γ s ∈ S0 ∧ HasDerivAt γ (B.FF k (γ s)) s) → γ 0 = y0 →
      ‖γ T‖ ≤ b T := by
  set c1 : ℝ := 4 * (7 + 12 * π) * B.c with hc1
  have hπ := Real.pi_pos
  have hcc := B.c_nonneg
  have hc10 : 0 ≤ c1 := by positivity
  set K : ℝ := (1 + k + ‖y0.2.2‖ ^ 2) * exp (c1 / (1 + y0.1)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hcA := B.cA_pos
  set Kd : ℝ := 2 * K / B.cA + 2 * K with hKd
  have hKd0 : 0 ≤ Kd := by positivity
  refine ⟨fun T => ‖y0‖ + Kd * T + K, fun a b hab => ?_, fun T hT γ hγ h0 => ?_⟩
  · have := mul_le_mul_of_nonneg_left hab hKd0; simp only; linarith
  have ht : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (γ s).1) (B.FF k (γ s)).1 s := fun s hs =>
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E3 × E3) (p := γ s)).comp_hasDerivAt s (hγ s hs).2
  have h2 : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (γ s).2) (B.FF k (γ s)).2 s := fun s hs =>
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E3 × E3) (p := γ s)).comp_hasDerivAt s (hγ s hs).2
  have hP : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => (γ s).2.2) (B.GG k (γ s)) s := fun s hs =>
    HasFDerivAt.comp_hasDerivAt (f := fun s => (γ s).2) (f' := (B.FF k (γ s)).2) s
      (hasFDerivAt_snd (𝕜 := ℝ) (E := E3) (F := E3) (p := (γ s).2)) (h2 s hs)
  have hpt : ∀ s ∈ Icc 0 T, HasDerivAt (fun s => pt (γ s)) ((B.FF k (γ s)).1, B.XX (γ s)) s := fun s hs =>
    (ht s hs).prodMk
      (HasFDerivAt.comp_hasDerivAt (f := fun s => (γ s).2) (f' := (B.FF k (γ s)).2) s
        (hasFDerivAt_fst (𝕜 := ℝ) (E := E3) (F := E3) (p := (γ s).2)) (h2 s hs))
  -- the Lyapunov function
  set L : ℝ → ℝ := fun s => (1 + k + ‖(γ s).2.2‖ ^ 2) * exp (c1 / (1 + (γ s).1)) with hL
  have hLd : ∀ s ∈ Icc 0 T, HasDerivAt L (2 * ⟪(γ s).2.2, B.GG k (γ s)⟫ * exp (c1 / (1 + (γ s).1))
      + (1 + k + ‖(γ s).2.2‖ ^ 2) * (exp (c1 / (1 + (γ s).1)) *
        (-(c1 * (B.FF k (γ s)).1) / (1 + (γ s).1) ^ 2))) s := by
    intro s hs
    have hpos : 1 + (γ s).1 ≠ 0 := by
      have : 0 ≤ (γ s).1 := (hγ s hs).1
      positivity
    have a := ((hP s hs).norm_sq).const_add (1 + k)
    have b := ((hasDerivAt_const s c1).div ((ht s hs).const_add 1) hpos).exp
    refine (a.mul b).congr_deriv ?_
    simp
  have hanti : AntitoneOn L (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hLd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hLd s (interior_subset hs)).differentiableAt.differentiableWithinAt) (fun s hs => ?_)
    have hs' := interior_subset hs
    have hS := (hγ s hs').1
    rw [(hLd s hs').deriv]
    have g1 := B.norm_GG_le hk hS
    have g2 := B.P_sq_le hk hS
    have g3 := B.VV_nonneg k (γ s)
    have g4 := B.VV_le_fst k hS
    have g5 : ‖(γ s).2.2‖ ≤ 2 * (B.FF k (γ s)).1 := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left g4 zero_le_two)
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith
    have g6 : ⟪(γ s).2.2, B.GG k (γ s)⟫ ≤ 2 * (B.FF k (γ s)).1 *
        ((7 + 12 * π) * (B.c / (1 + (γ s).1) ^ 2) * (1 + k + ‖(γ s).2.2‖ ^ 2)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul g5 g1 (norm_nonneg _) (by linarith))
    have g7 : 2 * ⟪(γ s).2.2, B.GG k (γ s)⟫ + (1 + k + ‖(γ s).2.2‖ ^ 2) *
        (-(c1 * (B.FF k (γ s)).1) / (1 + (γ s).1) ^ 2) ≤ 0 := by
      have : (1 + k + ‖(γ s).2.2‖ ^ 2) * (-(c1 * (B.FF k (γ s)).1) / (1 + (γ s).1) ^ 2)
          = - (2 * (2 * (B.FF k (γ s)).1 *
        ((7 + 12 * π) * (B.c / (1 + (γ s).1) ^ 2) * (1 + k + ‖(γ s).2.2‖ ^ 2)))) := by
        rw [hc1]; ring
      rw [this]; linarith
    have g8 := mul_nonpos_of_nonneg_of_nonpos (exp_pos (c1 / (1 + (γ s).1))).le g7
    linarith
  have hW : ∀ s ∈ Icc 0 T, 1 + k + ‖(γ s).2.2‖ ^ 2 ≤ K := by
    intro s hs
    have a := hanti (left_mem_Icc.2 hT) hs hs.1
    simp only [hL, h0] at a
    refine le_trans ?_ a
    have hS : 0 ≤ (γ s).1 := (hγ s hs).1
    have : 1 ≤ exp (c1 / (1 + (γ s).1)) := Real.one_le_exp (by positivity)
    exact le_mul_of_one_le_right (by positivity) this
  have hPK : ∀ s ∈ Icc 0 T, ‖(γ s).2.2‖ ≤ K := fun s hs => by
    have := hW s hs; nlinarith [sq_nonneg (‖(γ s).2.2‖ - 1), norm_nonneg (γ s).2.2]
  have hVK : ∀ s ∈ Icc 0 T, B.VV k (γ s) ≤ K := fun s hs => by
    have a := hW s hs
    have b := B.VV_sq_le hk (hγ s hs).1
    have c := B.VV_nonneg k (γ s)
    nlinarith [sq_nonneg (B.VV k (γ s) - 1)]
  have hbd : ∀ s ∈ Ico 0 T, ‖((B.FF k (γ s)).1, B.XX (γ s))‖ ≤ Kd := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have hS := (hγ s hs').1
    have p1 : 0 ≤ 2 * K / B.cA := by positivity
    refine max_le ?_ ?_
    · change ‖(B.FF k (γ s)).1‖ ≤ _
      rw [Real.norm_of_nonneg (B.FF_fst_nonneg k hS)]
      have : 2 * B.VV k (γ s) / B.cA ≤ 2 * K / B.cA :=
        div_le_div_of_nonneg_right (by linarith [hVK s hs']) hcA.le
      linarith [B.fst_le k hS]
    · change ‖B.XX (γ s)‖ ≤ _
      linarith [B.norm_XX_le hS, hPK s hs']
  have hdisp := norm_image_sub_le_of_norm_deriv_le_segment' (fun s hs => (hpt s hs).hasDerivWithinAt) hbd T
    (right_mem_Icc.2 hT)
  rw [sub_zero, h0] at hdisp
  have hptT : ‖pt (γ T)‖ ≤ ‖y0‖ + Kd * T := by
    have a := norm_add_le (pt y0) (pt (γ T) - pt y0)
    rw [add_sub_cancel] at a
    linarith [norm_pt_le y0]
  have hx : ‖(γ T).1‖ ≤ ‖pt (γ T)‖ := norm_fst_le (pt (γ T))
  have hx2 : ‖(γ T).2.1‖ ≤ ‖pt (γ T)‖ := norm_snd_le (pt (γ T))
  have hPT := hPK T (right_mem_Icc.2 hT)
  have : 0 ≤ ‖y0‖ + Kd * T := by positivity
  refine max_le ?_ (max_le ?_ ?_)
  · linarith
  · linarith
  · linarith

theorem exists_sys {k : ℝ} (hk : 0 ≤ k) {y0 : Ph} (hy0 : y0 ∈ S0) :
    ∃ γ : ℝ → Ph, γ 0 = y0 ∧ ∀ s, 0 ≤ s → γ s ∈ S0 ∧ HasDerivWithinAt γ (B.FF k (γ s)) (Ici 0) s := by
  obtain ⟨b, hb, hap⟩ := B.apriori hk y0
  exact (B.locExt hk).exists_global hy0 b hb hap

end Bg
end Geo
end EV
