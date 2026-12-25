import EinsteinVlasov.Kinematics

/-! # Conservation of the mass shell and growth of the energy along causal geodesics -/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

private theorem diffAt_of_decay {g : Spacetime → Bil Spacetime} {ε δ : ℝ} (hg : MetricDecay g ε δ)
    {z : Spacetime} (hz : 0 ≤ z.1) : DifferentiableAt ℝ g z :=
  (hg.smooth z hz).differentiableAt (by norm_num)

/-- Product rule for `g(U, V)` along a curve. -/
private theorem hasDerivWithinAt_bil {g : Spacetime → Bil Spacetime} {γ U V : ℝ → Spacetime}
    {γ' U' V' : Spacetime} {S : Set ℝ} {s : ℝ} (hd : DifferentiableAt ℝ g (γ s))
    (hγ : HasDerivWithinAt γ γ' S s) (hU : HasDerivWithinAt U U' S s)
    (hV : HasDerivWithinAt V V' S s) :
    HasDerivWithinAt (fun σ => g (γ σ) (U σ) (V σ))
      (fderiv ℝ g (γ s) γ' (U s) (V s) + g (γ s) U' (V s) + g (γ s) (U s) V') S s := by
  have h1 : HasDerivWithinAt (fun σ => g (γ σ)) (fderiv ℝ g (γ s) γ') S s :=
    hd.hasFDerivAt.comp_hasDerivWithinAt s hγ
  have h2 := (h1.clm_apply hU).clm_apply hV
  refine h2.congr_deriv ?_
  simp only [add_apply]

/-- `g(P, P)` is constant along pregeodesics. -/
theorem normSq_const {g : Spacetime → Bil Spacetime} {ε δ : ℝ} {lam : ℝ → ℝ}
    {γ P : ℝ → Spacetime} {a b : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100) (hδ : δ ≤ 1)
    (hg : MetricDecay g ε δ) (hγ : IsPregeodesicOn g lam γ P (Icc a b))
    (ht : ∀ s ∈ Icc a b, 0 ≤ (γ s).1) {s s₀ : ℝ} (hs : s ∈ Icc a b) (hs₀ : s₀ ∈ Icc a b) :
    g (γ s) (P s) (P s) = g (γ s₀) (P s₀) (P s₀) := by
  have key : ∀ σ ∈ Icc a b, HasDerivWithinAt (fun σ => g (γ σ) (P σ) (P σ)) 0 (Icc a b) σ := by
    intro σ hσ
    have hz := (hg.norm_sub_eta_le hε hδ (ht σ hσ)).trans hε'
    have hd := diffAt_of_decay hg (ht σ hσ)
    have hsym := hg.symm _ (ht σ hσ)
    refine (hasDerivWithinAt_bil hd (hγ σ hσ).1 (hγ σ hσ).2 (hγ σ hσ).2).congr_deriv ?_
    have h1 := accel_spec hsym hz hd (P σ) (P σ)
    rw [hsym (P σ) (lam σ • accel g (γ σ) (P σ))]
    simp only [map_smul, smul_apply, smul_eq_mul, h1]
    ring
  rcases (hs.1.trans hs.2).eq_or_lt with hab | hab
  · subst hab
    obtain rfl : s = a := le_antisymm hs.2 hs.1
    obtain rfl : s₀ = s := le_antisymm hs₀.2 hs₀.1
    rfl
  have hconst := (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun σ => g (γ σ) (P σ) (P σ)) (fun σ hσ => (key σ hσ).differentiableWithinAt) ?_ hs hs₀
  · exact hconst
  · intro σ hσ
    have := (key σ hσ).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Icc hab) σ hσ)
    rw [this]; ext; simp

/-- For any vector field `Y`, `d/ds g(P, Y) = lam (½ (∂_Y g)(P,P) + g(P, ∂_P Y))`. -/
theorem hasDerivWithinAt_momentum {g : Spacetime → Bil Spacetime} {ε δ : ℝ} {lam : ℝ → ℝ}
    {γ P : ℝ → Spacetime} {S : Set ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100) (hδ : δ ≤ 1)
    (hg : MetricDecay g ε δ) (hγ : IsPregeodesicOn g lam γ P S) {s : ℝ} (hs : s ∈ S)
    (ht : 0 ≤ (γ s).1) {Y : Spacetime → Spacetime} {Y' : Spacetime →L[ℝ] Spacetime}
    (hY : HasFDerivAt Y Y' (γ s)) :
    HasDerivWithinAt (fun σ => g (γ σ) (P σ) (Y (γ σ)))
      (lam s * ((1 / 2) * fderiv ℝ g (γ s) (Y (γ s)) (P s) (P s) + g (γ s) (P s) (Y' (P s)))) S s := by
  have hz := (hg.norm_sub_eta_le hε hδ ht).trans hε'
  have hd := diffAt_of_decay hg ht
  have hsym := hg.symm _ ht
  have hYγ : HasDerivWithinAt (fun σ => Y (γ σ)) (Y' (lam s • P s)) S s :=
    hY.comp_hasDerivWithinAt s (hγ s hs).1
  refine (hasDerivWithinAt_bil hd (hγ s hs).1 (hγ s hs).2 hYγ).congr_deriv ?_
  have h1 := accel_spec hsym hz hd (P s) (Y (γ s))
  simp only [map_smul, smul_apply, smul_eq_mul, h1]
  ring

/-- Symmetry of `∂_t g`. -/
private theorem fderiv_dt_symm {g : Spacetime → Bil Spacetime} {ε δ : ℝ} (hg : MetricDecay g ε δ)
    {z : Spacetime} (hz : 0 ≤ z.1) (u v : Spacetime) :
    fderiv ℝ g z dt u v = fderiv ℝ g z dt v u := by
  have hd := diffAt_of_decay hg hz
  have hc : HasDerivWithinAt (fun s : ℝ => z + s • dt) dt (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dt).const_add z |>.hasDerivWithinAt (s := Ici 0)
  have hd' : DifferentiableAt ℝ g (z + (0 : ℝ) • dt) := by simpa using hd
  have h1 := hasDerivWithinAt_bil (U := fun _ => u) (V := fun _ => v) hd' hc
    (hasDerivWithinAt_const _ _ _) (hasDerivWithinAt_const _ _ _)
  have h2 := hasDerivWithinAt_bil (U := fun _ => v) (V := fun _ => u) hd' hc
    (hasDerivWithinAt_const _ _ _) (hasDerivWithinAt_const _ _ _)
  have h3 := h2.congr (f₁ := fun s : ℝ => g (z + s • dt) u v)
    (fun s hs => hg.symm _ (by
      have : (0:ℝ) ≤ s := hs
      simp [dt]; positivity) u v) (hg.symm _ (by simpa using hz) u v)
  have := (uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ h1 h3
  simpa using this

private theorem abs_fderiv_le (g : Spacetime → Bil Spacetime) (z w u v : Spacetime) :
    |fderiv ℝ g z w u v| ≤ ‖fderiv ℝ g z‖ * ‖w‖ * ‖u‖ * ‖v‖ := by
  have h1 : ‖fderiv ℝ g z w u v‖ ≤ ‖fderiv ℝ g z w u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖fderiv ℝ g z w u‖ ≤ ‖fderiv ℝ g z w‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖fderiv ℝ g z w‖ ≤ ‖fderiv ℝ g z‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
  rw [← Real.norm_eq_abs]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))

private theorem growth_facts {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8) :
    1 ≤ (1 + t) ^ δ ∧ ((1 + t) ^ δ) ^ 2 ≤ √(1 + t) ∧ 1 ≤ √(1 + t) ∧ √(1 + t) ^ 2 = 1 + t := by
  have h1 : (1:ℝ) ≤ 1 + t := by linarith
  refine ⟨Real.one_le_rpow h1 hδ, ?_, Real.one_le_sqrt.mpr h1, Real.sq_sqrt (by linarith)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le h1
  push_cast; linarith

/-- The size of `∂h` near the light cone, split into an integrable part and a part which carries a
weight in `t - r`. -/
private theorem weight_split {ε D R r k : ℝ} (hε : 0 ≤ ε) (hD : 1 ≤ D) (hDR : D ^ 2 ≤ R)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (hk : 1 ≤ k) :
    ε * D / ((R ^ 2 + r) * k) ≤ ε * (1 / R ^ 2 + 1 / (R * k ^ 2)) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have h1 : ε * D / ((R ^ 2 + r) * k) ≤ ε * (D / (R ^ 2 * k)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε)
  rcases le_total D k with h | h
  · have : D / (R ^ 2 * k) ≤ 1 / R ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) hR2]; nlinarith
    have h2 : 0 ≤ 1 / (R * k ^ 2) := by positivity
    linarith
  · have : D / (R ^ 2 * k) ≤ 1 / (R * k ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : D * k ≤ R := by nlinarith
      have h4 : D * k * (R * k) ≤ R * (R * k) := mul_le_mul_of_nonneg_right h3 (by positivity)
      nlinarith
    have h2 : 0 ≤ 1 / R ^ 2 := by positivity
    linarith

private theorem rho_facts {r : ℝ} (hr : 0 ≤ r) :
    r ≤ √(1 + r ^ 2) ∧ √(1 + r ^ 2) ≤ r + 1 ∧ √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 ∧ 1 ≤ √(1 + r ^ 2) := by
  refine ⟨Real.le_sqrt_of_sq_le (by linarith), ?_, Real.sq_sqrt (by positivity),
    Real.one_le_sqrt.mpr (by nlinarith)⟩
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

private theorem weight_compare {r t ρ : ℝ} (h1 : r ≤ ρ) (h2 : ρ ≤ r + 1) :
    1 / (1 + |t - r|) ^ 2 ≤ 2 / (1 + (ρ - t) ^ 2) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 : |ρ - t| ≤ 1 + |t - r| := by
    have := neg_abs_le (t - r); have := le_abs_self (t - r)
    rw [abs_le]; constructor <;> linarith
  have h4 : (ρ - t) ^ 2 ≤ (1 + |t - r|) ^ 2 := by
    rw [← sq_abs (ρ - t)]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have := abs_nonneg (t - r)
  nlinarith

/-- The scalar inequality behind the energy estimate: `β` is the coefficient of `P` along the
incoming null direction, `c` the rate at which `P` crosses the (smoothed) light cones. -/
private theorem scalar_bound {ε D R r t ρ p0 c β : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100)
    (hD : 1 ≤ D) (hDR : D ^ 2 ≤ R) (hR : 1 ≤ R) (hRt : R ^ 2 = 1 + t) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h1 : r ≤ ρ) (h2 : ρ ≤ r + 1) (hp : 0 ≤ p0)
    (hc : -(2 * (ε * D / (1 + t)) * p0) ≤ c) (hc' : c ≤ 3 * p0) (hβ : |β| ≤ 3 / 2 * p0)
    (hβc : |2 * β - c| ≤ 2 * p0 / (1 + r ^ 2)) :
    β ^ 2 * (ε * D / ((1 + t + r) * (1 + |t - r|))) ≤
      ε * (8 * p0 ^ 2 / (1 + t) + 3 / 2 * p0 * (c / (√(1 + t) * (1 + (ρ - t) ^ 2)))) := by
  have hRs : √(1 + t) = R := by rw [← hRt]; exact Real.sqrt_sq (by linarith)
  rw [hRs]
  set k := 1 + |t - r| with hk
  have hk1 : 1 ≤ k := by have := abs_nonneg (t - r); linarith
  set A := ε * D / ((1 + t + r) * k) with hA
  have hA0 : 0 ≤ A := by positivity
  set W := 1 / (1 + (ρ - t) ^ 2) with hW
  have hW0 : 0 ≤ W := by positivity
  have hW1 : W ≤ 1 := by
    rw [hW, div_le_one (by positivity)]; linarith [sq_nonneg (ρ - t)]
  set u := 1 / (1 + t) with hu
  have hu0 : 0 < u := by positivity
  set e := ε * D * u with he
  have hee : ε * D / (1 + t) = e := by rw [he, hu]; ring
  rw [hee] at hc
  have he0 : 0 ≤ e := by positivity
  have hDD : D ≤ R := le_trans (by rw [sq]; exact le_mul_of_one_le_left (by linarith) hD) hDR
  have hRu : R * R * u = 1 := by rw [hu, ← hRt]; field_simp
  have hiR : 1 / R = R * u := by rw [div_eq_iff (by positivity)]; linarith
  -- the bounds of `A`
  have hA1 : A ≤ ε * (u + R * u * (2 * W)) := by
    have := weight_split hε hD hDR hR hr hk1
    rw [hRt] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ hε)
    have h5 : 1 / (R * k ^ 2) = R * u * (1 / k ^ 2) := by rw [← hiR]; field_simp
    rw [h5]
    have := weight_compare (t := t) h1 h2
    have h6 : R * u * (1 / k ^ 2) ≤ R * u * (2 / (1 + (ρ - t) ^ 2)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h7 : 2 / (1 + (ρ - t) ^ 2) = 2 * W := by rw [hW]; ring
    rw [h7] at h6
    linarith
  have hA2 : A ≤ e := by
    rw [← hee, hA]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    calc 1 + t = (1 + t) * 1 := (mul_one _).symm
      _ ≤ (1 + t + r) * k := mul_le_mul (by linarith) hk1 zero_le_one (by positivity)
  have hDDu : D * D * u ≤ 1 := by
    have h3 : D * D ≤ R * R := mul_le_mul hDD hDD (by linarith) (by linarith)
    have h4 : D * D * u ≤ R * R * u := mul_le_mul_of_nonneg_right h3 hu0.le
    linarith
  have hDRu : D * (R * u) ≤ 1 := by
    have : D * (R * u) ≤ R * (R * u) := mul_le_mul_of_nonneg_right hDD (by positivity)
    linarith
  have hDu : D * u ≤ 1 := by
    have h3 : D * u ≤ D * u * D := le_mul_of_one_le_right (by positivity) hD
    linarith
  have he1 : e ≤ ε := by
    rw [he, mul_assoc]; exact mul_le_of_le_one_right hε hDu
  -- `c A`
  have hcA : c * A ≤ ε * (5 * p0 * u + 2 * (R * u) * W * c) := by
    have h3 : c * A ≤ (c + 2 * e * p0) * A := by
      have : 0 ≤ 2 * e * p0 * A := by positivity
      linarith
    have h4 : (c + 2 * e * p0) * A ≤ (c + 2 * e * p0) * (ε * (u + R * u * (2 * W))) :=
      mul_le_mul_of_nonneg_left hA1 (by linarith)
    have h5 : (c + 2 * e * p0) ≤ 4 * p0 := by
      have : e * p0 ≤ 1 / 100 * p0 := mul_le_mul_of_nonneg_right (he1.trans hε') hp
      linarith
    have h6 : (c + 2 * e * p0) * (ε * u) ≤ 4 * p0 * (ε * u) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h7 : e * (R * u) ≤ ε * u := by
      have : e * (R * u) = ε * u * (D * (R * u)) := by rw [he]; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hDRu
    have h8 : 2 * e * p0 * (ε * (R * u * (2 * W))) ≤ ε * (p0 * u) := by
      have h9 : 2 * e * p0 * (ε * (R * u * (2 * W))) = 4 * (ε * p0 * W) * (e * (R * u)) := by ring
      rw [h9]
      have h10 : 4 * (ε * p0 * W) * (e * (R * u)) ≤ 4 * (ε * p0 * W) * (ε * u) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
      have h11 : 4 * ε * W ≤ 1 := by
        have : ε * W ≤ ε * 1 := mul_le_mul_of_nonneg_left hW1 hε
        linarith
      have h12 : (4 * ε * W) * (ε * p0 * u) ≤ 1 * (ε * p0 * u) :=
        mul_le_mul_of_nonneg_right h11 (by positivity)
      linarith
    linarith
  -- the error terms
  have hE1 : e * A ≤ ε * (ε * u) := by
    have : e * A ≤ e * e := mul_le_mul_of_nonneg_left hA2 he0
    have h3 : e * e = ε * (ε * u) * (D * D * u) := by rw [he]; ring
    have h4 : ε * (ε * u) * (D * D * u) ≤ ε * (ε * u) * 1 :=
      mul_le_mul_of_nonneg_left hDDu (by positivity)
    linarith
  have hE2 : A * (1 / (1 + r ^ 2)) ≤ 2 * (ε * u) := by
    have h3 : 1 + t ≤ 2 * (k * (1 + r ^ 2)) := by
      have h4 := le_abs_self (t - r)
      have h5 : 0 ≤ |t - r| * r ^ 2 := by positivity
      have h6 : k * (1 + r ^ 2) = 1 + r ^ 2 + |t - r| + |t - r| * r ^ 2 := by rw [hk]; ring
      rw [h6]; linarith [sq_nonneg (r - 1), abs_nonneg (t - r), sq_nonneg r]
    have h4 : A * (1 / (1 + r ^ 2)) = ε * D / ((1 + t + r) * (k * (1 + r ^ 2))) := by
      rw [hA]; field_simp
    rw [h4]
    have h5 : ε * D / ((1 + t + r) * (k * (1 + r ^ 2))) ≤ ε * D / ((1 + t) * ((1 + t) / 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul <;> first | positivity | linarith
    refine h5.trans ?_
    have h6 : ε * D / ((1 + t) * ((1 + t) / 2)) = 2 * (ε * u) * (D * u) := by
      rw [hu]; field_simp
    rw [h6]
    exact mul_le_of_le_one_right (by positivity) hDu
  -- `|2 β|`
  have hβ2 : |2 * β| ≤ c + 4 * e * p0 + 2 * p0 * (1 / (1 + r ^ 2)) := by
    have h3 : |2 * β| ≤ |2 * β - c| + |c| := by
      have := abs_add_le (2 * β - c) c; simpa using this
    have h4 : |c| ≤ c + 4 * e * p0 := by
      have := mul_nonneg he0 hp
      rw [abs_le]; constructor <;> linarith
    have h5 : 2 * p0 / (1 + r ^ 2) = 2 * p0 * (1 / (1 + r ^ 2)) := by ring
    linarith
  have hββ : β ^ 2 ≤ 3 / 4 * p0 * |2 * β| := by
    have : |β| * |β| ≤ 3 / 2 * p0 * |β| := mul_le_mul_of_nonneg_right hβ (abs_nonneg β)
    rw [abs_mul, abs_two, ← sq_abs, sq]; linarith
  have hfin : β ^ 2 * A ≤ 3 / 4 * p0 * (c * A + 4 * p0 * (e * A)
      + 2 * p0 * (A * (1 / (1 + r ^ 2)))) := by
    have h3 : β ^ 2 * A ≤ 3 / 4 * p0 * |2 * β| * A := mul_le_mul_of_nonneg_right hββ hA0
    have h4 : 3 / 4 * p0 * A * |2 * β| ≤
        3 / 4 * p0 * A * (c + 4 * e * p0 + 2 * p0 * (1 / (1 + r ^ 2))) :=
      mul_le_mul_of_nonneg_left hβ2 (by positivity)
    linarith
  have hs : c * A + 4 * p0 * (e * A) + 2 * p0 * (A * (1 / (1 + r ^ 2)))
      ≤ ε * (10 * p0 * u + 2 * (R * u) * W * c) := by
    have h3 : 4 * p0 * (e * A) ≤ 4 * p0 * (ε * (ε * u)) :=
      mul_le_mul_of_nonneg_left hE1 (by positivity)
    have h4 : 2 * p0 * (A * (1 / (1 + r ^ 2))) ≤ 2 * p0 * (2 * (ε * u)) :=
      mul_le_mul_of_nonneg_left hE2 (by positivity)
    have h5 : 4 * ε * (ε * p0 * u) ≤ 1 * (ε * p0 * u) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlast : 3 / 4 * p0 * (c * A + 4 * p0 * (e * A) + 2 * p0 * (A * (1 / (1 + r ^ 2))))
      ≤ 3 / 4 * p0 * (ε * (10 * p0 * u + 2 * (R * u) * W * c)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have e1 : c / (R * (1 + (ρ - t) ^ 2)) = (R * u) * W * c := by
    rw [← hiR, hW]; field_simp
  have e2 : 8 * p0 ^ 2 / (1 + t) = 8 * p0 ^ 2 * u := by rw [hu]; ring
  rw [e1, e2]
  have : 0 ≤ ε * p0 ^ 2 * u := by positivity
  linarith

private theorem cone_defect {r ρ u q p0 : ℝ} (hr : 0 < r) (h1 : r ≤ ρ) (h3 : ρ ^ 2 = 1 + r ^ 2)
    (hu : |u| ≤ r * q) (hq : q ≤ 2 * p0) (hq0 : 0 ≤ q) :
    |u * (1 / r - 1 / ρ)| ≤ 2 * p0 / ρ ^ 2 := by
  have hρ0 : 0 < ρ := by linarith
  have h4 : 0 ≤ 1 / r - 1 / ρ := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hr h1
  have h5 : r * (1 / r - 1 / ρ) ≤ 1 / ρ ^ 2 := by
    have : r * (1 / r - 1 / ρ) = (ρ - r) * ρ / ρ ^ 2 := by field_simp
    rw [this]; gcongr; nlinarith
  rw [abs_mul, abs_of_nonneg h4]
  calc |u| * (1 / r - 1 / ρ) ≤ r * q * (1 / r - 1 / ρ) := mul_le_mul_of_nonneg_right hu h4
    _ = q * (r * (1 / r - 1 / ρ)) := by ring
    _ ≤ q * (1 / ρ ^ 2) := mul_le_mul_of_nonneg_left h5 hq0
    _ ≤ 2 * p0 * (1 / ρ ^ 2) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = 2 * p0 / ρ ^ 2 := by ring

/-- Pointwise bound of `(∂_t h)(P, P)` for causal `P`: up to a term which is integrable against
`dt / (1 + t)`, it is controlled by the rate at which `P` crosses the outgoing light cones. -/
private theorem abs_dt_metric_le {g : Spacetime → Bil Spacetime} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 100) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8) (hg : MetricDecay g ε δ) {t : ℝ} {x : Space}
    (ht : 0 ≤ t) {P : Spacetime} (hP : g (t, x) P P ≤ 0) (hP0 : 0 < P.1) :
    |fderiv ℝ g (t, x) dt P P| ≤ ε * (22 * P.1 ^ 2 / (1 + t) + 3 / 2 * P.1 *
      ((P.1 - ⟪x, P.2⟫ / √(1 + ‖x‖ ^ 2)) / (√(1 + t) * (1 + (√(1 + ‖x‖ ^ 2) - t) ^ 2)))) := by
  obtain ⟨hD, hDR, hR, hRt⟩ := growth_facts ht hδ hδ'
  have hz0 : ‖g (t, x) - eta‖ ≤ ε := hg.norm_sub_eta_le (z := (t, x)) hε (by linarith) ht
  have hz : ‖g (t, x) - eta‖ ≤ 1 / 100 := hz0.trans hε'
  have hPn : ‖P‖ ≤ 2 * P.1 := norm_le_of_causal hz hP hP0.le
  have hp := norm_snd_le_of_causal hz hP hP0.le
  have hdt : ‖dt‖ = 1 := by simp [dt, Prod.norm_def]
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    have h1 := hg.dh_le t 0 ht
    simp only [norm_zero, add_zero, sub_zero, abs_of_nonneg ht] at h1
    have h2 : ‖fderiv ℝ g (t, 0)‖ ≤ ε / (1 + t) := by
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 + t) ^ δ ≤ 1 + t := by
        have := Real.rpow_le_rpow_of_exponent_le (x := 1 + t) (by linarith)
          (show δ ≤ 1 by linarith)
        simpa using this
      have h3 : ε * (1 + t) ^ δ * (1 + t) ≤ ε * (1 + t) * (1 + t) := by gcongr
      linarith
    have h3 : |fderiv ℝ g (t, 0) dt P P| ≤ ε / (1 + t) * 1 * (2 * P.1) * (2 * P.1) := by
      refine (abs_fderiv_le g _ _ _ _).trans ?_
      rw [hdt]; gcongr
    refine h3.trans ?_
    have h4 : 0 ≤ ε * (18 * P.1 ^ 2 / (1 + t)) := by positivity
    have h5 : 0 ≤ ε * (3 / 2 * P.1 * ((P.1 - ⟪(0:Space), P.2⟫ / √(1 + ‖(0:Space)‖ ^ 2)) /
        (√(1 + t) * (1 + (√(1 + ‖(0:Space)‖ ^ 2) - t) ^ 2)))) := by
      rw [inner_zero_left, zero_div, sub_zero]; positivity
    have h6 : ε / (1 + t) * 1 * (2 * P.1) * (2 * P.1) + ε * (18 * P.1 ^ 2 / (1 + t))
      = ε * (22 * P.1 ^ 2 / (1 + t)) := by ring
    rw [mul_add]; linarith
  · set r := ‖x‖ with hr
    have hr0 : 0 < r := norm_pos_iff.mpr hx
    obtain ⟨hρ1, hρ2, hρ3, hρ4⟩ := rho_facts hr0.le
    set ρ := √(1 + r ^ 2) with hρ
    set p0 := P.1 with hp0
    set p := P.2 with hpdef
    have hin : |⟪x, p⟫| ≤ r * ‖p‖ := abs_real_inner_le_norm x p
    set β := (p0 - ⟪x, p⟫ / r) / 2 with hβ
    set L : Spacetime := (1, -(r⁻¹ • x)) with hL
    have hLn : ‖L‖ = 1 := by
      have : ‖r⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hr, inv_mul_cancel₀ hr0.ne']
      simp [hL, Prod.norm_def, this]
    set T : Spacetime := P - β • L with hT
    have hTan : T.1 * ‖x‖ = ⟪x, T.2⟫ := by
      have e1 : T.1 = p0 - β := by simp [hT, hL, hp0]
      have e2 : T.2 = p + (β * r⁻¹) • x := by
        simp [hT, hL, hpdef, smul_smul]
      rw [e1, e2, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, ← hr, hβ]
      field_simp; ring
    have hdec : fderiv ℝ g (t, x) dt P P = fderiv ℝ g (t, x) dt T P
        + β * fderiv ℝ g (t, x) dt T L + β ^ 2 * fderiv ℝ g (t, x) dt L L := by
      have hPT : P = T + β • L := by rw [hT]; abel
      have hs := fderiv_dt_symm hg (z := (t, x)) ht L T
      have e : fderiv ℝ g (t, x) dt P P = fderiv ℝ g (t, x) dt (T + β • L) P := by rw [← hPT]
      rw [e]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      have e2 : fderiv ℝ g (t, x) dt L P = fderiv ℝ g (t, x) dt L (T + β • L) := by rw [← hPT]
      rw [e2]
      simp only [map_add, map_smul, smul_eq_mul, hs]
      ring
    have hp3 : ‖p‖ ≤ 2 * p0 := by nlinarith
    have hin2 : |⟪x, p⟫ / r| ≤ ‖p‖ := by
      rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith
    have hin3 : |⟪x, p⟫ / ρ| ≤ ‖p‖ := by
      have : 0 < ρ := by linarith
      rw [abs_div, abs_of_pos this, div_le_iff₀ this]
      nlinarith [norm_nonneg p]
    have hβa : |β| ≤ 3 / 2 * p0 := by
      rw [hβ, abs_le]; rw [abs_le] at hin2; constructor <;> linarith
    have hTn : ‖T‖ ≤ 4 * p0 := by
      have := norm_sub_le P (β • L)
      rw [norm_smul, hLn, Real.norm_eq_abs, ← hT] at this; linarith
    have hεt : ε / (1 + t + r) ≤ ε / (1 + t) :=
      div_le_div_of_nonneg_left hε (by positivity) (by linarith)
    have b1 : |fderiv ℝ g (t, x) dt T P| ≤ ε / (1 + t) * 1 * (4 * p0) * (2 * p0) := by
      refine (hg.dh_good t x ht hx dt T P hTan).trans ?_
      rw [hdt]; gcongr
    have b2 : |fderiv ℝ g (t, x) dt T L| ≤ ε / (1 + t) * 1 * (4 * p0) * 1 := by
      refine (hg.dh_good t x ht hx dt T L hTan).trans ?_
      rw [hdt, hLn]; gcongr
    have b3 : |fderiv ℝ g (t, x) dt L L| ≤ ε * (1 + t) ^ δ / ((1 + t + r) * (1 + |t - r|)) := by
      refine (abs_fderiv_le g _ _ _ _).trans ?_
      rw [hdt, hLn]; simpa using hg.dh_le t x ht
    have b2' : |β * fderiv ℝ g (t, x) dt T L| ≤ 3 / 2 * p0 * (ε / (1 + t) * 1 * (4 * p0) * 1) := by
      rw [abs_mul]; gcongr
    have b3' : |β ^ 2 * fderiv ℝ g (t, x) dt L L| ≤
        β ^ 2 * (ε * (1 + t) ^ δ / ((1 + t + r) * (1 + |t - r|))) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg β)]; gcongr
    have hh : ‖g (t, x) - eta‖ ≤ ε * (1 + t) ^ δ / (1 + t) := by
      exact (hg.h_le t x ht).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [norm_nonneg x]))
    have hsb := scalar_bound (ε := ε) (D := (1 + t) ^ δ) (R := √(1 + t)) (r := r) (t := t) (ρ := ρ)
      (p0 := p0) (c := p0 - ⟪x, p⟫ / ρ) (β := β) hε hε' hD hDR hR hRt hr0.le ht hρ1 hρ2 hP0.le ?_ ?_ hβa
      ?_
    · rw [hdec]
      refine (abs_add_three _ _ _).trans ?_
      have e : ε * (22 * p0 ^ 2 / (1 + t)) = ε / (1 + t) * 1 * (4 * p0) * (2 * p0)
        + 3 / 2 * p0 * (ε / (1 + t) * 1 * (4 * p0) * 1) + ε * (8 * p0 ^ 2 / (1 + t)) := by ring
      rw [mul_add ε] at hsb ⊢
      linarith
    · have h1 : ‖g (t, x) - eta‖ * p0 ≤ ε * (1 + t) ^ δ / (1 + t) * p0 := by gcongr
      rw [abs_le] at hin3; linarith
    · rw [abs_le] at hin3; linarith
    · have e : 2 * β - (p0 - ⟪x, p⟫ / ρ) = -(⟪x, p⟫ * (1 / r - 1 / ρ)) := by rw [hβ]; ring
      rw [e, abs_neg, ← hρ3]
      exact cone_defect hr0 hρ1 hρ3 hin hp3 (norm_nonneg p)

/-- Derivative of the crossing functional `arctan (√(1 + r²) - t) / √(1 + t)`. -/
private theorem hasDerivWithinAt_crossing {γ : ℝ → Spacetime} {v : Spacetime} {l : ℝ} {S : Set ℝ}
    {s : ℝ} (hγ : HasDerivWithinAt γ (l • v) S s) (ht : 0 ≤ (γ s).1) :
    HasDerivWithinAt (fun σ => (√(1 + (γ σ).1))⁻¹ * Real.arctan (√(1 + ‖(γ σ).2‖ ^ 2) - (γ σ).1))
      (-(l * ((v.1 - ⟪(γ s).2, v.2⟫ / √(1 + ‖(γ s).2‖ ^ 2)) /
          (√(1 + (γ s).1) * (1 + (√(1 + ‖(γ s).2‖ ^ 2) - (γ s).1) ^ 2))))
        - l * v.1 / (1 + (γ s).1) * (Real.arctan (√(1 + ‖(γ s).2‖ ^ 2) - (γ s).1)
          / (2 * √(1 + (γ s).1)))) S s := by
  have h1 : HasDerivWithinAt (fun σ => (γ σ).1) (l * v.1) S s := by
    exact (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt s hγ
  have h2 : HasDerivWithinAt (fun σ => (γ σ).2) (l • v.2) S s := by
    exact (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt s hγ
  have hτ : 0 < 1 + (γ s).1 := by linarith
  have hR : 0 < √(1 + (γ s).1) := Real.sqrt_pos.mpr hτ
  have hR2 : √(1 + (γ s).1) ^ 2 = 1 + (γ s).1 := Real.sq_sqrt hτ.le
  have hρ : 0 < √(1 + ‖(γ s).2‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h3 : HasDerivWithinAt (fun σ => (√(1 + (γ σ).1))⁻¹)
      (-(l * v.1 / (2 * √(1 + (γ s).1))) / √(1 + (γ s).1) ^ 2) S s :=
    ((h1.const_add 1).sqrt hτ.ne').inv hR.ne'
  have h4 : HasDerivWithinAt (fun σ => √(1 + ‖(γ σ).2‖ ^ 2) - (γ σ).1)
      (2 * ⟪(γ s).2, l • v.2⟫ / (2 * √(1 + ‖(γ s).2‖ ^ 2)) - l * v.1) S s :=
    ((h2.norm_sq.const_add 1).sqrt (by positivity)).sub h1
  refine (h3.mul h4.arctan).congr_deriv ?_
  rw [inner_smul_right, hR2]
  set θ := Real.arctan (√(1 + ‖(γ s).2‖ ^ 2) - (γ s).1)
  set u := √(1 + ‖(γ s).2‖ ^ 2) - (γ s).1
  have hu : 0 < 1 + u ^ 2 := by positivity
  field_simp
  ring

/-- Logarithmic derivative of the energy. -/
private theorem log_energy_deriv {g : Spacetime → Bil Spacetime} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 100) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8) (hg : MetricDecay g ε δ) {z P : Spacetime}
    (ht : 0 ≤ z.1) (hP : FutureCausal g z P) {l : ℝ} (hl : 0 < l) :
    |l * (1 / 2 * fderiv ℝ g z dt P P) / -(g z P dt)| ≤ ε * (24 * (l * P.1 / (1 + z.1))
      - 3 / 2 * (-(l * ((P.1 - ⟪z.2, P.2⟫ / √(1 + ‖z.2‖ ^ 2)) /
          (√(1 + z.1) * (1 + (√(1 + ‖z.2‖ ^ 2) - z.1) ^ 2))))
        - l * P.1 / (1 + z.1) * (Real.arctan (√(1 + ‖z.2‖ ^ 2) - z.1) / (2 * √(1 + z.1))))) := by
  have hz : ‖g z - eta‖ ≤ 1 / 100 := (hg.norm_sub_eta_le hε (by linarith) ht).trans hε'
  have hp0 := hP.2
  have hE : P.1 / 2 ≤ -(g z P dt) := le_neg_dt_of_causal hz hP.1 hp0.le
  have hE0 : 0 < -(g z P dt) := by linarith
  have key := abs_dt_metric_le (x := z.2) hε hε' hδ hδ' hg ht (P := P) hP.1 hP.2
  set B := (P.1 - ⟪z.2, P.2⟫ / √(1 + ‖z.2‖ ^ 2)) /
          (√(1 + z.1) * (1 + (√(1 + ‖z.2‖ ^ 2) - z.1) ^ 2)) with hB
  set θ := Real.arctan (√(1 + ‖z.2‖ ^ 2) - z.1) / (2 * √(1 + z.1)) with hθ
  have hθ1 : -1 ≤ θ := by
    have h1 : 1 ≤ √(1 + z.1) := Real.one_le_sqrt.mpr (by linarith)
    have h2 := Real.neg_pi_div_two_lt_arctan (√(1 + ‖z.2‖ ^ 2) - z.1)
    have h3 := Real.pi_lt_four
    rw [hθ, le_div_iff₀ (by positivity)]
    linarith
  have key' : |fderiv ℝ g z dt P P| ≤ ε * (22 * P.1 ^ 2 / (1 + z.1) + 3 / 2 * P.1 * B) := key
  set F := |fderiv ℝ g z dt P P| with hF
  have hF0 : 0 ≤ F := abs_nonneg _
  have e1 : |l * (1 / 2 * fderiv ℝ g z dt P P) / -(g z P dt)| = l / 2 * F / -(g z P dt) := by
    rw [abs_div, abs_of_pos hE0, abs_mul, abs_of_pos hl, abs_mul, ← hF,
      abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]; ring
  rw [e1]
  have h1 : l / 2 * F / -(g z P dt) ≤ l / 2 * F / (P.1 / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hE
  have h2 : l / 2 * F / (P.1 / 2) = l / P.1 * F := by field_simp
  have h3 : l / P.1 * F ≤ l / P.1 * (ε * (22 * P.1 ^ 2 / (1 + z.1) + 3 / 2 * P.1 * B)) :=
    mul_le_mul_of_nonneg_left key' (by positivity)
  have hτ : 0 < 1 + z.1 := by linarith
  have h4 : l / P.1 * (ε * (22 * P.1 ^ 2 / (1 + z.1) + 3 / 2 * P.1 * B))
      = ε * (22 * (l * P.1 / (1 + z.1)) + 3 / 2 * (l * B)) := by field_simp
  have h5 : 0 ≤ ε * (l * P.1 / (1 + z.1)) := by positivity
  have h6 : 0 ≤ ε * (l * P.1 / (1 + z.1)) * (θ + 1) := mul_nonneg h5 (by linarith)
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ _ := by linarith

/-- The energy is a positive quantity with a controlled logarithm. -/
private theorem log_energy_diff_le {g : Spacetime → Bil Spacetime} {ε δ : ℝ} {lam : ℝ → ℝ}
    {γ P : ℝ → Spacetime} {a b : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8)
    (hg : MetricDecay g ε δ) (hab : a ≤ b) (hl : ∀ s ∈ Icc a b, 0 < lam s)
    (hγ : IsPregeodesicOn g lam γ P (Icc a b)) (ht : ∀ s ∈ Icc a b, 0 ≤ (γ s).1)
    (hP : ∀ s ∈ Icc a b, FutureCausal g (γ s) (P s)) {c : ℝ} (hc : |c| = 1) :
    c * (Real.log (-(g (γ b) (P b) dt)) - Real.log (-(g (γ a) (P a) dt)))
      ≤ 24 * ε + 24 * ε * (Real.log (1 + (γ b).1) - Real.log (1 + (γ a).1)) := by
  set K : ℝ → ℝ := fun σ => (√(1 + (γ σ).1))⁻¹ * Real.arctan (√(1 + ‖(γ σ).2‖ ^ 2) - (γ σ).1)
    with hK
  have hE : ∀ s ∈ Icc a b, 0 < -(g (γ s) (P s) dt) := by
    intro s hs
    have hz : ‖g (γ s) - eta‖ ≤ 1 / 100 :=
      (hg.norm_sub_eta_le hε (by linarith) (ht s hs)).trans hε'
    have := le_neg_dt_of_causal hz (hP s hs).1 (hP s hs).2.le
    have := (hP s hs).2
    linarith
  have hKb : ∀ s ∈ Icc a b, |K s| ≤ 2 := by
    intro s hs
    have h1 : 1 ≤ √(1 + (γ s).1) := Real.one_le_sqrt.mpr (by linarith [ht s hs])
    have h2 : |Real.arctan (√(1 + ‖(γ s).2‖ ^ 2) - (γ s).1)| ≤ 2 := by
      have h3 := Real.pi_lt_four
      rw [abs_le]
      constructor
      · linarith [Real.neg_pi_div_two_lt_arctan (√(1 + ‖(γ s).2‖ ^ 2) - (γ s).1)]
      · linarith [Real.arctan_lt_pi_div_two (√(1 + ‖(γ s).2‖ ^ 2) - (γ s).1)]
    rw [hK]
    simp only
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (√(1 + (γ s).1))⁻¹ * _ ≤ 1 * 2 :=
          mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (abs_nonneg _) zero_le_one
      _ = 2 := by norm_num
  have hanti : AntitoneOn (fun σ => c * Real.log (-(g (γ σ) (P σ) dt))
      - ε * (24 * Real.log (1 + (γ σ).1) - 3 / 2 * K σ)) (Icc a b) := by
    have hder := fun s (hs : s ∈ Icc a b) =>
      (((hasDerivWithinAt_momentum hε hε' (by linarith) hg hγ hs (ht s hs)
        (hasFDerivAt_const dt (γ s))).neg.log (hE s hs).ne').const_mul c).sub
      ((((((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivWithinAt s
        (hγ s hs).1).const_add 1).log (by have := ht s hs; exact (by linarith : 1 + (γ s).1 ≠ 0))).const_mul 24).sub
        ((hasDerivWithinAt_crossing (hγ s hs).1 (ht s hs)).const_mul (3 / 2)) |>.const_mul ε)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).mono interior_subset) ?_
    intro s hs
    have hs' := interior_subset hs
    have key := log_energy_deriv hε hε' hδ hδ' hg (ht s hs') (hP s hs') (hl s hs')
    rw [abs_le] at key
    rcases (abs_eq zero_le_one).mp hc with rfl | rfl
    · simp only [Pi.neg_apply, Function.comp_apply, zero_apply, map_zero, add_zero,
        ContinuousLinearMap.coe_fst', Prod.smul_fst,
        smul_eq_mul]
      rw [neg_div, one_mul]
      linarith [key.1]
    · simp only [Pi.neg_apply, Function.comp_apply, zero_apply, map_zero, add_zero,
        ContinuousLinearMap.coe_fst', Prod.smul_fst,
        smul_eq_mul]
      rw [neg_div]
      linarith [key.2]
  have h1 := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only at h1
  have h2 := hKb a (left_mem_Icc.mpr hab)
  have h3 := hKb b (right_mem_Icc.mpr hab)
  rw [abs_le] at h2 h3
  have h4 : ε * (K a - K b) ≤ ε * 4 := mul_le_mul_of_nonneg_left (by linarith) hε
  linarith

private theorem le_of_log_diff {E E' τ τ' C : ℝ} (hE : 0 < E) (hE' : 0 < E') (hτ : 0 < τ)
    (hτ' : 0 < τ')
    (h : Real.log E' - Real.log E ≤ C + C * (Real.log τ' - Real.log τ)) :
    E' ≤ Real.exp C * (τ' / τ) ^ C * E := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_div hτ'.ne' hτ.ne']
  calc E' = Real.exp (Real.log E') := (Real.exp_log hE').symm
    _ ≤ Real.exp (C + (Real.log τ' - Real.log τ) * C + Real.log E) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hE]

/-- **Energy growth.** Along causal geodesics the energy `E = -g(P, ∂_t)` changes at most by a
factor `e^{Cε} ((1+t)/(1+t'))^{Cε}`. The estimate uses the null structure: the only component of
`∂h` without `1/(1+t)` decay is weighted by the rate at which the geodesic crosses the outgoing
light cones. -/
theorem energy_growth : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧ 0 < C ∧
    ∀ (g : Spacetime → Bil Spacetime) (ε δ : ℝ) (lam : ℝ → ℝ) (γ P : ℝ → Spacetime) (a b : ℝ),
      0 ≤ ε → ε ≤ ε₀ → 0 ≤ δ → δ ≤ 1 / 8 → MetricDecay g ε δ → a ≤ b →
      (∀ s ∈ Icc a b, 0 < lam s) → IsPregeodesicOn g lam γ P (Icc a b) →
      (∀ s ∈ Icc a b, 0 ≤ (γ s).1) → (∀ s ∈ Icc a b, FutureCausal g (γ s) (P s)) →
      -(g (γ b) (P b) dt) ≤ Real.exp (C * ε) * ((1 + (γ b).1) / (1 + (γ a).1)) ^ (C * ε)
          * -(g (γ a) (P a) dt) ∧
      -(g (γ a) (P a) dt) ≤ Real.exp (C * ε) * ((1 + (γ b).1) / (1 + (γ a).1)) ^ (C * ε)
          * -(g (γ b) (P b) dt) := by
  refine ⟨1 / 100, 24, by norm_num, le_rfl, by norm_num, ?_⟩
  intro g ε δ lam γ P a b hε hε' hδ hδ' hg hab hl hγ ht hP
  have hE : ∀ s ∈ Icc a b, 0 < -(g (γ s) (P s) dt) := by
    intro s hs
    have hz : ‖g (γ s) - eta‖ ≤ 1 / 100 :=
      (hg.norm_sub_eta_le hε (by linarith) (ht s hs)).trans hε'
    have := le_neg_dt_of_causal hz (hP s hs).1 (hP s hs).2.le
    have := (hP s hs).2
    linarith
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hτa : 0 < 1 + (γ a).1 := by linarith [ht a ha]
  have hτb : 0 < 1 + (γ b).1 := by linarith [ht b hb]
  constructor
  · apply le_of_log_diff (hE a ha) (hE b hb) hτa hτb
    have := log_energy_diff_le hε hε' hδ hδ' hg hab hl hγ ht hP (c := 1) (by simp)
    linarith
  · apply le_of_log_diff (hE b hb) (hE a ha) hτa hτb
    have := log_energy_diff_le hε hε' hδ hδ' hg hab hl hγ ht hP (c := -1) (by simp)
    linarith

/-- The energy cannot tend to `0` in finite time. -/
private theorem energy_pos_of_limit {g : Spacetime → Bil Spacetime} {ε δ : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 100) (hδ' : δ ≤ 1 / 8) (hg : MetricDecay g ε δ) {γ P : ℝ → Spacetime}
    {S : Set ℝ} {s₀ s₁ : ℝ} [(𝓝[S] s₁).NeBot] (ht : 0 ≤ (γ s₁).1)
    (hγc : ContinuousWithinAt γ S s₁) (hPc : ContinuousWithinAt P S s₁)
    (hcaus : g (γ s₁) (P s₁) (P s₁) ≤ 0) (hP0 : (P s₁).1 = 0)
    (hE₀ : 0 < -(g (γ s₀) (P s₀) dt)) (F : ℝ → ℝ) (hF : ContinuousWithinAt F S s₁)
    (hB : ∀ σ ∈ S, -(g (γ s₀) (P s₀) dt) ≤ F σ * -(g (γ σ) (P σ) dt)) : False := by
  have hz : ‖g (γ s₁) - eta‖ ≤ 1 / 100 := (hg.norm_sub_eta_le hε (by linarith) ht).trans hε'
  have h0 : P s₁ = 0 := by
    have := norm_le_of_causal hz hcaus hP0.ge
    rw [hP0, mul_zero] at this
    exact norm_le_zero_iff.mp this
  have hgc : ContinuousWithinAt (fun σ => g (γ σ)) S s₁ :=
    (diffAt_of_decay hg ht).continuousAt.comp_continuousWithinAt hγc
  have hlim := hF.mul ((hgc.clm_apply hPc).clm_apply (continuousWithinAt_const (b := dt))).neg
  have h1 := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hB)
  have h2 : F s₁ * -(g (γ s₁) (P s₁) dt) = 0 := by
    rw [h0, map_zero, zero_apply, neg_zero, mul_zero]
  exact absurd (h1.trans_eq h2) (not_le.mpr hE₀)

/-- A geodesic that is future causal at one point is future causal everywhere. -/
theorem futureCausal_persists : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 100 ∧
    ∀ (g : Spacetime → Bil Spacetime) (ε δ : ℝ) (lam : ℝ → ℝ) (γ P : ℝ → Spacetime) (a b s₀ : ℝ),
      0 ≤ ε → ε ≤ ε₀ → 0 ≤ δ → δ ≤ 1 / 8 → MetricDecay g ε δ →
      (∀ s ∈ Icc a b, 0 < (P s).1 → 0 < lam s) → IsPregeodesicOn g lam γ P (Icc a b) →
      (∀ s ∈ Icc a b, 0 ≤ (γ s).1) → s₀ ∈ Icc a b → FutureCausal g (γ s₀) (P s₀) →
      ∀ s ∈ Icc a b, FutureCausal g (γ s) (P s) := by
  obtain ⟨ε₀, C, h0, h1, hC, key⟩ := energy_growth
  refine ⟨ε₀, h0, h1, ?_⟩
  intro g ε δ lam γ P a b s₀ hε hε₀ hδ hδ' hg hl hγ ht hs₀ hP₀
  have hε' : ε ≤ 1 / 100 := hε₀.trans h1
  have hcaus : ∀ s ∈ Icc a b, g (γ s) (P s) (P s) ≤ 0 := fun s hs => by
    rw [normSq_const hε hε' (by linarith) hg hγ ht hs hs₀]; exact hP₀.1
  have hγc : ContinuousOn γ (Icc a b) := fun s hs => (hγ s hs).1.continuousWithinAt
  have hPc : ContinuousOn P (Icc a b) := fun s hs => (hγ s hs).2.continuousWithinAt
  have hP1c : ContinuousOn (fun s => (P s).1) (Icc a b) := continuous_fst.comp_continuousOn hPc
  have hE₀ : 0 < -(g (γ s₀) (P s₀) dt) := by
    have hz : ‖g (γ s₀) - eta‖ ≤ 1 / 100 :=
      (hg.norm_sub_eta_le hε (by linarith) (ht s₀ hs₀)).trans hε'
    have := le_neg_dt_of_causal hz hP₀.1 hP₀.2.le
    have := hP₀.2
    linarith
  have hgrow : ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → (∀ s ∈ Icc c d, 0 < (P s).1) →
      -(g (γ d) (P d) dt) ≤ Real.exp (C * ε) * ((1 + (γ d).1) / (1 + (γ c).1)) ^ (C * ε)
          * -(g (γ c) (P c) dt) ∧
      -(g (γ c) (P c) dt) ≤ Real.exp (C * ε) * ((1 + (γ d).1) / (1 + (γ c).1)) ^ (C * ε)
          * -(g (γ d) (P d) dt) := fun c d hcd hsub hpos =>
    key g ε δ lam γ P c d hε hε₀ hδ hδ' hg hcd (fun s hs => hl s (hsub hs) (hpos s hs))
      (fun s hs => ⟨(hγ s (hsub hs)).1.mono hsub, (hγ s (hsub hs)).2.mono hsub⟩)
      (fun s hs => ht s (hsub hs)) (fun s hs => ⟨hcaus s (hsub hs), hpos s hs⟩)
  intro s hs
  refine ⟨hcaus s hs, ?_⟩
  by_contra hneg
  rw [not_lt] at hneg
  rcases le_total s₀ s with h | h
  · -- first zero of `P⁰` to the right of `s₀`
    have hsub : Icc s₀ s ⊆ Icc a b := Icc_subset_Icc hs₀.1 hs.2
    set Z := Icc s₀ s ∩ (fun σ => (P σ).1) ⁻¹' Iic 0 with hZ
    have hZc : IsClosed Z := (hP1c.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZn : Z.Nonempty := ⟨s, right_mem_Icc.mpr h, hneg⟩
    have hZb : BddBelow Z := ⟨s₀, fun σ hσ => hσ.1.1⟩
    set s₁ := sInf Z with hs₁
    have hm : s₁ ∈ Z := hZc.csInf_mem hZn hZb
    have hpos : ∀ σ ∈ Ico s₀ s₁, 0 < (P σ).1 := by
      intro σ hσ
      by_contra hn
      rw [not_lt] at hn
      have : s₁ ≤ σ := csInf_le hZb ⟨⟨hσ.1, hσ.2.le.trans hm.1.2⟩, hn⟩
      exact absurd hσ.2 (not_lt.mpr this)
    have hlt : s₀ < s₁ := by
      rcases hm.1.1.eq_or_lt with h2 | h2
      · exfalso; have h3 : (P s₁).1 ≤ 0 := hm.2
        rw [← h2] at h3; exact absurd hP₀.2 (not_lt.mpr h3)
      · exact h2
    have hsI : Ico s₀ s₁ ⊆ Icc a b := fun σ hσ => hsub ⟨hσ.1, hσ.2.le.trans hm.1.2⟩
    have hs₁m : s₁ ∈ Icc a b := hsub hm.1
    have : (𝓝[Ico s₀ s₁] s₁).NeBot := right_nhdsWithin_Ico_neBot hlt
    have hcγ := (hγc s₁ hs₁m).mono hsI
    have hcP := (hPc s₁ hs₁m).mono hsI
    have hcP1 : ContinuousWithinAt (fun σ => (P σ).1) (Ico s₀ s₁) s₁ := (hP1c s₁ hs₁m).mono hsI
    have hz1 : (P s₁).1 = 0 := le_antisymm hm.2
      (ge_of_tendsto hcP1 (eventually_mem_nhdsWithin.mono fun σ hσ => (hpos σ hσ).le))
    have hcγ1 : ContinuousWithinAt (fun σ => (γ σ).1) (Ico s₀ s₁) s₁ :=
      continuous_fst.continuousAt.comp_continuousWithinAt hcγ
    have hτ₀ : 0 < 1 + (γ s₀).1 := by linarith [ht s₀ hs₀]
    have hτ₁ : 0 < 1 + (γ s₁).1 := by linarith [ht s₁ hs₁m]
    refine energy_pos_of_limit (S := Ico s₀ s₁) hε hε' hδ' hg (ht s₁ hs₁m) hcγ hcP
      (hcaus s₁ hs₁m) hz1 hE₀
      (fun σ => Real.exp (C * ε) * ((1 + (γ σ).1) / (1 + (γ s₀).1)) ^ (C * ε)) ?_ ?_
    · exact continuousWithinAt_const.mul (((continuousWithinAt_const.add hcγ1).div
        continuousWithinAt_const hτ₀.ne').rpow_const (Or.inl (div_pos hτ₁ hτ₀).ne'))
    · intro σ hσ
      exact (hgrow s₀ σ hσ.1 (Icc_subset_Icc hs₀.1 (hsI hσ).2)
        (fun τ hτ => hpos τ ⟨hτ.1, hτ.2.trans_lt hσ.2⟩)).2
  · -- last zero of `P⁰` to the left of `s₀`
    have hsub : Icc s s₀ ⊆ Icc a b := Icc_subset_Icc hs.1 hs₀.2
    set Z := Icc s s₀ ∩ (fun σ => (P σ).1) ⁻¹' Iic 0 with hZ
    have hZc : IsClosed Z := (hP1c.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZn : Z.Nonempty := ⟨s, left_mem_Icc.mpr h, hneg⟩
    have hZb : BddAbove Z := ⟨s₀, fun σ hσ => hσ.1.2⟩
    set s₁ := sSup Z with hs₁
    have hm : s₁ ∈ Z := hZc.csSup_mem hZn hZb
    have hpos : ∀ σ ∈ Ioc s₁ s₀, 0 < (P σ).1 := by
      intro σ hσ
      by_contra hn
      rw [not_lt] at hn
      have : σ ≤ s₁ := le_csSup hZb ⟨⟨hm.1.1.trans hσ.1.le, hσ.2⟩, hn⟩
      exact absurd hσ.1 (not_lt.mpr this)
    have hlt : s₁ < s₀ := by
      rcases hm.1.2.eq_or_lt with h2 | h2
      · exfalso; have h3 : (P s₁).1 ≤ 0 := hm.2
        rw [h2] at h3; exact absurd hP₀.2 (not_lt.mpr h3)
      · exact h2
    have hsI : Ioc s₁ s₀ ⊆ Icc a b := fun σ hσ => hsub ⟨hm.1.1.trans hσ.1.le, hσ.2⟩
    have hs₁m : s₁ ∈ Icc a b := hsub hm.1
    have : (𝓝[Ioc s₁ s₀] s₁).NeBot := left_nhdsWithin_Ioc_neBot hlt
    have hcγ := (hγc s₁ hs₁m).mono hsI
    have hcP := (hPc s₁ hs₁m).mono hsI
    have hcP1 : ContinuousWithinAt (fun σ => (P σ).1) (Ioc s₁ s₀) s₁ := (hP1c s₁ hs₁m).mono hsI
    have hz1 : (P s₁).1 = 0 := le_antisymm hm.2
      (ge_of_tendsto hcP1 (eventually_mem_nhdsWithin.mono fun σ hσ => (hpos σ hσ).le))
    have hcγ1 : ContinuousWithinAt (fun σ => (γ σ).1) (Ioc s₁ s₀) s₁ :=
      continuous_fst.continuousAt.comp_continuousWithinAt hcγ
    have hτ₀ : 0 < 1 + (γ s₀).1 := by linarith [ht s₀ hs₀]
    have hτ₁ : 0 < 1 + (γ s₁).1 := by linarith [ht s₁ hs₁m]
    refine energy_pos_of_limit (S := Ioc s₁ s₀) hε hε' hδ' hg (ht s₁ hs₁m) hcγ hcP
      (hcaus s₁ hs₁m) hz1 hE₀
      (fun σ => Real.exp (C * ε) * ((1 + (γ s₀).1) / (1 + (γ σ).1)) ^ (C * ε)) ?_ ?_
    · exact continuousWithinAt_const.mul ((continuousWithinAt_const.div
        (continuousWithinAt_const.add hcγ1) hτ₁.ne').rpow_const (Or.inl (div_pos hτ₀ hτ₁).ne'))
    · intro σ hσ
      exact (hgrow σ s₀ hσ.2 (Icc_subset_Icc (hsI hσ).1 hs₀.2)
        (fun τ hτ => hpos τ ⟨hσ.1.trans_le hτ.1, hτ.2⟩)).1

end EinsteinVlasov
