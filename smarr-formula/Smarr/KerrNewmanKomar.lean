import Smarr.KerrNewman
/-! # Mass, angular momentum and charge of Kerr–Newman as integrals at infinity -/
open Matrix MeasureTheory Filter Topology
noncomputable section
namespace Smarr
namespace KerrNewman

variable {M a Q : ℝ}

/-- `∮ ⋆dξ♭` over the sphere `v = const, r = const` of the Kerr–Newman metric. -/
def komarFluxKN (M a Q : ℝ) (ξ : R4 → R4) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    komarForm (metric M a Q) ξ ![0, r, θ, φ] (Pi.single 2 1) (Pi.single 3 1)

/-- The electromagnetic field `F = dA`, `F_{bc} = ∂_b A_c - ∂_c A_b`. -/
def maxwell (a Q : ℝ) (x : R4) : Mat4 :=
  Matrix.of fun b c => pd b (fun y => potential a Q y c) x - pd c (fun y => potential a Q y b) x

private lemma hodge2_e23 (w : ℝ) (G F : Mat4) :
    hodge2 w G F (Pi.single 2 1) (Pi.single 3 1)
      = w / 2 * ((G⁻¹ * F * (G⁻¹)ᵀ) 0 1 - (G⁻¹ * F * (G⁻¹)ᵀ) 1 0) := by
  unfold hodge2
  generalize G⁻¹ * F * (G⁻¹)ᵀ = K
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
    Pi.single_apply]
  ring

private lemma inv_metric (x : R4) (hS : Sig a (x 1) (x 2) ≠ 0) (hs : Real.sin (x 2) ≠ 0) :
    (metric M a Q x)⁻¹ =
      !![a ^ 2 * Real.sin (x 2) ^ 2 / Sig a (x 1) (x 2), (x 1 ^ 2 + a ^ 2) / Sig a (x 1) (x 2), 0,
          a / Sig a (x 1) (x 2);
        (x 1 ^ 2 + a ^ 2) / Sig a (x 1) (x 2), Del M a Q (x 1) / Sig a (x 1) (x 2), 0,
          a / Sig a (x 1) (x 2);
        0, 0, 1 / Sig a (x 1) (x 2), 0;
        a / Sig a (x 1) (x 2), a / Sig a (x 1) (x 2), 0,
          1 / (Sig a (x 1) (x 2) * Real.sin (x 2) ^ 2)] := by
  apply Matrix.inv_eq_right_inv
  have hc : Real.cos (x 2) ^ 2 = 1 - Real.sin (x 2) ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq (x 2)]; ring
  have hS2 : Sig a (x 1) (x 2) = x 1 ^ 2 + a ^ 2 * (1 - Real.sin (x 2) ^ 2) := by
    rw [Sig, hc]
  unfold metric
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;>
    (try rw [hS2]) <;> ring

private lemma pd_eq_zero {f : R4 → ℝ} {x : R4} {i : Fin 4}
    (h : ∀ t : ℝ, f (x + t • Pi.single i 1) = f x) : pd i f x = 0 := by
  unfold pd
  by_cases hf : DifferentiableAt ℝ f x
  · rw [← hf.lineDeriv_eq_fderiv]
    simp [lineDeriv, h]
  · simp [fderiv_zero_of_not_differentiableAt hf]

private lemma pd_one {f : R4 → ℝ} {r θ φ d : ℝ} (hf : DifferentiableAt ℝ f ![0, r, θ, φ])
    (h : HasDerivAt (fun t => f ![0, t, θ, φ]) d r) : pd 1 f ![0, r, θ, φ] = d := by
  unfold pd
  have h1 : HasDerivAt (fun t : ℝ => (![0, t, θ, φ] : R4)) (Pi.single 1 1) r := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const r (0:ℝ)
    · simpa using hasDerivAt_id' r
    · simpa using hasDerivAt_const r θ
    · simpa using hasDerivAt_const r φ
  exact (hf.hasFDerivAt.comp_hasDerivAt r h1).unique h

private lemma Sig_pos' {r : ℝ} (hr : 0 < r) (θ : ℝ) : 0 < Sig a r θ := by
  unfold Sig; positivity

/-- Dual of a two-form `F` with `F₁₀ = d₀`, `F₁₃ = d₃`, `F₀₃ = 0` on the sphere. -/
private lemma hodge2_metric {r θ φ : ℝ} (hr : 0 < r) (hs : 0 < Real.sin θ) (F : Mat4) (d0 d3 : ℝ)
    (h00 : F 0 0 = 0) (h11 : F 1 1 = 0) (h33 : F 3 3 = 0) (h03 : F 0 3 = 0) (h30 : F 3 0 = 0)
    (h10 : F 1 0 = d0) (h01 : F 0 1 = -d0) (h13 : F 1 3 = d3) (h31 : F 3 1 = -d3) :
    hodge2 (√|(metric M a Q ![0, r, θ, φ]).det|) (metric M a Q ![0, r, θ, φ]) F
        (Pi.single 2 1) (Pi.single 3 1)
      = Real.sin θ / Sig a r θ * (d0 * ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * Del M a Q r)
          + d3 * a * (r ^ 2 + a ^ 2 - Del M a Q r)) := by
  have hS := Sig_pos' (a := a) hr θ
  have hdet : √|(metric M a Q ![0, r, θ, φ]).det| = Sig a r θ * Real.sin θ := by
    rw [det_metric _ (by simpa using hS.ne'), abs_neg, abs_sq]
    simpa using Real.sqrt_sq (mul_pos hS hs).le
  rw [hdet, hodge2_e23, inv_metric _ (by simpa using hS.ne') (by simpa using hs.ne')]
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply, h00, h11, h33, h03, h30,
    h10, h01, h13, h31]
  simp
  field_simp
  ring

/-- Dual of `dα` for a one-form `α` whose components do not depend on `v, φ`. -/
private lemma hodge2_dform {r θ φ : ℝ} (hr : 0 < r) (hs : 0 < Real.sin θ) (α : Fin 4 → R4 → ℝ)
    (d0 d3 : ℝ) (h0 : ∀ i x (t : ℝ), α i (x + t • Pi.single 0 1) = α i x)
    (h3 : ∀ i x (t : ℝ), α i (x + t • Pi.single 3 1) = α i x)
    (hd0 : pd 1 (α 0) ![0, r, θ, φ] = d0) (hd3 : pd 1 (α 3) ![0, r, θ, φ] = d3) :
    hodge2 (√|(metric M a Q ![0, r, θ, φ]).det|) (metric M a Q ![0, r, θ, φ])
        (Matrix.of fun b c => pd b (α c) ![0, r, θ, φ] - pd c (α b) ![0, r, θ, φ])
        (Pi.single 2 1) (Pi.single 3 1)
      = Real.sin θ / Sig a r θ * (d0 * ((r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * Real.sin θ ^ 2 * Del M a Q r)
          + d3 * a * (r ^ 2 + a ^ 2 - Del M a Q r)) := by
  have e0 : ∀ i, pd 0 (α i) ![0, r, θ, φ] = 0 := fun i => pd_eq_zero (h0 i _)
  have e3 : ∀ i, pd 3 (α i) ![0, r, θ, φ] = 0 := fun i => pd_eq_zero (h3 i _)
  apply hodge2_metric hr hs <;> simp [e0, e3, hd0, hd3]

private lemma hasDerivAt_sq (r : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
  simpa using hasDerivAt_pow 2 r

private lemma hasDerivAt_Sig (r θ : ℝ) : HasDerivAt (fun t => Sig a t θ) (2 * r) r := by
  unfold Sig
  simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2 * Real.cos θ ^ 2)

private lemma hasDerivAt_Del (r : ℝ) : HasDerivAt (fun t => Del M a Q t) (2 * r - 2 * M) r := by
  unfold Del
  simpa using ((((hasDerivAt_pow 2 r).sub ((hasDerivAt_id' r).const_mul (2 * M))).add_const
    (a ^ 2)).add_const (Q ^ 2))

/-- Integrand of the Komar mass, in the variable `u = 1 / r`. -/
private def f1 (M a Q u θ : ℝ) : ℝ :=
  2 * (a ^ 2 * u ^ 2 + 1) * (a ^ 2 * M * Real.cos θ ^ 2 * u ^ 2 - M + Q ^ 2 * u) * Real.sin θ
    / (1 + a ^ 2 * Real.cos θ ^ 2 * u ^ 2) ^ 2

private def f2 (M a Q u θ : ℝ) : ℝ :=
  -2 * a * (a ^ 4 * M * Real.cos θ ^ 2 * u ^ 4 - a ^ 2 * M * Real.cos θ ^ 2 * u ^ 2
      - a ^ 2 * M * u ^ 2 + a ^ 2 * Q ^ 2 * Real.cos θ ^ 2 * u ^ 3 + a ^ 2 * Q ^ 2 * u ^ 3
      - 3 * M + 2 * Q ^ 2 * u) * Real.sin θ ^ 3
    / (1 + a ^ 2 * Real.cos θ ^ 2 * u ^ 2) ^ 2

private def f3 (a Q u θ : ℝ) : ℝ :=
  Q * (a ^ 2 * u ^ 2 + 1) * (1 - a ^ 2 * Real.cos θ ^ 2 * u ^ 2) * Real.sin θ
    / (1 + a ^ 2 * Real.cos θ ^ 2 * u ^ 2) ^ 2

private lemma integrand1 {r θ φ : ℝ} (hr : 0 < r) (hs : 0 < Real.sin θ) :
    komarForm (metric M a Q) dt ![0, r, θ, φ] (Pi.single 2 1) (Pi.single 3 1)
      = f1 M a Q r⁻¹ θ := by
  have hS := Sig_pos' (a := a) hr θ
  have hS' : r ^ 2 + a ^ 2 * Real.cos θ ^ 2 ≠ 0 := hS.ne'
  have a0 : flat (metric M a Q) dt 0 = fun x => -(Del M a Q (x 1) - a ^ 2 * Real.sin (x 2) ^ 2)
      / Sig a (x 1) (x 2) := by
    funext x; simp [flat, metric, dt, Fin.sum_univ_four]
  have a3 : flat (metric M a Q) dt 3 = fun x => -(a * Real.sin (x 2) ^ 2 * (x 1 ^ 2 + a ^ 2
      - Del M a Q (x 1))) / Sig a (x 1) (x 2) := by
    funext x; simp [flat, metric, dt, Fin.sum_univ_four]
  unfold komarForm dFlat
  rw [hodge2_dform hr hs (flat (metric M a Q) dt)
    ((-(2 * r - 2 * M) * Sig a r θ - -(Del M a Q r - a ^ 2 * Real.sin θ ^ 2) * (2 * r))
      / Sig a r θ ^ 2)
    ((-(a * Real.sin θ ^ 2 * (2 * r - (2 * r - 2 * M))) * Sig a r θ
      - -(a * Real.sin θ ^ 2 * (r ^ 2 + a ^ 2 - Del M a Q r)) * (2 * r)) / Sig a r θ ^ 2)]
  · have hc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      rw [← Real.sin_sq_add_cos_sq θ]; ring
    unfold f1 Del Sig
    rw [hc]
    have h2 : 1 + a ^ 2 * Real.cos θ ^ 2 * r⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · intro i x t
    fin_cases i <;> simp [flat, metric, dt, Fin.sum_univ_four]
  · intro i x t
    fin_cases i <;> simp [flat, metric, dt, Fin.sum_univ_four]
  · rw [a0]
    apply pd_one
    · have : Sig a ((![0, r, θ, φ] : R4) 1) ((![0, r, θ, φ] : R4) 2) ≠ 0 := hS.ne'
      unfold Sig Del at *
      fun_prop (disch := assumption)
    · exact ((hasDerivAt_Del (M := M) (a := a) (Q := Q) r).sub_const
        (a ^ 2 * Real.sin θ ^ 2)).neg.div (hasDerivAt_Sig r θ) hS.ne'
  · rw [a3]
    apply pd_one
    · have : Sig a ((![0, r, θ, φ] : R4) 1) ((![0, r, θ, φ] : R4) 2) ≠ 0 := hS.ne'
      unfold Sig Del at *
      fun_prop (disch := assumption)
    · exact ((((((hasDerivAt_sq r).add_const (a ^ 2)).sub (hasDerivAt_Del r)).const_mul
        (a * Real.sin θ ^ 2)).neg).div (hasDerivAt_Sig r θ) hS.ne')

private lemma integrand2 {r θ φ : ℝ} (hr : 0 < r) (hs : 0 < Real.sin θ) :
    komarForm (metric M a Q) dφ ![0, r, θ, φ] (Pi.single 2 1) (Pi.single 3 1)
      = f2 M a Q r⁻¹ θ := by
  have hS := Sig_pos' (a := a) hr θ
  have hS' : r ^ 2 + a ^ 2 * Real.cos θ ^ 2 ≠ 0 := hS.ne'
  have a0 : flat (metric M a Q) dφ 0 = fun x => -(a * Real.sin (x 2) ^ 2 * (x 1 ^ 2 + a ^ 2
      - Del M a Q (x 1))) / Sig a (x 1) (x 2) := by
    funext x; simp [flat, metric, dφ, Fin.sum_univ_four]
  have a3 : flat (metric M a Q) dφ 3 = fun x => ((x 1 ^ 2 + a ^ 2) ^ 2
      - Del M a Q (x 1) * a ^ 2 * Real.sin (x 2) ^ 2) / Sig a (x 1) (x 2)
        * Real.sin (x 2) ^ 2 := by
    funext x; simp [flat, metric, dφ, Fin.sum_univ_four]
  unfold komarForm dFlat
  rw [hodge2_dform hr hs (flat (metric M a Q) dφ)
    ((-(a * Real.sin θ ^ 2 * (2 * r - (2 * r - 2 * M))) * Sig a r θ
      - -(a * Real.sin θ ^ 2 * (r ^ 2 + a ^ 2 - Del M a Q r)) * (2 * r)) / Sig a r θ ^ 2)
    ((((2 * (r ^ 2 + a ^ 2) * (2 * r)) - (2 * r - 2 * M) * a ^ 2 * Real.sin θ ^ 2) * Sig a r θ
      - ((r ^ 2 + a ^ 2) ^ 2 - Del M a Q r * a ^ 2 * Real.sin θ ^ 2) * (2 * r)) / Sig a r θ ^ 2
        * Real.sin θ ^ 2)]
  · have hc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      rw [← Real.sin_sq_add_cos_sq θ]; ring
    have hc3 : Real.sin θ ^ 3 = (1 - Real.cos θ ^ 2) * Real.sin θ := by
      rw [← hc]; ring
    unfold f2 Del Sig
    rw [hc3, hc]
    have h2 : 1 + a ^ 2 * Real.cos θ ^ 2 * r⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · intro i x t
    fin_cases i <;> simp [flat, metric, dφ, Fin.sum_univ_four]
  · intro i x t
    fin_cases i <;> simp [flat, metric, dφ, Fin.sum_univ_four]
  · rw [a0]
    apply pd_one
    · have : Sig a ((![0, r, θ, φ] : R4) 1) ((![0, r, θ, φ] : R4) 2) ≠ 0 := hS.ne'
      unfold Sig Del at *
      fun_prop (disch := assumption)
    · exact ((((((hasDerivAt_sq r).add_const (a ^ 2)).sub (hasDerivAt_Del r)).const_mul
        (a * Real.sin θ ^ 2)).neg).div (hasDerivAt_Sig r θ) hS.ne')
  · rw [a3]
    apply pd_one
    · have : Sig a ((![0, r, θ, φ] : R4) 1) ((![0, r, θ, φ] : R4) 2) ≠ 0 := hS.ne'
      unfold Sig Del at *
      fun_prop (disch := assumption)
    · have h1 : HasDerivAt (fun t : ℝ => (t ^ 2 + a ^ 2) ^ 2) (2 * (r ^ 2 + a ^ 2) * (2 * r)) r :=
        HasDerivAt.comp (h₂ := fun t : ℝ => t ^ 2) (h := fun t : ℝ => t ^ 2 + a ^ 2) r
          (hasDerivAt_sq (r ^ 2 + a ^ 2)) ((hasDerivAt_sq r).add_const (a ^ 2))
      exact ((h1.sub (((hasDerivAt_Del r).mul_const (a ^ 2)).mul_const (Real.sin θ ^ 2))).div
        (hasDerivAt_Sig r θ) hS.ne').mul_const (Real.sin θ ^ 2)

private lemma integrand3 {r θ φ : ℝ} (hr : 0 < r) (hs : 0 < Real.sin θ) :
    hodge2 (√|(metric M a Q ![0, r, θ, φ]).det|) (metric M a Q ![0, r, θ, φ])
          (maxwell a Q ![0, r, θ, φ]) (Pi.single 2 1) (Pi.single 3 1)
      = f3 a Q r⁻¹ θ := by
  have hS := Sig_pos' (a := a) hr θ
  have hS' : r ^ 2 + a ^ 2 * Real.cos θ ^ 2 ≠ 0 := hS.ne'
  unfold maxwell
  rw [hodge2_dform hr hs (fun i y => potential a Q y i)
    (-((Q * 1 * Sig a r θ - Q * r * (2 * r)) / Sig a r θ ^ 2))
    ((Q * 1 * Sig a r θ - Q * r * (2 * r)) / Sig a r θ ^ 2 * (a * Real.sin θ ^ 2))]
  · have hc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
      rw [← Real.sin_sq_add_cos_sq θ]; ring
    unfold f3 Del Sig
    rw [hc]
    have h2 : 1 + a ^ 2 * Real.cos θ ^ 2 * r⁻¹ ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  · intro i x t
    fin_cases i <;> simp [potential]
  · intro i x t
    fin_cases i <;> simp [potential]
  · change pd 1 (fun x => -(Q * x 1 / Sig a (x 1) (x 2))) _ = _
    apply pd_one
    · have : Sig a ((![0, r, θ, φ] : R4) 1) ((![0, r, θ, φ] : R4) 2) ≠ 0 := hS.ne'
      unfold Sig at *
      fun_prop (disch := assumption)
    · exact (((hasDerivAt_id' r).const_mul Q).div (hasDerivAt_Sig r θ) hS.ne').neg
  · change pd 1 (fun x => Q * x 1 / Sig a (x 1) (x 2) * (a * Real.sin (x 2) ^ 2)) _ = _
    apply pd_one
    · have : Sig a ((![0, r, θ, φ] : R4) 1) ((![0, r, θ, φ] : R4) 2) ≠ 0 := hS.ne'
      unfold Sig at *
      fun_prop (disch := assumption)
    · exact (((hasDerivAt_id' r).const_mul Q).div (hasDerivAt_Sig r θ) hS.ne').mul_const
        (a * Real.sin θ ^ 2)

/-- If the integrand is `f (1 / r) θ` with `f` jointly continuous, the flux converges to
`2π ∫ f 0 θ dθ`. -/
private lemma tendsto_flux {G : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ}
    (hf : Continuous (Function.uncurry f))
    (hG : ∀ r θ φ : ℝ, 0 < r → 0 < Real.sin θ → G r θ φ = f r⁻¹ θ)
    (hL : ∫ θ in (0 : ℝ)..Real.pi, f 0 θ = L) :
    Tendsto (fun r => ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), G r θ φ) atTop
      (𝓝 (2 * Real.pi * L)) := by
  have hc : Continuous fun u => ∫ θ in (0 : ℝ)..Real.pi, f u θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 Real.pi
  have h0 : Tendsto (fun r : ℝ => 2 * Real.pi * ∫ θ in (0 : ℝ)..Real.pi, f r⁻¹ θ) atTop
      (𝓝 (2 * Real.pi * L)) := by
    rw [← hL]
    exact ((hc.tendsto 0).comp tendsto_inv_atTop_zero).const_mul _
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ θ : ℝ, θ ≠ Real.pi := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with θ hθ hmem
  rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_of_le_of_ne hmem.2 hθ)
  simp [hG r θ _ hr hs]

private lemma den_ne (c u : ℝ) : (1 + a ^ 2 * c ^ 2 * u ^ 2) ^ 2 ≠ 0 := by positivity

/-- The parameter `M` is the Komar mass `lim_{r→∞} -(1/8π) ∮ ⋆dt♭`. -/
theorem tendsto_komarMass :
    Tendsto (fun r => -(1 / (8 * Real.pi)) * komarFluxKN M a Q dt r) atTop (𝓝 M) := by
  have key : Tendsto (komarFluxKN M a Q dt) atTop (𝓝 (2 * Real.pi * (-4 * M))) := by
    refine tendsto_flux (f := f1 M a Q) ?_ (fun r θ φ hr hs => integrand1 hr hs) ?_
    · unfold f1 Function.uncurry
      exact Continuous.div (by fun_prop) (by fun_prop) fun p => den_ne _ _
    · have : ∀ θ, f1 M a Q 0 θ = -2 * M * Real.sin θ := fun θ => by unfold f1; ring
      simp only [this, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero,
        Real.cos_pi]
      ring
  have h := key.const_mul (-(1 / (8 * Real.pi)))
  have e : -(1 / (8 * Real.pi)) * (2 * Real.pi * (-4 * M)) = M := by
    field_simp [Real.pi_ne_zero]; norm_num
  rwa [e] at h

/-- `J = a M` is the Komar angular momentum `lim_{r→∞} (1/16π) ∮ ⋆dφ♭`. -/
theorem tendsto_komarAngularMomentum :
    Tendsto (fun r => 1 / (16 * Real.pi) * komarFluxKN M a Q dφ r) atTop (𝓝 (a * M)) := by
  have key : Tendsto (komarFluxKN M a Q dφ) atTop (𝓝 (2 * Real.pi * (8 * a * M))) := by
    refine tendsto_flux (f := f2 M a Q) ?_ (fun r θ φ hr hs => integrand2 hr hs) ?_
    · unfold f2 Function.uncurry
      exact Continuous.div (by fun_prop) (by fun_prop) fun p => den_ne _ _
    · have : ∀ θ, f2 M a Q 0 θ = 6 * a * M * Real.sin θ ^ 3 := fun θ => by unfold f2; ring
      simp only [this, intervalIntegral.integral_const_mul, integral_sin_pow_three,
        Real.cos_zero, Real.cos_pi]
      ring
  have h := key.const_mul (1 / (16 * Real.pi))
  have e : 1 / (16 * Real.pi) * (2 * Real.pi * (8 * a * M)) = a * M := by
    field_simp [Real.pi_ne_zero]; norm_num
  rwa [e] at h

/-- `Q` is the electric charge `lim_{r→∞} (1/4π) ∮ ⋆F`. -/
theorem tendsto_charge :
    Tendsto (fun r => 1 / (4 * Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        hodge2 (√|(metric M a Q ![0, r, θ, φ]).det|) (metric M a Q ![0, r, θ, φ])
          (maxwell a Q ![0, r, θ, φ]) (Pi.single 2 1) (Pi.single 3 1)) atTop (𝓝 Q) := by
  have key := tendsto_flux (L := 2 * Q) (f := f3 a Q)
    (G := fun r θ φ => hodge2 (√|(metric M a Q ![0, r, θ, φ]).det|) (metric M a Q ![0, r, θ, φ])
          (maxwell a Q ![0, r, θ, φ]) (Pi.single 2 1) (Pi.single 3 1))
    (by
      unfold f3 Function.uncurry
      exact Continuous.div (by fun_prop) (by fun_prop) fun p => den_ne _ _)
    (fun r θ φ hr hs => integrand3 hr hs)
    (by
      have : ∀ θ, f3 a Q 0 θ = Q * Real.sin θ := fun θ => by unfold f3; ring
      simp only [this, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero,
        Real.cos_pi]
      ring)
  have h := key.const_mul (1 / (4 * Real.pi))
  have e : 1 / (4 * Real.pi) * (2 * Real.pi * (2 * Q)) = Q := by
    field_simp [Real.pi_ne_zero]; norm_num
  rwa [e] at h

/-- **Smarr's mass formula for Kerr–Newman black holes**, with every quantity read off from the
metric and the potential: `MK`, `J`, `q` are the Komar mass, Komar angular momentum and charge at
infinity; `Ω` makes `χ = ∂_v + Ω ∂_φ` null on the horizon `r = r₊`; `κ` is its surface gravity;
`A` is the area of the horizon cross-section; `Φ = -A(χ)` on the horizon. -/
theorem smarr_formula_geometric (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    {MK J q Ω κ A Φ : ℝ}
    (hMK : Tendsto (fun r => -(1 / (8 * Real.pi)) * komarFluxKN M a Q dt r) atTop (𝓝 MK))
    (hJ : Tendsto (fun r => 1 / (16 * Real.pi) * komarFluxKN M a Q dφ r) atTop (𝓝 J))
    (hq : Tendsto (fun r => 1 / (4 * Real.pi) *
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        hodge2 (√|(metric M a Q ![0, r, θ, φ]).det|) (metric M a Q ![0, r, θ, φ])
          (maxwell a Q ![0, r, θ, φ]) (Pi.single 2 1) (Pi.single 3 1)) atTop (𝓝 q))
    (hΩ : ∀ x : R4, x 1 = rPlus M a Q →
      ip (metric M a Q x) (dt x + Ω • dφ x) (dt x + Ω • dφ x) = 0)
    (hκ : ∀ x : R4, x 1 = rPlus M a Q →
      IsSurfaceGravityAt (metric M a Q) (fun y => dt y + Ω • dφ y) κ x)
    (hA : A = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        √(metric M a Q ![0, rPlus M a Q, θ, φ] 2 2 * metric M a Q ![0, rPlus M a Q, θ, φ] 3 3
          - metric M a Q ![0, rPlus M a Q, θ, φ] 2 3 ^ 2))
    (hΦ : ∀ x : R4, x 1 = rPlus M a Q → Φ = -(potential a Q x ⬝ᵥ (dt x + Ω • dφ x))) :
    MK = 2 * Ω * J + κ * A / (4 * Real.pi) + Φ * q := by
  have e1 : MK = M := tendsto_nhds_unique hMK tendsto_komarMass
  have e2 : J = a * M := tendsto_nhds_unique hJ tendsto_komarAngularMomentum
  have e3 : q = Q := tendsto_nhds_unique hq tendsto_charge
  have e4 : Ω = horizonOmega M a Q := (null_iff_omega hM h Ω).1 hΩ
  subst e4
  have hx : (![0, rPlus M a Q, 0, 0] : R4) 1 = rPlus M a Q := rfl
  have e5 : κ = surfaceGravity M a Q := (isSurfaceGravityAt_iff hM h _ hx κ).1 (hκ _ hx)
  have e6 : A = horizonArea M a Q := hA.trans (area_eq hM h 0)
  have e7 : Φ = horizonPhi M a Q := (hΦ _ hx).trans (potential_horizon hM _ hx)
  rw [e1, e2, e3, e5, e6, e7]
  exact smarr_formula_explicit hM h

end KerrNewman
end Smarr

