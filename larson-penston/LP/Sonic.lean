import LP.PolySeries
/-!
# The analytic Larson–Penston branch through the sonic point
-/
open Set Filter Topology
namespace LarsonPenston

section sonicPoly
variable {R : Type*} [CommRing R]

/-- `μ` with `M = 1 + X μ` (`h` stands for `1/2`) -/
def sonicMu (h X b s β : R) : R := h * (1 - b) + X * (β - s)
/-- `p` with `P = 1 + X p` -/
def sonicP (h X b s : R) : R := h * b + X * s
def sonicZ (h X b s β : R) : R := b + (1 + b) * X * sonicMu h X b s β
def sonicEp (h X b s β Q : R) : R :=
  (1 + b) * sonicMu h X b s β + sonicP h X b s * sonicZ h X b s β
    - Q * (1 + X * sonicP h X b s) * sonicZ h X b s β
def sonicH1 (h X b c s β H : R) : R := c * H * (2 * (β - s) + sonicMu h X b s β ^ 2)
def sonicE (h X b s β H : R) : R :=
  -(1 + 2 * b) * sonicMu h X b s β - (1 + b) * X * sonicMu h X b s β ^ 2
    + H * (2 * (β - s) + sonicMu h X b s β ^ 2) + 2 * s * H
    + 2 * (3 * sonicMu h X b s β + 3 * X * sonicMu h X b s β ^ 2 + X ^ 2 * sonicMu h X b s β ^ 3)
      * sonicP h X b s * H
def sonicZ2 (h X b s β H : R) : R :=
  (1 + X * sonicMu h X b s β) * (1 - (1 + b) * (1 + X * sonicMu h X b s β))
    + 2 * (1 + X * sonicMu h X b s β) ^ 3 * sonicP h X b s * H
/-- right-hand side polynomial for `π` -/
def sonicRs (h X b s β Q : R) : R :=
  h * ((1 + b) * (β - s) + b * s + (1 + b) * sonicMu h X b s β * sonicP h X b s
    - sonicEp h X b s β Q)
/-- constant for `π` -/
def sonicGs (h b : R) : R := h * ((1 + b) * (h * (1 - b)) + h * b * b - b)
/-- right-hand side polynomial for `β` -/
def sonicRb (h X b c s β Q H : R) : R :=
  h * (-(1 + 2 * b) * (β - s) - (1 + b) * sonicMu h X b s β ^ 2
    + 2 * β * sonicH1 h X b c s β H + sonicH1 h X b c s β H * sonicMu h X b s β ^ 2
    + c * (2 * (h * (1 - b)) * (β - s) + X * (β - s) ^ 2)
    + 6 * (β - s) * sonicP h X b s * H + 6 * (h * (1 - b)) * s * H
    + 6 * (h * (1 - b)) * (h * b) * sonicH1 h X b c s β H
    + 2 * (3 * sonicMu h X b s β ^ 2 + X * sonicMu h X b s β ^ 3) * sonicP h X b s * H
    - (sonicE h X b s β H - Q * sonicZ2 h X b s β H))
  + sonicRs h X b s β Q
/-- constant for `β` -/
def sonicGb (h b c : R) : R :=
  h * (-(1 + 2 * b) * (h * (1 - b)) + c * (h * (1 - b)) ^ 2 + 6 * (h * (1 - b)) * (h * b) * c
    - (1 - b)) + sonicGs h b

end sonicPoly

theorem sonic_Ep_eq {t b s β Q : ℝ} (hQ : Q = 1 - t * Q) :
    1 / 2 * sonicEp (1/2) t b s β Q = sonicGs (1/2) b + t * sonicRs (1/2) t b s β Q := by
  have key : Q * (1 + t * sonicP (1/2) t b s) * sonicZ (1/2) t b s β
      = b + t * sonicEp (1/2) t b s β Q := by
    unfold sonicEp
    unfold sonicZ
    linear_combination ((1 + t * sonicP (1/2) t b s)
      * (b + (1 + b) * t * sonicMu (1/2) t b s β)) * hQ
  have h2 : sonicEp (1/2) t b s β Q = (1 + b) * sonicMu (1/2) t b s β
      + sonicP (1/2) t b s * sonicZ (1/2) t b s β - (b + t * sonicEp (1/2) t b s β Q) := by
    rw [← key]; rfl
  unfold sonicRs sonicGs
  generalize sonicEp (1/2) t b s β Q = e at *
  rw [show sonicZ (1/2) t b s β = b + (1 + b) * t * sonicMu (1/2) t b s β from rfl] at h2
  unfold sonicP sonicMu at *
  linear_combination (1/2) * h2

theorem sonic_Z2_eq {t b s β H : ℝ}
    (hH : b * H = 1 + t * (H * (2 * (β - s) + sonicMu (1/2) t b s β ^ 2))) :
    sonicZ2 (1/2) t b s β H = (1 - b) + t * sonicE (1/2) t b s β H := by
  unfold sonicZ2 sonicE sonicP
  linear_combination hH

theorem sonic_QZ2_eq {t b s β Q H : ℝ} (hQ : Q = 1 - t * Q)
    (hH : b * H = 1 + t * (H * (2 * (β - s) + sonicMu (1/2) t b s β ^ 2))) :
    Q * sonicZ2 (1/2) t b s β H
      = (1 - b) + t * (sonicE (1/2) t b s β H - Q * sonicZ2 (1/2) t b s β H) := by
  linear_combination sonic_Z2_eq hH + sonicZ2 (1/2) t b s β H * hQ

theorem sonic_E_eq {t b c s β Q H : ℝ} (hQ : Q = 1 - t * Q) 
    (hH : b * H = 1 + t * (H * (2 * (β - s) + sonicMu (1/2) t b s β ^ 2)))
    (hH' : H = c + t * sonicH1 (1/2) t b c s β H) :
    1 / 2 * (sonicE (1/2) t b s β H - 2 * c * β - Q * sonicZ2 (1/2) t b s β H)
      + 1 / 2 * sonicEp (1/2) t b s β Q
      = sonicGb (1/2) b c + t * sonicRb (1/2) t b c s β Q H := by
  have h1 := sonic_QZ2_eq hQ hH
  have h2 := sonic_Ep_eq (b := b) (s := s) (β := β) hQ
  unfold sonicGb sonicRb
  rw [h2]
  generalize sonicRs (1/2) t b s β Q = r1 at *
  generalize sonicGs (1/2) b = r2 at *
  generalize Q * sonicZ2 (1/2) t b s β H = z at *
  have h3 : sonicE (1/2) t b s β H - 2 * c * β = -(1 + 2 * b) * (1/2 * (1 - b)) 
      + c * (1/2 * (1 - b)) ^ 2 + 6 * (1/2 * (1 - b)) * (1/2 * b) * c
      + t * (-(1 + 2 * b) * (β - s) - (1 + b) * sonicMu (1/2) t b s β ^ 2
    + 2 * β * sonicH1 (1/2) t b c s β H + sonicH1 (1/2) t b c s β H * sonicMu (1/2) t b s β ^ 2
    + c * (2 * (1/2 * (1 - b)) * (β - s) + t * (β - s) ^ 2)
    + 6 * (β - s) * sonicP (1/2) t b s * H + 6 * (1/2 * (1 - b)) * s * H
    + 6 * (1/2 * (1 - b)) * (1/2 * b) * sonicH1 (1/2) t b c s β H
    + 2 * (3 * sonicMu (1/2) t b s β ^ 2 + t * sonicMu (1/2) t b s β ^ 3) * sonicP (1/2) t b s * H) := by
    unfold sonicE
    generalize sonicH1 (1/2) t b c s β H = k at *
    unfold sonicP sonicMu
    linear_combination (2 * β + (1/2 * (1 - b) + t * (β - s)) ^ 2 + 6 * (1/2 * (1 - b)) * (1/2 * b)) * hH'
  generalize sonicE (1/2) t b s β H = e at *
  linear_combination 1/2 * h3 - 1/2 * h1 


theorem sonic_dP {t b s β Q ds : ℝ} (h1t : 0 < 1 + t) (hQ : Q = 1 - t * Q)
    (hs : t * ds + 2 * s = sonicGs (1/2) b + t * sonicRs (1/2) t b s β Q) :
    sonicP (1/2) t b s + t * (s + t * ds)
      = fP (1 + b) (1 + t) (1 + t * sonicMu (1/2) t b s β) (1 + t * sonicP (1/2) t b s) := by
  have h1 := sonic_Ep_eq (b := b) (s := s) (β := β) hQ
  have hQ' : Q = 1 / (1 + t) := by
    rw [eq_div_iff h1t.ne']; linarith
  have key : Q * (1 + t * sonicP (1/2) t b s) * sonicZ (1/2) t b s β
      = b + t * sonicEp (1/2) t b s β Q := by
    unfold sonicEp
    unfold sonicZ
    linear_combination ((1 + t * sonicP (1/2) t b s)
      * (b + (1 + b) * t * sonicMu (1/2) t b s β)) * hQ
  have h3 : fP (1 + b) (1 + t) (1 + t * sonicMu (1/2) t b s β) (1 + t * sonicP (1/2) t b s)
      = 1 / 2 * (Q * (1 + t * sonicP (1/2) t b s) * sonicZ (1/2) t b s β) := by
    unfold fP sonicZ
    rw [hQ']
    field_simp
    ring
  rw [h3, key]
  unfold sonicP
  linear_combination t * hs - t * h1

theorem sonic_dM {t b c s β Q H ds dβ : ℝ} (h1t : 0 < 1 + t) (hQ : Q = 1 - t * Q)
    (hbc : b * c = 1)
    (hs : t * ds + 2 * s = sonicGs (1/2) b + t * sonicRs (1/2) t b s β Q)
    (hH' : H = c + t * sonicH1 (1/2) t b c s β H)
    (hβ : t * dβ + (2 - c) * β = sonicGb (1/2) b c + t * sonicRb (1/2) t b c s β Q H)
    (hne : (1 + t * sonicMu (1/2) t b s β) ^ 2 - (1 + t) ≠ 0) :
    sonicMu (1/2) t b s β + t * ((β - s) + t * (dβ - ds))
      = fM (1 + b) (1 + t) (1 + t * sonicMu (1/2) t b s β) (1 + t * sonicP (1/2) t b s) := by
  have hH : b * H = 1 + t * (H * (2 * (β - s) + sonicMu (1/2) t b s β ^ 2)) := by
    unfold sonicH1 at hH'
    linear_combination b * hH' + (1 + t * (H * (2 * (β - s) + sonicMu (1/2) t b s β ^ 2))) * hbc
  have h1 := sonic_Ep_eq (b := b) (s := s) (β := β) hQ
  have h2 := sonic_QZ2_eq hQ hH
  have h3 := sonic_E_eq hQ hH hH'
  have hQ' : Q = 1 / (1 + t) := by
    rw [eq_div_iff h1t.ne']; linarith
  have hD : ((1 + t * sonicMu (1/2) t b s β) ^ 2 - (1 + t)) * H = -t := by
    have : (1 + t * sonicMu (1/2) t b s β) ^ 2 - (1 + t)
        = -t * (b - t * (2 * (β - s) + sonicMu (1/2) t b s β ^ 2)) := by
      unfold sonicMu; ring
    rw [this]; linear_combination (-t) * hH
  have h4 : 2 * (1 + t * sonicMu (1/2) t b s β) ^ 3 * (1 - (1 + t * sonicP (1/2) t b s))
      / ((1 + t * sonicMu (1/2) t b s β) ^ 2 - (1 + t))
      = 2 * (1 + t * sonicMu (1/2) t b s β) ^ 3 * sonicP (1/2) t b s * H := by
    rw [div_eq_iff hne]
    linear_combination (-2 * (1 + t * sonicMu (1/2) t b s β) ^ 3 * sonicP (1/2) t b s) * hD
  have h5 : fM (1 + b) (1 + t) (1 + t * sonicMu (1/2) t b s β) (1 + t * sonicP (1/2) t b s)
      = 1 / 2 * (Q * sonicZ2 (1/2) t b s β H) := by
    unfold fM
    rw [h4, hQ']
    unfold sonicZ2
    field_simp
  rw [h5, h2]
  have h6 : sonicMu (1/2) t b s β = 1/2 * (1 - b) + t * (β - s) := rfl
  linear_combination h6 + t * hβ - t * hs + t * h1 - t * h3


/-- the parameter space -/
abbrev SonicL : Type := ↥(Icc (2:ℝ) 3)

theorem sonic_L_bounds (l : SonicL) : 1 ≤ (l:ℝ) - 1 ∧ (l:ℝ) - 1 ≤ 2 := by
  have := l.2.1; have := l.2.2; constructor <;> linarith

theorem sonic_cont_b : Continuous (fun l : SonicL => (l:ℝ) - 1) := by fun_prop

theorem sonic_cont_c : Continuous (fun l : SonicL => 1 / ((l:ℝ) - 1)) := by
  apply Continuous.div continuous_const sonic_cont_b
  intro l; have := (sonic_L_bounds l).1; linarith

theorem sonic_c_bounds (l : SonicL) : 0 < 1 / ((l:ℝ) - 1) ∧ 1 / ((l:ℝ) - 1) ≤ 1 := by
  have h := (sonic_L_bounds l).1
  constructor
  · apply div_pos one_pos; linarith
  · rw [div_le_one (by linarith)]; exact h

/-- the polynomial system: unknowns `X, b, 1/b, π, β, Q, H` -/
noncomputable def sonicPoly : Fin 7 → MvPolynomial (Fin 7) ℝ :=
  ![1, 0, 0,
    sonicRs (MvPolynomial.C (1/2)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 3)
      (MvPolynomial.X 4) (MvPolynomial.X 5),
    sonicRb (MvPolynomial.C (1/2)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) (MvPolynomial.X 6),
    - MvPolynomial.X 5,
    sonicH1 (MvPolynomial.C (1/2)) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 6)]

noncomputable def sonicData : Fin 7 → SonicL → ℝ :=
  ![fun _ => 0, fun l => l - 1, fun l => 1 / ((l:ℝ) - 1), fun l => sonicGs (1/2) ((l:ℝ) - 1),
    fun l => sonicGb (1/2) ((l:ℝ) - 1) (1 / ((l:ℝ) - 1)), fun _ => 1, fun l => 1 / ((l:ℝ) - 1)]

noncomputable def sonicMult : Fin 7 → ℕ → SonicL → ℝ :=
  ![fun _ _ => 1, fun _ _ => 1, fun _ _ => 1, fun n _ => 1 / (n + 2),
    fun n l => 1 / (n + (2 - 1 / ((l:ℝ) - 1))), fun _ _ => 1, fun _ _ => 1]

theorem sonicGb_cont {b c : SonicL → ℝ} (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun l => sonicGb (1/2) (b l) (c l)) := by
  unfold sonicGb sonicGs; fun_prop

theorem sonicData_cont : ∀ i, Continuous (sonicData i) := by
  have hb := sonic_cont_b
  have hc := sonic_cont_c
  have h3 : Continuous (fun l : SonicL => sonicGs (1/2) ((l:ℝ) - 1)) := by
    unfold sonicGs; fun_prop
  have h4 : Continuous (fun l : SonicL => sonicGb (1/2) ((l:ℝ) - 1) (1 / ((l:ℝ) - 1))) :=
    sonicGb_cont hb hc
  intro i
  fin_cases i
  · exact continuous_const
  · exact hb
  · exact hc
  · exact h3
  · exact h4
  · exact continuous_const
  · exact hc

theorem sonicMult_cont : ∀ i n, Continuous (sonicMult i n) := by
  intro i n
  fin_cases i
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · show Continuous fun l : SonicL => 1 / ((n:ℝ) + (2 - 1 / ((l:ℝ) - 1)))
    apply Continuous.div continuous_const
    · exact continuous_const.add (continuous_const.sub sonic_cont_c)
    · intro l
      have := (sonic_c_bounds l).2
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  · exact continuous_const
  · exact continuous_const

theorem sonicMult_le : ∀ i n l, |sonicMult i n l| ≤ 1 := by
  intro i n l
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have aux : ∀ x : ℝ, 1 ≤ x → |1 / x| ≤ 1 := by
    intro x hx
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; exact hx
  fin_cases i
  · exact abs_one.le
  · exact abs_one.le
  · exact abs_one.le
  · exact aux _ (by linarith)
  · exact aux _ (by have := (sonic_c_bounds l).2; linarith)
  · exact abs_one.le
  · exact abs_one.le

theorem sonicData_bound : ∃ G : ℝ, ∀ i l, |sonicData i l| ≤ G := by
  have h : ∀ i, ∃ G : ℝ, ∀ l, |sonicData i l| ≤ G := by
    intro i
    obtain ⟨G, hG⟩ := (isCompact_univ (X := SonicL)).exists_bound_of_continuousOn
      (sonicData_cont i).continuousOn
    exact ⟨G, fun l => by simpa using hG l (mem_univ l)⟩
  choose G hG using h
  refine ⟨∑ i, |G i|, fun i l => (hG i l).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |G i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem sonic_series : ∃ r > (0:ℝ), ∃ s β Q H : SonicL → ℝ → ℝ,
    (∀ l, AnalyticOnNhd ℝ (s l) (Ioo (-r) r)) ∧ (∀ l, AnalyticOnNhd ℝ (β l) (Ioo (-r) r)) ∧
    ContinuousOn (Function.uncurry s) (univ ×ˢ Ioo (-r) r) ∧
    ContinuousOn (Function.uncurry β) (univ ×ˢ Ioo (-r) r) ∧
    (∀ l, s l 0 = 1 / 2 * sonicGs (1/2) ((l:ℝ) - 1)) ∧
    (∀ l, β l 0 = 1 / (2 - 1 / ((l:ℝ) - 1)) * sonicGb (1/2) ((l:ℝ) - 1) (1 / ((l:ℝ) - 1))) ∧
    ∀ l, ∀ t ∈ Ioo (-r) r,
      Q l t = 1 - t * Q l t ∧
      H l t = 1 / ((l:ℝ) - 1) + t * sonicH1 (1/2) t ((l:ℝ) - 1) (1 / ((l:ℝ) - 1)) (s l t) (β l t)
        (H l t) ∧
      t * deriv (s l) t + 2 * s l t = sonicGs (1/2) ((l:ℝ) - 1)
        + t * sonicRs (1/2) t ((l:ℝ) - 1) (s l t) (β l t) (Q l t) ∧
      t * deriv (β l) t + (2 - 1 / ((l:ℝ) - 1)) * β l t
        = sonicGb (1/2) ((l:ℝ) - 1) (1 / ((l:ℝ) - 1))
        + t * sonicRb (1/2) t ((l:ℝ) - 1) (1 / ((l:ℝ) - 1)) (s l t) (β l t) (Q l t) (H l t) := by
  obtain ⟨G, hG⟩ := sonicData_bound
  obtain ⟨r, hr, hfam⟩ := polySeries_family sonicPoly G
  obtain ⟨f, han, hcont, h0, halg, hbb, -⟩ := hfam SonicL sonicData sonicMult sonicData_cont
    sonicMult_cont hG sonicMult_le
  refine ⟨r, hr, f 3, f 4, f 5, f 6, han 3, han 4, hcont 3, hcont 4, ?_, ?_, ?_⟩
  · intro l
    rw [h0 3 l]
    show 1 / (((0:ℕ):ℝ) + 2) * _ = _
    rw [Nat.cast_zero, zero_add]; rfl
  · intro l
    rw [h0 4 l]
    show 1 / (((0:ℕ):ℝ) + (2 - 1 / ((l:ℝ) - 1))) * _ = _
    rw [Nat.cast_zero, zero_add]; rfl
  · intro l t ht
    have e0 : f 0 l t = t := by
      have := halg 0 l (fun n => rfl) t ht
      rw [this]
      show 0 + t * MvPolynomial.eval _ (1 : MvPolynomial (Fin 7) ℝ) = t
      simp
    have e1 : f 1 l t = (l:ℝ) - 1 := by
      have := halg 1 l (fun n => rfl) t ht
      rw [this]
      show (l:ℝ) - 1 + t * MvPolynomial.eval _ (0 : MvPolynomial (Fin 7) ℝ) = _
      simp
    have e2 : f 2 l t = 1 / ((l:ℝ) - 1) := by
      have := halg 2 l (fun n => rfl) t ht
      rw [this]
      show 1 / ((l:ℝ) - 1) + t * MvPolynomial.eval _ (0 : MvPolynomial (Fin 7) ℝ) = _
      simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := halg 5 l (fun n => rfl) t ht
      refine this.trans ?_
      show 1 + t * MvPolynomial.eval _ (- MvPolynomial.X 5 : MvPolynomial (Fin 7) ℝ) = _
      simp; ring
    · have := halg 6 l (fun n => rfl) t ht
      refine this.trans ?_
      rw [show sonicPoly 6 = sonicH1 (MvPolynomial.C (1/2)) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 6) from rfl,
        show sonicData 6 l = 1 / ((l:ℝ) - 1) from rfl]
      congr 2
      simp only [sonicH1, sonicMu, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        MvPolynomial.eval_C, MvPolynomial.eval_X, e0, e1, e2]
    · have := hbb 3 l 2 two_pos (fun n => rfl) t ht
      refine this.trans ?_
      rw [show sonicPoly 3 = sonicRs (MvPolynomial.C (1/2)) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5) from rfl,
        show sonicData 3 l = sonicGs (1/2) ((l:ℝ) - 1) from rfl]
      congr 2
      simp only [sonicRs, sonicEp, sonicZ, sonicP, sonicMu, map_add, map_sub, map_mul,
        map_one, MvPolynomial.eval_C, MvPolynomial.eval_X, e0, e1]
    · have hc := sonic_c_bounds l
      have := hbb 4 l (2 - 1 / ((l:ℝ) - 1)) (by linarith [hc.2]) (fun n => rfl) t ht
      refine this.trans ?_
      rw [show sonicPoly 4 = sonicRb (MvPolynomial.C (1/2)) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4) (MvPolynomial.X 5)
        (MvPolynomial.X 6) from rfl,
        show sonicData 4 l = sonicGb (1/2) ((l:ℝ) - 1) (1 / ((l:ℝ) - 1)) from rfl]
      congr 2
      simp only [sonicRb, sonicRs, sonicH1, sonicE, sonicZ2, sonicEp, sonicZ, sonicP, sonicMu,
        map_add, map_sub, map_mul, map_pow, map_neg,
        map_one, map_ofNat, MvPolynomial.eval_C, MvPolynomial.eval_X, e0, e1, e2]


theorem sonic_core : ∃ r > (0:ℝ), r ≤ 1 / 2 ∧ ∃ s β : SonicL → ℝ → ℝ,
    (∀ l, AnalyticOnNhd ℝ (s l) (Ioo (-r) r)) ∧ (∀ l, AnalyticOnNhd ℝ (β l) (Ioo (-r) r)) ∧
    ContinuousOn (Function.uncurry s) (univ ×ˢ Ioo (-r) r) ∧
    ContinuousOn (Function.uncurry β) (univ ×ˢ Ioo (-r) r) ∧
    (∀ l, s l 0 = 1 / 2 * sonicGs (1/2) ((l:ℝ) - 1)) ∧
    (∀ l, β l 0 = 1 / (2 - 1 / ((l:ℝ) - 1)) * sonicGb (1/2) ((l:ℝ) - 1) (1 / ((l:ℝ) - 1))) ∧
    ∀ l : SonicL, ∀ t ∈ Ioo (-r) r,
      0 < 1 + t * sonicMu (1/2) t ((l:ℝ) - 1) (s l t) (β l t) ∧
      0 < 1 + t * sonicP (1/2) t ((l:ℝ) - 1) (s l t) ∧
      0 < (l:ℝ) - 1 - t * (2 * (β l t - s l t) + sonicMu (1/2) t ((l:ℝ) - 1) (s l t) (β l t) ^ 2) ∧
      (t ≠ 0 →
        sonicP (1/2) t ((l:ℝ) - 1) (s l t) + t * (s l t + t * deriv (s l) t)
          = fP l (1 + t) (1 + t * sonicMu (1/2) t ((l:ℝ) - 1) (s l t) (β l t))
            (1 + t * sonicP (1/2) t ((l:ℝ) - 1) (s l t)) ∧
        sonicMu (1/2) t ((l:ℝ) - 1) (s l t) (β l t)
            + t * ((β l t - s l t) + t * (deriv (β l) t - deriv (s l) t))
          = fM l (1 + t) (1 + t * sonicMu (1/2) t ((l:ℝ) - 1) (s l t) (β l t))
            (1 + t * sonicP (1/2) t ((l:ℝ) - 1) (s l t))) := by
  obtain ⟨r, hr, s, β, Q, H, hs, hβ, cs, cβ, s0, β0, heq⟩ := sonic_series
  have hK : IsCompact ((univ : Set SonicL) ×ˢ Icc (-(r/2)) (r/2)) := isCompact_univ.prod isCompact_Icc
  have hsub : (univ : Set SonicL) ×ˢ Icc (-(r/2)) (r/2) ⊆ univ ×ˢ Ioo (-r) r := by
    apply Set.prod_mono_right
    intro x hx; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨B1, hB1⟩ := hK.exists_bound_of_continuousOn (cs.mono hsub)
  obtain ⟨B2, hB2⟩ := hK.exists_bound_of_continuousOn (cβ.mono hsub)
  obtain ⟨K, hK1, hKs, hKβ⟩ : ∃ K : ℝ, 1 ≤ K ∧ B1 + 1 ≤ K ∧ B1 + B2 + 1 ≤ K :=
    ⟨max 1 (max (B1 + 1) (B1 + B2 + 1)), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hK0 : 0 < K := by linarith
  have hr'0 : 0 < min (r / 2) (1 / (6 * K ^ 2)) := lt_min (by linarith) (by positivity)
  have hr'1 : min (r / 2) (1 / (6 * K ^ 2)) ≤ r / 2 := min_le_left _ _
  have hr'2 : min (r / 2) (1 / (6 * K ^ 2)) * (6 * K ^ 2) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  generalize min (r / 2) (1 / (6 * K ^ 2)) = r' at *
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hr'3 : r' * K ≤ 1 / 6 := by nlinarith
  have hr'4 : r' ≤ 1 / 6 := by nlinarith
  have hIoo : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) (by linarith)
  refine ⟨r', hr'0, by linarith, s, β, fun l => (hs l).mono hIoo, fun l => (hβ l).mono hIoo,
    cs.mono (Set.prod_mono_right hIoo), cβ.mono (Set.prod_mono_right hIoo), s0, β0, ?_⟩
  intro l t ht
  obtain ⟨hQ, hH, eqs, eqβ⟩ := heq l t (hIoo ht)
  have hb := sonic_L_bounds l
  have hcb := sonic_c_bounds l
  have hbc : ((l:ℝ) - 1) * (1 / ((l:ℝ) - 1)) = 1 := by
    rw [mul_one_div, div_self (by linarith)]
  have hl : (l:ℝ) = 1 + ((l:ℝ) - 1) := by ring
  have htK : (l, t) ∈ (univ : Set SonicL) ×ˢ Icc (-(r/2)) (r/2) :=
    ⟨mem_univ _, by constructor <;> linarith [ht.1, ht.2]⟩
  have b1 : |s l t| ≤ B1 := hB1 _ htK
  have b2 : |β l t| ≤ B2 := hB2 _ htK
  have hta : |t| ≤ r' := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
  have hta1 : |t| ≤ 1 := by linarith
  rw [hl]
  generalize hbdef : (l:ℝ) - 1 = b at *
  rw [show 1 + b - 1 = b by ring]
  have bα : |β l t - s l t| ≤ K - 1 := (abs_sub _ _).trans (by linarith)
  have bt : ∀ x y : ℝ, |x| ≤ y → |t * x| ≤ r' * y := fun x y h => by
    rw [abs_mul]; exact mul_le_mul hta h (abs_nonneg _) hr'0.le
  have bt1 : ∀ x y : ℝ, |x| ≤ y → |t * x| ≤ y := fun x y h => by
    rw [abs_mul]
    calc |t| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hta1 (abs_nonneg _)
      _ ≤ y := by linarith
  have bμ : |sonicMu (1/2) t b (s l t) (β l t)| ≤ K := by
    unfold sonicMu
    refine (abs_add_le _ _).trans ?_
    have h1 : |1 / 2 * (1 - b)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := bt1 _ _ bα
    linarith
  have bp : |sonicP (1/2) t b (s l t)| ≤ K := by
    unfold sonicP
    refine (abs_add_le _ _).trans ?_
    have h1 : |1 / 2 * b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := bt1 _ _ b1
    linarith
  have c1 := (abs_le.mp (bt _ _ bμ)).1
  have c2 := (abs_le.mp (bt _ _ bp)).1
  have c3 : |2 * (β l t - s l t) + sonicMu (1/2) t b (s l t) (β l t) ^ 2| ≤ 3 * K ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_pow, abs_two]
    have := pow_le_pow_left₀ (abs_nonneg _) bμ 2
    linarith
  have c4 := (abs_le.mp (bt _ _ c3)).2
  have c5 : 0 < b - t * (2 * (β l t - s l t) + sonicMu (1/2) t b (s l t) (β l t) ^ 2) := by
    linarith
  refine ⟨by linarith, by linarith, c5, fun ht0 => ⟨?_, ?_⟩⟩
  · exact sonic_dP (by linarith [ht.1]) hQ eqs
  · refine sonic_dM (by linarith [ht.1]) hQ hbc eqs hH eqβ ?_
    have : (1 + t * sonicMu (1/2) t b (s l t) (β l t)) ^ 2 - (1 + t)
        = -t * (b - t * (2 * (β l t - s l t) + sonicMu (1/2) t b (s l t) (β l t) ^ 2)) := by
      unfold sonicMu; ring
    rw [this]
    exact mul_ne_zero (neg_ne_zero.mpr ht0) c5.ne'

theorem sonic_hasDerivAt_M {s β : ℝ → ℝ} {ds dβ b q : ℝ} (hs : HasDerivAt s ds (q - 1))
    (hβ : HasDerivAt β dβ (q - 1)) :
    HasDerivAt (fun x => 1 + (x - 1) * sonicMu (1/2) (x - 1) b (s (x - 1)) (β (x - 1)))
      (sonicMu (1/2) (q - 1) b (s (q - 1)) (β (q - 1))
        + (q - 1) * ((β (q - 1) - s (q - 1)) + (q - 1) * (dβ - ds))) q := by
  have h1 := hs.comp_sub_const q 1
  have h2 := hβ.comp_sub_const q 1
  have h0 : HasDerivAt (fun x : ℝ => x - 1) 1 q := (hasDerivAt_id' q).sub_const 1
  have h3 := (h0.fun_mul ((h0.fun_mul (h2.fun_sub h1)).const_add (1 / 2 * (1 - b)))).const_add 1
  unfold sonicMu
  convert h3 using 1
  ring

theorem sonic_hasDerivAt_P {s : ℝ → ℝ} {ds b q : ℝ} (hs : HasDerivAt s ds (q - 1)) :
    HasDerivAt (fun x => 1 + (x - 1) * sonicP (1/2) (x - 1) b (s (x - 1)))
      (sonicP (1/2) (q - 1) b (s (q - 1)) + (q - 1) * (s (q - 1) + (q - 1) * ds)) q := by
  have h1 := hs.comp_sub_const q 1
  have h0 : HasDerivAt (fun x : ℝ => x - 1) 1 q := (hasDerivAt_id' q).sub_const 1
  have h3 := (h0.fun_mul ((h0.fun_mul h1).const_add (1 / 2 * b))).const_add 1
  unfold sonicP
  convert h3 using 1
  ring

theorem exists_sonicFamily : ∃ (r : ℝ) (M P : ℝ → ℝ → ℝ), SonicFamily r M P := by
  obtain ⟨r, hr, hr2, s, β, hs, hβ, cs, cβ, s0, β0, hall⟩ := sonic_core
  have h23 : (2:ℝ) ≤ 3 := by norm_num
  set π : ℝ → SonicL := projIcc 2 3 h23 with hπ
  have hπc : Continuous π := continuous_projIcc
  have hπl : ∀ lam (h : lam ∈ Icc (2:ℝ) 3), π lam = ⟨lam, h⟩ := fun lam h => projIcc_of_mem h23 h
  have hmem : ∀ q ∈ Ioo (1 - r) (1 + r), q - 1 ∈ Ioo (-r) r := fun q hq =>
    ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hmap : MapsTo (fun x : ℝ × ℝ => (π x.1, x.2 - 1)) (Icc 2 3 ×ˢ Ioo (1 - r) (1 + r))
      (univ ×ˢ Ioo (-r) r) := fun x hx => ⟨mem_univ _, hmem _ hx.2⟩
  have hmapc : Continuous (fun x : ℝ × ℝ => (π x.1, x.2 - 1)) := by fun_prop
  have cs' : ContinuousOn (fun x : ℝ × ℝ => s (π x.1) (x.2 - 1)) (Icc 2 3 ×ˢ Ioo (1 - r) (1 + r)) :=
    cs.comp hmapc.continuousOn hmap
  have cβ' : ContinuousOn (fun x : ℝ × ℝ => β (π x.1) (x.2 - 1)) (Icc 2 3 ×ˢ Ioo (1 - r) (1 + r)) :=
    cβ.comp hmapc.continuousOn hmap
  have hsub : AnalyticOnNhd ℝ (fun q : ℝ => q - 1) (Ioo (1 - r) (1 + r)) :=
    fun q _ => analyticAt_id.sub analyticAt_const
  have as' : ∀ l, AnalyticOnNhd ℝ (fun q => s l (q - 1)) (Ioo (1 - r) (1 + r)) := fun l =>
    (hs l).comp hsub hmem
  have aβ' : ∀ l, AnalyticOnNhd ℝ (fun q => β l (q - 1)) (Ioo (1 - r) (1 + r)) := fun l =>
    (hβ l).comp hsub hmem
  have h1mem : (1:ℝ) ∈ Ioo (1 - r) (1 + r) := ⟨by linarith, by linarith⟩
  have ds : ∀ l, ∀ q ∈ Ioo (1 - r) (1 + r), HasDerivAt (s l) (deriv (s l) (q - 1)) (q - 1) :=
    fun l q hq => ((hs l) _ (hmem q hq)).differentiableAt.hasDerivAt
  have dβ : ∀ l, ∀ q ∈ Ioo (1 - r) (1 + r), HasDerivAt (β l) (deriv (β l) (q - 1)) (q - 1) :=
    fun l q hq => ((hβ l) _ (hmem q hq)).differentiableAt.hasDerivAt
  have hsq : ∀ (l : SonicL) (t : ℝ), (1 + t * sonicMu (1/2) t ((l:ℝ) - 1) (s l t) (β l t)) ^ 2
      - (1 + t) = -t * ((l:ℝ) - 1 - t * (2 * (β l t - s l t)
        + sonicMu (1/2) t ((l:ℝ) - 1) (s l t) (β l t) ^ 2)) := by
    intro l t; unfold sonicMu; ring
  refine ⟨r, fun lam q => 1 + (q - 1) * sonicMu (1/2) (q - 1) (lam - 1) (s (π lam) (q - 1))
      (β (π lam) (q - 1)),
    fun lam q => 1 + (q - 1) * sonicP (1/2) (q - 1) (lam - 1) (s (π lam) (q - 1)), ?_⟩
  constructor
  case r_pos => exact hr
  case r_le => exact hr2
  case contM =>
    unfold Function.uncurry sonicMu
    fun_prop
  case contP =>
    unfold Function.uncurry sonicP
    fun_prop
  case anM =>
    intro lam _
    have h1 := as' (π lam)
    have h2 := aβ' (π lam)
    unfold sonicMu
    exact analyticOnNhd_const.add (hsub.mul (analyticOnNhd_const.add (hsub.mul (h2.sub h1))))
  case anP =>
    intro lam _
    have h1 := as' (π lam)
    unfold sonicP
    exact analyticOnNhd_const.add (hsub.mul (analyticOnNhd_const.add (hsub.mul h1)))
  case M_one => intro lam _; simp
  case P_one => intro lam _; simp
  case dM_one =>
    intro lam _
    have := sonic_hasDerivAt_M (b := lam - 1) (ds (π lam) 1 h1mem) (dβ (π lam) 1 h1mem)
    convert this using 1
    unfold sonicMu; ring
  case dP_one =>
    intro lam _
    have := sonic_hasDerivAt_P (b := lam - 1) (ds (π lam) 1 h1mem)
    convert this using 1
    unfold sonicP; ring
  case posM =>
    intro lam hl q hq
    have := (hall (π lam) (q - 1) (hmem q hq)).1
    rw [hπl lam hl] at this ⊢
    exact this
  case posP =>
    intro lam hl q hq
    have := (hall (π lam) (q - 1) (hmem q hq)).2.1
    rw [hπl lam hl] at this ⊢
    exact this
  case left =>
    intro lam hl q hq
    have h1 := (hall (π lam) (q - 1) (hmem q ⟨hq.1, by linarith [hq.2]⟩)).2.2.1
    have h2 := hsq (π lam) (q - 1)
    rw [hπl lam hl] at h1 h2 ⊢
    have h3 := mul_pos (show 0 < -(q - 1) by linarith [hq.2]) h1
    rw [← h2] at h3
    simp only at h3 ⊢
    linarith
  case right =>
    intro lam hl q hq
    have h1 := (hall (π lam) (q - 1) (hmem q ⟨by linarith [hq.1], hq.2⟩)).2.2.1
    have h2 := hsq (π lam) (q - 1)
    rw [hπl lam hl] at h1 h2 ⊢
    have h3 := mul_pos (show 0 < (q - 1) by linarith [hq.1]) h1
    simp only at h2 h3 ⊢
    linarith
  case sol =>
    intro lam hl q hq hq1
    have h1 := (hall (π lam) (q - 1) (hmem q hq)).2.2.2 (sub_ne_zero.mpr hq1)
    have hM := sonic_hasDerivAt_M (b := lam - 1) (ds (π lam) q hq) (dβ (π lam) q hq)
    have hP := sonic_hasDerivAt_P (b := lam - 1) (ds (π lam) q hq)
    rw [hπl lam hl] at h1 hM hP ⊢
    simp only at h1
    rw [add_sub_cancel] at h1
    rw [h1.2] at hM
    rw [h1.1] at hP
    exact ⟨hM, hP⟩
  case crit =>
    have hl : (2:ℝ) ∈ Icc (2:ℝ) 3 := ⟨le_refl _, h23⟩
    have hlt : β (π 2) 0 - s (π 2) 0 < 0 := by
      rw [s0, β0, hπl 2 hl]
      simp only [sonicGb, sonicGs]
      norm_num
    have hc : ContinuousAt (fun q => β (π 2) (q - 1) - s (π 2) (q - 1)) 1 :=
      ((aβ' (π 2) 1 h1mem).sub (as' (π 2) 1 h1mem)).continuousAt
    have hev : ∀ᶠ q in 𝓝 (1:ℝ), β (π 2) (q - 1) - s (π 2) (q - 1) < 0 := by
      apply hc.eventually_lt_const
      simpa using hlt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨max (1 - r / 2) (1 - ε / 2), ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      max_lt (by linarith) (by linarith)⟩, ?_⟩
    intro q hq
    have hq1 : 1 - ε / 2 < q := (le_max_right _ _).trans_lt hq.1
    have h1 := hball (y := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hq.2])
    have h2 : 0 < (q - 1) ^ 2 := by
      have : q - 1 ≠ 0 := by linarith [hq.2]
      positivity
    have h3 := mul_neg_of_pos_of_neg h2 h1
    show 1 + (q - 1) * sonicMu (1/2) (q - 1) (2 - 1) _ _ < 1
    unfold sonicMu
    linarith

end LarsonPenston
