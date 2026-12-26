import BDNK.Shock.E1.Exist
import BDNK.Shock.E1.Unique
import BDNK.Shock.Reduce

/-!
# For `e = 1` every shock of the sharply causal conformal BDNK fluid has a smooth profile
-/

open Filter Topology Set
open scoped ContDiff
noncomputable section
namespace BDNK.Shock
open BDNK

namespace E1

/-- The Lorentz factor `S = √(1+v²)` and the three-velocity `V = v/S`. -/
private lemma vel (v : ℝ) : 0 < √(1 + v ^ 2) ∧ v = v / √(1 + v ^ 2) * √(1 + v ^ 2) ∧
    √(1 + v ^ 2) ^ 2 * (1 - (v / √(1 + v ^ 2)) ^ 2) = 1 ∧ v / √(1 + v ^ 2) < 1 := by
  have h0 : 0 < √(1 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨h0, by field_simp, ?_, ?_⟩
  · rw [div_pow, mul_sub, mul_div_cancel₀ _ (by positivity)]; linarith
  · rw [div_lt_one h0]; exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- The factor of the direction field. -/
private def kap (η₀ k : ℝ) (z : ℝ × ℝ) : ℝ :=
  k * √(1 - z.1 ^ 2) / (36 * (η₀ * (k * z.2) ^ (3 / 4 : ℝ)) * z.1 ^ 2)

private lemma kap_pos {η₀ k : ℝ} (hη : 0 < η₀) (hk : 0 < k) : ∀ z ∈ Om, 0 < kap η₀ k z := by
  rintro ⟨V, a⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  have h4 : 0 < √(1 - V ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h5 : 0 < (k * a) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (mul_pos hk h3) _
  unfold kap
  positivity

private lemma kap_smooth {η₀ k : ℝ} (hη : 0 < η₀) (hk : 0 < k) :
    ContDiffOn ℝ ∞ (kap η₀ k) Om := by
  rintro ⟨V, a⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  apply ContDiffAt.contDiffWithinAt
  have h4 : 1 - V ^ 2 ≠ 0 := by nlinarith
  have h5 : 0 < (k * a) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (mul_pos hk h3) _
  unfold kap
  refine ContDiffAt.div ?_ ?_ ?_
  · exact contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) h4)
  · refine (contDiffAt_const.mul (contDiffAt_const.mul (ContDiffAt.rpow_const_of_ne ?_ ?_))).mul ?_
    · fun_prop
    · exact (mul_pos hk h3).ne'
    · fun_prop
  · simp only; positivity

private lemma sq_eq {S V : ℝ} (hS : S ^ 2 * (1 - V ^ 2) = 1) : 1 - V ^ 2 ≠ 0 ∧
    S ^ 2 = 1 / (1 - V ^ 2) := by
  have h : 1 - V ^ 2 ≠ 0 := by rintro h; rw [h] at hS; simp at hS
  exact ⟨h, by rw [eq_div_iff h, hS]⟩

/-- The solved flux equations at `e = 1` in the variables `V`, `a`. -/
private lemma rhs1 {S V k q a : ℝ} (hS : S ^ 2 * (1 - V ^ 2) = 1) :
    V * S * P1 1 ((V * S) ^ 2) * (k - k * a * (4 * (V * S) ^ 2 + 1) / 3)
      - P0 1 ((V * S) ^ 2) * S * (k * q - 4 / 3 * (k * a) * (V * S) * S)
      = 3 * V * S ^ 3 * k * NN q V a := by
  obtain ⟨h, h2⟩ := sq_eq hS
  have e1 : V * S * P1 1 ((V * S) ^ 2) * (k - k * a * (4 * (V * S) ^ 2 + 1) / 3)
      - P0 1 ((V * S) ^ 2) * S * (k * q - 4 / 3 * (k * a) * (V * S) * S)
      = S * (V * (27 * V ^ 2 * S ^ 2 + 18) * (k - k * a * (4 * V ^ 2 * S ^ 2 + 1) / 3)
        - 27 * V ^ 2 * S ^ 2 * (k * q - 4 / 3 * (k * a) * V * S ^ 2)) := by
    unfold P0 P1; ring
  have e2 : 3 * V * S ^ 3 * k * NN q V a = S * (3 * V * S ^ 2 * k * NN q V a) := by ring
  rw [e1, e2, h2]
  unfold NN; field_simp; ring

private lemma rhs2 {S V k q a : ℝ} (hS : S ^ 2 * (1 - V ^ 2) = 1) :
    V * S * S * S5 1 ((V * S) ^ 2) * (k * q - 4 / 3 * (k * a) * (V * S) * S)
      - (1 + (V * S) ^ 2) * S3 1 ((V * S) ^ 2) * (k - k * a * (4 * (V * S) ^ 2 + 1) / 3)
      = S ^ 4 * k * MM q V a := by
  obtain ⟨h, h2⟩ := sq_eq hS
  have e1 : V * S * S * S5 1 ((V * S) ^ 2) * (k * q - 4 / 3 * (k * a) * (V * S) * S)
      - (1 + (V * S) ^ 2) * S3 1 ((V * S) ^ 2) * (k - k * a * (4 * (V * S) ^ 2 + 1) / 3)
      = V * S ^ 2 * (18 * V ^ 2 * S ^ 2 + 9) * (k * q - 4 / 3 * (k * a) * V * S ^ 2)
        - (1 + V ^ 2 * S ^ 2) * (18 * V ^ 2 * S ^ 2 + 3)
          * (k - k * a * (4 * V ^ 2 * S ^ 2 + 1) / 3) := by
    unfold S5 S3; ring
  have e2 : S ^ 4 * k * MM q V a = (S ^ 2) ^ 2 * k * MM q V a := by ring
  rw [e1, e2, h2]
  unfold MM; field_simp; ring

/-- The fluxes along the direction field. -/
private lemma flux_val {S V k q a N L d : ℝ} (hS : S ^ 2 * (1 - V ^ 2) = 1) (hS0 : 0 < S)
    (hV : 0 < V) (hL : N * L = k * NN q V a * S / (36 * V))
    (hd : N * d = k * MM q V a * S ^ 2 / (36 * V ^ 2)) :
    k * a * (4 * (V * S) ^ 2 + 1) / 3 + N * (4 * (V * S) * S5 1 ((V * S) ^ 2) / (1 * (4 - 1)) * L
      + 4 * P0 1 ((V * S) ^ 2) / (3 * (1 * (4 - 1))) * d) = k ∧
    4 / 3 * (k * a) * (V * S) * S + N * (4 * S * S3 1 ((V * S) ^ 2) / (1 * (4 - 1)) * L
      + 4 * (V * S) * P1 1 ((V * S) ^ 2) / (3 * (1 * (4 - 1)) * S) * d) = k * q := by
  obtain ⟨h, h2⟩ := sq_eq hS
  constructor
  · have e : k * a * (4 * (V * S) ^ 2 + 1) / 3
        + N * (4 * (V * S) * S5 1 ((V * S) ^ 2) / (1 * (4 - 1)) * L
        + 4 * P0 1 ((V * S) ^ 2) / (3 * (1 * (4 - 1))) * d)
        = k * a * (4 * V ^ 2 * S ^ 2 + 1) / 3
          + 4 / 3 * V * S * (18 * V ^ 2 * S ^ 2 + 9) * (N * L)
          + 12 * V ^ 2 * S ^ 2 * (N * d) := by unfold S5 P0; ring
    have e' : k * a * (4 * V ^ 2 * S ^ 2 + 1) / 3
          + 4 / 3 * V * S * (18 * V ^ 2 * S ^ 2 + 9) * (k * NN q V a * S / (36 * V))
          + 12 * V ^ 2 * S ^ 2 * (k * MM q V a * S ^ 2 / (36 * V ^ 2))
        = k * a * (4 * V ^ 2 * S ^ 2 + 1) / 3
          + S ^ 2 * (18 * V ^ 2 * S ^ 2 + 9) * (k * NN q V a) / 27
          + (S ^ 2) ^ 2 * (k * MM q V a) / 3 := by field_simp; ring
    rw [e, hL, hd, e', h2]
    unfold MM NN; field_simp; ring
  · have e : 4 / 3 * (k * a) * (V * S) * S + N * (4 * S * S3 1 ((V * S) ^ 2) / (1 * (4 - 1)) * L
        + 4 * (V * S) * P1 1 ((V * S) ^ 2) / (3 * (1 * (4 - 1)) * S) * d)
        = 4 / 3 * (k * a) * V * S ^ 2 + 4 / 3 * S * (18 * V ^ 2 * S ^ 2 + 3) * (N * L)
          + 4 / 9 * V * (27 * V ^ 2 * S ^ 2 + 18) * (N * d) := by
      unfold S3 P1; field_simp; ring
    have e' : 4 / 3 * (k * a) * V * S ^ 2
          + 4 / 3 * S * (18 * V ^ 2 * S ^ 2 + 3) * (k * NN q V a * S / (36 * V))
          + 4 / 9 * V * (27 * V ^ 2 * S ^ 2 + 18) * (k * MM q V a * S ^ 2 / (36 * V ^ 2))
        = 4 / 3 * (k * a) * V * S ^ 2
          + S ^ 2 * (18 * V ^ 2 * S ^ 2 + 3) * (k * NN q V a) / (27 * V)
          + (27 * V ^ 2 * S ^ 2 + 18) * (k * MM q V a) * S ^ 2 / (81 * V) := by
      field_simp; ring
    rw [e, hL, hd, e', h2]
    unfold MM NN; field_simp; ring

private lemma ideal_eq {ε v S V : ℝ} (hv : v = V * S) (hS : S ^ 2 * (1 - V ^ 2) = 1) :
    ε = ε * (4 * v ^ 2 + 1) / 3 * rst V ∧
      4 / 3 * ε * v * S = ε * (4 * v ^ 2 + 1) / 3 * QQ V := by
  obtain ⟨h, h2⟩ := sq_eq hS
  have h3 : v ^ 2 = V ^ 2 * (1 / (1 - V ^ 2)) := by rw [hv, mul_pow, h2]
  have h4 : 4 / 3 * ε * v * S = 4 / 3 * ε * V * (1 / (1 - V ^ 2)) := by rw [← h2, hv]; ring
  have h5 : 1 + 3 * V ^ 2 ≠ 0 := by positivity
  rw [h4, h3]
  unfold rst QQ
  constructor
  · field_simp; ring
  · field_simp; ring

private lemma lt_of_vel {p m P M : ℝ} (hp : 0 < p) (hp1 : p < 1) (hm : 0 < m) (hP : 0 < P)
    (hM : 0 < M) (a3 : P ^ 2 * (1 - p ^ 2) = 1) (b3 : M ^ 2 * (1 - m ^ 2) = 1)
    (hlt : p * P < m * M) : p < m := by
  by_contra hc
  have hc := not_lt.1 hc
  have h3 : m ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ hm.le hc 2
  have hle : M ≤ P := by
    by_contra hcc
    have h5 : P ^ 2 < M ^ 2 := pow_lt_pow_left₀ (not_le.1 hcc) hP.le two_ne_zero
    have h4 : 0 < 1 - p ^ 2 := by nlinarith
    linarith [mul_pos (sub_pos.2 h5) h4, mul_nonneg (sq_nonneg M) (sub_nonneg.2 h3)]
  linarith [mul_le_mul hc hle hM.le hp.le]

private lemma par_of_QQ {p m : ℝ} (hp : 0 < p) (hpm : p < m) (hm : m < 1) (hQ : QQ p = QQ m) :
    Par p m (QQ p) := by
  have h3 : 3 * p * m = 1 := by
    have h5 : 1 + 3 * p ^ 2 ≠ 0 := by positivity
    have h6 : 1 + 3 * m ^ 2 ≠ 0 := by positivity
    unfold QQ at hQ
    rw [div_eq_div_iff h5 h6] at hQ
    have : (m - p) * (3 * p * m - 1) = 0 := by linear_combination hQ / 4
    have := (mul_eq_zero.1 this).resolve_left (sub_pos.2 hpm).ne'
    linarith
  exact ⟨by nlinarith, by nlinarith, h3, rfl⟩

/-- The data of a shock in the three-velocity. -/
private lemma shock_par {η₀ εm vm εp vp : ℝ} (hs : IsShock (sharpFluid 1 η₀) εm vm εp vp) :
    ∃ p m k : ℝ, p = vp / √(1 + vp ^ 2) ∧ m = vm / √(1 + vm ^ 2) ∧
      k = εm * (4 * vm ^ 2 + 1) / 3 ∧ 0 < k ∧ Par p m (QQ p) ∧ εm = k * rst m ∧ εp = k * rst p ∧
      4 / 3 * εm * vm * √(1 + vm ^ 2) = k * QQ p ∧ 1 / 2 < vm ^ 2 := by
  obtain ⟨h1, h2⟩ := shock_flux one_pos le_rfl hs
  have hεm := hs.εm_pos
  have hvp := hs.vp_pos
  have hlt := hs.vp_lt
  have hvm : 0 < vm := hvp.trans hlt
  obtain ⟨a1, a2, a3, a4⟩ := vel vp
  obtain ⟨b1, b2, b3, b4⟩ := vel vm
  have hp : 0 < vp / √(1 + vp ^ 2) := by positivity
  have hm : 0 < vm / √(1 + vm ^ 2) := by positivity
  have hm2 : √(1 + vm ^ 2) ^ 2 = 1 + vm ^ 2 := Real.sq_sqrt (by positivity)
  generalize hpd : vp / √(1 + vp ^ 2) = p at *
  generalize hmd : vm / √(1 + vm ^ 2) = m at *
  generalize √(1 + vp ^ 2) = P at *
  generalize √(1 + vm ^ 2) = M at *
  obtain ⟨r1, r2⟩ := ideal_eq (ε := εm) b2 b3
  obtain ⟨r3, r4⟩ := ideal_eq (ε := εp) a2 a3
  have hk : 0 < εm * (4 * vm ^ 2 + 1) / 3 := by positivity
  rw [← h1] at r3 r4
  have hQ : QQ p = QQ m := by
    apply mul_left_cancel₀ hk.ne'
    rw [← r2, ← r4, h2]
  have hpm : p < m := lt_of_vel hp a4 hm a1 b1 a3 b3 (by rw [← a2, ← b2]; exact hlt)
  have hPar : Par p m (QQ p) := par_of_QQ hp hpm b4 hQ
  refine ⟨p, m, _, rfl, rfl, rfl, hk, hPar, r1, r3, by rw [hQ]; exact r2, ?_⟩
  have := hPar.m_gt
  nlinarith [mul_pos (pow_pos b1 2) (sub_pos.2 this)]

/-- The factor `kap` in the variables of the profile. -/
private lemma kap_eq {η₀ k S V a : ℝ} (hS : S ^ 2 * (1 - V ^ 2) = 1) (hS0 : 0 < S) :
    kap η₀ k (V, a) = k / S / (36 * (η₀ * (k * a) ^ (3 / 4 : ℝ)) * V ^ 2) := by
  have h : √(1 - V ^ 2) = 1 / S := by
    rw [show 1 - V ^ 2 = (1 / S) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (by positivity)
  unfold kap
  simp only [h, mul_one_div]

/-- A profile solves the reduced system wherever it is in the physical region. -/
private lemma profile_ode {η₀ : ℝ} (hη : 0 < η₀) {εm vm εp vp : ℝ}
    {ε v : ℝ → ℝ} (h : IsProfile (sharpFluid 1 η₀) εm vm εp vp ε v) {k q : ℝ} (hk : 0 < k)
    (hεm : 0 < εm) (hvm : 1 / 2 < vm ^ 2)
    (hk1 : k = εm * (4 * vm ^ 2 + 1) / 3) (hk2 : 4 / 3 * εm * vm * √(1 + vm ^ 2) = k * q)
    (x : ℝ) (hx : (v x / √(1 + v x ^ 2), ε x / k) ∈ Om) :
    HasDerivAt (fun x => (v x / √(1 + v x ^ 2), ε x / k))
      (kap η₀ k (v x / √(1 + v x ^ 2), ε x / k) • dir q (v x / √(1 + v x ^ 2), ε x / k)) x := by
  have dε : Differentiable ℝ ε := h.ε_C1.differentiable one_ne_zero
  have dv : Differentiable ℝ v := h.v_C1.differentiable one_ne_zero
  obtain ⟨k1, k2, he⟩ := profile_eqs one_pos le_rfl h
  obtain ⟨e1, e2⟩ := flux_const one_pos le_rfl hη hεm hvm dε dv h.ε_pos h.ε_bot h.v_bot he
  rw [← hk1] at e1
  rw [hk2] at e2
  obtain ⟨g1, g2⟩ := he x
  rw [e1, e2] at g1 g2
  have hεx := h.ε_pos x
  have hN : 0 < η₀ * ε x ^ (3 / 4 : ℝ) := mul_pos hη (Real.rpow_pos_of_pos hεx _)
  obtain ⟨b1, b2, b3, b4⟩ := vel (v x)
  have hV : 0 < v x / √(1 + v x ^ 2) := hx.1
  have hd1 : HasDerivAt (fun x => v x / √(1 + v x ^ 2)) (deriv v x / √(1 + v x ^ 2) ^ 3) x := by
    have hs := (((dv x).hasDerivAt.fun_pow 2).const_add 1).sqrt
      (by positivity : 1 + v x ^ 2 ≠ 0)
    refine ((dv x).hasDerivAt.fun_div hs b1.ne').congr_deriv ?_
    have h2 : √(1 + v x ^ 2) ^ 2 = 1 + v x ^ 2 := Real.sq_sqrt (by positivity)
    generalize √(1 + v x ^ 2) = S at *
    field_simp
    simp
    left; linear_combination 2 * h2
  have hd2 : HasDerivAt (fun x => ε x / k) (deriv ε x / k) x := (dε x).hasDerivAt.div_const k
  refine (hd1.prodMk hd2).congr_deriv ?_
  rw [kap_eq b3 b1]
  have ha : ε x = k * (ε x / k) := by field_simp
  rw [← ha]
  generalize η₀ * ε x ^ (3 / 4 : ℝ) = N at *
  generalize deriv ε x = A at *
  generalize deriv v x = D at *
  have ha0 : 0 < ε x / k := div_pos hεx hk
  generalize ε x / k = a at *
  rw [ha] at g1 g2
  clear hx hd1 hd2 he
  generalize v x / √(1 + v x ^ 2) = V at *
  generalize √(1 + v x ^ 2) = S at *
  rw [b2] at g1 g2
  rw [rhs1 b3] at g1
  rw [rhs2 b3] at g2
  obtain ⟨c1, c2⟩ := sq_eq b3
  have c3 : 1 - V ^ 2 = 1 / S ^ 2 := by field_simp; linarith
  ext
  · simp only [dir, Prod.smul_mk, smul_eq_mul]
    field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 b1.ne')
    linear_combination g2
  · simp only [dir, Prod.smul_mk, smul_eq_mul]
    rw [c3]
    field_simp
    field_simp at g1
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero three_ne_zero hV.ne') (pow_ne_zero 2 b1.ne'))
    linear_combination g1

end E1

open E1

/-- **Every shock has a smooth profile when `e = 1`.** -/
theorem exists_smooth_profile {η₀ : ℝ} (hη : 0 < η₀) {εm vm εp vp : ℝ}
    (hs : IsShock (sharpFluid 1 η₀) εm vm εp vp) :
    ∃ ε v : ℝ → ℝ, ContDiff ℝ ∞ ε ∧ ContDiff ℝ ∞ v ∧ IsProfile (sharpFluid 1 η₀) εm vm εp vp ε v := by
  obtain ⟨p, m, k, hp, hm, hk1, hk, hPar, hεm, hεp, hk2, hvm⟩ := shock_par hs
  obtain ⟨z, zs, zd, zr, zb, zt⟩ := exists_orbit hPar (kap_smooth hη hk) (kap_pos hη hk)
  have hm1 := hPar.m_lt
  have hp1 := hPar.p_lt_m
  have hp0 := hPar.p_gt
  have hb : ∀ x, 0 < 1 - (z x).1 ^ 2 := fun x => by nlinarith [zr x]
  have s1 : ContDiff ℝ ∞ (fun x => (z x).1) := contDiff_fst.comp zs
  have s2 : ContDiff ℝ ∞ (fun x => (z x).2) := contDiff_snd.comp zs
  have hback : ∀ u : ℝ, u / √(1 + u ^ 2) / √(1 - (u / √(1 + u ^ 2)) ^ 2) = u := by
    intro u
    obtain ⟨b1, b2, b3, b4⟩ := vel u
    have h : √(1 - (u / √(1 + u ^ 2)) ^ 2) = 1 / √(1 + u ^ 2) := by
      rw [show 1 - (u / √(1 + u ^ 2)) ^ 2 = (1 / √(1 + u ^ 2)) ^ 2 by
        rw [one_div, inv_pow]; exact eq_inv_of_mul_eq_one_right b3]
      exact Real.sqrt_sq (by positivity)
    rw [h]; field_simp
  have hεs : ContDiff ℝ ∞ (fun x => k * (z x).2) := contDiff_const.mul s2
  have hvs : ContDiff ℝ ∞ (fun x => (z x).1 / √(1 - (z x).1 ^ 2)) :=
    s1.div ((contDiff_const.sub (s1.pow 2)).sqrt fun x => (hb x).ne')
      fun x => (Real.sqrt_pos.2 (hb x)).ne'
  have lim : ∀ {l : Filter ℝ} {u : ℝ} {a : ℝ}, u / √(1 + u ^ 2) < 1 → 0 < u / √(1 + u ^ 2) →
      Tendsto z l (𝓝 (u / √(1 + u ^ 2), a)) →
      Tendsto (fun x => (z x).1 / √(1 - (z x).1 ^ 2)) l (𝓝 u) ∧
      Tendsto (fun x => k * (z x).2) l (𝓝 (k * a)) := by
    intro l u a h1 h0 h
    have t1 := (continuous_fst.tendsto _).comp h
    have t2 := (continuous_snd.tendsto _).comp h
    refine ⟨?_, t2.const_mul k⟩
    have h3 : √(1 - (u / √(1 + u ^ 2)) ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
    have := t1.div ((t1.pow 2).const_sub 1).sqrt h3
    rw [hback u] at this
    exact this
  have key : ∀ x, (planar (fun x => k * (z x).2) (fun x => (z x).1 / √(1 - (z x).1 ^ 2))).stress
        (sharpFluid 1 η₀) 1 1 x = k ∧
      (planar (fun x => k * (z x).2) (fun x => (z x).1 / √(1 - (z x).1 ^ 2))).stress
        (sharpFluid 1 η₀) 0 1 x = k * QQ p := by
    intro y
    obtain ⟨r1, r2, r3⟩ := zr (y 1)
    have dε := hεs.differentiable (by simp) (y 1)
    have dv := hvs.differentiable (by simp) (y 1)
    have hε0 : 0 < k * (z (y 1)).2 := mul_pos hk r3
    rw [planar_stress_one_one one_pos le_rfl y hε0 dε dv,
      planar_stress_zero_one one_pos le_rfl y hε0 dε dv]
    have hz := zd (y 1)
    have d1 : HasDerivAt (fun x => (z x).1) _ (y 1) := hz.fst
    have d2 : HasDerivAt (fun x => (z x).2) _ (y 1) := hz.snd
    have hbx := hb (y 1)
    have hsq : 0 < √(1 - (z (y 1)).1 ^ 2) := Real.sqrt_pos.2 hbx
    have hsq2 : √(1 - (z (y 1)).1 ^ 2) ^ 2 = 1 - (z (y 1)).1 ^ 2 := Real.sq_sqrt hbx.le
    have hS : (1 / √(1 - (z (y 1)).1 ^ 2)) ^ 2 * (1 - (z (y 1)).1 ^ 2) = 1 := by
      rw [one_div, inv_pow, hsq2, inv_mul_cancel₀ hbx.ne']
    have hS0 : 0 < 1 / √(1 - (z (y 1)).1 ^ 2) := by positivity
    have dV := (d1.fun_div (((d1.fun_pow 2).const_sub 1).sqrt hbx.ne') hsq.ne').deriv
    have dE := (d2.const_mul k).deriv
    beta_reduce at dV dE ⊢
    rw [dV, dE]
    have hW : √(1 + ((z (y 1)).1 / √(1 - (z (y 1)).1 ^ 2)) ^ 2) = 1 / √(1 - (z (y 1)).1 ^ 2) := by
      rw [show 1 + ((z (y 1)).1 / √(1 - (z (y 1)).1 ^ 2)) ^ 2 = (1 / √(1 - (z (y 1)).1 ^ 2)) ^ 2 by
        rw [div_pow, div_pow, hsq2]; field_simp; ring]
      exact Real.sqrt_sq hS0.le
    rw [hW]
    have hke := kap_eq (η₀ := η₀) (k := k) (a := (z (y 1)).2) hS hS0
    rw [Prod.mk.eta] at hke
    have hN : 0 < η₀ * (k * (z (y 1)).2) ^ (3 / 4 : ℝ) :=
      mul_pos hη (Real.rpow_pos_of_pos hε0 _)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, dir, hke]
    rw [div_eq_mul_one_div (z (y 1)).1 (√(1 - (z (y 1)).1 ^ 2))]
    generalize η₀ * (k * (z (y 1)).2) ^ (3 / 4 : ℝ) = N at *
    clear hke hW dE dV hz d1 d2 dε dv
    generalize (z (y 1)).2 = a at *
    generalize (z (y 1)).1 = V at *
    have hV : 0 < V := by linarith
    generalize √(1 - V ^ 2) = R at *
    refine flux_val (q := QQ p) hS hS0 hV ?_ ?_
    · rw [← hsq2]; field_simp
    · field_simp
      simp
      left; linear_combination 2 * hsq2
  subst hp hm
  obtain ⟨l1, l2⟩ := lim hm1 (by linarith) zb
  obtain ⟨l3, l4⟩ := lim (by linarith) (by linarith) zt
  rw [← hεm] at l2
  rw [← hεp] at l4
  exact ⟨_, _, hεs, hvs, hεs.of_le (by simp), hvs.of_le (by simp), fun x => mul_pos hk (zr x).2.2,
    ⟨k, fun y => (key y).1⟩, ⟨_, fun y => (key y).2⟩, l2, l1, l4, l3⟩

/-- **The profile is unique up to translation.** -/
theorem profile_unique {η₀ : ℝ} (hη : 0 < η₀) {εm vm εp vp : ℝ}
    (hs : IsShock (sharpFluid 1 η₀) εm vm εp vp) {ε₁ v₁ ε₂ v₂ : ℝ → ℝ}
    (h₁ : IsProfile (sharpFluid 1 η₀) εm vm εp vp ε₁ v₁)
    (h₂ : IsProfile (sharpFluid 1 η₀) εm vm εp vp ε₂ v₂) :
    ∃ d, ∀ x, ε₂ x = ε₁ (x + d) ∧ v₂ x = v₁ (x + d) := by
  obtain ⟨p, m, k, hp, hm, hk1, hk, hPar, hεm, hεp, hk2, hvm⟩ := shock_par hs
  obtain ⟨z, zs, zd, zr, zb, zt⟩ := exists_orbit hPar (kap_smooth hη hk) (kap_pos hη hk)
  have hm1 := hPar.m_lt
  have hzO : ∀ x, z x ∈ Om := fun x =>
    ⟨by linarith [zr x], by linarith [zr x], (zr x).2.2⟩
  have hc : Continuous fun u : ℝ => u / √(1 + u ^ 2) :=
    continuous_id.div (by fun_prop) fun u => (vel u).1.ne'
  have shift : ∀ {ε v : ℝ → ℝ}, IsProfile (sharpFluid 1 η₀) εm vm εp vp ε v →
      ∃ d, ∀ x, (v x / √(1 + v x ^ 2), ε x / k) = z (x + d) := by
    intro ε v h
    refine orbit_unique hPar (kap_smooth hη hk) (kap_pos hη hk) zd hzO zb zt
      (y := fun x => (v x / √(1 + v x ^ 2), ε x / k)) ?_ ?_ ?_ ?_ ?_
    · exact (hc.comp h.v_C1.continuous).prodMk (h.ε_C1.continuous.div_const k)
    · exact fun x => ⟨(vel (v x)).2.2.2, div_pos (h.ε_pos x) hk⟩
    · exact fun x hx => profile_ode hη h hk hs.εm_pos hvm hk1 hk2 x hx
    · have : rst m = εm / k := by rw [eq_div_iff hk.ne', mul_comm]; exact hεm.symm
      rw [this, hm]
      exact ((hc.tendsto _).comp h.v_bot).prodMk_nhds (h.ε_bot.div_const k)
    · have : rst p = εp / k := by rw [eq_div_iff hk.ne', mul_comm]; exact hεp.symm
      rw [this, hp]
      exact ((hc.tendsto _).comp h.v_top).prodMk_nhds (h.ε_top.div_const k)
  obtain ⟨d₁, g₁⟩ := shift h₁
  obtain ⟨d₂, g₂⟩ := shift h₂
  have inj : ∀ {a b : ℝ}, a / √(1 + a ^ 2) = b / √(1 + b ^ 2) → a = b := by
    intro a b h
    obtain ⟨a1, a2, a3, -⟩ := vel a
    obtain ⟨b1, b2, b3, -⟩ := vel b
    rw [a2, b2]
    rw [h] at a3 ⊢
    have hne := (sq_eq b3).1
    have : √(1 + a ^ 2) ^ 2 = √(1 + b ^ 2) ^ 2 := mul_right_cancel₀ hne (a3.trans b3.symm)
    rw [(pow_left_inj₀ a1.le b1.le two_ne_zero).1 this]
  refine ⟨d₂ - d₁, fun x => ?_⟩
  have h := (g₂ x).trans ((congrArg z (by ring)).trans (g₁ (x + (d₂ - d₁))).symm)
  obtain ⟨e1, e2⟩ := Prod.mk.inj h
  exact ⟨(div_left_inj' hk.ne').1 e2, inj e1⟩

end BDNK.Shock
