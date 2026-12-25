import EulerShock.EOSLemmas

/-! # The pointwise inequality near the constant state, for every non-exceptional fluid -/

open MeasureTheory Set Filter Topology

namespace RelEuler

/-- Second order Taylor expansion with `o(x²)` error, from a derivative differentiable at a point. -/
theorem ploc_taylor2 {f f' : ℝ → ℝ} {N A : ℝ} (hf0 : f N = 0) (hf'0 : f' N = 0)
    (hf : ∀ᶠ y in 𝓝 N, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' (2 * A) N) {e : ℝ}
    (he : 0 < e) : ∀ᶠ y in 𝓝 N, |f y - A * (y - N) ^ 2| ≤ e * (y - N) ^ 2 := by
  have h1 : ∀ᶠ y in 𝓝 N, |f' y - 2 * A * (y - N)| ≤ e * |y - N| := by
    have := (hasDerivAt_iff_isLittleO.1 hf').def he
    filter_upwards [this] with y hy
    simp only [hf'0, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hy
    rwa [mul_comm (y - N) (2 * A)] at hy
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hf.and h1)
  filter_upwards [Metric.closedBall_mem_nhds N hr] with y hy
  have hyr : |y - N| ≤ r := by simpa [Real.dist_eq] using hy
  have hsub : ∀ z ∈ Metric.closedBall N |y - N|, z ∈ Metric.closedBall N r := fun z hz =>
    Metric.closedBall_subset_closedBall hyr hz
  have key := (convex_closedBall N |y - N|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f z - A * (z - N) ^ 2) (f' := fun z => f' z - 2 * A * (z - N))
    (C := e * |y - N|) (x := N) (y := y)
    (fun z hz => by
      have h2 := (hball (hsub z hz)).1
      have h3 : HasDerivAt (fun z : ℝ => A * (z - N) ^ 2) (2 * A * (z - N)) z := by
        have := (((hasDerivAt_id z).sub_const N).pow 2).const_mul A
        refine this.congr_deriv ?_
        simp only [id]; push_cast; ring
      exact (h2.sub h3).hasDerivWithinAt)
    (fun z hz => by
      have h2 := (hball (hsub z hz)).2
      have h3 : |z - N| ≤ |y - N| := by simpa [Real.dist_eq] using hz
      rw [Real.norm_eq_abs]
      exact h2.trans (mul_le_mul_of_nonneg_left h3 he.le))
    (by simp) (by simp [Real.dist_eq])
  simp only [Real.norm_eq_abs, hf0, sub_self] at key
  have h4 : e * |y - N| * |y - N| = e * (y - N) ^ 2 := by
    rw [mul_assoc, abs_mul_abs_self]; ring
  rw [h4] at key
  simpa using key

theorem ploc_sq_le_one {s σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hs : s ^ 2 = 1) :
    (s * (1 - σ ^ 2) * σ) ^ 2 ≤ 1 := by
  have hσ2 : σ ^ 2 < 1 := by nlinarith
  have hσ20 : 0 < σ ^ 2 := by positivity
  have h0 : (s * (1 - σ ^ 2) * σ) ^ 2 = (1 - σ ^ 2) ^ 2 * σ ^ 2 := by
    rw [mul_pow, mul_pow, hs, one_mul]
  rw [h0]
  have h1 : (1 - σ ^ 2) ^ 2 ≤ 1 := by nlinarith
  exact (mul_le_of_le_one_left hσ20.le h1).trans hσ2.le

theorem ploc_cross {μ q x w : ℝ} (hμ : 0 < μ) (hq : q ^ 2 ≤ 1) :
    -(μ / 2 * x ^ 2 + 2 / μ * w ^ 2) ≤ 2 * q * x * w := by
  have h1 : 0 ≤ (μ * x + 2 * q * w) ^ 2 / (2 * μ) := by positivity
  have h2 : (μ * x + 2 * q * w) ^ 2 / (2 * μ)
      = μ / 2 * x ^ 2 + 2 * q * x * w + 2 / μ * (q ^ 2 * w ^ 2) := by field_simp; ring
  have h3 : 2 / μ * (q ^ 2 * w ^ 2) ≤ 2 / μ * w ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_of_le_one_left (sq_nonneg w) hq
  linarith

/-- The quadratic part in the variables `w = a - σ x / N`, `D = B - a²`. -/
theorem ploc_quad_pos {N σ μ s x w D : ℝ} (hN : 0 < N) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hs : s ^ 2 = 1) (hsle : s ≤ 1) (hsge : -1 ≤ s) (hμ : 0 < μ) (hD0 : 0 ≤ D) :
    μ / 2 * x ^ 2 + N * (w ^ 2 + D) ≤
      μ * x ^ 2 + 2 * (s * (1 - σ ^ 2) * σ) * x * w + s * (1 - σ ^ 2) * N * w ^ 2
          - s * σ ^ 2 * N * D + (2 * N + 2 / μ) * (D + w ^ 2) := by
  have hσ2 : σ ^ 2 < 1 := by nlinarith
  have hσ20 : 0 < σ ^ 2 := by positivity
  have hcross := ploc_cross (x := x) (w := w) hμ (ploc_sq_le_one hσ hσ1 hs)
  have hw2 : -1 * (N * w ^ 2) ≤ s * (1 - σ ^ 2) * (N * w ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hD2 : s * σ ^ 2 * (N * D) ≤ 1 * (N * D) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hfin : (2 * N + 2 / μ) * (D + w ^ 2)
      = 2 * N * D + 2 * N * w ^ 2 + 2 / μ * D + 2 / μ * w ^ 2 := by ring
  have : 0 ≤ 2 / μ * D := by positivity
  rw [hfin]
  linarith

theorem ploc_quad_id1 {N hb σ x a w B D : ℝ} (hN : 0 < N) (hσ : 0 < σ)
    (ha : a = w + σ * x / N) (hB : B = D + a ^ 2) :
    2 / (N * σ) * (σ * (N * hb / 2 * B + σ ^ 2 * hb / N / 2 * x ^ 2)
        - a * (σ ^ 2 * hb * x)) = hb * (D + w ^ 2) := by
  rw [hB, ha]; field_simp; ring

theorem ploc_quad_id2 {N hb σ μ d s x a w B D : ℝ} (hN : 0 < N)
    (ha : a = w + σ * x / N) (hB : B = D + a ^ 2)
    (hμd : μ = s * ((1 - σ ^ 2) * σ ^ 2 / N + d / 2)) :
    s * (N * hb * (a ^ 2 - σ ^ 2 * B) + hb * d / 2 * x ^ 2)
        = hb * (μ * x ^ 2 + 2 * (s * (1 - σ ^ 2) * σ) * x * w + s * (1 - σ ^ 2) * N * w ^ 2
          - s * σ ^ 2 * N * D) := by
  rw [hB, ha, hμd]; field_simp; ring

theorem ploc_quad_low {N σ μ c x a w B D : ℝ} (hN : 0 < N) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hc0 : 0 < c) (hcN : 2 * c ≤ N) (hcμ : c * (1 + 2 / N ^ 2) ≤ μ / 2)
    (hD0 : 0 ≤ D) (ha : a = w + σ * x / N) (hB : B = D + a ^ 2) :
    c * (x ^ 2 + B) ≤ μ / 2 * x ^ 2 + N * (w ^ 2 + D) := by
  have hσ2 : σ ^ 2 < 1 := by nlinarith
  have ha2 : a ^ 2 ≤ 2 * w ^ 2 + 2 / N ^ 2 * x ^ 2 := by
    have h1 : a ^ 2 ≤ 2 * w ^ 2 + 2 * (σ * x / N) ^ 2 := by
      rw [ha]; linarith [sq_nonneg (w - σ * x / N)]
    have h2 : 2 * (σ * x / N) ^ 2 = σ ^ 2 * (2 / N ^ 2 * x ^ 2) := by field_simp
    have h3 : 0 ≤ 2 / N ^ 2 * x ^ 2 := by positivity
    have h4 := mul_le_of_le_one_left h3 hσ2.le
    linarith
  calc c * (x ^ 2 + B) ≤ c * (x ^ 2 + (D + (2 * w ^ 2 + 2 / N ^ 2 * x ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        rw [hB]; linarith
    _ = c * (1 + 2 / N ^ 2) * x ^ 2 + (2 * c) * w ^ 2 + c * D := by ring
    _ ≤ μ / 2 * x ^ 2 + N * w ^ 2 + N * D := by
        have h1 := mul_le_mul_of_nonneg_right hcμ (sq_nonneg x)
        have h2 := mul_le_mul_of_nonneg_right hcN (sq_nonneg w)
        have h3 := mul_le_mul_of_nonneg_right (show c ≤ N by linarith) hD0
        linarith
    _ = _ := by ring

/-- Coercivity of the quadratic part. -/
theorem ploc_quad {N hb σ μ d s : ℝ} (hN : 0 < N) (hhb : 0 < hb) (hσ : 0 < σ) (hσ1 : σ < 1)
    (hs : s ^ 2 = 1) (hμ : 0 < μ) (hμd : μ = s * ((1 - σ ^ 2) * σ ^ 2 / N + d / 2)) :
    ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ x a B : ℝ, a ^ 2 ≤ B →
      c * (x ^ 2 + B) ≤ s * (N * hb * (a ^ 2 - σ ^ 2 * B) + hb * d / 2 * x ^ 2)
        + K * (σ * (N * hb / 2 * B + σ ^ 2 * hb / N / 2 * x ^ 2) - a * (σ ^ 2 * hb * x)) := by
  have hs1 : |s| = 1 := by
    rw [← sq_abs] at hs
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg s) two_ne_zero).1 hs
  have hsle : s ≤ 1 := by rw [← hs1]; exact le_abs_self s
  have hsge : -1 ≤ s := by have := neg_abs_le s; rwa [hs1] at this
  obtain ⟨c, hc0, hcN, hcμ⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c ≤ N ∧ c * (1 + 2 / N ^ 2) ≤ μ / 2 := by
    have h2 : 0 < 1 + 2 / N ^ 2 := by positivity
    refine ⟨min (N / 2) (μ / 2 / (1 + 2 / N ^ 2)), lt_min (by positivity) (by positivity), ?_, ?_⟩
    · have := min_le_left (N / 2) (μ / 2 / (1 + 2 / N ^ 2)); linarith
    · exact (le_div_iff₀ h2).1 (min_le_right _ _)
  refine ⟨2 / (N * σ) * (2 * N + 2 / μ), hb * c, by positivity, by positivity, ?_⟩
  intro x a B haB
  have ha : a = (a - σ * x / N) + σ * x / N := by ring
  have hB : B = (B - a ^ 2) + a ^ 2 := by ring
  have hD0 : 0 ≤ B - a ^ 2 := by linarith
  have e1 := ploc_quad_id1 (hb := hb) hN hσ ha hB
  have e2 := ploc_quad_id2 (hb := hb) hN ha hB hμd
  have h1 := ploc_quad_low hN hσ hσ1 hc0 hcN hcμ hD0 ha hB
  have h2 := ploc_quad_pos (x := x) (w := a - σ * x / N) hN hσ hσ1 hs hsle hsge hμ hD0
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hhb.le
  rw [mul_assoc hb c, e2, mul_comm (2 / (N * σ)), mul_assoc (2 * N + 2 / μ), e1]
  refine h3.trans (le_of_eq ?_)
  ring

theorem ploc_abs_quad_le {σ a B : ℝ} (hσ2 : σ ^ 2 ≤ 1) (haB : a ^ 2 ≤ B) :
    |a ^ 2 - σ ^ 2 * B| ≤ B := by
  have hB0 : 0 ≤ B := (sq_nonneg a).trans haB
  have h1 := mul_le_of_le_one_left hB0 hσ2
  have h2 : 0 ≤ σ ^ 2 * B := mul_nonneg (sq_nonneg σ) hB0
  rw [abs_le]; constructor <;> linarith [sq_nonneg a]

theorem ploc_abs_mul_le {a x B : ℝ} (haB : a ^ 2 ≤ B) : |a| * |x| ≤ x ^ 2 + B := by
  have h1 := sq_nonneg (|a| - |x|)
  have h2 := sq_abs a
  have h3 := sq_abs x
  have h4 := sq_nonneg a
  have h5 := sq_nonneg x
  nlinarith

theorem ploc_two_g {g B : ℝ} (hg : 1 ≤ g) (hB : B = g ^ 2 - 1) : 2 * (g - 1) ≤ B := by
  rw [hB]; nlinarith

/-- Absorption of the errors in the production density. -/
theorem ploc_absorb {N hb σ d s K c e n h P G j x a g B : ℝ}
    (hhb : 0 < hb) (hσ : 0 < σ) (hσ1 : σ < 1) (hs1 : |s| = 1)
    (hK : 0 ≤ K) (he : 0 < e) (hec : e * (1 + 3 * K) ≤ c / 2) (hn : 0 < n) (hg : 1 ≤ g)
    (hB : B = g ^ 2 - 1) (haB : a ^ 2 ≤ B)
    (hquad : c * (x ^ 2 + B) ≤ s * (N * hb * (a ^ 2 - σ ^ 2 * B) + hb * d / 2 * x ^ 2)
        + K * (σ * (N * hb / 2 * B + σ ^ 2 * hb / N / 2 * x ^ 2) - a * (σ ^ 2 * hb * x)))
    (h1 : |n * h - N * hb| ≤ e) (h2 : |G - hb * d / 2 * x ^ 2| ≤ e * x ^ 2)
    (h3 : |j - σ ^ 2 * hb / N / 2 * x ^ 2| ≤ e * x ^ 2)
    (h4 : |n * (h - hb) - σ ^ 2 * hb * x| ≤ e * |x|)
    (h5 : N * hb / 2 - e ≤ n * (h - hb / 2)) (h6 : |a| * |n * h| ≤ 2 * e)
    (hP : P = s * (n * h * (a ^ 2 - σ ^ 2 * B) + G)
      + K * (σ * (n * h * B - hb * n * (g - 1) + j) - n * a * h * (g - 1) - a * (n * (h - hb)))) :
    c / 2 * (x ^ 2 + B) ≤ P := by
  have hB0 : 0 ≤ B := (sq_nonneg a).trans haB
  have hg1 : 0 ≤ g - 1 := by linarith
  have hgB : 2 * (g - 1) ≤ B := ploc_two_g hg hB
  have hσ2 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1.le
  have hσ20 : 0 ≤ σ ^ 2 := by positivity
  have t1 : s * (N * hb * (a ^ 2 - σ ^ 2 * B)) - e * B ≤ s * (n * h * (a ^ 2 - σ ^ 2 * B)) := by
    have k1 : |a ^ 2 - σ ^ 2 * B| ≤ B := ploc_abs_quad_le hσ2 haB
    have k2 : |s * ((n * h - N * hb) * (a ^ 2 - σ ^ 2 * B))| ≤ e * B := by
      rw [abs_mul, abs_mul, hs1, one_mul]
      exact mul_le_mul h1 k1 (abs_nonneg _) he.le
    have k3 := (abs_le.1 k2).1
    linarith [show s * ((n * h - N * hb) * (a ^ 2 - σ ^ 2 * B))
      = s * (n * h * (a ^ 2 - σ ^ 2 * B)) - s * (N * hb * (a ^ 2 - σ ^ 2 * B)) by ring]
  have t2 : s * (hb * d / 2 * x ^ 2) - e * x ^ 2 ≤ s * G := by
    have k2 : |s * (G - hb * d / 2 * x ^ 2)| ≤ e * x ^ 2 := by
      rw [abs_mul, hs1, one_mul]; exact h2
    have k3 := (abs_le.1 k2).1
    linarith [show s * (G - hb * d / 2 * x ^ 2) = s * G - s * (hb * d / 2 * x ^ 2) by ring]
  have t3 : N * hb / 2 * B - e * B ≤ n * h * B - hb * n * (g - 1) := by
    have k1 := mul_le_mul_of_nonneg_right h5 hB0
    have k2 := mul_le_mul_of_nonneg_left hgB (mul_pos hhb hn).le
    linarith
  have t4 : σ ^ 2 * hb / N / 2 * x ^ 2 - e * x ^ 2 ≤ j := by linarith [(abs_le.1 h3).1]
  have t34 : σ * (N * hb / 2 * B + σ ^ 2 * hb / N / 2 * x ^ 2) - e * (x ^ 2 + B)
      ≤ σ * (n * h * B - hb * n * (g - 1) + j) := by
    have k1 := mul_le_mul_of_nonneg_left (add_le_add t3 t4) hσ.le
    have k2 : 0 ≤ (1 - σ) * (e * (x ^ 2 + B)) := by
      have : 0 ≤ 1 - σ := by linarith
      positivity
    linarith
  have t5 : n * a * h * (g - 1) ≤ e * B := by
    calc n * a * h * (g - 1) = (a * (n * h)) * (g - 1) := by ring
      _ ≤ (2 * e) * (g - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hg1
          exact (le_abs_self _).trans (by rw [abs_mul]; exact h6)
      _ = e * (2 * (g - 1)) := by ring
      _ ≤ e * B := mul_le_mul_of_nonneg_left hgB he.le
  have t6 : a * (n * (h - hb)) ≤ a * (σ ^ 2 * hb * x) + e * (x ^ 2 + B) := by
    have k1 : |a * (n * (h - hb) - σ ^ 2 * hb * x)| ≤ e * (x ^ 2 + B) := by
      rw [abs_mul]
      calc |a| * |n * (h - hb) - σ ^ 2 * hb * x| ≤ |a| * (e * |x|) :=
            mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = e * (|a| * |x|) := by ring
        _ ≤ e * (x ^ 2 + B) := mul_le_mul_of_nonneg_left (ploc_abs_mul_le haB) he.le
    have k2 := (abs_le.1 k1).2
    linarith [show a * (n * (h - hb) - σ ^ 2 * hb * x)
      = a * (n * (h - hb)) - a * (σ ^ 2 * hb * x) by ring]
  have hx0 := sq_nonneg x
  have tK : K * (σ * (N * hb / 2 * B + σ ^ 2 * hb / N / 2 * x ^ 2) - a * (σ ^ 2 * hb * x))
      - K * (3 * e * (x ^ 2 + B)) ≤
      K * (σ * (n * h * B - hb * n * (g - 1) + j) - n * a * h * (g - 1) - a * (n * (h - hb))) := by
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have : 0 ≤ e * x ^ 2 := by positivity
    linarith
  have hE := mul_le_mul_of_nonneg_right hec (add_nonneg hx0 hB0)
  rw [hP]
  linarith

/-- The final Young inequality. -/
theorem ploc_young {c M D P m a B x : ℝ} (hc : 0 < c) (hm : 0 ≤ m)
    (hB1 : B ≤ 1) (haB : a ^ 2 ≤ B) (hP : c / 2 * (x ^ 2 + B) ≤ P)
    (hD : D ≤ M * (|a| + B + |x|)) : m * D ≤ P + 3 * M ^ 2 / c * m ^ 2 := by
  have hB0 : 0 ≤ B := (sq_nonneg a).trans haB
  set t := |a| + B + |x| with ht
  have ht2 : t ^ 2 ≤ 6 * (x ^ 2 + B) := by
    have h1 : t ^ 2 ≤ 3 * (|a| ^ 2 + B ^ 2 + |x| ^ 2) := by
      nlinarith [sq_nonneg (|a| - B), sq_nonneg (|a| - |x|), sq_nonneg (B - |x|)]
    rw [sq_abs, sq_abs] at h1
    nlinarith [sq_nonneg x]
  have h1 : m * D ≤ m * (M * t) := mul_le_mul_of_nonneg_left hD hm
  have h2 : 0 ≤ (c * t - 6 * M * m) ^ 2 / (12 * c) := by positivity
  have h3 : (c * t - 6 * M * m) ^ 2 / (12 * c)
      = c / 12 * t ^ 2 - m * (M * t) + 3 * M ^ 2 / c * m ^ 2 := by field_simp; ring
  have h4 : c / 12 * t ^ 2 ≤ c / 12 * (6 * (x ^ 2 + B)) :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  linarith

theorem ploc_deriv_acousticalH (eos : EOS) {N : ℝ} (hN : 0 < N) :
    deriv eos.acousticalH N = -(2 / eos.h N ^ 2) *
      ((1 - eos.cs2 N) * eos.cs2 N / N + deriv eos.cs2 N / 2) := by
  have hh := eos.h_pos hN
  have h1 := eos.hasDerivAt_h hN
  have h2 : HasDerivAt eos.cs2 (deriv eos.cs2 N) N :=
    ((eos.contDiffOn_cs2.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hN)).hasDerivAt
  have h3 : HasDerivAt eos.acousticalH _ N :=
    (h2.const_sub 1).div (h1.pow 2) (by positivity)
  rw [h3.deriv]
  have h4 : deriv eos.h N = eos.cs2 N * eos.h N / N := by
    unfold EOS.cs2; field_simp
  simp only [h4]
  field_simp
  ring

theorem ploc_one_le {a g : ℝ} (hg : 0 < g) (h : a ^ 2 + 1 ≤ g ^ 2) : 1 ≤ g := by
  by_contra hlt
  push Not at hlt
  nlinarith [sq_nonneg a]

theorem ploc_le_two {g B : ℝ} (hB : B = g ^ 2 - 1) (hB1 : B ≤ 1) : g ≤ 2 := by
  by_contra hlt
  push Not at hlt
  nlinarith

/-- Linear upper bound for the density. -/
theorem ploc_dens (eos : EOS) {nb s K M0 M1 M2 n a g B : ℝ} (hnb : 0 < nb) (hn : 0 < n)
    (hs1 : |s| = 1) (hK : 0 ≤ K) (hg1 : 1 ≤ g) (hB : B = g ^ 2 - 1) (hB1 : B ≤ 1)
    (hnhM : |n * eos.h n| ≤ M0)
    (F6 : |n * eos.h n - nb * eos.h nb| ≤ M1 * |n - nb|)
    (F7 : |eos.p n - eos.p nb| ≤ M2 * |n - nb|) :
    densS eos nb s K n a g ≤ (2 * M0 + |M1| + |M2|) * (|a| + B + |n - nb|) := by
  have hσ := eos.cs_pos hnb
  have hσ1 := eos.cs_lt_one hnb
  have hg : 0 < g := by linarith
  have hB0 : 0 ≤ B := by linarith [ploc_two_g hg1 hB]
  have hM0 : 0 ≤ M0 := (abs_nonneg _).trans hnhM
  have hrho : eos.rho nb = nb * eos.h nb - eos.p nb := by unfold EOS.p; ring
  have hg2 : g ^ 2 = 1 + B := by rw [hB]; ring
  have x0 := abs_nonneg (n - nb)
  have a0 := abs_nonneg a
  have F6' := F6.trans (mul_le_mul_of_nonneg_right (le_abs_self M1) x0)
  have F7' := F7.trans (mul_le_mul_of_nonneg_right (le_abs_self M2) x0)
  have hJ := mul_nonneg hK (eos.relEnergyS_nonneg hn hnb hg1)
  have hgle : g ≤ 2 := ploc_le_two hB hB1
  have G1 : |n * eos.h n * g * a| ≤ 2 * M0 * |a| := by
    rw [abs_mul, abs_mul, abs_of_pos hg]
    refine mul_le_mul_of_nonneg_right ?_ a0
    calc |n * eos.h n| * g ≤ M0 * 2 := mul_le_mul hnhM hgle hg.le hM0
      _ = 2 * M0 := by ring
  have G2 : |n * eos.h n * g ^ 2 - eos.p n - eos.rho nb|
      ≤ M0 * B + |M1| * |n - nb| + |M2| * |n - nb| := by
    have : n * eos.h n * g ^ 2 - eos.p n - eos.rho nb = n * eos.h n * B
        + (n * eos.h n - nb * eos.h nb) - (eos.p n - eos.p nb) := by rw [hrho, hg2]; ring
    rw [this]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ F6')) F7')
    rw [abs_mul, abs_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_right hnhM hB0
  have G3 : s * (n * eos.h n * g * a + eos.cs nb * (n * eos.h n * g ^ 2 - eos.p n - eos.rho nb))
      ≤ 2 * M0 * |a| + (M0 * B + |M1| * |n - nb| + |M2| * |n - nb|) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hs1, one_mul]
    refine (abs_add_le _ _).trans (add_le_add G1 ?_)
    rw [abs_mul, abs_of_pos hσ]
    refine (mul_le_mul hσ1.le G2 (abs_nonneg _) zero_le_one).trans (one_mul _).le
  unfold densS
  have hsum : (2 * M0 + |M1| + |M2|) * (|a| + B + |n - nb|)
      = 2 * M0 * |a| + (M0 * B + |M1| * |n - nb| + |M2| * |n - nb|)
      + ((|M1| + |M2|) * |a| + (M0 + |M1| + |M2|) * B + 2 * M0 * |n - nb|) := by ring
  have : 0 ≤ (|M1| + |M2|) * |a| + (M0 + |M1| + |M2|) * B + 2 * M0 * |n - nb| := by positivity
  linarith

/-- If the genuine nonlinearity coefficient `dH/dn` is nonzero at the background density, the
pointwise inequality holds for all states in a neighbourhood of the constant state, with sign
`s = 1` if `dH/dn < 0` (the usual case) and `s = -1` if `dH/dn > 0`. -/
theorem keyIneq_local (eos : EOS) {nb : ℝ} (hnb : 0 < nb) {s : ℝ}
    (hs : (s = 1 ∧ deriv eos.acousticalH nb < 0) ∨ (s = -1 ∧ 0 < deriv eos.acousticalH nb)) :
    ∃ K K' C δ : ℝ, 0 ≤ K ∧ K ≤ K' ∧ 0 < C ∧ 0 < δ ∧
      KeyIneq eos nb s K K' C (fun n g => |n - nb| ≤ δ ∧ g ^ 2 ≤ 1 + δ ^ 2) := by
  have hhb := eos.h_pos hnb
  have hσ := eos.cs_pos hnb
  have hσ1 := eos.cs_lt_one hnb
  have hσ2 := eos.cs_sq hnb
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h.1] <;> norm_num
  have hs1 : |s| = 1 := by rcases hs with h | h <;> rw [h.1] <;> norm_num
  have hdh : nb * deriv eos.h nb = eos.cs nb ^ 2 * eos.h nb := by
    rw [hσ2]; unfold EOS.cs2; field_simp
  have hdh' : deriv eos.h nb = eos.cs nb ^ 2 * eos.h nb / nb := by
    rw [← hdh]; field_simp
  have hdc : HasDerivAt eos.cs2 (deriv eos.cs2 nb) nb :=
    ((eos.contDiffOn_cs2.differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hnb)).hasDerivAt
  have hμ : 0 < s * ((1 - eos.cs nb ^ 2) * eos.cs nb ^ 2 / nb + deriv eos.cs2 nb / 2) := by
    rw [ploc_deriv_acousticalH eos hnb, ← hσ2] at hs
    have hp : 0 < 2 / eos.h nb ^ 2 := by positivity
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; nlinarith
    · rw [h1]; nlinarith
  obtain ⟨K, c, hK, hc, hquad⟩ := ploc_quad hnb hhb hσ hσ1 hs2 hμ rfl
  obtain ⟨e, he, hec⟩ : ∃ e : ℝ, 0 < e ∧ e * (1 + 3 * K) ≤ c / 2 :=
    ⟨c / 2 / (1 + 3 * K), by positivity, le_of_eq (by field_simp)⟩
  -- local expansions
  have hpos : ∀ᶠ y in 𝓝 nb, 0 < y := Ioi_mem_nhds hnb
  have hh1 := eos.hasDerivAt_h hnb
  have hp1 := eos.hasDerivAt_p hnb
  have hnh : HasDerivAt (fun y => y * eos.h y) (1 * eos.h nb + nb * deriv eos.h nb) nb :=
    (hasDerivAt_id nb).mul hh1
  have E1 : ∀ᶠ y in 𝓝 nb, |y * eos.h y - nb * eos.h nb| ≤ e := by
    have := Metric.tendsto_nhds.1 hnh.continuousAt e he
    filter_upwards [this] with y hy
    rw [Real.dist_eq] at hy
    exact hy.le
  have E2 : ∀ᶠ y in 𝓝 nb, |((1 + eos.cs nb ^ 2) * (eos.p y - eos.p nb)
      - eos.cs nb ^ 2 * (y * eos.h y - nb * eos.h nb))
        - eos.h nb * deriv eos.cs2 nb / 2 * (y - nb) ^ 2| ≤ e * (y - nb) ^ 2 := by
    refine ploc_taylor2 (f := fun y => (1 + eos.cs nb ^ 2) * (eos.p y - eos.p nb)
      - eos.cs nb ^ 2 * (y * eos.h y - nb * eos.h nb))
      (f' := fun y => eos.h y * (eos.cs2 y - eos.cs nb ^ 2)) (by simp) (by simp [hσ2]) ?_ ?_ he
    · filter_upwards [hpos] with y hy
      have hhy := eos.h_pos hy
      have k1 := ((eos.hasDerivAt_p hy).sub_const (eos.p nb)).const_mul (1 + eos.cs nb ^ 2)
      have k2 := (((hasDerivAt_id y).mul (eos.hasDerivAt_h hy)).sub_const
        (nb * eos.h nb)).const_mul (eos.cs nb ^ 2)
      have k3 := k1.sub k2
      refine k3.congr_deriv ?_
      have : eos.h y * eos.cs2 y = y * deriv eos.h y := by unfold EOS.cs2; field_simp
      rw [mul_sub, this]; simp only [id]; ring
    · have := hh1.mul (hdc.sub_const (eos.cs nb ^ 2))
      refine this.congr_deriv ?_
      rw [hσ2]; ring
  have E3 : ∀ᶠ y in 𝓝 nb, |(y * (eos.h y - eos.h nb) - (eos.p y - eos.p nb))
        - eos.cs nb ^ 2 * eos.h nb / nb / 2 * (y - nb) ^ 2| ≤ e * (y - nb) ^ 2 := by
    refine ploc_taylor2 (f := fun y => y * (eos.h y - eos.h nb) - (eos.p y - eos.p nb))
      (f' := fun y => eos.h y - eos.h nb) (by simp) (by simp) ?_ ?_ he
    · filter_upwards [hpos] with y hy
      have k3 := ((hasDerivAt_id y).mul ((eos.hasDerivAt_h hy).sub_const (eos.h nb))).sub
        ((eos.hasDerivAt_p hy).sub_const (eos.p nb))
      refine k3.congr_deriv ?_
      simp only [id]; ring
    · refine (hh1.sub_const (eos.h nb)).congr_deriv ?_
      rw [hdh']; ring
  have E4 : ∀ᶠ y in 𝓝 nb, |y * (eos.h y - eos.h nb) - eos.cs nb ^ 2 * eos.h nb * (y - nb)|
      ≤ e * |y - nb| := by
    have k1 : HasDerivAt (fun y => y * (eos.h y - eos.h nb)) (eos.cs nb ^ 2 * eos.h nb) nb := by
      refine ((hasDerivAt_id nb).mul (hh1.sub_const (eos.h nb))).congr_deriv ?_
      rw [← hdh]; simp
    filter_upwards [(hasDerivAt_iff_isLittleO.1 k1).def he] with y hy
    simp only [sub_self, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hy
    rwa [mul_comm (y - nb)] at hy
  have E5 : ∀ᶠ y in 𝓝 nb, nb * eos.h nb / 2 - e ≤ y * (eos.h y - eos.h nb / 2) := by
    have k1 : ContinuousAt (fun y => y * (eos.h y - eos.h nb / 2)) nb :=
      continuousAt_id.mul (hh1.continuousAt.sub continuousAt_const)
    have k2 : nb * eos.h nb / 2 - e < nb * (eos.h nb - eos.h nb / 2) := by linarith
    filter_upwards [k1.eventually (lt_mem_nhds k2)] with y hy using hy.le
  obtain ⟨M1, hM1, E6⟩ := hnh.isBigO_sub.exists_pos
  obtain ⟨M2, hM2, E7⟩ := hp1.isBigO_sub.exists_pos
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.bound.and E7.bound))))))
  set M0 := nb * eos.h nb + e with hM0
  have hM0pos : 0 < M0 := by positivity
  set M := 2 * M0 + |M1| + |M2| with hM
  have hMpos : 0 < M := by positivity
  refine ⟨K, K, 3 * M ^ 2 / c, min r (min 1 (2 * e / M0)), hK, le_rfl, by positivity,
    by positivity, ?_⟩
  set δ := min r (min 1 (2 * e / M0)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδr : δ ≤ r := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδe : δ * M0 ≤ 2 * e := by
    have : δ ≤ 2 * e / M0 := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ hM0pos] at this
  rintro n a g hn hg hag ⟨hnδ, hgδ⟩ m hm
  obtain ⟨F1, F2, F3, F4, F5, F6, F7⟩ := hball
    (show n ∈ Metric.closedBall nb r by rw [Metric.mem_closedBall, Real.dist_eq]; linarith)
  simp only [Real.norm_eq_abs] at F6 F7
  have hg1 : 1 ≤ g := ploc_one_le hg hag
  obtain ⟨B, hB⟩ : ∃ B, B = g ^ 2 - 1 := ⟨_, rfl⟩
  have haB : a ^ 2 ≤ B := by linarith
  have hB0 : 0 ≤ B := (sq_nonneg a).trans haB
  have hBδ : B ≤ δ ^ 2 := by linarith
  have hB1 : B ≤ 1 := hBδ.trans (pow_le_one₀ hδ0.le hδ1)
  have haδ : |a| ≤ δ := abs_le_of_sq_le_sq (haB.trans hBδ) hδ0.le
  have hnhM : |n * eos.h n| ≤ M0 := by
    rw [abs_of_pos (mul_pos hn (eos.h_pos hn))]
    linarith [(abs_le.1 F1).2]
  have F8 : |a| * |n * eos.h n| ≤ 2 * e :=
    (mul_le_mul haδ hnhM (abs_nonneg _) hδ0.le).trans hδe
  have hrho : eos.rho nb = nb * eos.h nb - eos.p nb := by unfold EOS.p; ring
  have hg2 : g ^ 2 = 1 + B := by rw [hB]; ring
  have hP := ploc_absorb (P := prodS eos nb s K n a g) hhb hσ hσ1 hs1 hK he hec hn hg1 hB haB
    (hquad (n - nb) a B haB) F1 F2 F3 F4 F5 F8 (by
      unfold prodS relEnergyS
      rw [hrho, hg2, hσ2]; ring)
  refine ploc_young (M := M) hc hm hB1 haB hP ?_
  exact ploc_dens eos hnb hn hs1 hK hg1 hB hB1 hnhM F6 F7

end RelEuler
