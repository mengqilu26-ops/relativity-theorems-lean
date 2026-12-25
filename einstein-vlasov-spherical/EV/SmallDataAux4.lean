/- Small data: decay of the energy density under the bootstrap assumption. -/
import EV.SmallDataAux3

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace

noncomputable section
namespace EV

theorem sd_inner_num {t α E0 n : ℝ} (ht : 1 ≤ t) (hE0 : 0 < E0) (hα0 : 0 ≤ α)
    (hα : 116 * α * E0 ^ 3 ≤ 1) :
    -(t * (n ^ 2 / E0 ^ 3)) + 29 * α * n * (1 + t) * n ≤ -(t / (2 * E0 ^ 3)) * n ^ 2 := by
  have hp : 0 < E0 ^ 3 := by positivity
  have h1 : 58 * α ≤ 1 / (2 * E0 ^ 3) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : 29 * α * (1 + t) ≤ t * (1 / (2 * E0 ^ 3)) := by
    calc 29 * α * (1 + t) ≤ 29 * α * (2 * t) := by gcongr; linarith
      _ = t * (58 * α) := by ring
      _ ≤ _ := by gcongr
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg n)
  have e1 : -(t * (n ^ 2 / E0 ^ 3)) = -(2 * (t * (1 / (2 * E0 ^ 3)) * n ^ 2)) := by
    field_simp
  have e2 : -(t / (2 * E0 ^ 3)) * n ^ 2 = -(t * (1 / (2 * E0 ^ 3)) * n ^ 2) := by ring
  rw [e1, e2]
  nlinarith

/-- the momentum support at a fixed point has diameter `O(1/t)` -/
theorem sd_diam {R P : ℝ} (hR : 0 ≤ R) (hP : 0 ≤ P) {I : Set ℝ} {f : ℝ → E3 → E3 → ℝ} (hI : TimeInt I)
    (h : IsRed I f) (h0 : ∀ x v, f 0 x v ≠ 0 → ‖x‖ ≤ R) {t α : ℝ} (htI : t ∈ I) (ht : 1 ≤ t)
    (hα0 : 0 ≤ α) (hα : 116 * α * (P + 2) ^ 3 ≤ 1)
    (hd : ∀ (z : E3 × E3) (h : E3) (c w : ℝ → E3 × E3), ‖z.2‖ ≤ P + 1 →
        c t = z → w t = (0, h) → ContinuousOn c (Icc 0 t) → ContinuousOn w (Icc 0 t) →
        (∀ s ∈ Ioo 0 t, HasDerivAt c (Kt (f s) (c s)) s) →
        (∀ s ∈ Ioo 0 t, HasDerivAt w (fderiv ℝ (Kt (f s)) (c s) (w s)) s) →
        ‖(w 0).1 + t • velD z.2 h‖ ≤ 29 * α * ‖h‖ * (1 + t))
    (x v v' : E3) (hv : f t x v ≠ 0) (hv' : f t x v' ≠ 0) (hvP : ‖v‖ ≤ P + 1) (hvP' : ‖v'‖ ≤ P + 1) :
    ‖v - v'‖ ≤ 4 * R * (P + 2) ^ 3 / t := by
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = P + 2 := ⟨_, rfl⟩
  have hE0p : 0 < E0 := by rw [hE0]; linarith
  rw [← hE0] at hα ⊢
  have ht0 : 0 ≤ t := by linarith
  have h0t : (0:ℝ) ∈ Icc 0 t := left_mem_Icc.2 ht0
  obtain ⟨Φ, W, hrep⟩ := red_rep hI h htI (‖x‖ + P + 2)
  obtain ⟨k, hk⟩ : ∃ k, k = v - v' := ⟨_, rfl⟩
  -- the segment
  set ζ : ℝ → E3 × E3 := fun θ => (x, v' + θ • k) with hζ
  have hseg : ∀ θ ∈ Icc (0:ℝ) 1, ‖v' + θ • k‖ ≤ P + 1 := by
    intro θ hθ
    have e1 : v' + θ • k = (1 - θ) • v' + θ • v := by rw [hk]; module
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hθ.2]), Real.norm_of_nonneg hθ.1]
    nlinarith [hθ.1, hθ.2]
  have hB : ∀ θ ∈ Icc (0:ℝ) 1, ‖ζ θ‖ < ‖x‖ + P + 2 := by
    intro θ hθ
    have h1 := hseg θ hθ
    have h2 := norm_nonneg x
    rw [Prod.norm_def]
    exact max_lt (by simp only [hζ]; linarith) (by simp only [hζ]; linarith)
  have hζd : ∀ θ : ℝ, HasDerivAt ζ (0, k) θ := by
    intro θ
    refine (hasDerivAt_const θ x).prodMk ?_
    simpa using ((hasDerivAt_id θ).smul_const k).const_add v'
  set φ : ℝ → ℝ := fun θ => ⟪(Φ 0 (ζ θ)).1, k⟫ with hφ
  have hφd : ∀ θ ∈ Icc (0:ℝ) 1, HasDerivAt φ ⟪(W 0 (ζ θ) (0, k)).1, k⟫ θ := by
    intro θ hθ
    have h1 := ((hrep _ (hB θ hθ)).2.2.2.2.2 0 h0t).1
    have h2 := (h1.comp_hasDerivAt θ (hζd θ)).fst
    have h3 := HasDerivAt.inner ℝ h2 (hasDerivAt_const θ k)
    simpa [hφ] using h3
  have hbd : ∀ θ ∈ Icc (0:ℝ) 1, ⟪(W 0 (ζ θ) (0, k)).1, k⟫ ≤ -(t / (2 * E0 ^ 3)) * ‖k‖ ^ 2 := by
    intro θ hθ
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := hrep _ (hB θ hθ)
    have h1 := hd (ζ θ) k (fun s => Φ s (ζ θ)) (fun s => W s (ζ θ) (0, k)) (hseg θ hθ) a1
      (by simp only [a2]; rfl) a3 (a4.clm_apply continuousOn_const) (fun s hs => (a5 s hs).1)
      (fun s hs => by simpa using (a5 s hs).2.clm_apply (hasDerivAt_const s ((0:E3), k)))
    have h2 := inner_velD_ge (ζ θ).2 k
    have h3 : en (ζ θ).2 ≤ E0 := (en_le _).trans (by have := hseg θ hθ; simp only [hζ]; linarith)
    have h4 : ‖k‖ ^ 2 / E0 ^ 3 ≤ ‖k‖ ^ 2 / en (ζ θ).2 ^ 3 := by
      have := en_pos (ζ θ).2
      gcongr
    have h5 : ⟪(W 0 (ζ θ) (0, k)).1 + t • velD (ζ θ).2 k, k⟫ ≤ 29 * α * ‖k‖ * (1 + t) * ‖k‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    rw [inner_add_left, real_inner_smul_left] at h5
    have h6 : t * (‖k‖ ^ 2 / E0 ^ 3) ≤ t * ⟪velD (ζ θ).2 k, k⟫ :=
      mul_le_mul_of_nonneg_left (h4.trans h2) ht0
    refine le_trans ?_ (sd_inner_num (n := ‖k‖) ht hE0p hα0 hα)
    linarith
  -- mean value theorem
  have hmv : φ 1 - φ 0 ≤ -(t / (2 * E0 ^ 3)) * ‖k‖ ^ 2 := by
    obtain ⟨θ, hθ, he⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one
      (fun θ hθ => (hφd θ hθ).continuousAt.continuousWithinAt)
      (fun θ hθ => hφd θ ⟨hθ.1.le, hθ.2.le⟩)
    have := hbd θ ⟨hθ.1.le, hθ.2.le⟩
    rw [he] at this
    simpa using this
  -- the endpoints are in the initial support
  have hend : ∀ θ ∈ Icc (0:ℝ) 1, f t x (v' + θ • k) ≠ 0 → ‖(Φ 0 (ζ θ)).1‖ ≤ R := by
    intro θ hθ hne
    have h1 := ((hrep _ (hB θ hθ)).2.2.2.2.2 0 h0t).2
    refine h0 _ (Φ 0 (ζ θ)).2 ?_
    rw [← h1]; exact hne
  have e1 := hend 1 ⟨zero_le_one, le_rfl⟩ (by rw [hk]; simpa using hv)
  have e0 := hend 0 ⟨le_rfl, zero_le_one⟩ (by simpa using hv')
  have h7 : φ 0 - φ 1 ≤ 2 * R * ‖k‖ := by
    have h8 : φ 0 - φ 1 = ⟪(Φ 0 (ζ 0)).1 - (Φ 0 (ζ 1)).1, k⟫ := by simp only [hφ, inner_sub_left]
    rw [h8]
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_sub_le _ _).trans (by linarith)
  rw [← hk]
  have h9 : t / (2 * E0 ^ 3) * ‖k‖ ^ 2 ≤ 2 * R * ‖k‖ := by linarith
  rcases (norm_nonneg k).eq_or_lt with hz | hz
  · rw [← hz]; positivity
  · have h10 : t / (2 * E0 ^ 3) * ‖k‖ ≤ 2 * R := by
      refine le_of_mul_le_mul_right ?_ hz
      calc _ = t / (2 * E0 ^ 3) * ‖k‖ ^ 2 := by ring
        _ ≤ _ := h9
    rw [le_div_iff₀ (by linarith)]
    have h11 : t / (2 * E0 ^ 3) * ‖k‖ * (2 * E0 ^ 3) = t * ‖k‖ := by field_simp
    have h12 := mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ 2 * E0 ^ 3)
    rw [h11] at h12
    linarith

/-- improved decay under the bootstrap assumption -/
theorem sd_improve (R P : ℝ) (hR : 0 ≤ R) (hP : 0 ≤ P) : ∃ η0 > 0, ∃ C, 0 ≤ C ∧
    ∀ I f T, SdHyp R P η0 I f T → ∀ ε, 0 ≤ ε → (∀ x v, f 0 x v ≤ ε) → ∀ t ∈ Icc 0 T,
      (∀ x v, f t x v ≠ 0 → ‖x‖ ≤ R + t ∧ ‖v‖ ≤ P + 1) ∧
      (∀ x, rho (f t) x ≤ C * ε / (1 + t) ^ 3) ∧ ∀ x, 1 / 2 ≤ DD (f t) x := by
  obtain ⟨K, A, hK, hA, hder⟩ := sd_deriv R P hR hP
  obtain ⟨K', -, hcoeff⟩ := sd_coeff R hR
  obtain ⟨C1, hC1, hdiam⟩ := exists_rho_le_diam (P + 1)
  obtain ⟨C2, hC2, hrho⟩ := exists_rho_le (P + 1)
  obtain ⟨N, hN⟩ : ∃ N, N = 1 + 20 * (R + 1) ^ 2 + 2 * K + 2 * K * (2 + P) + 10 * A
    + 116 * A * (P + 2) ^ 3 := ⟨_, rfl⟩
  have n1 : 0 ≤ 20 * (R + 1) ^ 2 := by positivity
  have n2 : 0 ≤ 2 * K := by positivity
  have n3 : 0 ≤ 2 * K * (2 + P) := by positivity
  have n4 : 0 ≤ 10 * A := by positivity
  have n5 : 0 ≤ 116 * A * (P + 2) ^ 3 := by positivity
  have hNp : 0 < N := by rw [hN]; linarith
  have hη : 0 < 1 / N := by positivity
  have hsm : ∀ X, X ≤ N → 1 / N * X ≤ 1 := fun X hX => by
    rw [one_div, inv_mul_eq_div, div_le_one hNp]; exact hX
  have k1 := hsm 1 (by linarith)
  have k2 := hsm _ (show 20 * (R + 1) ^ 2 ≤ N by linarith)
  have k3 := hsm _ (show 2 * K ≤ N by linarith)
  have k4 := hsm _ (show 2 * K * (2 + P) ≤ N by linarith)
  have k5 := hsm _ (show 10 * A ≤ N by linarith)
  have k6 := hsm _ (show 116 * A * (P + 2) ^ 3 ≤ N by linarith)
  generalize 1 / N = η at hη k1 k2 k3 k4 k5 k6
  refine ⟨η, hη, C1 * (8 * R * (P + 2) ^ 3) ^ 3 + 8 * C2, by positivity, ?_⟩
  intro I f T H ε hε hf0 t ht
  have hI := H.int
  have htI : t ∈ I := hI.icc T H.mem ht
  have ht0 := ht.1
  obtain ⟨hb, hd⟩ := hder η I f T hη.le (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) H
  have hsupp : ∀ x v, f t x v ≠ 0 → ‖x‖ ≤ R + t ∧ ‖v‖ ≤ P + 1 := fun x v hx =>
    sd_supp hP hη.le hK (by linarith) (by nlinarith) H hb ht x v hx
  refine ⟨hsupp, fun x => ?_, (hcoeff P η I f T hη.le (by linarith) H t ht).2.1⟩
  obtain ⟨F, Pb, hsl⟩ := sd_sliceAt hI H.red H.supp0 htI
  have hS : Slice ε (R + t) (P + 1) (f t) :=
    ⟨hsl.cont, hsl.nonneg, (red_supp hI H.red hf0 (fun x v hx => (H.supp0 x v hx).1) htI).1, hsl.symm, hsupp⟩
  have hp : 0 < 1 + t := by linarith
  rcases le_total 1 t with h1 | h1
  · have hdd := hdiam ε (R + t) (f t) hS hε x (4 * R * (P + 2) ^ 3 / t) (by positivity)
      (fun v v' hv hv' => sd_diam hR hP hI H.red (fun x v hx => (H.supp0 x v hx).1) htI h1
        (by positivity : 0 ≤ A * η) (by linarith) (hd t ht) x v v' hv hv' (hsupp x v hv).2 (hsupp x v' hv').2)
    have h2 : 4 * R * (P + 2) ^ 3 / t ≤ 8 * R * (P + 2) ^ 3 / (1 + t) := by
      rw [div_le_div_iff₀ (by linarith) hp]
      have : 0 ≤ 4 * R * (P + 2) ^ 3 := by positivity
      nlinarith
    refine hdd.trans ?_
    calc C1 * ε * (4 * R * (P + 2) ^ 3 / t) ^ 3 ≤ C1 * ε * (8 * R * (P + 2) ^ 3 / (1 + t)) ^ 3 := by gcongr
      _ = C1 * (8 * R * (P + 2) ^ 3) ^ 3 * ε / (1 + t) ^ 3 := by rw [div_pow]; field_simp
      _ ≤ _ := by gcongr; linarith
  · refine (hrho ε (R + t) (f t) hS x).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h2 : (1 + t) ^ 3 ≤ 8 := by
      calc (1 + t) ^ 3 ≤ (1 + 1) ^ 3 := by gcongr
        _ = 8 := by norm_num
    calc C2 * ε * (1 + t) ^ 3 ≤ C2 * ε * 8 := by gcongr
      _ = 8 * C2 * ε := by ring
      _ ≤ _ := by gcongr; have : 0 ≤ C1 * (8 * R * (P + 2) ^ 3) ^ 3 := by positivity
                  linarith

end EV
