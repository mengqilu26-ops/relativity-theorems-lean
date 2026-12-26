import BDNK.Uniform.Main

/-! # Uniform fluids at rest: a solution that breaks down -/

open Filter Topology Set
open scoped ContDiff

noncomputable section
namespace BDNK.Uniform
open BDNK BDNK.Shock

/-- A solution of `y' = -k (c + y^{4/3})` that reaches `0` at a finite time. -/
theorem exists_hitting {k c y₀ : ℝ} (hk : 0 < k) (hc : 0 < c) (hy : 0 < y₀) :
    ∃ a < 0, ∃ T > 0, ∃ y : ℝ → ℝ, y 0 = y₀ ∧ (∀ t ∈ Ioo a T, 0 < y t) ∧ Tendsto y (𝓝[<] T) (𝓝 0) ∧
      ∀ t ∈ Ioo a T, HasDerivAt y (-(k * (c + y t ^ (4 / 3 : ℝ)))) t := by
  set M := y₀ + 1 with hM
  have hM0 : 0 < M := by positivity
  let F : ℝ → ℝ := fun s => k * (c + min |s| M ^ (4 / 3 : ℝ))
  have hF0 : ∀ s, 0 < F s := fun s => by
    have : 0 ≤ min |s| M ^ (4 / 3 : ℝ) := Real.rpow_nonneg (le_min (abs_nonneg s) hM0.le) _
    positivity
  have hF1 : ∀ s, F s ≤ F M := fun s => by
    have h1 : min |s| M ≤ min |M| M := by rw [abs_of_pos hM0, min_self]; exact min_le_right _ _
    have := Real.rpow_le_rpow (le_min (abs_nonneg s) hM0.le) h1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
    exact mul_le_mul_of_nonneg_left (by linarith) hk.le
  have hFc : Continuous F := by
    refine continuous_const.mul (continuous_const.add ?_)
    exact (continuous_abs.min continuous_const).rpow_const fun _ => Or.inr (by norm_num)
  have hφc : Continuous fun s => (F s)⁻¹ := hFc.inv₀ fun s => (hF0 s).ne'
  let H : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..y, (F s)⁻¹
  have hH : ∀ y, HasDerivAt H (F y)⁻¹ y := fun y => hφc.integral_hasStrictDerivAt 0 y |>.hasDerivAt
  have hH0 : H 0 = 0 := intervalIntegral.integral_same
  have hmono : StrictMono H := strictMono_of_deriv_pos fun y => by
    rw [(hH y).deriv]; exact inv_pos.2 (hF0 y)
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun y => (hH y).continuousAt
  set m := (F M)⁻¹ with hm
  have hm0 : 0 < m := inv_pos.2 (hF0 M)
  have hG : Monotone fun y => H y - m * y := by
    refine monotone_of_deriv_nonneg
      (fun y => ((hH y).sub ((hasDerivAt_id y).const_mul m)).differentiableAt) fun y => ?_
    have h1 : HasDerivAt (fun y => H y - m * y) ((F y)⁻¹ - m * 1) y :=
      (hH y).sub ((hasDerivAt_id y).const_mul m)
    rw [h1.deriv]
    have := inv_anti₀ (hF0 y) (hF1 y)
    linarith
  have hsurj : Function.Surjective H := by
    refine hHc.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hm0)
      filter_upwards [eventually_ge_atTop 0] with y hy
      have := hG hy; simp only [hH0, mul_zero, sub_zero] at this; simpa using this
    · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hm0)
      filter_upwards [eventually_le_atBot 0] with y hy
      have := hG hy; simp only [hH0, mul_zero, sub_zero] at this; simpa using this
  let I := hmono.orderIsoOfSurjective H hsurj
  have hI : ∀ s, H (I.symm s) = s := fun s => I.apply_symm_apply s
  have hI' : ∀ y, I.symm (H y) = y := fun y => I.symm_apply_apply y
  have hIc : Continuous I.symm := I.symm.continuous
  have hId : ∀ s, HasDerivAt I.symm (F (I.symm s)) s := fun s => by
    have h1 := (hH (I.symm s)).of_local_left_inverse hIc.continuousAt (inv_pos.2 (hF0 _)).ne'
      (Eventually.of_forall hI)
    simpa using h1
  have hI0 : I.symm 0 = 0 := by simpa [hH0] using hI' 0
  have hT : 0 < H y₀ := by simpa [hH0] using hmono hy
  have ha : H y₀ - H M < 0 := by have := hmono (show y₀ < M by simp [hM]); linarith
  refine ⟨H y₀ - H M, ha, H y₀, hT, fun t => I.symm (H y₀ - t), by simp [hI'], ?_, ?_, ?_⟩
  · intro t ht
    have := I.symm.strictMono (show (0 : ℝ) < H y₀ - t by linarith [ht.2])
    rwa [hI0] at this
  · have h1 : Tendsto (fun t => I.symm (H y₀ - t)) (𝓝 (H y₀)) (𝓝 (I.symm (H y₀ - H y₀))) :=
      (hIc.comp (continuous_const.sub continuous_id)).tendsto _
    rw [sub_self, hI0] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · intro t ht
    have h1 : 0 < I.symm (H y₀ - t) := by
      have := I.symm.strictMono (show (0 : ℝ) < H y₀ - t by linarith [ht.2])
      rwa [hI0] at this
    have h2 : I.symm (H y₀ - t) < M := by
      have := I.symm.strictMono (show H y₀ - t < H M by linarith [ht.1])
      rwa [hI'] at this
    have h3 := (hId (H y₀ - t)).comp t ((hasDerivAt_id t).const_sub (H y₀))
    refine h3.congr_deriv ?_
    simp only [F, abs_of_pos h1, min_eq_left h2.le]; ring

/-- Bootstrap: a positive solution of `ε' = r (E - ε) ε^{1/4}` is smooth. -/
theorem smooth_of_ode {ε : ℝ → ℝ} {r E a T : ℝ} (h0 : ∀ t ∈ Ioo a T, 0 < ε t)
    (h : ∀ t ∈ Ioo a T, HasDerivAt ε (r * (E - ε t) * ε t ^ (1 / 4 : ℝ)) t) :
    ContDiffOn ℝ ∞ ε (Ioo a T) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.2 fun t ht => (h t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (h t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun t ht => (h t ht).deriv
    exact (contDiffOn_const.mul (contDiffOn_const.sub ih)).mul
      (ih.rpow_const_of_ne fun t ht => (h0 t ht).ne')

/-- **Breakdown in finite time.** For every initial energy density `ε₀ > 0` and every negative energy `E` there
is a smooth uniform solution whose energy density tends to `0` at a finite time `T`, while its second derivative
tends to `+∞`. -/
theorem exists_breakdown {e η₀ : ℝ} (he : 0 < e) (hη : 0 < η₀) {ε₀ E : ℝ} (h0 : 0 < ε₀) (hE : E < 0) :
    ∃ a < 0, ∃ T > 0, ∃ ε : ℝ → ℝ, IsSolution (sharpFluid e η₀) a T ε ∧ ContDiffOn ℝ ∞ ε (Ioo a T) ∧
      ε 0 = ε₀ ∧ (∀ t ∈ Ioo a T, energy (sharpFluid e η₀) ε t = E) ∧
      Tendsto ε (𝓝[<] T) (𝓝 0) ∧ Tendsto (deriv (deriv ε)) (𝓝[<] T) atTop := by
  obtain ⟨a, ha, T, hT, y, hy0, hypos, hylim, hyd⟩ := exists_hitting (k := e / (4 * η₀)) (c := -E)
    (y₀ := ε₀ ^ (3 / 4 : ℝ)) (by positivity) (by linarith) (Real.rpow_pos_of_pos h0 _)
  set r := e / (3 * η₀) with hr
  have hr0 : 0 < r := by positivity
  let ε : ℝ → ℝ := fun t => y t ^ (4 / 3 : ℝ)
  have hpos : ∀ t ∈ Ioo a T, 0 < ε t := fun t ht => Real.rpow_pos_of_pos (hypos t ht) _
  have hode : ∀ t ∈ Ioo a T, HasDerivAt ε (r * (E - ε t) * ε t ^ (1 / 4 : ℝ)) t := by
    intro t ht
    refine ((hyd t ht).rpow_const (p := (4 / 3 : ℝ)) (Or.inl (hypos t ht).ne')).congr_deriv ?_
    have h1 : ε t ^ (1 / 4 : ℝ) = y t ^ (4 / 3 - 1 : ℝ) := by
      simp only [ε]; rw [← Real.rpow_mul (hypos t ht).le]; norm_num
    rw [h1, hr]; simp only [ε]; field_simp; ring
  have hsm := smooth_of_ode hpos hode
  have hen : ∀ t ∈ Ioo a T, energy (sharpFluid e η₀) ε t = E := fun t ht =>
    (energy_iff he hη (hpos t ht) (hode t ht)).2 rfl
  have hlim : Tendsto ε (𝓝[<] T) (𝓝 0) := by
    have := hylim.rpow_const (p := (4 / 3 : ℝ)) (Or.inr (by norm_num))
    simpa using this
  have hnear : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT (ha.trans hT)
  refine ⟨a, ha, T, hT, ε, ⟨by exact_mod_cast contDiffOn_infty.1 hsm 2, hpos, ?_⟩, hsm, ?_, hen, hlim, ?_⟩
  · intro n p hp
    have h1 : HasDerivAt (energy (sharpFluid e η₀) ε) 0 (p 0) := by
      refine (hasDerivAt_const (p 0) E).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht using hen t ht
    rw [uniform_divStress _ p (by filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht using
      (hode t ht).differentiableAt) h1]
    simp
  · simp only [ε, hy0]; rw [← Real.rpow_mul h0.le]; norm_num
  · have h2 : ∀ t ∈ Ioo a T, r ^ 2 * E ^ 2 / 4 * ε t ^ (-(1 / 2) : ℝ) ≤ deriv (deriv ε) t := by
      intro t ht
      have hp := hpos t ht
      have h3 : deriv ε =ᶠ[𝓝 t] fun s => r * (E - ε s) * ε s ^ (1 / 4 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hode s hs).deriv
      have h4 := (((hode t ht).const_sub E).const_mul r).mul
        ((hode t ht).rpow_const (p := (1 / 4 : ℝ)) (Or.inl hp.ne'))
      refine le_of_le_of_eq ?_ (h3.deriv_eq.trans h4.deriv).symm
      have e1 : ε t ^ (1 / 4 : ℝ) * ε t ^ (1 / 4 : ℝ) = ε t ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hp]; norm_num
      have e2 : ε t ^ (1 / 4 : ℝ) * ε t ^ (1 / 4 - 1 : ℝ) = ε t ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_add hp]; norm_num
      have p1 : 0 < ε t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp _
      have p2 : 0 < ε t ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hp _
      have key : r * -(r * (E - ε t) * ε t ^ (1 / 4 : ℝ)) * ε t ^ (1 / 4 : ℝ)
          + r * (E - ε t) * (r * (E - ε t) * ε t ^ (1 / 4 : ℝ) * (1 / 4) * ε t ^ (1 / 4 - 1 : ℝ))
          = r ^ 2 * (ε t - E) * ε t ^ (1 / 2 : ℝ) + r ^ 2 * (ε t - E) ^ 2 / 4 * ε t ^ (-(1 / 2) : ℝ) := by
        rw [← e1, ← e2]; ring
      rw [key]
      have h5 : 0 ≤ r ^ 2 * (ε t - E) * ε t ^ (1 / 2 : ℝ) := by
        have : 0 < ε t - E := by linarith
        positivity
      have h6 : E ^ 2 ≤ (ε t - E) ^ 2 := by nlinarith
      have h7 : r ^ 2 * E ^ 2 / 4 * ε t ^ (-(1 / 2) : ℝ)
          ≤ r ^ 2 * (ε t - E) ^ 2 / 4 * ε t ^ (-(1 / 2) : ℝ) := by gcongr
      linarith
    refine tendsto_atTop_mono' _ (by filter_upwards [hnear] with t ht using h2 t ht) ?_
    refine Tendsto.const_mul_atTop (by have := hE.ne; positivity) ?_
    refine (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).comp ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hlim, by filter_upwards [hnear] with t ht using hpos t ht⟩

end BDNK.Uniform
