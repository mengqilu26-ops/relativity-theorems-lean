import StaticUniqueness.Defs

/-!
# A small calculus for functions with symbol-type decay at infinity in `ℝ³`

`DecayD n f` says that `f` is smooth near infinity and `f = O(rⁿ)`, `∂f = O(rⁿ⁻¹)`,
`∂∂f = O(rⁿ⁻²)`, for an integer `n`.
-/

open Set Filter Asymptotics
open scoped ContDiff Topology

noncomputable section

namespace StaticUniqueness

/-- neighbourhoods of infinity -/
abbrev decayL : Filter E3 := Bornology.cobounded E3

theorem decay_eventually_iff {P : E3 → Prop} :
    (∀ᶠ x in decayL, P x) ↔ ∃ R : ℝ, ∀ x, R < ‖x‖ → P x := by
  rw [decayL, ← comap_norm_atTop, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨R, hR⟩
    exact ⟨R, fun x hx => hR _ hx.le x rfl⟩
  · rintro ⟨R, hR⟩
    exact ⟨R + 1, fun b hb x hx => hR x (by linarith)⟩

theorem decay_eventually_nhds {P : E3 → Prop} (h : ∀ᶠ x in decayL, P x) :
    ∀ᶠ x in decayL, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨R, hR⟩ := decay_eventually_iff.1 h
  refine decay_eventually_iff.2 ⟨R, fun x hx => ?_⟩
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact hR y hy

theorem decay_eventually_gt (r : ℝ) : ∀ᶠ x : E3 in decayL, r < ‖x‖ :=
  decay_eventually_iff.2 ⟨r, fun _ h => h⟩

theorem decay_eventually_ne : ∀ᶠ x : E3 in decayL, ‖x‖ ≠ 0 :=
  (decay_eventually_gt 0).mono fun _ h => h.ne'

/-! ### Powers of `r` -/

theorem decay_pow_mul {f g : E3 → ℝ} {a b : ℤ} (hf : f =O[decayL] fun x => ‖x‖ ^ a)
    (hg : g =O[decayL] fun x => ‖x‖ ^ b) :
    (fun x => f x * g x) =O[decayL] fun x => ‖x‖ ^ (a + b) := by
  refine (hf.mul hg).congr' EventuallyEq.rfl ?_
  filter_upwards [decay_eventually_ne] with x hx
  rw [zpow_add₀ hx]

theorem decay_pow_mono {f : E3 → ℝ} {a b : ℤ} (hf : f =O[decayL] fun x => ‖x‖ ^ a)
    (hab : a ≤ b) : f =O[decayL] fun x => ‖x‖ ^ b := by
  refine hf.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [decay_eventually_gt 1] with x hx
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact zpow_le_zpow_right₀ hx.le hab

theorem decay_coord (i : Fin 3) : (fun x : E3 => x i) =O[decayL] fun x => ‖x‖ ^ (1 : ℤ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
  rw [one_mul, zpow_one, norm_norm]
  exact EuclideanSpace.norm_eq x ▸ PiLp.norm_apply_le x i

theorem decay_const (c : ℝ) : (fun _ : E3 => c) =O[decayL] fun x => ‖x‖ ^ (0 : ℤ) := by
  simpa using isBigO_const_const c (one_ne_zero (α := ℝ)) decayL

/-! ### Partial derivatives -/

theorem decay_pd_eq {f : E3 → ℝ} {f' : E3 →L[ℝ] ℝ} {x : E3} (h : HasFDerivAt f f' x)
    (i : Fin 3) : pd univ i f x = f' (bv i) := by
  rw [pd, fderivWithin_univ, h.fderiv]

theorem decay_pd_congr {f g : E3 → ℝ} {x : E3} (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    pd univ i f x = pd univ i g x := by
  rw [pd, pd, fderivWithin_univ, fderivWithin_univ, h.fderiv_eq]

theorem decay_pd_add {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y + g y) x = pd univ i f x + pd univ i g x := by
  rw [decay_pd_eq (hf.hasFDerivAt.fun_add hg.hasFDerivAt), decay_pd_eq hf.hasFDerivAt,
    decay_pd_eq hg.hasFDerivAt]
  rfl

theorem decay_pd_mul {f g : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    pd univ i (fun y => f y * g y) x = pd univ i f x * g x + f x * pd univ i g x := by
  rw [decay_pd_eq (hf.hasFDerivAt.fun_mul hg.hasFDerivAt), decay_pd_eq hf.hasFDerivAt,
    decay_pd_eq hg.hasFDerivAt]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem decay_pd_const (c : ℝ) (i : Fin 3) (x : E3) : pd univ i (fun _ => c) x = 0 := by
  rw [decay_pd_eq (hasFDerivAt_const c x)]; rfl

theorem decay_pd_contDiffAt {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) (i : Fin 3) :
    ContDiffAt ℝ ∞ (pd univ i f) x := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y (bv i)) x := h.clm_apply contDiffAt_const
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  rw [pd, fderivWithin_univ]

theorem decay_differentiableAt {f : E3 → ℝ} {x : E3} (hf : ContDiffAt ℝ ∞ f x) :
    DifferentiableAt ℝ f x := hf.differentiableAt (by simp)

theorem decay_pd_coord (i j : Fin 3) (x : E3) :
    pd univ i (fun y : E3 => y j) x = if j = i then 1 else 0 := by
  have h : HasFDerivAt (fun y : E3 => y j) (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
  rw [decay_pd_eq h]
  change (bv i) j = _
  simp

theorem decay_pd_norm {x : E3} (hx : ‖x‖ ≠ 0) (i : Fin 3) :
    pd univ i (fun y : E3 => ‖y‖) x = x i * ‖x‖⁻¹ := by
  have hd : HasFDerivAt (fun y : E3 => ‖y‖) (fderiv ℝ (fun y : E3 => ‖y‖) x) x :=
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.1 hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := (hd.fun_mul hd).unique
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => (sq ‖y‖).symm))
  have h3 := congrArg (fun L : E3 →L[ℝ] ℝ => L (bv i)) h2
  rw [decay_pd_eq hd]
  have h4 : inner ℝ x (bv i) = x i := by
    rw [bv, EuclideanSpace.inner_single_right]; simp
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, h4] at h3
  push_cast at h3
  field_simp
  linarith

theorem decay_contDiffAt_zpow {x : E3} (hx : ‖x‖ ≠ 0) (n : ℤ) :
    ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖ ^ n) x := by
  have h := contDiffAt_norm ℝ (n := ∞) (norm_ne_zero_iff.1 hx)
  obtain n | n := n
  · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using h.pow n
  · simp only [zpow_negSucc]
    exact (h.pow (n + 1)).inv (pow_ne_zero _ hx)

theorem decay_pd_zpow {x : E3} (hx : ‖x‖ ≠ 0) (n : ℤ) (i : Fin 3) :
    pd univ i (fun y : E3 => ‖y‖ ^ n) x = n * ‖x‖ ^ (n - 2) * x i := by
  have hd : HasFDerivAt (fun y : E3 => ‖y‖) (fderiv ℝ (fun y : E3 => ‖y‖) x) x :=
    ((contDiffAt_norm ℝ (norm_ne_zero_iff.1 hx)).differentiableAt one_ne_zero).hasFDerivAt
  have h := (hasDerivAt_zpow n ‖x‖ (Or.inl hx)).comp_hasFDerivAt x hd
  have h' := decay_pd_eq h i
  have h1 := decay_pd_norm hx i
  rw [decay_pd_eq hd] at h1
  rw [show (fun y : E3 => ‖y‖ ^ n) = ((fun x => x ^ n) ∘ fun y : E3 => ‖y‖) from rfl, h',
    smul_apply, h1, smul_eq_mul, show n - 1 = (n - 2) + 1 by ring,
    zpow_add_one₀ hx]
  field_simp

/-! ### The class `DecayD n` -/

/-- `f` is smooth near infinity and `f = O(rⁿ)`, `∂f = O(rⁿ⁻¹)`, `∂∂f = O(rⁿ⁻²)`. -/
structure DecayD (n : ℤ) (f : E3 → ℝ) : Prop where
  smooth : ∀ᶠ x in decayL, ContDiffAt ℝ ∞ f x
  zero : f =O[decayL] fun x => ‖x‖ ^ n
  one : ∀ i, pd univ i f =O[decayL] fun x => ‖x‖ ^ (n - 1)
  two : ∀ i j, pd univ i (pd univ j f) =O[decayL] fun x => ‖x‖ ^ (n - 2)

theorem decay_isBigO_of_bound {f : E3 → ℝ} {C R : ℝ} {a : ℕ} {n : ℤ} (hn : n = -(a : ℤ))
    (h : ∀ x, R < ‖x‖ → |f x| ≤ C / ‖x‖ ^ a) : f =O[decayL] fun x => ‖x‖ ^ n := by
  refine IsBigO.of_bound C (decay_eventually_iff.2 ⟨R, fun x hx => ?_⟩)
  have h1 := h x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hn, zpow_neg, zpow_natCast]
  rwa [div_eq_mul_inv] at h1

theorem decay_bound_of_isBigO {f : E3 → ℝ} {a : ℕ} {n : ℤ} (hn : n = -(a : ℤ))
    (h : f =O[decayL] fun x => ‖x‖ ^ n) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in decayL, |f x| ≤ C / ‖x‖ ^ a := by
  obtain ⟨C, hC, h⟩ := h.exists_nonneg
  refine ⟨C, hC, h.bound.mono fun x hx => ?_⟩
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hn, zpow_neg, zpow_natCast,
    ← div_eq_mul_inv] at hx

/-- finitely many `O` bounds have a common constant -/
theorem decay_bound_finite {ι : Type*} [Fintype ι] {f : ι → E3 → ℝ} {a : ℕ} {n : ℤ}
    (hn : n = -(a : ℤ)) (h : ∀ i, f i =O[decayL] fun x => ‖x‖ ^ n) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in decayL, ∀ i, |f i x| ≤ C / ‖x‖ ^ a := by
  choose C hC hb using fun i => decay_bound_of_isBigO hn (h i)
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, ?_⟩
  filter_upwards [eventually_all.2 hb] with x hx i
  refine (hx i).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i)

theorem decay_of_decayO2 {a : ℕ} {f : E3 → ℝ} (n : ℤ) (hn : n = -(a : ℤ)) (h : DecayO2 a f)
    (hs : ∀ᶠ x in decayL, ContDiffAt ℝ ∞ f x) : DecayD n f := by
  obtain ⟨C, R, h⟩ := h
  exact ⟨hs, decay_isBigO_of_bound hn fun x hx => (h x hx).1,
    fun i => decay_isBigO_of_bound (a := a + 1) (by push_cast; omega) fun x hx => (h x hx).2.1 i,
    fun i j => decay_isBigO_of_bound (a := a + 2) (by push_cast; omega)
      fun x hx => (h x hx).2.2 i j⟩

theorem DecayD.decayO2 {a : ℕ} {f : E3 → ℝ} {n : ℤ} (h : DecayD n f) (hn : n = -(a : ℤ)) :
    DecayO2 a f := by
  obtain ⟨C0, hC0, h0⟩ := decay_bound_of_isBigO hn h.zero
  obtain ⟨C1, hC1, h1⟩ := decay_bound_finite (a := a + 1) (n := n - 1) (by push_cast; omega) h.one
  obtain ⟨C2, hC2, h2⟩ := decay_bound_finite (ι := Fin 3 × Fin 3) (a := a + 2) (n := n - 2)
    (by push_cast; omega) fun p => h.two p.1 p.2
  obtain ⟨R, hR⟩ := decay_eventually_iff.1 (h0.and (h1.and h2))
  refine ⟨C0 + C1 + C2, R, fun x hx => ⟨?_, fun i => ?_, fun i j => ?_⟩⟩
  · refine (hR x hx).1.trans ?_
    gcongr; linarith
  · refine ((hR x hx).2.1 i).trans ?_
    gcongr; linarith
  · refine ((hR x hx).2.2 (i, j)).trans ?_
    gcongr; linarith

namespace DecayD

variable {f g : E3 → ℝ} {a b : ℤ}

theorem congr (h : DecayD a f) (hfg : ∀ᶠ x in decayL, f x = g x) : DecayD a g := by
  have h1 := decay_eventually_nhds hfg
  have h2 := decay_eventually_nhds h1
  have e1 : ∀ i, ∀ᶠ x in decayL, pd univ i f x = pd univ i g x := fun i =>
    h1.mono fun x hx => decay_pd_congr hx i
  refine ⟨?_, h.zero.congr' hfg EventuallyEq.rfl, fun i => (h.one i).congr' (e1 i) EventuallyEq.rfl,
    fun i j => (h.two i j).congr' ?_ EventuallyEq.rfl⟩
  · filter_upwards [h.smooth, h1] with x hx hx'
    exact hx.congr_of_eventuallyEq (hx'.mono fun y hy => hy.symm)
  · filter_upwards [h2] with x hx
    exact decay_pd_congr (hx.mono fun y hy => decay_pd_congr hy j) i

theorem mono (h : DecayD a f) (hab : a ≤ b) : DecayD b f :=
  ⟨h.smooth, decay_pow_mono h.zero hab, fun i => decay_pow_mono (h.one i) (by omega),
    fun i j => decay_pow_mono (h.two i j) (by omega)⟩

theorem const (c : ℝ) : DecayD 0 (fun _ => c) := by
  have h1 : ∀ i, pd univ i (fun _ => c) = fun _ => 0 := fun i => funext (decay_pd_const c i)
  refine ⟨Eventually.of_forall fun x => contDiffAt_const, decay_const c, fun i => ?_,
    fun i j => ?_⟩
  · rw [h1]; exact isBigO_zero _ _
  · rw [h1, funext (decay_pd_const 0 i)]; exact isBigO_zero _ _

theorem add (hf : DecayD a f) (hg : DecayD a g) : DecayD a (fun x => f x + g x) := by
  have h1 : ∀ i, ∀ᶠ x in decayL,
      pd univ i (fun y => f y + g y) x = pd univ i f x + pd univ i g x := fun i => by
    filter_upwards [hf.smooth, hg.smooth] with x hx hx'
    exact decay_pd_add (decay_differentiableAt hx) (decay_differentiableAt hx') i
  refine ⟨?_, hf.zero.add hg.zero, fun i => ?_, fun i j => ?_⟩
  · filter_upwards [hf.smooth, hg.smooth] with x hx hx'
    exact hx.add hx'
  · exact ((hf.one i).add (hg.one i)).congr' ((h1 i).mono fun x hx => hx.symm) EventuallyEq.rfl
  · refine ((hf.two i j).add (hg.two i j)).congr' ?_ EventuallyEq.rfl
    filter_upwards [decay_eventually_nhds (h1 j), hf.smooth, hg.smooth] with x h hx hx'
    rw [decay_pd_congr h i, decay_pd_add (decay_differentiableAt (decay_pd_contDiffAt hx j))
      (decay_differentiableAt (decay_pd_contDiffAt hx' j)) i]

theorem mul (hf : DecayD a f) (hg : DecayD b g) : DecayD (a + b) (fun x => f x * g x) := by
  have h1 : ∀ i, ∀ᶠ x in decayL,
      pd univ i (fun y => f y * g y) x = pd univ i f x * g x + f x * pd univ i g x := fun i => by
    filter_upwards [hf.smooth, hg.smooth] with x hx hx'
    exact decay_pd_mul (decay_differentiableAt hx) (decay_differentiableAt hx') i
  refine ⟨?_, decay_pow_mul hf.zero hg.zero, fun i => ?_, fun i j => ?_⟩
  · filter_upwards [hf.smooth, hg.smooth] with x hx hx'
    exact hx.mul hx'
  · refine IsBigO.congr' (f₁ := fun x => pd univ i f x * g x + f x * pd univ i g x) ?_
      ((h1 i).mono fun x hx => hx.symm) EventuallyEq.rfl
    exact (decay_pow_mono (decay_pow_mul (hf.one i) hg.zero) (by omega)).add
      (decay_pow_mono (decay_pow_mul hf.zero (hg.one i)) (by omega))
  · refine IsBigO.congr' (f₁ := fun x => (pd univ i (pd univ j f) x * g x
      + pd univ j f x * pd univ i g x) + (pd univ i f x * pd univ j g x
      + f x * pd univ i (pd univ j g) x)) ?_ ?_ EventuallyEq.rfl
    · exact ((decay_pow_mono (decay_pow_mul (hf.two i j) hg.zero) (by omega)).add
        (decay_pow_mono (decay_pow_mul (hf.one j) (hg.one i)) (by omega))).add
        ((decay_pow_mono (decay_pow_mul (hf.one i) (hg.one j)) (by omega)).add
        (decay_pow_mono (decay_pow_mul hf.zero (hg.two i j)) (by omega)))
    · filter_upwards [decay_eventually_nhds (h1 j), hf.smooth, hg.smooth] with x h hx hx'
      have dx := decay_differentiableAt hx
      have dx' := decay_differentiableAt hx'
      have ddx := decay_differentiableAt (decay_pd_contDiffAt hx j)
      have ddx' := decay_differentiableAt (decay_pd_contDiffAt hx' j)
      rw [decay_pd_congr h i, decay_pd_add (ddx.fun_mul dx') (dx.fun_mul ddx') i, decay_pd_mul ddx dx' i,
        decay_pd_mul dx ddx' i]

theorem const_mul (c : ℝ) (hf : DecayD a f) : DecayD a (fun x => c * f x) := by
  simpa using (const c).mul hf

theorem sub (hf : DecayD a f) (hg : DecayD a g) : DecayD a (fun x => f x - g x) :=
  (hf.add (hg.const_mul (-1))).congr (Eventually.of_forall fun x => by ring)

theorem zpow_norm (n : ℤ) : DecayD n (fun x => ‖x‖ ^ n) := by
  have h1 : ∀ (n : ℤ) (i : Fin 3), ∀ᶠ x in decayL,
      pd univ i (fun y : E3 => ‖y‖ ^ n) x = n * ‖x‖ ^ (n - 2) * x i := fun n i =>
    decay_eventually_ne.mono fun x hx => decay_pd_zpow hx n i
  have hself : ∀ (c : ℝ) (n : ℤ), (fun x : E3 => c * ‖x‖ ^ n) =O[decayL] fun x => ‖x‖ ^ n :=
    fun c n => (isBigO_refl _ _).const_mul_left c
  refine ⟨decay_eventually_ne.mono fun x hx => decay_contDiffAt_zpow hx n, isBigO_refl _ _,
    fun i => ?_, fun i j => ?_⟩
  · refine IsBigO.congr' ?_ ((h1 n i).mono fun x hx => hx.symm) EventuallyEq.rfl
    exact decay_pow_mono (decay_pow_mul (hself n (n - 2)) (decay_coord i)) (by omega)
  · refine IsBigO.congr' (f₁ := fun x => n * (((n - 2 : ℤ) * ‖x‖ ^ (n - 2 - 2) * x i) * x j)
      + (n * if j = i then 1 else 0) * ‖x‖ ^ (n - 2)) ?_ ?_ EventuallyEq.rfl
    · refine (IsBigO.const_mul_left ?_ _).add (hself _ _)
      exact decay_pow_mono (decay_pow_mul (decay_pow_mul (hself _ (n - 2 - 2)) (decay_coord i))
        (decay_coord j)) (by omega)
    · filter_upwards [decay_eventually_nhds (h1 n j), h1 (n - 2) i, decay_eventually_ne]
        with x h h' hx
      have d1 : DifferentiableAt ℝ (fun y : E3 => ‖y‖ ^ (n - 2)) x :=
        decay_differentiableAt (decay_contDiffAt_zpow hx (n - 2))
      have d2 : DifferentiableAt ℝ (fun y : E3 => y j) x :=
        (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).differentiableAt
      rw [decay_pd_congr h i, decay_pd_mul (d1.const_mul _) d2 i,
        decay_pd_mul (differentiableAt_const _) d1 i, h', decay_pd_const, decay_pd_coord]
      ring

theorem norm : DecayD 1 (fun x => ‖x‖) := by simpa using zpow_norm 1

theorem inv_norm : DecayD (-1) (fun x => ‖x‖⁻¹) := by simpa using zpow_norm (-1)

/-- if `w - c = O₂(1/r)` then `w⁴ - c⁴ = O₂(1/r)` -/
theorem pow_four {w : E3 → ℝ} {c : ℝ} (h : DecayD (-1) (fun x => w x - c)) :
    DecayD (-1) (fun x => w x ^ 4 - c ^ 4) := by
  have h0 : DecayD 0 (fun x => w x - c) := h.mono (by omega)
  have hw : DecayD 0 w := (h0.add (const c)).congr (Eventually.of_forall fun x => by ring)
  have h2 : DecayD 0 (fun x => w x * w x) := by simpa using hw.mul hw
  have h3 : DecayD 0 (fun x => (w x + c) * (w x * w x + c * c)) := by
    simpa using (hw.add (const c)).mul (h2.add (const (c * c)))
  have h4 := h.mul h3
  exact h4.congr (Eventually.of_forall fun x => by ring)

/-- if `w - c = O₂(1/r)` and `h - d = O₂(1/r)` then `w⁴ h - c⁴ d = O₂(1/r)` -/
theorem pow_four_mul {w h : E3 → ℝ} {c d : ℝ} (hw : DecayD (-1) (fun x => w x - c))
    (hh : DecayD (-1) (fun x => h x - d)) :
    DecayD (-1) (fun x => w x ^ 4 * h x - c ^ 4 * d) := by
  have h1 := pow_four hw
  have h2 : DecayD (-1) (fun x => (w x ^ 4 - c ^ 4) * (h x - d)) := (h1.mul hh).mono (by omega)
  exact ((h2.add (h1.const_mul d)).add (hh.const_mul (c ^ 4))).congr
    (Eventually.of_forall fun x => by ring)

end DecayD

end StaticUniqueness
