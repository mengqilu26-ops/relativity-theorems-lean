import LP.GlobalODE
/-!
# Continuing the sonic family to the whole subsonic interval `(0,1]` with a truncated vector field
-/
open Set Filter Topology
open scoped NNReal
namespace LarsonPenston


private theorem leftFlow_aux_s {r : ℝ} {M P : ℝ → ℝ → ℝ} (h : SonicFamily r M P) :
    ∃ s ∈ Ioo 0 r, ∀ lam ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc (1 - s) 1,
      1/2 < M lam q ∧ M lam q < 2 ∧ P lam q ≤ 1 := by
  have hr := h.r_pos
  have hsub : Icc (2:ℝ) 3 ×ˢ Icc (1 - r/2) 1 ⊆ Icc 2 3 ×ˢ Ioo (1 - r) (1 + r) :=
    prod_mono le_rfl fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hU : UniformContinuousOn (Function.uncurry M) (Icc (2:ℝ) 3 ×ˢ Icc (1 - r/2) 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (h.contM.mono hsub)
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hU (1/2 - 1/8) (by norm_num)
  have hs0 : 0 < min (δ/2) (r/2) := by positivity
  refine ⟨min (δ/2) (r/2), ⟨hs0, (min_le_right _ _).trans_lt (by linarith)⟩, ?_⟩
  set s := min (δ/2) (r/2)
  have hsδ : s ≤ δ/2 := min_le_left _ _
  have hsr : s ≤ r/2 := min_le_right _ _
  have hM : ∀ lam ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc (1 - s) 1, 5/8 < M lam q ∧ M lam q < 2 := by
    intro lam hl q hq
    have := hd (lam, q) ⟨hl, by linarith [hq.1], hq.2⟩ (lam, 1) ⟨hl, by linarith, le_rfl⟩ (by
      rw [Prod.dist_eq]
      simp only [dist_self, Real.dist_eq]
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hq.2])]
      exact max_lt hδ (by linarith [hq.1]))
    simp only [Function.uncurry, Real.dist_eq, h.M_one lam hl] at this
    have := abs_lt.mp this
    constructor <;> linarith [this.1, this.2]
  intro lam hl q hq
  refine ⟨by linarith [(hM lam hl q hq).1], (hM lam hl q hq).2, ?_⟩
  have hmono : MonotoneOn (P lam) (Icc (1 - s) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (h.anP lam hl x ⟨by linarith [hx.1], by linarith [hx.2]⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (h.anP lam hl x ⟨by linarith [hx.1], by linarith [hx.2]⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Ioo (1 - r) (1 + r) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [(h.sol lam hl x hx' hx.2.ne).hP.deriv]
      have h1 := h.posP lam hl x hx'
      have h2 := (hM lam hl x (Ioo_subset_Icc_self hx)).1
      have h3 : 0 < x := by linarith [hx.1, h.r_le]
      have h4 : 0 ≤ lam * M lam x - 1 := by nlinarith [hl.1]
      unfold fP
      positivity
  have := hmono hq (right_mem_Icc.mpr (by linarith)) hq.2
  rwa [h.P_one lam hl] at this

private theorem leftFlow_aux_c {r s : ℝ} {M P : ℝ → ℝ → ℝ} (h : SonicFamily r M P)
    (hs : s ∈ Ioo 0 r) (hM : ∀ lam ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc (1 - s) 1, 1/2 < M lam q) :
    ∃ c ∈ Ioo (1/2 : ℝ) 1, 1 - s < c ^ 2 ∧
      ∀ lam ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc (1 - s) 1, c < M lam q := by
  obtain ⟨hs0, hsr⟩ := hs
  have hr2 := h.r_le
  have hsub : Icc (2:ℝ) 3 ×ˢ Icc (1 - s) 1 ⊆ Icc 2 3 ×ˢ Ioo (1 - r) (1 + r) :=
    prod_mono le_rfl fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hK : IsCompact (Icc (2:ℝ) 3 ×ˢ Icc (1 - s) 1) := isCompact_Icc.prod isCompact_Icc
  have hmem : ((2:ℝ), (1:ℝ)) ∈ Icc (2:ℝ) 3 ×ˢ Icc (1 - s) 1 :=
    ⟨⟨le_rfl, by norm_num⟩, by linarith, le_rfl⟩
  obtain ⟨⟨l, q⟩, ⟨hl, hq⟩, hmin⟩ := hK.exists_isMinOn ⟨_, hmem⟩ (h.contM.mono hsub)
  have hmin' : ∀ lam ∈ Icc (2:ℝ) 3, ∀ x ∈ Icc (1 - s) 1, M l q ≤ M lam x :=
    fun lam hlam x hx => hmin (show (lam, x) ∈ _ from ⟨hlam, hx⟩)
  simp only at hl hq
  have h1 : M l q ≤ 1 := by
    have := hmin' 2 hmem.1 1 hmem.2
    rwa [h.M_one 2 hmem.1] at this
  have h2 : 1 - s < M l q ^ 2 := by
    rcases hq.2.lt_or_eq with hlt | heq
    · exact hq.1.trans_lt (h.left l hl q ⟨by linarith [hq.1], hlt⟩)
    · rw [heq, h.M_one l hl]; linarith
  have h3 : √(1 - s) < M l q := by
    rw [Real.sqrt_lt' (by linarith [hM l hl q hq])]; exact h2
  have h4 : 1/2 < √(1 - s) := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have h5 : √(1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  refine ⟨(√(1 - s) + M l q)/2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have : √(1 - s) < (√(1 - s) + M l q)/2 := by linarith
    calc 1 - s = √(1 - s) ^ 2 := h5.symm
      _ < _ := by gcongr
  · intro lam hlam x hx
    linarith [hmin' lam hlam x hx]


/-- the vector field in `τ = -log q`, as a function of `(q, M, P, lam)` -/
private noncomputable def leftFlow_aux_G (z : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(1/2) * (z.2.1 * (1 - z.2.2.2 * z.2.1) +
      2 * z.2.1 ^ 3 * (1 - z.2.2.1) / (z.2.1 ^ 2 - z.1)),
    -(1/2) * (z.2.2.1 * (z.2.2.2 * z.2.1 - 1)), 0)

private def leftFlow_aux_box (q₀ c : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  Icc 0 q₀ ×ˢ Icc c 2 ×ˢ Icc 0 1 ×ˢ Icc 2 3

private def leftFlow_aux_clamp (a b x : ℝ) : ℝ := max a (min b x)

private theorem leftFlow_aux_clamp_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    leftFlow_aux_clamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private theorem leftFlow_aux_clamp_eq {a b x : ℝ} (h : x ∈ Icc a b) :
    leftFlow_aux_clamp a b x = x := by
  unfold leftFlow_aux_clamp
  rw [min_eq_right h.2, max_eq_right h.1]

private theorem leftFlow_aux_clamp_lip (a b : ℝ) : LipschitzWith 1 (leftFlow_aux_clamp a b) :=
  (LipschitzWith.id.const_min b).const_max a

private theorem leftFlow_aux_G_lip {q₀ c : ℝ} (hc : 0 < c) (hq : q₀ < c ^ 2) :
    ∃ K : ℝ≥0, LipschitzOnWith K leftFlow_aux_G (leftFlow_aux_box q₀ c) := by
  have hcomp : IsCompact (leftFlow_aux_box q₀ c) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hconv : Convex ℝ (leftFlow_aux_box q₀ c) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
  apply ContDiffOn.locallyLipschitzOn hconv
  have hne : ∀ z ∈ leftFlow_aux_box q₀ c, z.2.1 ^ 2 - z.1 ≠ 0 := by
    rintro ⟨q, m, p, l⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4 ⊢
    have : c ^ 2 ≤ m ^ 2 := by have := h2.1; gcongr
    linarith [h1.2]
  unfold leftFlow_aux_G
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ contDiffOn_const)
  · refine contDiffOn_const.mul (ContDiffOn.add (by fun_prop) (ContDiffOn.div ?_ ?_ hne)) <;> fun_prop
  · fun_prop

private noncomputable def leftFlow_aux_F (q₀ c τ : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  leftFlow_aux_G (min (Real.exp (-τ)) q₀, leftFlow_aux_clamp c 2 x.1,
    leftFlow_aux_clamp 0 1 x.2.1, leftFlow_aux_clamp 2 3 x.2.2)

private theorem leftFlow_aux_F_mem {q₀ c : ℝ} (hq0 : 0 ≤ q₀) (hc2 : c ≤ 2) (τ : ℝ)
    (x : ℝ × ℝ × ℝ) : (min (Real.exp (-τ)) q₀, leftFlow_aux_clamp c 2 x.1,
    leftFlow_aux_clamp 0 1 x.2.1, leftFlow_aux_clamp 2 3 x.2.2) ∈ leftFlow_aux_box q₀ c :=
  ⟨⟨le_min (Real.exp_pos _).le hq0, min_le_right _ _⟩, leftFlow_aux_clamp_mem hc2 _,
    leftFlow_aux_clamp_mem (by norm_num) _, leftFlow_aux_clamp_mem (by norm_num) _⟩

private theorem leftFlow_aux_F_props {q₀ c : ℝ} (hq0 : 0 ≤ q₀) (hc : 0 < c) (hc2 : c ≤ 2)
    (hq : q₀ < c ^ 2) :
    ∃ (K : ℝ≥0) (C : ℝ), (∀ τ, LipschitzWith K (leftFlow_aux_F q₀ c τ)) ∧
      (∀ x, Continuous fun τ => leftFlow_aux_F q₀ c τ x) ∧
      (∀ τ x, ‖leftFlow_aux_F q₀ c τ x‖ ≤ C) := by
  obtain ⟨K, hK⟩ := leftFlow_aux_G_lip hc hq
  have hcomp : IsCompact (leftFlow_aux_box q₀ c) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hK.continuousOn
  refine ⟨K, C, fun τ => ?_, fun x => ?_, fun τ x => hC _ (leftFlow_aux_F_mem hq0 hc2 τ x)⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    refine (hK.dist_le_mul _ (leftFlow_aux_F_mem hq0 hc2 τ x) _
      (leftFlow_aux_F_mem hq0 hc2 τ y)).trans ?_
    gcongr
    have h1 := (leftFlow_aux_clamp_lip c 2).dist_le_mul x.1 y.1
    have h2 := (leftFlow_aux_clamp_lip 0 1).dist_le_mul x.2.1 y.2.1
    have h3 := (leftFlow_aux_clamp_lip 2 3).dist_le_mul x.2.2 y.2.2
    simp only [NNReal.coe_one, one_mul] at h1 h2 h3
    simp only [Prod.dist_eq, dist_self]
    refine max_le (by positivity) (max_le_max h1 (max_le_max h2 h3))
  · exact hK.continuousOn.comp_continuous (by fun_prop) (fun τ => leftFlow_aux_F_mem hq0 hc2 τ x)


private theorem leftFlow_aux_flow_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (F t)) (t₀ : ℝ) (S : Set ℝ)
    (w : ℝ → ℝ → E) (hw : ∀ l ∈ S, ∀ t, HasDerivAt (w l) (F t (w l t)) t)
    (h0 : ContinuousOn (fun l => w l t₀) S) :
    ContinuousOn (Function.uncurry w) (S ×ˢ Ici t₀) := by
  rintro ⟨l₁, t₁⟩ ⟨hl₁, ht₁⟩
  simp only at hl₁ ht₁
  have hfst : Tendsto (fun x : ℝ × ℝ => x.1) (𝓝[S ×ˢ Ici t₀] (l₁, t₁)) (𝓝[S] l₁) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun x hx => hx.1⟩
  have hsnd : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝[S ×ˢ Ici t₀] (l₁, t₁)) (𝓝 t₁) :=
    (continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds
  have e1 : Tendsto (fun x : ℝ × ℝ => dist (w x.1 t₀) (w l₁ t₀) * Real.exp (K * (x.2 - t₀))
      + dist (w l₁ x.2) (w l₁ t₁)) (𝓝[S ×ˢ Ici t₀] (l₁, t₁)) (𝓝 0) := by
    have a1 : Tendsto (fun x : ℝ × ℝ => dist (w x.1 t₀) (w l₁ t₀))
        (𝓝[S ×ˢ Ici t₀] (l₁, t₁)) (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp (h0 l₁ hl₁)).comp hfst
    have a2 : Tendsto (fun x : ℝ × ℝ => Real.exp (K * (x.2 - t₀)))
        (𝓝[S ×ˢ Ici t₀] (l₁, t₁)) (𝓝 (Real.exp (K * (t₁ - t₀)))) :=
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (K * (t - t₀))).tendsto t₁).comp hsnd
    have a3 : Tendsto (fun x : ℝ × ℝ => dist (w l₁ x.2) (w l₁ t₁))
        (𝓝[S ×ˢ Ici t₀] (l₁, t₁)) (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp (hw l₁ hl₁ t₁).continuousAt.tendsto).comp hsnd
    simpa using (a1.mul a2).add a3
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ e1)
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine (dist_triangle _ (w l₁ x.2) _).trans ?_
  exact add_le_add (dist_global_solution_le F K hK t₀ (hw x.1 hx.1) (hw l₁ hl₁) x.2 hx.2) le_rfl

/-- backward uniqueness for a scalar linear inequality: a positive solution stays positive -/
private theorem leftFlow_aux_pos {f f' : ℝ → ℝ} {K a : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ K * |f t|) (ha : 0 < f a) (t : ℝ) (ht : a ≤ t) : 0 < f t := by
  by_contra hneg
  rw [not_lt] at hneg
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨b, hb1, hb2⟩ := intermediate_value_Icc' ht hcont.continuousOn
    (show (0:ℝ) ∈ Icc (f t) (f a) from ⟨hneg, ha.le⟩)
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun u => f (b - u)) (f' := fun u => -f' (b - u)) (K := K) (a := 0) (b := b - a)
    (by fun_prop)
    (fun x _ => by
      have := (hf (b - x)).scomp x ((hasDerivAt_id' x).const_sub b)
      simp only [smul_eq_mul, neg_one_mul] at this
      exact this.hasDerivWithinAt)
    (by simpa using hb2) (fun x _ => by simpa using hb (b - x)) (b - a)
    ⟨by linarith [hb1.1], le_rfl⟩
  simp only [sub_sub_cancel] at key
  exact ha.ne' key


private theorem leftFlow_aux_G_fst (q m p l : ℝ) :
    (-q⁻¹) • (leftFlow_aux_G (q, m, p, l)).1 = fM l q m p := by
  simp only [fM, leftFlow_aux_G, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

private theorem leftFlow_aux_G_snd (q m p l : ℝ) :
    (-q⁻¹) • (leftFlow_aux_G (q, m, p, l)).2.1 = fP l q m p := by
  simp only [fP, leftFlow_aux_G, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

private theorem leftFlow_aux_F_bound {q₀ c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 2) (τ : ℝ)
    (x : ℝ × ℝ × ℝ) (y : ℝ) (hy : y = x.2.1 := by rfl) :
    |(leftFlow_aux_F q₀ c τ x).2.1| ≤ 5/2 * |y| := by
  subst hy
  have hm := leftFlow_aux_clamp_mem hc2 x.1
  have hl := leftFlow_aux_clamp_mem (show (2:ℝ) ≤ 3 by norm_num) x.2.2
  have hp : |leftFlow_aux_clamp 0 1 x.2.1| ≤ |x.2.1| := by
    have h1 := leftFlow_aux_clamp_mem (show (0:ℝ) ≤ 1 by norm_num) x.2.1
    rw [abs_of_nonneg h1.1]
    exact max_le (abs_nonneg _) ((min_le_right _ _).trans (le_abs_self _))
  simp only [leftFlow_aux_F, leftFlow_aux_G]
  generalize leftFlow_aux_clamp c 2 x.1 = m at *
  generalize leftFlow_aux_clamp 2 3 x.2.2 = l at *
  generalize leftFlow_aux_clamp 0 1 x.2.1 = p at *
  have h2 : |l * m - 1| ≤ 5 := by
    have hm0 : 0 ≤ m := hc.trans hm.1
    have h3 : 0 ≤ l * m := mul_nonneg (by linarith [hl.1]) hm0
    have h4 : l * m ≤ 3 * 2 := mul_le_mul hl.2 hm.2 hm0 (by norm_num)
    rw [abs_le]; constructor <;> linarith
  calc |-(1/2) * (p * (l * m - 1))| = 1/2 * (|p| * |l * m - 1|) := by
        rw [abs_mul, abs_mul]; norm_num
    _ ≤ 1/2 * (|x.2.1| * 5) := by gcongr
    _ = _ := by ring

/-- the truncated flow in the variable `q ∈ (0,q₀]` -/
private theorem leftFlow_aux_flow {q₀ c : ℝ} (hq0 : 0 < q₀) (hc : 0 < c)
    (hc2 : c ≤ 2) (hq : q₀ < c ^ 2) (A B : ℝ → ℝ) (hA : ContinuousOn A (Icc 2 3))
    (hB : ContinuousOn B (Icc 2 3)) (hBpos : ∀ l ∈ Icc (2:ℝ) 3, 0 < B l) :
    ∃ U V : ℝ → ℝ → ℝ, ContinuousOn (Function.uncurry U) (Icc 2 3 ×ˢ Ioc 0 q₀) ∧
      ContinuousOn (Function.uncurry V) (Icc 2 3 ×ˢ Ioc 0 q₀) ∧
      (∀ l ∈ Icc (2:ℝ) 3, U l q₀ = A l ∧ V l q₀ = B l) ∧
      (∀ l ∈ Icc (2:ℝ) 3, ∀ q ∈ Ioc 0 q₀, 0 < V l q) ∧
      (∀ l ∈ Icc (2:ℝ) 3, ∀ q ∈ Ioc 0 q₀, c ≤ U l q → U l q ≤ 2 → V l q ≤ 1 →
        SolAt l (U l) (V l) q) := by
  obtain ⟨K, C, hK, hcont, hC⟩ := leftFlow_aux_F_props hq0.le hc hc2 hq
  choose w hw0 hw using fun l : ℝ => exists_global_solution (leftFlow_aux_F q₀ c) K C hK hcont hC
    (-Real.log q₀) (A l, B l, l)
  have hflow := leftFlow_aux_flow_cont (leftFlow_aux_F q₀ c) K hK (-Real.log q₀) (Icc 2 3) w
    (fun l _ => hw l) (by simp only [hw0]; exact hA.prodMk (hB.prodMk continuousOn_id))
  -- the three components
  have hw1 : ∀ l t, HasDerivAt (fun t => (w l t).1) (leftFlow_aux_F q₀ c t (w l t)).1 t :=
    fun l t => (hw l t).fst
  have hw2 : ∀ l t, HasDerivAt (fun t => (w l t).2.1) (leftFlow_aux_F q₀ c t (w l t)).2.1 t :=
    fun l t => (hw l t).snd.fst
  have hw3 : ∀ l t, (w l t).2.2 = l := by
    intro l t
    have h1 : ∀ t, HasDerivAt (fun t => (w l t).2.2) 0 t := fun t => (hw l t).snd.snd
    have := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
      t (-Real.log q₀)
    rw [this, hw0]
  have hmaps : MapsTo (fun x : ℝ × ℝ => (x.1, -Real.log x.2)) (Icc 2 3 ×ˢ Ioc 0 q₀)
      (Icc 2 3 ×ˢ Ici (-Real.log q₀)) := by
    rintro ⟨l, q⟩ ⟨hl, hq⟩
    exact ⟨hl, neg_le_neg (Real.log_le_log hq.1 hq.2)⟩
  have hlog : ContinuousOn (fun x : ℝ × ℝ => (x.1, -Real.log x.2)) (Icc (2:ℝ) 3 ×ˢ Ioc 0 q₀) :=
    continuousOn_fst.prodMk (ContinuousOn.log continuousOn_snd (fun x hx => hx.2.1.ne')).neg
  have hW := hflow.comp hlog hmaps
  have hVpos : ∀ l ∈ Icc (2:ℝ) 3, ∀ q ∈ Ioc 0 q₀, 0 < (w l (-Real.log q)).2.1 := by
    intro l hl q hq'
    refine leftFlow_aux_pos (K := 5/2) (hw2 l) (fun t => ?_) (a := -Real.log q₀)
      (by simp only [hw0]; exact hBpos l hl) _ (neg_le_neg (Real.log_le_log hq'.1 hq'.2))
    exact leftFlow_aux_F_bound hc.le hc2 _ _ _
  refine ⟨fun l q => (w l (-Real.log q)).1, fun l q => (w l (-Real.log q)).2.1,
    hW.fst, hW.snd.fst, fun l _ => ?_, hVpos, fun l hl q hq' h1 h2 h3 => ?_⟩
  · simp only [hw0, and_self]
  · have hV := hVpos l hl q hq'
    have hF : leftFlow_aux_F q₀ c (-Real.log q) (w l (-Real.log q)) =
        leftFlow_aux_G (q, (w l (-Real.log q)).1, (w l (-Real.log q)).2.1, l) := by
      unfold leftFlow_aux_F
      rw [neg_neg, Real.exp_log hq'.1, min_eq_left hq'.2, hw3 l, leftFlow_aux_clamp_eq ⟨h1, h2⟩,
        leftFlow_aux_clamp_eq ⟨hV.le, h3⟩, leftFlow_aux_clamp_eq hl]
    have hlogd : HasDerivAt (fun q => -Real.log q) (-q⁻¹) q := (Real.hasDerivAt_log hq'.1.ne').neg
    have d1 := (hw1 l (-Real.log q)).scomp q hlogd
    have d2 := (hw2 l (-Real.log q)).scomp q hlogd
    rw [hF] at d1 d2
    exact ⟨d1.congr_deriv (leftFlow_aux_G_fst _ _ _ _), d2.congr_deriv (leftFlow_aux_G_snd _ _ _ _)⟩


private theorem leftFlow_aux_glue {f g h : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (hg : HasDerivAt g d a) (h1 : ∀ x ≤ a, h x = f x) (h2 : ∀ x, a ≤ x → h x = g x) :
    HasDerivAt h d a := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact (hf.hasDerivWithinAt.congr (fun x hx => h1 x hx) (h1 a le_rfl)).union
    (hg.hasDerivWithinAt.congr (fun x hx => h2 x hx) (h2 a le_rfl))

/-- gluing two families along `q = q₀` -/
private noncomputable def leftFlow_aux_paste (q₀ : ℝ) (U M : ℝ → ℝ → ℝ) (l q : ℝ) : ℝ :=
  M l (max q q₀) + U l (min q q₀) - M l q₀

private theorem leftFlow_aux_paste_left {q₀ l q : ℝ} {U M : ℝ → ℝ → ℝ} (h : q ≤ q₀) :
    leftFlow_aux_paste q₀ U M l q = U l q := by
  unfold leftFlow_aux_paste
  rw [max_eq_right h, min_eq_left h]; ring

private theorem leftFlow_aux_paste_right {q₀ l q : ℝ} {U M : ℝ → ℝ → ℝ} (h0 : U l q₀ = M l q₀)
    (h : q₀ ≤ q) : leftFlow_aux_paste q₀ U M l q = M l q := by
  unfold leftFlow_aux_paste
  rw [max_eq_left h, min_eq_right h, h0]; ring

private theorem leftFlow_aux_paste_cont {q₀ : ℝ} (hq0 : 0 < q₀) (hq1 : q₀ ≤ 1)
    {U M : ℝ → ℝ → ℝ} (hU : ContinuousOn (Function.uncurry U) (Icc 2 3 ×ˢ Ioc 0 q₀))
    (hM : ContinuousOn (Function.uncurry M) (Icc 2 3 ×ˢ Icc q₀ 1)) :
    ContinuousOn (Function.uncurry (leftFlow_aux_paste q₀ U M)) (Icc 2 3 ×ˢ Ioc 0 1) := by
  have h1 : ContinuousOn (Function.uncurry M ∘ fun x : ℝ × ℝ => (x.1, max x.2 q₀))
      (Icc 2 3 ×ˢ Ioc 0 1) :=
    hM.comp (by fun_prop) fun x hx => ⟨hx.1, le_max_right _ _, max_le hx.2.2 hq1⟩
  have h2 : ContinuousOn (Function.uncurry U ∘ fun x : ℝ × ℝ => (x.1, min x.2 q₀))
      (Icc 2 3 ×ˢ Ioc 0 1) :=
    hU.comp (by fun_prop) fun x hx => ⟨hx.1, lt_min hx.2.1 hq0, min_le_right _ _⟩
  have h3 : ContinuousOn (Function.uncurry M ∘ fun x : ℝ × ℝ => (x.1, q₀))
      (Icc 2 3 ×ˢ Ioc 0 1) :=
    hM.comp (by fun_prop) fun x hx => ⟨hx.1, le_rfl, hq1⟩
  exact (h1.add h2).sub h3

/-- The family is extended to `(0,1]`, jointly continuous in `(lam,q)`, and solves the reduced
system at every point where its value lies in the box `[c,2] × [0,1]`. -/
theorem exists_leftFlow {r : ℝ} {M P : ℝ → ℝ → ℝ} (h : SonicFamily r M P) :
    ∃ s ∈ Ioo 0 r, ∃ c ∈ Ioo (1/2 : ℝ) 1, 1 - s < c ^ 2 ∧ ∃ m p : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry m) (Icc 2 3 ×ˢ Ioc 0 1) ∧
      ContinuousOn (Function.uncurry p) (Icc 2 3 ×ˢ Ioc 0 1) ∧
      (∀ lam ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc (1 - s) 1,
        m lam q = M lam q ∧ p lam q = P lam q ∧ c < m lam q ∧ m lam q < 2) ∧
      (∀ lam ∈ Icc (2:ℝ) 3, ∀ q ∈ Ioc (0:ℝ) 1, 0 < p lam q) ∧
      (∀ lam ∈ Icc (2:ℝ) 3, ∀ q ∈ Ioo (0:ℝ) 1, c ≤ m lam q → m lam q ≤ 2 → p lam q ≤ 1 →
        SolAt lam (m lam) (p lam) q) := by
  obtain ⟨s, hs, hsb⟩ := leftFlow_aux_s h
  obtain ⟨c, hc, hsc, hcM⟩ := leftFlow_aux_c h hs fun l hl q hq => (hsb l hl q hq).1
  have hr := h.r_le
  have hs0 := hs.1
  have hsr := hs.2
  refine ⟨s, hs, c, hc, hsc, ?_⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = 1 - s := ⟨_, rfl⟩
  rw [← hq₀] at hsc hsb hcM ⊢
  have hq0 : 0 < q₀ := by linarith
  have hq1 : q₀ < 1 := by linarith
  have hsub : Icc (2:ℝ) 3 ×ˢ Icc q₀ 1 ⊆ Icc 2 3 ×ˢ Ioo (1 - r) (1 + r) :=
    prod_mono le_rfl fun q hq => ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hsec : ContinuousOn (fun l : ℝ => (l, q₀)) (Icc (2:ℝ) 3) := by fun_prop
  have hmaps : MapsTo (fun l : ℝ => (l, q₀)) (Icc (2:ℝ) 3) (Icc 2 3 ×ˢ Icc q₀ 1) :=
    fun l hl => ⟨hl, le_rfl, hq1.le⟩
  have hcM' := h.contM.mono hsub
  have hcP' := h.contP.mono hsub
  have hpos : ∀ l ∈ Icc (2:ℝ) 3, ∀ q ∈ Icc q₀ 1, 0 < P l q := fun l hl q hq =>
    h.posP l hl q ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨U, V, hUc, hVc, h0, hVpos, hsol⟩ := leftFlow_aux_flow hq0 (by linarith [hc.1])
    (by linarith [hc.2]) hsc (fun l => M l q₀) (fun l => P l q₀) (hcM'.comp hsec hmaps)
    (hcP'.comp hsec hmaps) (fun l hl => hpos l hl q₀ ⟨le_rfl, hq1.le⟩)
  refine ⟨leftFlow_aux_paste q₀ U M, leftFlow_aux_paste q₀ V P,
    leftFlow_aux_paste_cont hq0 hq1.le hUc hcM', leftFlow_aux_paste_cont hq0 hq1.le hVc hcP',
    fun l hl q hq => ?_, fun l hl q hq => ?_, fun l hl q hq h1 h2 h3 => ?_⟩
  · rw [leftFlow_aux_paste_right (h0 l hl).1 hq.1, leftFlow_aux_paste_right (h0 l hl).2 hq.1]
    exact ⟨rfl, rfl, hcM l hl q hq, (hsb l hl q hq).2.1⟩
  · rcases le_total q q₀ with hle | hle
    · rw [leftFlow_aux_paste_left hle]; exact hVpos l hl q ⟨hq.1, hle⟩
    · rw [leftFlow_aux_paste_right (h0 l hl).2 hle]; exact hpos l hl q ⟨hle, hq.2⟩
  · have hMsol : q₀ ≤ q → SolAt l (M l) (P l) q := fun hle =>
      h.sol l hl q ⟨by linarith, by linarith [hq.2]⟩ hq.2.ne
    have hUsol : q ≤ q₀ → SolAt l (U l) (V l) q := by
      intro hle
      rw [leftFlow_aux_paste_left hle] at h1 h2 h3
      exact hsol l hl q ⟨hq.1, hle⟩ h1 h2 h3
    rcases lt_trichotomy q q₀ with hlt | heq | hgt
    · have hS := hUsol hlt.le
      have eU : leftFlow_aux_paste q₀ U M l =ᶠ[𝓝 q] U l := by
        filter_upwards [Iio_mem_nhds hlt] with x hx using leftFlow_aux_paste_left (le_of_lt hx)
      have eV : leftFlow_aux_paste q₀ V P l =ᶠ[𝓝 q] V l := by
        filter_upwards [Iio_mem_nhds hlt] with x hx using leftFlow_aux_paste_left (le_of_lt hx)
      constructor
      · rw [eU.eq_of_nhds, eV.eq_of_nhds]; exact hS.hM.congr_of_eventuallyEq eU
      · rw [eU.eq_of_nhds, eV.eq_of_nhds]; exact hS.hP.congr_of_eventuallyEq eV
    · subst heq
      have hS := hUsol le_rfl
      have hS' := hMsol le_rfl
      have e1 : ∀ x, q ≤ x → leftFlow_aux_paste q U M l x = M l x :=
        fun x hx => leftFlow_aux_paste_right (h0 l hl).1 hx
      have e2 : ∀ x, q ≤ x → leftFlow_aux_paste q V P l x = P l x :=
        fun x hx => leftFlow_aux_paste_right (h0 l hl).2 hx
      have aM := hS.hM
      have aP := hS.hP
      rw [(h0 l hl).1, (h0 l hl).2] at aM aP
      constructor
      · rw [e1 q le_rfl, e2 q le_rfl]
        exact leftFlow_aux_glue aM hS'.hM (fun x hx => leftFlow_aux_paste_left hx) e1
      · rw [e1 q le_rfl, e2 q le_rfl]
        exact leftFlow_aux_glue aP hS'.hP (fun x hx => leftFlow_aux_paste_left hx) e2
    · have hS := hMsol hgt.le
      have eU : leftFlow_aux_paste q₀ U M l =ᶠ[𝓝 q] M l := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx using
          leftFlow_aux_paste_right (h0 l hl).1 (le_of_lt hx)
      have eV : leftFlow_aux_paste q₀ V P l =ᶠ[𝓝 q] P l := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx using
          leftFlow_aux_paste_right (h0 l hl).2 (le_of_lt hx)
      constructor
      · rw [eU.eq_of_nhds, eV.eq_of_nhds]; exact hS.hM.congr_of_eventuallyEq eU
      · rw [eU.eq_of_nhds, eV.eq_of_nhds]; exact hS.hP.congr_of_eventuallyEq eV

end LarsonPenston
