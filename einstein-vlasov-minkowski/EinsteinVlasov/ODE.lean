import Mathlib

/-! # Global existence for ordinary differential equations with a priori bounds -/

open Set Filter Topology
open scoped NNReal

namespace EinsteinVlasov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness on a general interval. -/
private theorem ode_unique_aux {F : E → E} {T : ℝ} {y₁ y₂ : ℝ → E}
    (h₁ : ∀ s ∈ Icc 0 T, HasDerivWithinAt y₁ (F (y₁ s)) (Icc 0 T) s)
    (h₂ : ∀ s ∈ Icc 0 T, HasDerivWithinAt y₂ (F (y₂ s)) (Icc 0 T) s)
    (hF : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 1 F (y₁ s)) (h0 : y₁ 0 = y₂ 0) :
    Icc 0 T ⊆ {s | y₁ s = y₂ s} := by
  have c₁ : ContinuousOn y₁ (Icc 0 T) := fun s hs => (h₁ s hs).continuousWithinAt
  have c₂ : ContinuousOn y₂ (Icc 0 T) := fun s hs => (h₂ s hs).continuousWithinAt
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h0 ?_
  · have : {s | y₁ s = y₂ s} ∩ Icc 0 T = Icc 0 T ∩ (fun s => y₁ s - y₂ s) ⁻¹' {0} := by
      ext s
      simp [sub_eq_zero, and_comm]
    rw [this]
    exact (c₁.sub c₂).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  · rintro x ⟨hx, hx0, hxT⟩
    have hxI : x ∈ Icc 0 T := ⟨hx0, hxT.le⟩
    obtain ⟨K, U, hU, hL⟩ := (hF x hxI).exists_lipschitzOnWith
    have e₁ : ∀ᶠ s in 𝓝[Icc 0 T] x, y₁ s ∈ U := (c₁ x hxI) hU
    have e₂ : ∀ᶠ s in 𝓝[Icc 0 T] x, y₂ s ∈ U := by
      refine (c₂ x hxI) ?_
      have hx' : y₁ x = y₂ x := hx
      rwa [← hx']
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (e₁.and e₂)
    set b := min T (x + ε / 2) with hb
    have hxb : x < b := lt_min hxT (by linarith)
    have hbT : b ≤ T := min_le_left _ _
    have hbε : b ≤ x + ε / 2 := min_le_right _ _
    have hsub : Icc x b ⊆ Icc 0 T := Icc_subset_Icc hx0 hbT
    have hmem : ∀ s ∈ Ico x b, y₁ s ∈ U ∧ y₂ s ∈ U := by
      intro s hs
      refine hball ⟨?_, hsub (Ico_subset_Icc_self hs)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hder : ∀ y : ℝ → E, (∀ s ∈ Icc 0 T, HasDerivWithinAt y (F (y s)) (Icc 0 T) s) →
        ∀ s ∈ Ico x b, HasDerivWithinAt y (F (y s)) (Ici s) s := by
      intro y hy s hs
      refine (hy s (hsub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin ?_
      exact mem_of_superset (Icc_mem_nhdsGE (hs.2.trans_le hbT))
        (Icc_subset_Icc_left (hx0.trans hs.1))
    have key := ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => U)
      (K := K) (fun _ _ => hL) (c₁.mono hsub) (hder y₁ h₁) (fun s hs => (hmem s hs).1)
      (c₂.mono hsub) (hder y₂ h₂) (fun s hs => (hmem s hs).2) hx
    exact mem_of_superset (Icc_mem_nhdsGT hxb) (fun s hs => key hs)

/-- Uniqueness for autonomous ODEs with a vector field that is `C¹` along the solutions. -/
theorem ode_unique_Icc {F : E → E} {T : ℝ} {y₁ y₂ : ℝ → E}
    (h₁ : ∀ s ∈ Icc 0 T, HasDerivWithinAt y₁ (F (y₁ s)) (Icc 0 T) s)
    (h₂ : ∀ s ∈ Icc 0 T, HasDerivWithinAt y₂ (F (y₂ s)) (Icc 0 T) s)
    (hF : ∀ s ∈ Icc 0 T, ContDiffAt ℝ 1 F (y₁ s)) (h0 : y₁ 0 = y₂ 0) :
    EqOn y₁ y₂ (Icc 0 T) := fun _ hs =>
  ode_unique_aux h₁ h₂ hF h0 hs

/-- Uniform local existence for initial data in a compact set. -/
private theorem ode_uniform_local [CompleteSpace E] {F : E → E} {C : Set E}
    (hC : IsCompact C) (hF : ∀ x ∈ C, ContDiffAt ℝ 1 F x) :
    ∃ ε > (0 : ℝ), ∀ x ∈ C, ∀ t₀ : ℝ, ∃ α : ℝ → E, α t₀ = x ∧
      ∀ t ∈ Icc t₀ (t₀ + ε), HasDerivWithinAt α (F (α t)) (Icc t₀ (t₀ + ε)) t := by
  refine hC.induction_on
    (p := fun s => ∃ ε > (0 : ℝ), ∀ x ∈ s, ∀ t₀ : ℝ, ∃ α : ℝ → E, α t₀ = x ∧
      ∀ t ∈ Icc t₀ (t₀ + ε), HasDerivWithinAt α (F (α t)) (Icc t₀ (t₀ + ε)) t) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, by simp⟩
  · rintro s t hst ⟨ε, hε, h⟩
    exact ⟨ε, hε, fun x hx => h x (hst hx)⟩
  · rintro s t ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    rintro x (hx | hx) t₀
    · obtain ⟨α, hα, hd⟩ := h x hx t₀
      have hsub : Icc t₀ (t₀ + min ε ε') ⊆ Icc t₀ (t₀ + ε) :=
        Icc_subset_Icc_right (by linarith [min_le_left ε ε'])
      exact ⟨α, hα, fun t ht => (hd t (hsub ht)).mono hsub⟩
    · obtain ⟨α, hα, hd⟩ := h' x hx t₀
      have hsub : Icc t₀ (t₀ + min ε ε') ⊆ Icc t₀ (t₀ + ε') :=
        Icc_subset_Icc_right (by linarith [min_le_right ε ε'])
      exact ⟨α, hα, fun t ht => (hd t (hsub ht)).mono hsub⟩
  · intro x₀ hx₀
    obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := IsPicardLindelof.of_contDiffAt_one (hF x₀ hx₀)
    refine ⟨Metric.closedBall x₀ r,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ (by exact_mod_cast hr)),
      ε, hε, fun x hx t₀ => ?_⟩
    obtain ⟨α, hα, hd⟩ := (hpl t₀).exists_eq_forall_mem_Icc_hasDerivWithinAt hx
    have hsub : Icc t₀ (t₀ + ε) ⊆ Icc (t₀ - ε) (t₀ + ε) := Icc_subset_Icc_left (by linarith)
    exact ⟨α, hα, fun t ht => (hd t (hsub ht)).mono hsub⟩

/-- Concatenation of two solutions. -/
private theorem ode_concat {F : E → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {y α : ℝ → E}
    (hy : ∀ s ∈ Icc a b, HasDerivWithinAt y (F (y s)) (Icc a b) s)
    (hα : ∀ s ∈ Icc b c, HasDerivWithinAt α (F (α s)) (Icc b c) s) (hyα : α b = y b) :
    ∃ z : ℝ → E, z a = y a ∧ ∀ s ∈ Icc a c, HasDerivWithinAt z (F (z s)) (Icc a c) s := by
  classical
  let z : ℝ → E := fun s => if s ≤ b then y s else α s
  have z₁ : EqOn z y (Icc a b) := fun s hs => ite_eq_left hs.2
  have z₂ : EqOn z α (Icc b c) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst h
      simp [z, hyα]
    · exact ite_eq_right (not_le.2 h)
  have d₁ : ∀ s ∈ Icc a b, HasDerivWithinAt z (F (z s)) (Icc a b) s := by
    intro s hs
    rw [z₁ hs]
    exact (hy s hs).congr z₁ (z₁ hs)
  have d₂ : ∀ s ∈ Icc b c, HasDerivWithinAt z (F (z s)) (Icc b c) s := by
    intro s hs
    rw [z₂ hs]
    exact (hα s hs).congr z₂ (z₂ hs)
  refine ⟨z, z₁ ⟨le_rfl, hab⟩, fun s hs => ?_⟩
  rcases lt_trichotomy s b with h | h | h
  · refine (d₁ s ⟨hs.1, h.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with t ht ht'
    exact ⟨ht.1, le_of_lt ht'⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (d₁ s ⟨hs.1, h.le⟩).union (d₂ s ⟨h.ge, hs.2⟩)
  · refine (d₂ s ⟨h.le, hs.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with t ht ht'
    exact ⟨le_of_lt ht', ht.2⟩

/-- A solution on `[0, b]` whose restriction to `[0, b)` lies in a closed set `C` containing the
initial value lies in `C` up to the end point. -/
private theorem ode_mem_closed {F : E → E} {b : ℝ} {C : Set E} (hC : IsClosed C) {y : ℝ → E}
    (h0 : y 0 ∈ C) (hy : ∀ s ∈ Icc 0 b, HasDerivWithinAt y (F (y s)) (Icc 0 b) s)
    (hm : ∀ s ∈ Ico 0 b, y s ∈ C) : ∀ s ∈ Icc 0 b, y s ∈ C := by
  intro s hs
  rcases hs.2.eq_or_lt with h | h
  · rcases hs.1.eq_or_lt with h' | h'
    · rwa [← h']
    · subst h
      have hc : ContinuousWithinAt y (Ico 0 s) s :=
        (hy s hs).continuousWithinAt.mono Ico_subset_Icc_self
      have hcl : s ∈ closure (Ico 0 s) := by
        rw [closure_Ico h'.ne]
        exact hs
      have := hc.mem_closure hcl hm
      rwa [hC.closure_eq] at this
  · exact hm s ⟨hs.1, h⟩

/-- If every solution on a subinterval stays in a fixed compact set on which the vector field is
`C¹`, then the solution exists on the whole interval. -/
theorem ode_exists_Icc [CompleteSpace E] {F : E → E} {x₀ : E} {T : ℝ} (hT : 0 ≤ T) {C : Set E}
    (hC : IsCompact C) (hF : ∀ x ∈ C, ContDiffAt ℝ 1 F x) (hx₀ : x₀ ∈ C)
    (apriori : ∀ b ∈ Ioc 0 T, ∀ y : ℝ → E, y 0 = x₀ →
      (∀ s ∈ Ico 0 b, HasDerivWithinAt y (F (y s)) (Ico 0 b) s) → ∀ s ∈ Ico 0 b, y s ∈ C) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ s ∈ Icc 0 T, HasDerivWithinAt y (F (y s)) (Icc 0 T) s := by
  obtain ⟨ε, hε, hloc⟩ := ode_uniform_local hC hF
  have step : ∀ n : ℕ, ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ s ∈ Icc 0 (min T (n * ε)),
      HasDerivWithinAt y (F (y s)) (Icc 0 (min T (n * ε))) s := by
    intro n
    induction n with
    | zero =>
      obtain ⟨α, hα, hd⟩ := hloc x₀ hx₀ 0
      have hsub : Icc 0 (min T (((0 : ℕ) : ℝ) * ε)) ⊆ Icc 0 (0 + ε) :=
        Icc_subset_Icc_right ((min_le_right _ _).trans (by simp [hε.le]))
      exact ⟨α, hα, fun t ht => (hd t (hsub ht)).mono hsub⟩
    | succ n ih =>
      obtain ⟨y, hy0, hy⟩ := ih
      set b := min T (n * ε) with hb
      have hb0 : 0 ≤ b := le_min hT (by positivity)
      have hbT : b ≤ T := min_le_left _ _
      have hm : ∀ s ∈ Icc 0 b, y s ∈ C := by
        refine ode_mem_closed hC.isClosed (hy0 ▸ hx₀) hy ?_
        intro s hs
        exact apriori b ⟨hs.1.trans_lt hs.2, hbT⟩ y hy0
          (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self) s hs
      obtain ⟨α, hα, hd⟩ := hloc (y b) (hm b ⟨hb0, le_rfl⟩) b
      obtain ⟨z, hz0, hz⟩ := ode_concat hb0 (by linarith) hy hd hα
      have hsub : Icc 0 (min T (((n + 1 : ℕ) : ℝ) * ε)) ⊆ Icc 0 (b + ε) := by
        refine Icc_subset_Icc_right ?_
        rw [hb, ← min_add_add_right]
        refine min_le_min (by linarith) (by push_cast; linarith)
      exact ⟨z, hz0.trans hy0, fun t ht => (hz t (hsub ht)).mono hsub⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (T / ε)
  have hmin : min T (n * ε) = T := min_eq_left ((div_le_iff₀ hε).1 hn)
  have := step n
  rwa [hmin] at this

/-- Gluing of solutions on a family of compact intervals exhausting `J`. -/
private theorem ode_glue {F : E → E} {x₀ : E} {J : Set ℝ}
    (hJ : ∀ s ∈ J, 0 ≤ s ∧ ∃ b ∈ J, s < b)
    (h : ∀ b ∈ J, ∃ y : ℝ → E, y 0 = x₀ ∧
      (∀ s ∈ Icc 0 b, HasDerivWithinAt y (F (y s)) (Icc 0 b) s) ∧
      ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 F (y s)) (h0 : 0 ∈ J) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ s ∈ J, HasDerivWithinAt y (F (y s)) J s := by
  classical
  choose! Y hY0 hY hYF using h
  have huniq : ∀ r ∈ J, ∀ b ∈ J, r ≤ b → Y r r = Y b r := by
    intro r hr b hb hrb
    have hsub : Icc 0 r ⊆ Icc 0 b := Icc_subset_Icc_right hrb
    exact ode_unique_aux (hY r hr) (fun s hs => (hY b hb s (hsub hs)).mono hsub) (hYF r hr)
      ((hY0 r hr).trans (hY0 b hb).symm) ⟨(hJ r hr).1, le_rfl⟩
  refine ⟨fun s => Y s s, hY0 0 h0, fun s hs => ?_⟩
  obtain ⟨hs0, b, hb, hsb⟩ := hJ s hs
  have h1 : HasDerivWithinAt (Y b) (F (Y b s)) J s := by
    refine (hY b hb s ⟨hs0, hsb.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsb)] with t ht ht'
    exact ⟨(hJ t ht).1, le_of_lt ht'⟩
  have h2 : (fun s => Y s s) =ᶠ[𝓝[J] s] Y b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hsb)] with t ht ht'
    exact huniq t ht b hb (le_of_lt ht')
  have h3 : Y s s = Y b s := huniq s hs b hb hsb.le
  show HasDerivWithinAt (fun s => Y s s) (F (Y s s)) J s
  rw [h3]
  exact h1.congr_of_eventuallyEq h2 h3

/-- Global version of `ode_exists_Icc`. -/
theorem ode_exists_Ici [CompleteSpace E] {F : E → E} {x₀ : E} {C : ℝ → Set E}
    (hC : ∀ T, 0 < T → IsCompact (C T)) (hF : ∀ T, 0 < T → ∀ x ∈ C T, ContDiffAt ℝ 1 F x)
    (hx₀ : ∀ T, 0 < T → x₀ ∈ C T)
    (apriori : ∀ b, 0 < b → ∀ y : ℝ → E, y 0 = x₀ →
      (∀ s ∈ Ico 0 b, HasDerivWithinAt y (F (y s)) (Ico 0 b) s) → ∀ s ∈ Ico 0 b, y s ∈ C b) :
    ∃ y : ℝ → E, y 0 = x₀ ∧ ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (F (y s)) (Ici 0) s := by
  -- every solution on a compact interval stays in the region where `F` is `C¹`
  have hreg : ∀ b, 0 < b → ∀ y : ℝ → E, y 0 = x₀ →
      (∀ s ∈ Icc 0 b, HasDerivWithinAt y (F (y s)) (Icc 0 b) s) →
      ∀ s ∈ Icc 0 b, ContDiffAt ℝ 1 F (y s) := by
    intro b hb y hy0 hy s hs
    refine hF b hb _ (ode_mem_closed (hC b hb).isClosed (hy0 ▸ hx₀ b hb) hy ?_ s hs)
    exact apriori b hb y hy0
      (fun t ht => (hy t (Ico_subset_Icc_self ht)).mono Ico_subset_Icc_self)
  let S : Set ℝ := {b | 0 < b ∧ ∃ y : ℝ → E, y 0 = x₀ ∧
    ∀ s ∈ Icc 0 b, HasDerivWithinAt y (F (y s)) (Icc 0 b) s}
  have hSdown : ∀ b ∈ S, ∀ c, 0 < c → c ≤ b → c ∈ S := by
    rintro b ⟨_, y, hy0, hy⟩ c hc hcb
    have hsub : Icc 0 c ⊆ Icc 0 b := Icc_subset_Icc_right hcb
    exact ⟨hc, y, hy0, fun s hs => (hy s (hsub hs)).mono hsub⟩
  obtain ⟨ε₀, hε₀, hloc₀⟩ := ode_uniform_local (hC 1 one_pos) (hF 1 one_pos)
  have hSne : ε₀ ∈ S := by
    obtain ⟨α, hα, hd⟩ := hloc₀ x₀ (hx₀ 1 one_pos) 0
    rw [zero_add] at hd
    exact ⟨hε₀, α, hα, hd⟩
  have hall : ∀ b, 0 < b → b ∈ S := by
    by_contra hcon
    push Not at hcon
    obtain ⟨B, hB0, hB⟩ := hcon
    have hbdd : BddAbove S := by
      refine ⟨B, fun b hb => ?_⟩
      by_contra hlt
      exact hB (hSdown b hb B hB0 (not_le.1 hlt).le)
    set b₀ := sSup S with hb₀
    have hb₀pos : 0 < b₀ := hε₀.trans_le (le_csSup hbdd hSne)
    have hlt : ∀ c, 0 < c → c < b₀ → c ∈ S := by
      intro c hc hcb
      obtain ⟨b, hb, hcb'⟩ := exists_lt_of_lt_csSup ⟨ε₀, hSne⟩ hcb
      exact hSdown b hb c hc hcb'.le
    obtain ⟨y, hy0, hy⟩ : ∃ y : ℝ → E, y 0 = x₀ ∧
        ∀ s ∈ Ico 0 b₀, HasDerivWithinAt y (F (y s)) (Ico 0 b₀) s := by
      refine ode_glue (x₀ := x₀) ?_ ?_ ⟨le_rfl, hb₀pos⟩
      · intro s hs
        obtain ⟨c, hc1, hc2⟩ := exists_between hs.2
        exact ⟨hs.1, c, ⟨hs.1.trans hc1.le, hc2⟩, hc1⟩
      · intro b hb
        obtain ⟨c, hc1, hc2⟩ := exists_between hb.2
        have hc0 : 0 < c := hb.1.trans_lt hc1
        obtain ⟨-, y, hy0, hy⟩ := hlt c hc0 hc2
        have hsub : Icc 0 b ⊆ Icc 0 c := Icc_subset_Icc_right hc1.le
        exact ⟨y, hy0, fun s hs => (hy s (hsub hs)).mono hsub,
          fun s hs => hreg c hc0 y hy0 hy s (hsub hs)⟩
    have hyC := apriori b₀ hb₀pos y hy0 hy
    obtain ⟨ε, hε, hloc⟩ := ode_uniform_local (hC b₀ hb₀pos) (hF b₀ hb₀pos)
    set c := max 0 (b₀ - ε / 2) with hc
    have hc0 : 0 ≤ c := le_max_left _ _
    have hcb : c < b₀ := max_lt hb₀pos (by linarith)
    have hcε : b₀ < c + ε := by linarith [le_max_right 0 (b₀ - ε / 2)]
    obtain ⟨α, hα, hd⟩ := hloc (y c) (hyC c ⟨hc0, hcb⟩) c
    have hsub : Icc 0 c ⊆ Ico 0 b₀ := fun s hs => ⟨hs.1, hs.2.trans_lt hcb⟩
    obtain ⟨z, hz0, hz⟩ := ode_concat hc0 (by linarith)
      (fun s hs => (hy s (hsub hs)).mono hsub) hd hα
    have hmem : c + ε ∈ S := ⟨by linarith, z, hz0.trans hy0, hz⟩
    exact absurd (le_csSup hbdd hmem) (not_le.2 hcε)
  refine ode_glue (x₀ := x₀) ?_ ?_ (mem_Ici.2 le_rfl)
  · intro s hs
    exact ⟨hs, s + 1, mem_Ici.2 (by linarith [mem_Ici.1 hs]), by linarith⟩
  · intro b hb
    have hb1 : 0 < b + 1 := by linarith [mem_Ici.1 hb]
    obtain ⟨-, y, hy0, hy⟩ := hall (b + 1) hb1
    have hsub : Icc 0 b ⊆ Icc 0 (b + 1) := Icc_subset_Icc_right (by linarith)
    exact ⟨y, hy0, fun s hs => (hy s (hsub hs)).mono hsub,
      fun s hs => hreg (b + 1) hb1 y hy0 hy s (hsub hs)⟩

end EinsteinVlasov
