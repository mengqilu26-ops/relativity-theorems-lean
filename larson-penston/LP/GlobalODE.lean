import LP.Defs
/-!
# Global solutions of bounded, globally Lipschitz ODEs, and continuous dependence
-/
open Set Filter Topology
open scoped NNReal
namespace LarsonPenston

private theorem globalODE_aux_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E → E) (K : ℝ≥0) (C : ℝ)
    (hK : ∀ t, LipschitzWith K (F t)) (hc : ∀ x, Continuous fun t => F t x)
    (hC : ∀ t x, ‖F t x‖ ≤ C) (t₀ : ℝ) (x₀ : E) (n : ℕ) :
    ∃ w : ℝ → E, w t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - (n + 1)) (t₀ + (n + 1)), HasDerivAt w (F t (w t)) t := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t₀ x₀)
  have hn : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
  have hmem : t₀ ∈ Icc (t₀ - ((n:ℝ) + 1)) (t₀ + ((n:ℝ) + 1)) := by
    constructor <;> linarith
  have hPL : IsPicardLindelof F (tmin := t₀ - ((n:ℝ) + 1)) (tmax := t₀ + ((n:ℝ) + 1))
      ⟨t₀, hmem⟩ x₀ (⟨C, hC0⟩ * ⟨(n:ℝ) + 1, hn⟩) 0 ⟨C, hC0⟩ K := by
    refine ⟨fun t _ => (hK t).lipschitzOnWith, fun x _ => (hc x).continuousOn,
      fun t _ x _ => hC t x, ?_⟩
    have h1 : max (t₀ + ((n:ℝ) + 1) - t₀) (t₀ - (t₀ - ((n:ℝ) + 1))) = (n:ℝ) + 1 := by simp
    have h2 : ((⟨C, hC0⟩ * ⟨(n:ℝ) + 1, hn⟩ : ℝ≥0) : ℝ) = C * ((n:ℝ) + 1) := rfl
    simp only [h1, h2, NNReal.coe_zero, sub_zero]
    exact le_rfl
  obtain ⟨w, hw0, hw⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨w, hw0, fun t ht => (hw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

theorem exists_global_solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (F : ℝ → E → E) (K : ℝ≥0) (C : ℝ)
    (hK : ∀ t, LipschitzWith K (F t)) (hc : ∀ x, Continuous fun t => F t x)
    (hC : ∀ t x, ‖F t x‖ ≤ C) (t₀ : ℝ) (x₀ : E) :
    ∃ w : ℝ → E, w t₀ = x₀ ∧ ∀ t, HasDerivAt w (F t (w t)) t := by
  choose α hα0 hα using globalODE_aux_local F K C hK hc hC t₀ x₀
  have huniq : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Ioo (t₀ - (n + 1)) (t₀ + (n + 1))) := by
    intro n m hnm
    have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    refine ODE_solution_unique_of_mem_Ioo (v := F) (s := fun _ => univ) (K := K) (t₀ := t₀)
      (fun t _ => (hK t).lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => ⟨hα n t ht, trivial⟩)
      (fun t ht => ⟨hα m t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩) ?_
    rw [hα0, hα0]
  refine ⟨fun t => α ⌈|t - t₀|⌉₊ t, hα0 _, fun t => ?_⟩
  set N := ⌈|t - t₀|⌉₊ with hN
  have key : ∀ s, |s - t₀| < N + 1 → α ⌈|s - t₀|⌉₊ s = α (N + 1) s := by
    intro s hs
    apply huniq
    · apply Nat.ceil_le.mpr; push_cast; exact hs.le
    · have := abs_lt.mp ((Nat.le_ceil |s - t₀|).trans_lt (lt_add_one _))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have ht : |t - t₀| < N + 1 := (Nat.le_ceil _).trans_lt (lt_add_one _)
  have h1 := hα (N + 1) t (by
    have := abs_lt.mp ht
    push_cast
    exact ⟨by linarith [this.1], by linarith [this.2]⟩)
  rw [← key t ht] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hopen : IsOpen {s : ℝ | |s - t₀| < N + 1} := isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds ht] with s hs using key s hs

theorem dist_global_solution_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E) (K : ℝ≥0) (hK : ∀ t, LipschitzWith K (F t)) (t₀ : ℝ) {v w : ℝ → E}
    (hv : ∀ t, HasDerivAt v (F t (v t)) t) (hw : ∀ t, HasDerivAt w (F t (w t)) t) (t : ℝ)
    (ht : t₀ ≤ t) :
    dist (v t) (w t) ≤ dist (v t₀) (w t₀) * Real.exp (K * (t - t₀)) :=
  dist_le_of_trajectories_ODE (v := F) hK
    (fun s _ => (hv s).continuousAt.continuousWithinAt) (fun s _ => (hv s).hasDerivWithinAt)
    (fun s _ => (hw s).continuousAt.continuousWithinAt) (fun s _ => (hw s).hasDerivWithinAt)
    le_rfl t ⟨ht, le_rfl⟩

end LarsonPenston
