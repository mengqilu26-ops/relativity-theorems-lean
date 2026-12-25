/- EV.QL: uniqueness, auxiliary lemmas. -/
import EV.QLAux1

open MeasureTheory Set Filter Topology Real

noncomputable section
namespace EV

theorem abs_le_of_deriv_bound {g g' B B' : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg : ContinuousOn g (Icc 0 t)) (hd : ∀ s ∈ Ioo 0 t, HasDerivAt g (g' s) s)
    (hB : ∀ s, HasDerivAt B (B' s) s) (hb : ∀ s ∈ Ioo 0 t, |g' s| ≤ B' s) (h0 : |g 0| ≤ B 0) :
    |g t| ≤ B t := by
  have hBc : ContinuousOn B (Icc 0 t) := fun s _ => (hB s).continuousAt.continuousWithinAt
  have m1 : MonotoneOn (fun s => B s - g s) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hBc.sub hg) ?_ ?_ <;> rw [interior_Icc]
    · exact fun s hs => ((hB s).sub (hd s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [((hB s).fun_sub (hd s hs)).deriv]
      linarith [le_abs_self (g' s), hb s hs]
  have m2 : MonotoneOn (fun s => B s + g s) (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hBc.add hg) ?_ ?_ <;> rw [interior_Icc]
    · exact fun s hs => ((hB s).add (hd s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [((hB s).fun_add (hd s hs)).deriv]
      linarith [neg_abs_le (g' s), hb s hs]
  have e1 := m1 (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  have e2 := m2 (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  simp only at e1 e2
  rw [abs_le] at h0 ⊢
  constructor <;> linarith [h0.1, h0.2]

theorem hasDerivAt_pow_fact (M K : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s => M * ((K * s) ^ (n + 1) / (n + 1).factorial))
      (K * (M * ((K * s) ^ n / n.factorial))) s := by
  have h1 : HasDerivAt (fun s => K * s) K s := by simpa using (hasDerivAt_id s).const_mul K
  have h2 := ((h1.fun_pow (n + 1)).div_const ((n + 1).factorial : ℝ)).const_mul M
  convert h2 using 1
  have : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chain_along {f : ℝ → E → ℝ} {c : ℝ → E} {c' : E} {s a : ℝ}
    (hd : DifferentiableAt ℝ (fun q : ℝ × E => f q.1 q.2) (s, c s))
    (hs : HasDerivAt (fun r => f r (c s)) a s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun r => f r (c r)) (a + fderiv ℝ (f s) (c s) c') s := by
  obtain ⟨L, hL⟩ := hd
  have h1 : HasDerivAt (fun r => f r (c r)) (L (1, c')) s :=
    hL.comp_hasDerivAt (f := fun r => (r, c r)) s ((hasDerivAt_id s).prodMk hc)
  have h2 : HasDerivAt (fun r => f r (c s)) (L (1, 0)) s :=
    hL.comp_hasDerivAt (f := fun r => (r, c s)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s _))
  have h3 : HasFDerivAt (f s) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (c s) :=
    hL.comp (c s) (hasFDerivAt_prodMk_right s (c s))
  rw [h3.fderiv, hs.unique h2]
  convert h1 using 1
  rw [ContinuousLinearMap.comp_apply, ← map_add]
  simp

variable [FiniteDimensional ℝ E]

/-- one step of the iteration proving uniqueness -/
theorem uniq_step (𝒦 : (E → ℝ) → E → E) (Cls : (E → ℝ) → Prop) (Q C G T : ℝ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hT : 0 ≤ T)
    (h0 : ∀ g, Cls g → ∀ z, Q < ‖z‖ → g z = 0)
    (hc : ∀ g, Cls g → ContDiff ℝ 1 g ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ G)
    (h1 : ∀ g, Cls g → ContDiff ℝ 1 (𝒦 g) ∧ ∀ z, ‖𝒦 g z‖ ≤ C ∧ ‖fderiv ℝ (𝒦 g) z‖ ≤ C)
    (h3 : ∀ g g', Cls g → Cls g' → ∀ ε, 0 ≤ ε → (∀ z, |g z - g' z| ≤ ε) →
      ∀ z, ‖𝒦 g z - 𝒦 g' z‖ ≤ C * ε)
    (f f' : ℝ → E → ℝ)
    (hf : ContinuousOn (fun q : ℝ × E => f q.1 q.2) (Icc 0 T ×ˢ univ))
    (hf' : ContinuousOn (fun q : ℝ × E => f' q.1 q.2) (Icc 0 T ×ˢ univ))
    (hd : ContDiffOn ℝ 1 (fun q : ℝ × E => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hd' : ContDiffOn ℝ 1 (fun q : ℝ × E => f' q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hcl : ∀ t ∈ Icc 0 T, Cls (f t)) (hcl' : ∀ t ∈ Icc 0 T, Cls (f' t))
    (he : ∀ t ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => f s z) (-(fderiv ℝ (f t) z (𝒦 (f t) z))) t)
    (he' : ∀ t ∈ Ioo 0 T, ∀ z, HasDerivAt (fun s => f' s z) (-(fderiv ℝ (f' t) z (𝒦 (f' t) z))) t)
    (h00 : f 0 = f' 0) {M : ℝ} (n : ℕ)
    (ih : ∀ t ∈ Icc 0 T, ∀ z, |f t z - f' t z| ≤ M * ((G * C * t) ^ n / n.factorial)) :
    ∀ t ∈ Icc 0 T, ∀ z, |f t z - f' t z| ≤ M * ((G * C * t) ^ (n + 1) / (n + 1).factorial) := by
  intro t ht z
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hclamp : ∀ s, clamp T s ∈ Icc 0 T := clamp_mem hT
  have hcont : Continuous (fun q : ℝ × E => f' (clamp T q.1) q.2) :=
    hf'.comp_continuous (f := fun q : ℝ × E => (clamp T q.1, q.2))
      (((continuous_clamp T).comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨hclamp _, mem_univ _⟩)
  have hKc : ∀ y, Continuous (fun s => 𝒦 (f' (clamp T s)) y) := by
    intro y
    rw [continuous_iff_continuousAt]
    intro s0
    rw [Metric.continuousAt_iff']
    intro ε hε
    have := eventually_unif (F := fun s z => f' (clamp T s) z) hcont
      (fun s => h0 _ (hcl' _ (hclamp s))) s0 (show 0 < ε / (C + 1) by positivity)
    filter_upwards [this] with s hs
    rw [dist_eq_norm]
    refine (h3 _ _ (hcl' _ (hclamp s)) (hcl' _ (hclamp s0)) _ (by positivity) hs y).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hKL : ∀ s, LipschitzWith C.toNNReal (𝒦 (f' (clamp T s))) := by
    intro s
    have h := h1 _ (hcl' _ (hclamp s))
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun x _ => (h.1.differentiable one_ne_zero) x) (fun x _ => (h.2 x).2)
      (mem_univ _) (mem_univ _)
  obtain ⟨c, hct, hcd⟩ := exists_global_solution _ _ hKc hKL t z
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun s => (hcd s).continuousAt
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsub' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hg : ContinuousOn (fun s => f s (c s) - f' s (c s)) (Icc 0 t) := by
    have hp : ContinuousOn (fun s => (s, c s)) (Icc 0 t) :=
      (continuous_id.prodMk hcc).continuousOn
    exact (hf.comp hp fun s hs => ⟨hsub hs, mem_univ _⟩).sub
      (hf'.comp hp fun s hs => ⟨hsub hs, mem_univ _⟩)
  have hopen : IsOpen (Ioo (0:ℝ) T ×ˢ (univ : Set E)) := isOpen_Ioo.prod isOpen_univ
  have key := abs_le_of_deriv_bound (g := fun s => f s (c s) - f' s (c s))
    (g' := fun s => fderiv ℝ (f s) (c s) (𝒦 (f' s) (c s) - 𝒦 (f s) (c s)))
    (B := fun s => M * ((G * C * s) ^ (n + 1) / (n + 1).factorial)) ht.1 hg (fun s hs => ?_)
    (hasDerivAt_pow_fact M (G * C) n) (fun s hs => ?_) (by simp [h00])
  · simpa only [hct] using key
  · have hsT := hsub' hs
    have hm : Ioo (0:ℝ) T ×ˢ (univ : Set E) ∈ 𝓝 (s, c s) :=
      hopen.mem_nhds ⟨hsT, mem_univ _⟩
    have hcs := hcd s
    rw [clamp_of_mem (Ioo_subset_Icc_self hsT)] at hcs
    have d1 := chain_along ((hd.contDiffAt hm).differentiableAt one_ne_zero) (he s hsT (c s)) hcs
    have d2 := chain_along ((hd'.contDiffAt hm).differentiableAt one_ne_zero) (he' s hsT (c s)) hcs
    convert d1.sub d2 using 1
    rw [map_sub]; ring
  · have hsT := Ioo_subset_Icc_self (hsub' hs)
    have hK0 : 0 ≤ M * ((G * C * s) ^ n / n.factorial) := (abs_nonneg _).trans (ih s hsT (c s))
    have a1 := h3 _ _ (hcl' s hsT) (hcl s hsT) _ hK0
      (fun z => by rw [abs_sub_comm]; exact ih s hsT z) (c s)
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [mul_assoc G C]
    gcongr
    exact (hc _ (hcl s hsT)).2 _

end EV
