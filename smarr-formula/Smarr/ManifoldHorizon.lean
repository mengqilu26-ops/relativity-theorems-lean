import Smarr.ManifoldNaturality
/-!
# The Komar integrand on the horizon of a spacetime manifold
-/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff Manifold
noncomputable section
namespace Smarr.Mfd

section Coordinates

lemma pd_add_smul {f h : R4 → ℝ} {Ω : ℝ} {y : R4} (hf : DifferentiableAt ℝ f y)
    (hh : DifferentiableAt ℝ h y) (a : Fin 4) :
    pd a (fun x => f x + Ω * h x) y = pd a f y + Ω * pd a h y := by
  have := (hf.hasFDerivAt.add (hh.hasFDerivAt.const_mul Ω)).fderiv
  unfold pd
  rw [show (fun x => f x + Ω * h x) = (f + fun x => Ω * h x) from rfl, this]
  simp

variable {g : R4 → Mat4} {ξ ψ : R4 → R4} {y : R4}

lemma dFlat_add_smul (Ω : ℝ) (hg : ∀ a b, DifferentiableAt ℝ (fun x => g x a b) y)
    (hξ : ∀ a, DifferentiableAt ℝ (fun x => ξ x a) y)
    (hψ : ∀ a, DifferentiableAt ℝ (fun x => ψ x a) y) :
    dFlat g (fun x => ξ x + Ω • ψ x) y = dFlat g ξ y + Ω • dFlat g ψ y := by
  have h1 : ∀ a, flat g (fun x => ξ x + Ω • ψ x) a = fun x => flat g ξ a x + Ω * flat g ψ a x := by
    intro a; ext x
    simp only [flat, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∀ a, DifferentiableAt ℝ (flat g ξ a) y := fun a =>
    DifferentiableAt.fun_sum fun b _ => (hg a b).mul (hξ b)
  have h3 : ∀ a, DifferentiableAt ℝ (flat g ψ a) y := fun a =>
    DifferentiableAt.fun_sum fun b _ => (hg a b).mul (hψ b)
  ext a b
  simp only [dFlat, h1, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    pd_add_smul (h2 _) (h3 _)]
  ring

lemma lieMetric_add_smul (Ω : ℝ) (hξ : ∀ a, DifferentiableAt ℝ (fun x => ξ x a) y)
    (hψ : ∀ a, DifferentiableAt ℝ (fun x => ψ x a) y) (a b : Fin 4) :
    lieMetric g (fun x => ξ x + Ω • ψ x) a b y = lieMetric g ξ a b y + Ω * lieMetric g ψ a b y := by
  simp only [lieMetric, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pd_add_smul (hξ _) (hψ _),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

lemma ip_symm {G : Mat4} (hG : G.IsSymm) (u v : R4) : ip G u v = ip G v u := by
  unfold ip
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hG.apply]; ring

lemma det_swap_last (a b c d : R4) :
    (Matrix.of ![a, b, d, c]).det = -(Matrix.of ![a, b, c, d]).det := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  ring

/-- `hodge2_horizon` for a volume form of either sign. -/
theorem hodge2_horizon' (w κ : ℝ) (G F : Mat4) (X s u v : R4)
    (hsymm : G.IsSymm) (hw : w ≠ 0) (hw2 : w ^ 2 = -G.det)
    (hFa : ∀ a b, F a b = -F b a)
    (hF : ∀ b, ∑ a, F a b * X a = 2 * κ * ∑ a, G b a * X a)
    (hXX : ip G X X = 0) (hXu : ip G X u = 0) (hXv : ip G X v = 0) (hXs : 0 < ip G X s)
    (hdet : 0 ≤ w * (Matrix.of ![X, s, u, v]).det) :
    hodge2 w G F u v = -2 * κ * √(ip G u u * ip G v v - ip G u v ^ 2) := by
  rcases lt_or_gt_of_ne hw with h | h
  · have h1 : 0 ≤ (Matrix.of ![X, s, v, u]).det := by
      rw [det_swap_last]; nlinarith
    rw [hodge2_swap, hodge2_horizon (-w) κ G F X s v u hsymm (by linarith) (by rw [neg_sq, hw2])
      hFa hF hXX hXv hXu hXs h1, ip_symm hsymm v u, mul_comm (ip G v v)]
  · exact hodge2_horizon w κ G F X s u v hsymm h hw2 hFa hF hXX hXu hXv hXs
      (nonneg_of_mul_nonneg_right hdet h)

lemma det_push (L : R3 →L[ℝ] R4) (X : R4) (x a b : R3) :
    (Matrix.of ![X, L x, L a, L b]).det = (Matrix.of ![x, a, b]).det *
      (Matrix.of ![X, L (Pi.single 0 1), L (Pi.single 1 1), L (Pi.single 2 1)]).det := by
  have hL : ∀ v : R3, L v = v 0 • L (Pi.single 0 1) + v 1 • L (Pi.single 1 1)
      + v 2 • L (Pi.single 2 1) := by
    intro v
    simp only [← map_smul, ← map_add]
    congr 1
    ext i; fin_cases i <;> simp
  rw [hL x, hL a, hL b]
  generalize L (Pi.single 0 1) = E0
  generalize L (Pi.single 1 1) = E1
  generalize L (Pi.single 2 1) = E2
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Matrix.submatrix]
  ring

end Coordinates

section Manifold
variable {M : Type*} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold 𝓘(ℝ, R4) ∞ M]

/-- `χ = ξ + Ω ψ`. -/
def comb (ξ ψ : VField M) (Ω : ℝ) : VField M := fun p => ξ p + Ω • ψ p

omit [IsManifold 𝓘(ℝ, R4) ∞ M] in
lemma fieldIn_comb (ξ ψ : VField M) (Ω : ℝ) (e : OpenPartialHomeomorph M R4) (y : R4) :
    fieldIn (comb ξ ψ Ω) e y = fieldIn ξ e y + Ω • fieldIn ψ e y := by
  have h : fAt (comb ξ ψ Ω) (e.symm y) = fAt ξ (e.symm y) + Ω • fAt ψ (e.symm y) := rfl
  simp only [fieldIn_apply, h, map_add, map_smul]

lemma metricIn_chartAt (g : BilinField M) (p : M) (i j : Fin 4) :
    metricIn g (chartAt R4 p) (chartAt R4 p p) i j
      = gAt g p (Pi.single i 1) (Pi.single j 1) := by
  rw [metricIn_apply, dchs_chartAt, dchs_chartAt, (chartAt R4 p).left_inv (mem_chart_source R4 p)]

lemma ip_chartAt (g : BilinField M) (p : M) (u v : R4) :
    ip (metricIn g (chartAt R4 p) (chartAt R4 p p)) u v = gAt g p u v := by
  rw [bilin_eq_sum, Finset.sum_comm]
  unfold ip
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [metricIn_chartAt]; ring

lemma ip_metricIn (g : BilinField M) (χ : VField M) {e : OpenPartialHomeomorph M R4}
    (he : e ∈ atlas R4 M) {y : R4} (hy : y ∈ e.target) :
    ip (metricIn g e y) (fieldIn χ e y) (fieldIn χ e y)
      = gAt g (e.symm y) (fAt χ (e.symm y)) (fAt χ (e.symm y)) := by
  have h : dchs e y (fieldIn χ e y) = fAt χ (e.symm y) := by
    have := dchs_dch he (e.map_target hy) (fAt χ (e.symm y))
    rwa [e.right_inv hy] at this
  have h1 := bilin_eq_sum ((gAt g (e.symm y)).bilinearComp (dchs e y) (dchs e y))
    (fieldIn χ e y) (fieldIn χ e y)
  simp only [ContinuousLinearMap.bilinearComp_apply, h] at h1
  rw [h1, Finset.sum_comm]
  unfold ip
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [metricIn_apply]; ring

lemma fieldIn_chartAt (χ : VField M) (p : M) :
    fieldIn χ (chartAt R4 p) (chartAt R4 p p) = fAt χ p := by
  rw [fieldIn_apply, (chartAt R4 p).left_inv (mem_chart_source R4 p), dch_chartAt]

omit [IsManifold 𝓘(ℝ, R4) ∞ M] in
lemma smooth_comb {ξ ψ : VField M} (hξ : OrientedSpacetime.IsSmoothField ξ)
    (hψ : OrientedSpacetime.IsSmoothField ψ) (Ω : ℝ) :
    OrientedSpacetime.IsSmoothField (comb ξ ψ Ω) := by
  intro e he i
  simp only [fieldIn_comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact (hξ e he i).add (contDiffOn_const.mul (hψ e he i))

/-- The surface gravity condition, read in the preferred chart. -/
lemma isSurfaceGravityAt (S : OrientedSpacetime M) {χ : VField M}
    (hχ : OrientedSpacetime.IsSmoothField χ) {κ : ℝ} {p : M}
    (h : ∀ v : TangentSpace 𝓘(ℝ, R4) p,
      mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) (fun q : M => S.g q (χ q) (χ q)) p v
        = (-2 * κ * S.g p (χ p) v : ℝ)) :
    IsSurfaceGravityAt (metricIn S.g (chartAt R4 p)) (fieldIn χ (chartAt R4 p)) κ
      (chartAt R4 p p) := by
  have := isManifold_one (M := M)
  set e := chartAt R4 p with he0
  have he : e ∈ atlas R4 M := chart_mem_atlas R4 p
  have hs : p ∈ e.source := mem_chart_source R4 p
  have ht : e p ∈ e.target := e.map_source hs
  intro a
  set F : R4 → ℝ := fun y => ip (metricIn S.g e y) (fieldIn χ e y) (fieldIn χ e y) with hF
  have hFs : DifferentiableAt ℝ F (e p) := by
    have : ContDiffOn ℝ ∞ F e.target := by
      simp only [hF, ip]
      exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
        ((S.smooth_g e he a b).mul (hχ e he a)).mul (hχ e he b)
    exact (this.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt (by norm_num)
  have h1 : (fun q : M => S.g q (χ q) (χ q)) =ᶠ[𝓝 p] F ∘ e := by
    filter_upwards [e.open_source.mem_nhds hs] with q hq
    have := ip_metricIn S.g χ he (e.map_source hq)
    rw [e.left_inv hq] at this
    exact this.symm
  have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, R4)) (I' := 𝓘(ℝ, ℝ))
  have h3 := mfderiv_comp p (I := 𝓘(ℝ, R4)) (I' := 𝓘(ℝ, R4)) (I'' := 𝓘(ℝ, ℝ))
    hFs.mdifferentiableAt (mdifferentiableAt_atlas (I := 𝓘(ℝ, R4)) he hs)
  rw [mfderiv_eq_fderiv] at h3
  have h4 : fderiv ℝ F (e p) (dch e p (Pi.single a 1))
      = -2 * κ * gAt S.g p (fAt χ p) (Pi.single a 1) := by
    refine Eq.trans ?_ (h (Pi.single a 1 : R4))
    rw [h2, h3]
    rfl
  rw [dch_chartAt] at h4
  rw [pd, h4, flat_eq S.g χ he ht, e.left_inv hs, dchs_chartAt, gAt_symm]

/-- `χ ∈ {ξ + Ω ψ}`: the Komar integrand on a cross-section of the Killing horizon. -/
theorem komar_horizon {S : OrientedSpacetime M} {ξ ψ : VField M} {N : Set R3} {Φ : R3 → M}
    {Ω κ : ℝ} (h : S.IsVacuumBlackHole ξ ψ N Φ Ω κ) {x a b : R3} (hx : x ∈ S2)
    (ha : x ⬝ᵥ a = 0) (hb : x ⬝ᵥ b = 0) (hab : 0 ≤ (Matrix.of ![x, a, b]).det) :
    S.komar ξ (Φ x) (OrientedSpacetime.push Φ x a) (OrientedSpacetime.push Φ x b)
      + Ω * S.komar ψ (Φ x) (OrientedSpacetime.push Φ x a) (OrientedSpacetime.push Φ x b)
      = -2 * κ * √(S.g (Φ x) (OrientedSpacetime.push Φ x a) (OrientedSpacetime.push Φ x a)
          * S.g (Φ x) (OrientedSpacetime.push Φ x b) (OrientedSpacetime.push Φ x b)
          - S.g (Φ x) (OrientedSpacetime.push Φ x a) (OrientedSpacetime.push Φ x b) ^ 2) := by
  set p := Φ x with hp
  set L : R3 →L[ℝ] R4 := mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R4) Φ x with hL
  set e := chartAt R4 p with he0
  have he : e ∈ atlas R4 M := chart_mem_atlas R4 p
  have hs : p ∈ e.source := mem_chart_source R4 p
  have ht : e p ∈ e.target := e.map_source hs
  have hnhds := e.open_target.mem_nhds ht
  have hgd : ∀ i j, DifferentiableAt ℝ (fun y => metricIn S.g e y i j) (e p) := fun i j =>
    ((S.smooth_g e he i j).contDiffAt hnhds).differentiableAt (by norm_num)
  have hfd : ∀ {ζ : VField M}, OrientedSpacetime.IsSmoothField ζ → ∀ i,
      DifferentiableAt ℝ (fun y => fieldIn ζ e y i) (e p) := fun hζ i =>
    ((hζ e he i).contDiffAt hnhds).differentiableAt (by norm_num)
  have hχs := smooth_comb h.smooth_ξ h.smooth_ψ Ω
  have hχe : fieldIn (comb ξ ψ Ω) e = fun y => fieldIn ξ e y + Ω • fieldIn ψ e y :=
    funext fun y => fieldIn_comb ξ ψ Ω e y
  have hχp : fieldIn (comb ξ ψ Ω) e (e p) = fAt (comb ξ ψ Ω) p := fieldIn_chartAt _ p
  have hk : ∀ {ζ : VField M}, OrientedSpacetime.IsSmoothField ζ → S.komar ζ p (L a) (L b)
      = hodge2 (volIn S e (e p)) (metricIn S.g e (e p))
        (dFlat (metricIn S.g e) (fieldIn ζ e) (e p)) (L a) (L b) := by
    intro ζ hζ
    have := komar_eq S hζ he hs (L a) (L b)
    rwa [dch_chartAt, dch_chartAt] at this
  have hdF := dFlat_add_smul (Ω := Ω) hgd (hfd h.smooth_ξ) (hfd h.smooth_ψ)
  have hK : ∀ i j, lieMetric (metricIn S.g e) (fieldIn (comb ξ ψ Ω) e) i j (e p) = 0 := by
    intro i j
    rw [hχe, lieMetric_add_smul Ω (hfd h.smooth_ξ) (hfd h.smooth_ψ), h.killing_ξ e he _ ht,
      h.killing_ψ e he _ ht, mul_zero, add_zero]
  have hκ : IsSurfaceGravityAt (metricIn S.g e) (fieldIn (comb ξ ψ Ω) e) κ (e p) :=
    isSurfaceGravityAt S hχs (h.surface_gravity x hx)
  have hcon := dFlat_contract_of_killing (metricIn S.g e) (fieldIn (comb ξ ψ Ω) e) κ (e p) hgd
    (hfd hχs) (Eventually.of_forall fun y => metricIn_symm S e y) hK hκ
  have hip : ∀ u v, ip (metricIn S.g e (e p)) u v = gAt S.g p u v := ip_chartAt S.g p
  have hvol : 0 ≤ volIn S e (e p) *
      (Matrix.of ![fieldIn (comb ξ ψ Ω) e (e p), L x, L a, L b]).det := by
    have h1 : volIn S e (e p) = volAt S p fun i => Pi.single i 1 := by
      rw [volIn_apply, e.left_inv hs]
      congr 1
      ext1 i
      exact dchs_chartAt p _
    rw [det_push, mul_left_comm, h1, ← alt4_eq, hχp]
    exact mul_nonneg hab (h.oriented x hx).le
  have key := hodge2_horizon' (volIn S e (e p)) κ (metricIn S.g e (e p))
    (dFlat (metricIn S.g e) (fieldIn (comb ξ ψ Ω) e) (e p)) (fieldIn (comb ξ ψ Ω) e (e p))
    (L x) (L a) (L b) (metricIn_symm S e _) (volIn_ne_zero S he ht) (volIn_sq S e _)
    (dFlat_antisymm _ _ _) hcon
    (by rw [hip, hχp]; exact h.null x hx)
    (by rw [hip, hχp]; exact h.normal x hx a ha)
    (by rw [hip, hχp]; exact h.normal x hx b hb)
    (by rw [hip, hχp]; exact h.outward x hx) hvol
  rw [hip, hip, hip, hχe, hdF, hodge2_add_smul, ← hk h.smooth_ξ, ← hk h.smooth_ψ] at key
  exact key

end Manifold

end Smarr.Mfd
