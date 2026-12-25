import KerrCauchyHorizon.LorentzAlg
import KerrCauchyHorizon.Mfd
import KerrCauchyHorizon.Vacuum
import KerrCauchyHorizon.Interior
import KerrCauchyHorizon.Decay

/-!
# C⁰-stability of the Kerr Cauchy horizon: main results

Reference: M. Dafermos and J. Luk, *The interior of dynamical vacuum black holes I: The C⁰-stability
of the Kerr Cauchy horizon*, Annals of Mathematics 202 (2025), 309–630.

**Exact Kerr, no assumptions beyond `0 < |a| < M`.**

* `kerrG_blToKS` (in `Interior.lean`): the metric `kerrG` used here is the Kerr metric in
  Boyer–Lindquist form.
* `kerr_extends_across_cauchyHorizon`: the Kerr black hole interior is a vacuum spacetime that
  embeds isometrically in a larger smooth vacuum spacetime, across the null hypersurface `r = r₋`,
  which is approached only as the advanced time `v → ∞`.

**Perturbations, conditional on the a priori estimate `AprioriDecay`.**

* `perturbed_kerr_extends_across_cauchyHorizon`: any Lorentzian metric on the region
  `{r₋ < r < r₀, u < u_f}` that satisfies `AprioriDecay` with small `ε` extends to a continuous
  Lorentzian metric across the hypersurface `r = r₋` (the Cauchy horizon of the background Kerr
  metric) and stays `C⁰`-close to Kerr.
* `exists_perturbation_with_blowup` (in `Sharpness.lean`): metrics other than Kerr, whose derivative
  across `r = r₋` blows up, satisfy the hypothesis.

**Not proved here.** That vacuum developments of perturbed data satisfy `AprioriDecay`, in any gauge.
This is the nonlinear PDE part of the theorem. Dafermos–Luk prove closely related estimates in their
Sections 5–15 and deduce continuity in Section 16; deriving `AprioriDecay` from their estimates would
need a further argument that is not given here.

**Not formalised here.** Initial data (on the event horizon or on a spacelike hypersurface), the
maximal globally hyperbolic development, and a double null gauge for the perturbed metric. No theorem
below assumes or concludes that a perturbed metric is vacuum.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

open TopologicalSpace (Opens)

set_option synthInstance.maxHeartbeats 400000

section Normed

/-! Generic versions of three facts, stated for an abstract normed group. They are applied to
`Form`, where instance search has trouble unifying the two additions. -/

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]

private theorem continuousOn_sub' {f g : X → E} {s : Set X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ f x - g x) s := hf.sub hg

private theorem continuousOn_add' {f g : X → E} {s : Set X} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x ↦ f x + g x) s := hf.add hg

private theorem norm_add_sub_le' {x y : E} {c : ℝ} (h : ‖y‖ ≤ c) : ‖x + y - x‖ ≤ c := by
  rwa [add_sub_cancel_left]

end Normed

/-! ## The spacetimes -/

/-- `kerrDomain` as an open submanifold of `ℝ⁴`. -/
def kerrDomainO (a : ℝ) : Opens E4 := ⟨kerrDomain a, isOpen_kerrDomain a⟩

/-- `interior` as an open submanifold of `ℝ⁴`. -/
def interiorO (M a : ℝ) : Opens E4 := ⟨interior M a, isOpen_interior M a⟩

/-- `devRegion` as an open submanifold of `ℝ⁴`. -/
def devRegionO (M a r₀ uf : ℝ) : Opens E4 := ⟨devRegion M a r₀ uf, isOpen_devRegion M a r₀ uf⟩

/-- `extRegion` as an open submanifold of `ℝ⁴`. -/
def extRegionO (M a r₀ uf : ℝ) : Opens E4 := ⟨extRegion M a r₀ uf, isOpen_extRegion M a r₀ uf⟩

variable {M a : ℝ}

/-- The Kerr black hole interior `r₋ < r < r₊` with its smooth metric, in the coordinates that are
regular at the event horizon. -/
def kerrInterior (ha : 0 < |a|) (haM : |a| < M) : LorentzMetric ∞ (interiorO M a) :=
  LorentzMetric.ofField _ (kerrG 1 M a)
    (fun _ hp ↦ isLorentzForm_kerrG (by norm_num) ((abs_nonneg a).trans haM.le)
      (interior_subset_kerrDomain ha haM hp))
    ((contDiffOn_kerrG 1 M a).mono (interior_subset_kerrDomain ha haM))

/-- Kerr in the coordinates regular at the Cauchy horizon, on the whole region `r > 0`. -/
def kerrOutgoing (haM : |a| < M) : LorentzMetric ∞ (kerrDomainO a) :=
  LorentzMetric.ofField _ (kerrG (-1) M a)
    (fun _ hp ↦ isLorentzForm_kerrG (by norm_num) ((abs_nonneg a).trans haM.le) hp)
    (contDiffOn_kerrG (-1) M a)

/-- The transition map as a map from the interior into the extended spacetime. -/
def interiorToOutgoing (ha : 0 < |a|) (haM : |a| < M) (x : interiorO M a) : kerrDomainO a :=
  ⟨inToOut M a x, interior_subset_kerrDomain ha haM
    ((image_inToOut ha haM).subset (mem_image_of_mem _ x.2))⟩

theorem ray_mem_closure (ha : 0 < |a|) (haM : |a| < M) {q : E4} (hq : q ∈ cauchyHorizon M a)
    {s : Set E4} (hs : ∃ ρ > rMinus M a, ∀ r ∈ Ioo (rMinus M a) ρ,
      ray a (retardedU a q) r (kerrN (-1) a q) ∈ s) : q ∈ closure s := by
  obtain ⟨ρ, hρ, hs⟩ := hs
  have hq' : kerrR a q = rMinus M a := hq
  have hpos : 0 < kerrR a q := hq' ▸ rMinus_pos ha haM
  have hray : ray a (retardedU a q) (rMinus M a) (kerrN (-1) a q) = q := by
    have := ksPt_kerrN (σ := -1) (by norm_num) hpos
    rw [hq'] at this
    simpa [ray, retardedU, hq'] using this
  have hc : Continuous fun r ↦ ray a (retardedU a q) r (kerrN (-1) a q) := by
    have := (continuous_ksPt (-1) a).comp
      (f := fun r : ℝ ↦ (r - retardedU a q, r, kerrN (-1) a q)) (by fun_prop)
    simpa [ray, Function.comp_def] using this
  have ht : Tendsto (fun r ↦ ray a (retardedU a q) r (kerrN (-1) a q)) (𝓝[>] (rMinus M a)) (𝓝 q) := by
    have := (hc.tendsto (rMinus M a)).mono_left (nhdsWithin_le_nhds (s := Ioi (rMinus M a)))
    rwa [hray] at this
  exact mem_closure_of_tendsto ht (mem_of_superset (Ioo_mem_nhdsGT hρ) hs)

theorem Delta_rMinus (haM : |a| < M) : Delta M a (rMinus M a) = 0 := by
  rw [Delta_eq haM]; ring

/-- A point of the Cauchy horizon with prescribed retarded coordinate `u`. -/
theorem exists_mem_cauchyHorizon (ha : 0 < |a|) (haM : |a| < M) (u : ℝ) :
    ∃ q ∈ cauchyHorizon M a, retardedU a q = u := by
  have hr := rMinus_pos ha haM
  have hn : (!₂[(0 : ℝ), 0, 1] : E3) 0 ^ 2 + (!₂[(0 : ℝ), 0, 1] : E3) 1 ^ 2
      + (!₂[(0 : ℝ), 0, 1] : E3) 2 ^ 2 = 1 := by simp
  have h := kerrR_ksPt (a := a) (σ := -1) (t := rMinus M a - u) (by norm_num) hr hn
  refine ⟨ksPt (-1) a (rMinus M a - u) (rMinus M a) !₂[(0 : ℝ), 0, 1], h, ?_⟩
  rw [retardedU, h]
  simp [ksPt]

/-! ## Exact Kerr: unconditional results -/

/-- **The exact Kerr interior** (`0 < |a| < M`). The Kerr black hole interior is a vacuum spacetime
that embeds isometrically into a larger vacuum spacetime with smooth metric, with image
`{r₋ < r < r₊}`. The hypersurface `r = r₋` of the larger spacetime is non-empty, null, and lies in
the boundary of the image and outside the image. The advanced time `v` tends to `∞` whenever a point
of the interior approaches it: this singles out the component of the Kerr Cauchy horizon that
emanates from future timelike infinity (on the other component `v` stays finite).

That the interior is globally hyperbolic, so that `r = r₋` bounds a domain of dependence, is standard
but not proved here. -/
theorem kerr_extends_across_cauchyHorizon (ha : 0 < |a|) (haM : |a| < M) :
    IsVacuumOn (kerrG 1 M a) (interior M a) ∧
    IsVacuumOn (kerrG (-1) M a) (kerrDomain a) ∧
    IsIsometricEmbedding (kerrInterior ha haM) (kerrOutgoing haM) (interiorToOutgoing ha haM) ∧
    range (interiorToOutgoing ha haM) =
      {q : kerrDomainO a | rMinus M a < kerrR a (q : E4) ∧ kerrR a (q : E4) < rPlus M a} ∧
    (∃ q : kerrDomainO a, (q : E4) ∈ cauchyHorizon M a) ∧
    ∀ q : kerrDomainO a, (q : E4) ∈ cauchyHorizon M a →
      q ∈ closure (range (interiorToOutgoing ha haM)) ∧
      q ∉ range (interiorToOutgoing ha haM) ∧
      gradNormSq (kerrG (-1) M a) (kerrR a) q = 0 ∧
      fderiv ℝ (kerrR a) q ≠ 0 ∧
      Tendsto (fun p : interiorO M a ↦ advancedTime a p)
        (comap (interiorToOutgoing ha haM) (𝓝 q)) atTop := by
  have hiso : IsIsometricEmbedding (kerrInterior ha haM) (kerrOutgoing haM)
      (interiorToOutgoing ha haM) := by
    refine isIsometricEmbedding_of_field (kerrInterior ha haM) (kerrOutgoing haM) (inToOut M a)
      (contDiffOn_inToOut ha haM) (fun p hp ↦ interior_subset_kerrDomain ha haM
        ((image_inToOut ha haM).subset (mem_image_of_mem _ hp))) (injOn_inToOut ha haM) ?_
    intro p hp v w
    have hp' : inToOut M a p ∈ kerrDomainO a := interior_subset_kerrDomain ha haM
        ((image_inToOut ha haM).subset (mem_image_of_mem _ hp))
    have e₁ : (kerrOutgoing haM).toField (inToOut M a p) = kerrG (-1) M a (inToOut M a p) :=
      LorentzMetric.ofField_toField _ _ _ _ hp'
    have e₂ : (kerrInterior ha haM).toField p = kerrG 1 M a p :=
      LorentzMetric.ofField_toField _ _ _ _ hp
    rw [e₁, e₂]
    exact inToOut_isometry ha haM hp v w
  have hrange : range (interiorToOutgoing ha haM) =
      {q : kerrDomainO a | rMinus M a < kerrR a (q : E4) ∧ kerrR a (q : E4) < rPlus M a} := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact (image_inToOut ha haM).subset (mem_image_of_mem _ x.2)
    · intro hq
      obtain ⟨x, hx, hxq⟩ := (image_inToOut ha haM).superset hq
      exact ⟨⟨x, hx⟩, Subtype.ext hxq⟩
  refine ⟨fun p hp ↦ kerrG_isVacuumOn (by norm_num) M a p (interior_subset_kerrDomain ha haM hp),
    kerrG_isVacuumOn (by norm_num) M a, hiso, hrange, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := exists_mem_cauchyHorizon ha haM 0
    have hq' : kerrR a q = rMinus M a := hq
    exact ⟨⟨q, show 0 < kerrR a q from hq' ▸ rMinus_pos ha haM⟩, hq⟩
  · intro q hq
    have hq' : kerrR a (q : E4) = rMinus M a := hq
    have hpos : 0 < kerrR a (q : E4) := q.2
    refine ⟨?_, ?_, ?_, fderiv_kerrR_ne_zero hpos, ?_⟩
    · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      have himg : Subtype.val '' range (interiorToOutgoing ha haM) = interior M a := by
        rw [← range_comp, ← image_inToOut ha haM, image_eq_range]
        rfl
      change (q : E4) ∈ closure (Subtype.val '' range (interiorToOutgoing ha haM))
      rw [himg]
      refine ray_mem_closure ha haM hq ⟨rPlus M a, rMinus_lt_rPlus haM, fun r hr ↦ ?_⟩
      have h := kerrR_ksPt (a := a) (σ := -1) (t := r - retardedU a (q : E4)) (by norm_num)
        ((rMinus_pos ha haM).trans hr.1) (kerrN_norm (σ := -1) (by norm_num) hpos)
      exact ⟨by rw [ray, h]; exact hr.1, by rw [ray, h]; exact hr.2⟩
    · rw [hrange]
      rintro ⟨h, -⟩
      exact absurd hq' h.ne'
    · rw [gradNormSq_kerrR (by norm_num) hpos, hq', Delta_rMinus haM, zero_mul]
    · have ht := tendsto_advancedTime ha haM hq
      refine ht.comp (f := fun p : interiorO M a ↦ (p : E4)) (tendsto_inf.2 ⟨?_, ?_⟩)
      · rw [tendsto_comap_iff]
        exact (continuous_subtype_val.tendsto q).comp tendsto_comap
      · exact tendsto_principal.2 (Eventually.of_forall fun p ↦ p.2)

/-- The Kerr black hole interior is `C⁰`-extendible. By itself this is weak, because the interior
also extends through the event horizon; the content is `kerr_extends_across_cauchyHorizon`, where the
extension is across `r = r₋`. -/
theorem kerr_interior_C0Extendible (ha : 0 < |a|) (haM : |a| < M) :
    C0Extendible (kerrInterior ha haM) := by
  obtain ⟨-, -, hiso, -, ⟨q, hq⟩, h⟩ := kerr_extends_across_cauchyHorizon ha haM
  exact c0Extendible_of_embedding (isConnected_kerrDomain a) _ _ _ hiso
    fun h' ↦ (h q hq).2.1 (h' ▸ mem_univ q)

/-! ## Perturbations: the continuous extension under a priori decay estimates -/

theorem devRegion_le_extRegion (ha : 0 < |a|) (haM : |a| < M) (r₀ uf : ℝ) :
    devRegionO M a r₀ uf ≤ extRegionO M a r₀ uf := devRegion_subset_extRegion ha haM r₀ uf

set_option maxHeartbeats 2000000 in
/-- **Continuous extension across `r = r₋` under the a priori estimates.**

Fix `0 < |a| < M`, a decay exponent `δ > 0` and the region `{r₋ < r < r₀, u < u_f}` of the black
hole interior. There is `ε₀ > 0` such that every Lorentzian metric `g` on that region whose
difference from Kerr satisfies the decay estimates `AprioriDecay` with `ε ≤ ε₀` extends to a
*continuous Lorentzian* metric `g'` on the region `{r₋/2 < r < r₀, u < u_f}`, which reaches beyond
`r = r₋`, with `|g' - g_Kerr| ≤ (1 + 1/√δ) ε` everywhere on it. The original region embeds
isometrically, and every point of `r = r₋` is a boundary point of it.

Here `r = r₋` is the Cauchy horizon of the background Kerr metric. It is not claimed that it is null
for `g'`, nor that `g` or `g'` is a vacuum metric. -/
theorem perturbed_kerr_extends_across_cauchyHorizon (ha : 0 < |a|) (haM : |a| < M) {δ : ℝ}
    (hδ : 0 < δ) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (rMinus M a) (rPlus M a)) (uf : ℝ) :
    ∃ ε₀ > 0, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ (k : ℕ∞ω) (g : LorentzMetric k (devRegionO M a r₀ uf)),
      AprioriDecay M a δ r₀ uf ε (fun p ↦ g.toField p - kerrG (-1) M a p) →
      (∃ g' : LorentzMetric 0 (extRegionO M a r₀ uf),
        IsIsometricEmbedding g g' (Opens.inclusion (devRegion_le_extRegion ha haM r₀ uf)) ∧
        ∀ p ∈ extRegion M a r₀ uf, ‖g'.toField p - kerrG (-1) M a p‖ ≤ (1 + 1 / √δ) * ε) ∧
      (extRegion M a r₀ uf ∩ cauchyHorizon M a).Nonempty ∧
      extRegion M a r₀ uf ∩ cauchyHorizon M a ⊆ closure (devRegion M a r₀ uf) \ devRegion M a r₀ uf ∧
      C0Extendible g := by
  obtain ⟨ε₁, hε₁, hstab⟩ := exists_lorentz_radius ha haM
  have hC : (0 : ℝ) < 1 + 1 / √δ := by positivity
  refine ⟨ε₁ / (1 + 1 / √δ), by positivity, fun ε hε hεle k g hdec ↦ ?_⟩
  have hM : 0 ≤ M := (abs_nonneg a).trans haM.le
  have hsub := devRegion_subset_extRegion ha haM r₀ uf
  have hdom := extRegion_subset_kerrDomain ha haM r₀ uf
  have hKs : ∀ p ∈ extRegion M a r₀ uf, ∀ v w, kerrG (-1) M a p v w = kerrG (-1) M a p w v :=
    fun p hp ↦ (isLorentzForm_kerrG (by norm_num) hM (hdom hp)).1
  have hcont : ContinuousOn (fun p ↦ g.toField p - kerrG (-1) M a p) (devRegion M a r₀ uf) :=
    continuousOn_sub' g.contDiffOn_toField.continuousOn
      ((contDiffOn_kerrG (-1) M a).continuousOn.mono (hsub.trans hdom))
  obtain ⟨h', hc', heq, hbd, hsymm⟩ := exists_continuous_extension ha haM hδ hr₀ hε hcont hdec
  have hsymm' := hsymm fun p hp v w ↦ by
    simp only [sub_apply]
    rw [(g.isLorentzForm_toField hp).1 v w, hKs p (hsub hp) v w]
  have hbd' : ∀ p ∈ extRegion M a r₀ uf, ‖h' p‖ ≤ ε₁ := fun p hp ↦ (hbd p hp).trans <| by
    calc (1 + 1 / √δ) * ε ≤ (1 + 1 / √δ) * (ε₁ / (1 + 1 / √δ)) := by gcongr
      _ = ε₁ := by field_simp
  have hL : ∀ p ∈ extRegionO M a r₀ uf, IsLorentzForm (kerrG (-1) M a p + h' p) := fun p hp ↦ by
    refine hstab p hp.1 _ (fun v w ↦ ?_) (norm_add_sub_le' (E := Form) (hbd' p hp))
    simp only [add_apply]
    rw [hKs p hp v w, hsymm' p hp v w]
  have hG : ContDiffOn ℝ 0 (fun p ↦ kerrG (-1) M a p + h' p) (extRegionO M a r₀ uf) :=
    contDiffOn_zero.2 (continuousOn_add' ((contDiffOn_kerrG (-1) M a).continuousOn.mono hdom) hc')
  let g' : LorentzMetric 0 (extRegionO M a r₀ uf) := LorentzMetric.ofField _ _ hL hG
  have hg' : ∀ p ∈ extRegion M a r₀ uf, g'.toField p = kerrG (-1) M a p + h' p := fun p hp ↦
    LorentzMetric.ofField_toField _ _ hL hG hp
  have hiso : IsIsometricEmbedding g g' (Opens.inclusion (devRegion_le_extRegion ha haM r₀ uf)) := by
    refine isIsometricEmbedding_of_field g g' id contDiffOn_id (fun p hp ↦ hsub hp)
      (injOn_id _) ?_
    intro p hp v w
    rw [fderiv_id, id, hg' p (hsub hp), heq hp]
    simp
  have hne : (extRegion M a r₀ uf ∩ cauchyHorizon M a).Nonempty := by
    obtain ⟨q, hq, hu⟩ := exists_mem_cauchyHorizon ha haM (uf - 1)
    have hq' : kerrR a q = rMinus M a := hq
    have := rMinus_pos ha haM
    exact ⟨q, ⟨by rw [hq']; linarith, by rw [hq']; exact hr₀.1, by rw [hu]; linarith⟩, hq⟩
  have hnot : ∀ q ∈ cauchyHorizon M a, q ∉ devRegion M a r₀ uf := fun q hq hq' ↦
    absurd (show kerrR a q = rMinus M a from hq) hq'.1.ne'
  refine ⟨⟨g', hiso, fun p hp ↦ ?_⟩, hne, fun q hq ↦ ⟨?_, hnot q hq.2⟩, ?_⟩
  · rw [hg' p hp]
    exact norm_add_sub_le' (E := Form) (hbd p hp)
  · have hq' : kerrR a q = rMinus M a := hq.2
    have hpos : 0 < kerrR a q := hq' ▸ rMinus_pos ha haM
    refine ray_mem_closure ha haM hq.2 ⟨r₀, hr₀.1, fun r hr ↦ ?_⟩
    have h := kerrR_ksPt (a := a) (σ := -1) (t := r - retardedU a q) (by norm_num)
      ((rMinus_pos ha haM).trans hr.1) (kerrN_norm (σ := -1) (by norm_num) hpos)
    refine ⟨by rw [ray, h]; exact hr.1, by rw [ray, h]; exact hr.2, ?_⟩
    have h0 : ray a (retardedU a q) r (kerrN (-1) a q) 0 = r - retardedU a q := by simp [ray, ksPt]
    rw [retardedU, h0, ray, h]
    simpa using hq.1.2.2
  · refine c0Extendible_of_embedding (isConnected_extRegion ha haM hr₀ uf) g g' _ hiso ?_
    intro huniv
    obtain ⟨q, hq, hqc⟩ := hne
    obtain ⟨x, hx⟩ := huniv.superset (mem_univ (⟨q, hq⟩ : extRegionO M a r₀ uf))
    have : (x : E4) = q := congrArg Subtype.val hx
    exact hnot q hqc (this ▸ x.2)

end KerrCH
