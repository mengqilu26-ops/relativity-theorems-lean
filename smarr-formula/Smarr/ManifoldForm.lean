import Smarr.ManifoldNaturality
/-!
# The Komar form pulled back to the slice is a smooth closed two-form
-/
open Matrix MeasureTheory Filter Topology
open scoped ContDiff Manifold
noncomputable section
namespace Smarr.Mfd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold 𝓘(ℝ, R4) ∞ M]

/-- `push` with values in `ℝ⁴`. -/
def pushL (Φ : R3 → M) (x : R3) : R3 →L[ℝ] R4 := mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R4) Φ x

lemma fderiv_chart_comp {N : Set R3} {Φ : R3 → M} (hN : IsOpen N)
    (hΦ : ContMDiffOn 𝓘(ℝ, R3) 𝓘(ℝ, R4) ∞ Φ N) {e : OpenPartialHomeomorph M R4}
    (he : e ∈ atlas R4 M) {x : R3} (hx : x ∈ N) (hxe : Φ x ∈ e.source) :
    fderiv ℝ (e ∘ Φ) x = (dch e (Φ x)).comp (pushL Φ x) := by
  have := isManifold_one (M := M)
  have h1 : MDifferentiableAt 𝓘(ℝ, R3) 𝓘(ℝ, R4) Φ x :=
    ((hΦ x hx).contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by norm_num)
  have h2 := mdifferentiableAt_atlas (I := 𝓘(ℝ, R4)) he hxe
  have h3 := mfderiv_comp x h2 h1
  rw [mfderiv_eq_fderiv] at h3
  exact h3

lemma contDiffAt_chart_comp {N : Set R3} {Φ : R3 → M} (hN : IsOpen N)
    (hΦ : ContMDiffOn 𝓘(ℝ, R3) 𝓘(ℝ, R4) ∞ Φ N) {e : OpenPartialHomeomorph M R4}
    (he : e ∈ atlas R4 M) {x : R3} (hx : x ∈ N) (hxe : Φ x ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ Φ) x := by
  have h2 := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, R4)) (n := ∞)
    (IsManifold.subset_maximalAtlas he) hxe
  exact (h2.comp x ((hΦ x hx).contMDiffAt (hN.mem_nhds hx))).contDiffAt

theorem exists_twoForm (S : OrientedSpacetime M) {ζ : VField M}
    (hζ : OrientedSpacetime.IsSmoothField ζ) (hK : S.IsKilling ζ) {N : Set R3} {Φ : R3 → M}
    (hN : IsOpen N) (hExt : Ext ⊆ N) (hΦ : ContMDiffOn 𝓘(ℝ, R3) 𝓘(ℝ, R4) ∞ Φ N)
    (hvac : ∀ x ∈ Ext, S.IsRicciFlatAt (Φ x)) :
    ∃ β : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ β N ∧
      (∀ x ∈ N, ∀ u v, β x ![u, v]
        = S.komar ζ (Φ x) (OrientedSpacetime.push Φ x u) (OrientedSpacetime.push Φ x v)) ∧
      ∀ x ∈ Ext, extDeriv β x = 0 := by
  have hloc : ∀ e : OpenPartialHomeomorph M R4, e ∈ atlas R4 M → ∃ K : R4 → R4 [⋀^Fin 2]→L[ℝ] ℝ,
      (∀ y u v, K y ![u, v] = hodge2 (volIn S e y) (metricIn S.g e y)
        (dFlat (metricIn S.g e) (fieldIn ζ e) y) u v) ∧
      ContDiffOn ℝ ∞ K e.target ∧
      ∀ y ∈ e.target, (∀ b c, ricci (metricIn S.g e) b c y = 0) → extDeriv K y = 0 :=
    fun e he => exists_closed_komarForm e.target e.open_target (metricIn S.g e) (fieldIn ζ e)
      (volIn S e) (S.smooth_g e he) (fun y _ => metricIn_symm S e y) (S.smooth_vol e he)
      (fun y _ => volIn_sq S e y) (fun y hy => volIn_ne_zero S he hy) (hζ e he) (hK e he)
  choose! K hKv hKs hKc using hloc
  let pb : OpenPartialHomeomorph M R4 → R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ := fun e x =>
    (K e (e (Φ x))).compContinuousLinearMap (fderiv ℝ (e ∘ Φ) x)
  have hpb : ∀ e ∈ atlas R4 M, ∀ x ∈ N, Φ x ∈ e.source → ∀ u v, pb e x ![u, v]
      = S.komar ζ (Φ x) (OrientedSpacetime.push Φ x u) (OrientedSpacetime.push Φ x v) := by
    intro e he x hx hxe u v
    have h1 := komar_eq S hζ he hxe (pushL Φ x u) (pushL Φ x v)
    refine Eq.trans ?_ h1.symm
    simp only [pb]
    rw [compContinuousLinearMap_pair, hKv e he, fderiv_chart_comp hN hΦ he hx hxe]
    rfl
  let β : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ := fun x => pb (chartAt R4 (Φ x)) x
  have hβ : ∀ x ∈ N, ∀ u v, β x ![u, v]
      = S.komar ζ (Φ x) (OrientedSpacetime.push Φ x u) (OrientedSpacetime.push Φ x v) :=
    fun x hx => hpb _ (chart_mem_atlas R4 _) x hx (mem_chart_source R4 _)
  have hev : ∀ x₀ ∈ N, β =ᶠ[𝓝 x₀] pb (chartAt R4 (Φ x₀)) := by
    intro x₀ hx₀
    have h1 : ∀ᶠ x in 𝓝 x₀, Φ x ∈ (chartAt R4 (Φ x₀)).source :=
      ((hΦ.continuousOn.continuousAt (hN.mem_nhds hx₀)).eventually
        ((chartAt R4 (Φ x₀)).open_source.mem_nhds (mem_chart_source R4 _)))
    filter_upwards [h1, hN.mem_nhds hx₀] with x hx hxN
    exact twoForm_ext fun u v => by rw [hβ x hxN, hpb _ (chart_mem_atlas R4 _) x hxN hx]
  refine ⟨β, fun x₀ hx₀ => ContDiffAt.contDiffWithinAt ?_, hβ, fun x₀ hx₀ => ?_⟩
  · have he := chart_mem_atlas R4 (Φ x₀)
    have hs := mem_chart_source R4 (Φ x₀)
    have hc := contDiffAt_chart_comp hN hΦ he hx₀ hs
    refine ContDiffAt.congr_of_eventuallyEq ?_ (hev x₀ hx₀)
    refine contDiffAt_pullback ?_ (hc.fderiv_right (m := ∞) (by norm_num))
    exact (((hKs _ he).contDiffAt
      ((chartAt R4 (Φ x₀)).open_target.mem_nhds ((chartAt R4 (Φ x₀)).map_source hs))).comp x₀ hc)
  · have hxN := hExt hx₀
    have he := chart_mem_atlas R4 (Φ x₀)
    have hs := mem_chart_source R4 (Φ x₀)
    have hc := contDiffAt_chart_comp hN hΦ he hxN hs
    have ht := (chartAt R4 (Φ x₀)).map_source hs
    rw [(hev x₀ hxN).extDeriv_eq]
    have h1 := extDeriv_pullback (f := chartAt R4 (Φ x₀) ∘ Φ) (x := x₀)
      (((hKs _ he).contDiffAt ((chartAt R4 (Φ x₀)).open_target.mem_nhds ht)).differentiableAt
        (by norm_num)) hc (by simp)
    refine h1.trans ?_
    rw [Function.comp_apply, hKc _ he _ ht (hvac x₀ hx₀ _ he hs)]
    ext v
    rfl

end Smarr.Mfd
