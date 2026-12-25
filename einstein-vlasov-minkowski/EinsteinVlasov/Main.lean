import EinsteinVlasov.Flat
import EinsteinVlasov.CauchySurface
import EinsteinVlasov.Divergence

/-!
# Main theorems

* `massive_background_theorem`, `massless_background_theorem`: every metric with the decay rates of
  the stability theorem and small size is future causally geodesically complete, has the slices
  `{t = τ}` as Cauchy surfaces, and disperses Vlasov matter with compactly supported data. These
  statements have no hypothesis on field equations.
* `minkowskiStability_of_globalDecay`: the stability theorem follows from the global existence of a
  wave gauge development with those decay rates.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section
namespace EinsteinVlasov

/-- A smaller loss is a stronger decay assumption. -/
theorem MetricDecay.mono {g : Spacetime → Bil Spacetime} {ε ε' δ δ' : ℝ} (h : MetricDecay g ε δ)
    (hε : 0 ≤ ε) (hεε' : ε ≤ ε') (hδ : δ ≤ δ') : MetricDecay g ε' δ' := by
  have key : ∀ t : ℝ, 0 ≤ t → ε * (1 + t) ^ δ ≤ ε' * (1 + t) ^ δ' := fun t ht =>
    mul_le_mul hεε' (Real.rpow_le_rpow_of_exponent_le (by linarith) hδ) (by positivity)
      (hε.trans hεε')
  refine ⟨h.symm, h.smooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x ht
    exact (h.h_le t x ht).trans (div_le_div_of_nonneg_right (key t ht) (by positivity))
  · intro t x ht
    exact (h.dh_le t x ht).trans (div_le_div_of_nonneg_right (key t ht) (by positivity))
  · intro t x ht
    exact (h.ddh_le t x ht).trans (div_le_div_of_nonneg_right (key t ht) (by positivity))
  · intro t x ht hx w T U hT
    refine (h.dh_good t x ht hx w T U hT).trans ?_
    gcongr
  · intro t x ht
    exact (h.scaling t x ht).trans (div_le_div_of_nonneg_right (key t ht) (by positivity))
  · intro t x ht a b
    refine (h.rotation t x ht a b).trans ?_
    have := div_le_div_of_nonneg_right (key t ht) (by positivity : (0 : ℝ) ≤ 1 + t + ‖x‖)
    gcongr

/-- Every slice `{t = τ}`, `τ > 0`, is met exactly once by every inextendible causal curve in
`{t > 0}`. -/
def SlicesAreCauchy (g : Spacetime → Bil Spacetime) : Prop :=
  ∀ (γ γ' : ℝ → Spacetime) (a b : ℝ), a < b → IsFutureCausalCurve g γ γ' a b →
    (∀ s ∈ Ioo a b, 0 < (γ s).1) → (¬∃ z : Spacetime, 0 < z.1 ∧ Tendsto γ (𝓝[>] a) (𝓝 z)) →
    (¬∃ z : Spacetime, Tendsto γ (𝓝[<] b) (𝓝 z)) → ∀ τ : ℝ, 0 < τ →
    ∃! s, s ∈ Ioo a b ∧ (γ s).1 = τ

/-- **Decaying backgrounds, massive particles.** -/
theorem massive_background_theorem {m K K' δ : ℝ} (hm : 0 < m) (hK : 0 < K) (hK' : 0 < K')
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8) :
    ∃ ε₀ C c : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < c ∧ c < 1 ∧
      ∀ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (ε F₀ : ℝ),
        0 ≤ ε → ε ≤ ε₀ → MetricDecay g ε δ → IsVlasovSolution m g f →
        (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
        FutureCausallyGeodesicallyComplete g ∧ SlicesAreCauchy g ∧
        (∀ (t : ℝ) (x p : Space), 0 ≤ t → f (t, x) p ≠ 0 → ‖x‖ ≤ K + c * t ∧ ‖p‖ ≤ K' + 1) ∧
        ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
          |energyMomentum m g f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ (-3 : ℝ) := by
  obtain ⟨ε₁, h₁, hcomplete⟩ := futureCausallyGeodesicallyComplete_of_decay
  obtain ⟨ε₂, C, c, h₂, hC, hc, hc', hmatter⟩ := massive_dispersal hm hK hK' hδ hδ'
  refine ⟨min (min ε₁ ε₂) (1 / 100), C, c, by positivity, hC, hc, hc', ?_⟩
  intro g f ε F₀ hε hεε hg hf hsupp hF
  have e₁ : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e₂ : ε ≤ ε₂ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e₃ : ε ≤ 1 / 100 := hεε.trans (min_le_right _ _)
  obtain ⟨hs, hT⟩ := hmatter g f ε F₀ hε e₂ hg hf hsupp hF
  refine ⟨hcomplete g ε δ hε e₁ hδ hδ' hg, ?_, hs, hT⟩
  intro γ γ' a b hab hγ hpos hpast hfut τ hτ
  exact existsUnique_slice hab
    (fun z hz => (hg.norm_sub_eta_le hε (by linarith) hz).trans e₃) hγ hpos hpast hfut hτ

/-- **Decaying backgrounds, massless particles.** -/
theorem massless_background_theorem {K K' δ : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (ε F₀ : ℝ),
        0 ≤ ε → ε ≤ ε₀ → MetricDecay g ε δ → IsVlasovSolution 0 g f →
        (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
        FutureCausallyGeodesicallyComplete g ∧ SlicesAreCauchy g ∧
        (∀ (t : ℝ) (x p : Space), 0 ≤ t → p ≠ 0 → f (t, x) p ≠ 0 →
          |t - ‖x‖| ≤ C * (1 + t) ^ (4 * δ) ∧ ‖p‖ ≤ C * (1 + t) ^ δ) ∧
        ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
          |energyMomentum 0 g f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ (-2 + 10 * δ) := by
  obtain ⟨ε₁, h₁, hcomplete⟩ := futureCausallyGeodesicallyComplete_of_decay
  obtain ⟨ε₂, C, h₂, hC, hmatter⟩ := massless_dispersal hK hK' hδ hδ'
  refine ⟨min (min ε₁ ε₂) (1 / 100), C, by positivity, hC, ?_⟩
  intro g f ε F₀ hε hεε hg hf hsupp hF
  have e₁ : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e₂ : ε ≤ ε₂ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e₃ : ε ≤ 1 / 100 := hεε.trans (min_le_right _ _)
  obtain ⟨hs, hT⟩ := hmatter g f ε F₀ hε e₂ hg hf hsupp hF
  refine ⟨hcomplete g ε δ hε e₁ hδ.le hδ' hg, ?_, hs, hT⟩
  intro γ γ' a b hab hγ hpos hpast hfut τ hτ
  exact existsUnique_slice hab
    (fun z hz => (hg.norm_sub_eta_le hε (by linarith) hz).trans e₃) hγ hpos hpast hfut hτ

/-- Matter decay in the form used in `MinkowskiStability`, for `m > 0` and `m = 0` together. -/
theorem matter_decay {m κ K K' : ℝ} (hm : 0 ≤ m) (hκ : 0 < κ) (hK : 0 < K) (hK' : 0 < K') :
    ∃ ε₀ δ C : ℝ, 0 < ε₀ ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ) (ε F₀ : ℝ),
        0 ≤ ε → ε ≤ ε₀ → MetricDecay g ε δ → IsVlasovSolution m g f →
        (∀ x p, f (0, x) p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K') → (∀ x p, |f (0, x) p| ≤ F₀) →
        ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
          |energyMomentum m g f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ matterRate m κ := by
  rcases hm.eq_or_lt with rfl | hm
  · have hδ : 0 < min (κ / 10) (1 / 8) := by positivity
    obtain ⟨ε₀, C, h₀, hC, h⟩ := massless_dispersal hK hK' hδ (min_le_right _ _)
    refine ⟨ε₀, _, C, h₀, hδ, min_le_right _ _, hC, ?_⟩
    intro g f ε F₀ hε hεε hg hf hsupp hF t x ht μ ν
    refine ((h g f ε F₀ hε hεε hg hf hsupp hF).2 t x ht μ ν).trans ?_
    have hF₀ : 0 ≤ F₀ := (abs_nonneg _).trans (hF 0 0)
    have hexp : -2 + 10 * min (κ / 10) (1 / 8) ≤ matterRate 0 κ := by
      have := min_le_left (κ / 10) (1 / 8 : ℝ)
      simp only [matterRate, lt_irrefl, ite_false]
      linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp)
      (by positivity)
  · obtain ⟨ε₀, C, c, h₀, hC, -, -, h⟩ :=
      massive_dispersal hm hK hK' (by norm_num : (0 : ℝ) ≤ 1 / 8) le_rfl
    refine ⟨ε₀, 1 / 8, C, h₀, by norm_num, le_rfl, hC, ?_⟩
    intro g f ε F₀ hε hεε hg hf hsupp hF t x ht μ ν
    simpa [matterRate, hm] using (h g f ε F₀ hε hεε hg hf hsupp hF).2 t x ht μ ν

/-- **Reduction of the stability theorem to its analytic core.** If small data have a global
development with the metric decay rates `MetricDecay` (this is `GlobalDecayingDevelopment`, the
part of the theorem that is *assumed* here), then the full stability statement holds: the
development is future causally geodesically complete, converges to Minkowski space, and the
energy-momentum tensor decays, for massive and for massless particles. -/
theorem minkowskiStability_of_globalDecay {m : ℝ} (hm : 0 ≤ m)
    (core : GlobalDecayingDevelopment m) : MinkowskiStability m := by
  intro γ κ K K' hγ hγ' hκ hK hK'
  obtain ⟨ε₁, C₁, h₁, hC₁, hcore⟩ := core γ K K' hγ hγ' hK hK'
  obtain ⟨ε₂, δ, C₂, h₂, hδ, hδ', hC₂, hmatter⟩ := matter_decay hm hκ hK hK'
  obtain ⟨ε₃, h₃, hcomplete⟩ := futureCausallyGeodesicallyComplete_of_decay
  refine ⟨min ε₁ (min δ (min ε₂ ε₃) / C₁), max C₁ C₂, by positivity, by positivity, ?_⟩
  intro D ε hD hsupp hε hεε hsmall
  obtain ⟨g, f, hsol, hatt, hdecay⟩ := hcore D ε hD hsupp hε (hεε.trans (min_le_left _ _)) hsmall
  have hCε : 0 ≤ C₁ * ε := by positivity
  have hsmall' : C₁ * ε ≤ min δ (min ε₂ ε₃) := by
    have := hεε.trans (min_le_right _ _)
    rw [le_div_iff₀ hC₁] at this
    linarith
  have e₀ : C₁ * ε ≤ δ := hsmall'.trans (min_le_left _ _)
  have e₂ : C₁ * ε ≤ ε₂ := hsmall'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₃ : C₁ * ε ≤ ε₃ := hsmall'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdecay' : MetricDecay g (C₁ * ε) δ := hdecay.mono hCε le_rfl e₀
  refine ⟨g, f, hsol, hatt, hcomplete g _ δ hCε e₃ hδ.le hδ' hdecay', ?_, ?_⟩
  · intro t x ht
    refine (hdecay.h_le t x ht).trans ?_
    have hC : C₁ * ε ≤ max C₁ C₂ * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le (by linarith) hC) (by positivity)
      (by positivity)
  · intro F₀ hF t x ht μ ν
    have hF₀ : 0 ≤ F₀ := (hD.nonneg_f0 0 0).trans (hF 0 0)
    refine (hmatter g f _ F₀ hCε e₂ hdecay' hsol.toIsVlasovSolution ?_ ?_ t x ht μ ν).trans ?_
    · intro x p hne
      rw [hatt.matter] at hne
      exact hsupp x p hne
    · intro x p
      rw [hatt.matter, abs_of_nonneg (hD.nonneg_f0 x p)]
      exact hF x p
    · have : C₂ ≤ max C₁ C₂ := le_max_right _ _
      gcongr

end EinsteinVlasov
