import BDNK.Shock.Finish
import BDNK.Shock.Reduce
import BDNK.Main

/-!
# Strong shocks have no C¹ profile in the sharply causal conformal BDNK fluid
-/

noncomputable section
namespace BDNK.Shock
open BDNK

/-- **Strong shocks have no smooth profile.** For every `e ∈ (0,1)` there is `V` such that, whatever the
viscosity scale `η₀ > 0`, no standing shock with upstream velocity `v₋ > V` (spatial part of the
four-velocity) has a C¹ profile. -/
theorem no_profile_of_strong_shock {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    ∃ V : ℝ, ∀ η₀ > 0, ∀ εm vm εp vp : ℝ, V < vm → IsShock (sharpFluid e η₀) εm vm εp vp →
      ¬ ∃ ε v : ℝ → ℝ, IsProfile (sharpFluid e η₀) εm vm εp vp ε v := by
  obtain ⟨W, hW, H⟩ := no_prof he he1
  refine ⟨W + 1, fun η₀ hη εm vm εp vp hV hs => ?_⟩
  rintro ⟨ε, v, hp⟩
  have h1 : W < vm ^ 2 := by nlinarith
  have h2 : 1 / 2 < vm ^ 2 := hW.trans h1
  obtain ⟨h3, h4⟩ := hs.reduce he he1 h2
  exact H _ h1 _ _ _ (pow_pos hs.vp_pos 2) h3 h4 (hp.reduce he he1 hη hs h2)

end BDNK.Shock
