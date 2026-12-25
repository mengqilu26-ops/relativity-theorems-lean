import ZerothLaw.CoordField
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Local regularity of the connection and metric calculus near a point

`VReg p X` says that the vector field `X` is `C^∞` on a neighbourhood of `p`. The Levi-Civita
connection of a `Spacetime` preserves such fields; the metric pairing of two of them is `C^∞` near
`p`.
-/

open Bundle FiberBundle VectorField Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

open Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- `X` is `C^∞` on a neighbourhood of `p`. -/
def VReg (p : M) (X : Π x : M, TangentSpace I x) : Prop := ∀ᶠ q in 𝓝 p, CMDiffAt ∞ (T% X) q

variable (I) in
/-- `h` is `C^∞` on a neighbourhood of `p`. -/
def FReg (p : M) (h : M → ℝ) : Prop := ∀ᶠ q in 𝓝 p, CMDiffAt ∞ h q

theorem VReg.eventually {p : M} {X : Π x : M, TangentSpace I x} (h : VReg p X) :
    ∀ᶠ q in 𝓝 p, VReg q X := eventually_eventually_nhds.2 h

theorem VReg.mdiffAt {p : M} {X : Π x : M, TangentSpace I x} (h : VReg p X) :
    MDiffAt (T% X) p := h.self_of_nhds.mdifferentiableAt (by simp)

theorem FReg.eventually {p : M} {h : M → ℝ} (hh : FReg I p h) :
    ∀ᶠ q in 𝓝 p, FReg I q h := eventually_eventually_nhds.2 hh

theorem FReg.mdiffAt {p : M} {h : M → ℝ} (hh : FReg I p h) :
    MDiffAt h p := hh.self_of_nhds.mdifferentiableAt (by simp)

theorem vreg_extend {p : M} (v : TangentSpace I p) : VReg p (extend E v) := by
  obtain ⟨s, hs, h⟩ := exists_contMDiffOn_extend (k := ∞) I E v
  filter_upwards [eventually_mem_nhds_iff.2 hs] with q hq using h.contMDiffAt hq

theorem VReg.add {p : M} {X Y : Π x : M, TangentSpace I x} (hX : VReg p X) (hY : VReg p Y) :
    VReg p (X + Y) := by
  filter_upwards [hX, hY] with q h1 h2 using h1.add_section h2

variable (S : Spacetime I M)

/-- The connection only depends on the germ. -/
theorem cov_congr {q : M} {σ τ : Π x : M, TangentSpace I x} (hσ : MDiffAt (T% σ) q)
    (h : ∀ᶠ y in 𝓝 q, σ y = τ y) : S.connection σ q = S.connection τ q := by
  have hτ : MDiffAt (T% τ) q := by
    refine hσ.congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    simp only [hy]
  exact S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hτ univ_mem h

/-- `∇_X σ` is smooth near `p` when `X` and `σ` are. -/
theorem VReg.cov [T2Space M] {p : M} {X σ : Π x : M, TangentSpace I x}
    (hX : VReg p X) (hσ : VReg p σ) : VReg p (fun y ↦ S.connection σ y (X y)) := by
  obtain ⟨U, hUσ, hUo, hpU⟩ := eventually_nhds_iff.1 hσ
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.1
    (hUo.mem_nhds hpU)
  have hglob : CMDiff ∞ (T% ((χ : M → ℝ) • σ)) :=
    ContMDiffOn.smul_section_of_tsupport χ.contMDiff.contMDiffOn hUo hχ
      (fun q hq ↦ (hUσ q hq).contMDiffWithinAt)
  have hc := S.connection_contMDiff.contMDiff.contMDiff (σ := (χ : M → ℝ) • σ)
    (by simpa using hglob.contMDiffOn)
  have h1 : ∀ᶠ q in 𝓝 p, ∀ᶠ y in 𝓝 q, χ y = 1 := eventually_eventually_nhds.2 χ.eventuallyEq_one
  have h2 : ∀ᶠ q in 𝓝 p, S.connection ((χ : M → ℝ) • σ) q = S.connection σ q := by
    filter_upwards [h1, hσ] with q hq1 hq2
    refine (cov_congr S (hq2.mdifferentiableAt (by simp)) ?_).symm
    filter_upwards [hq1] with y hy
    simp [hy]
  filter_upwards [hX, eventually_eventually_nhds.2 h2] with q hq1 hq2
  have h3 : CMDiffAt ∞ (T% (fun y ↦ S.connection ((χ : M → ℝ) • σ) y (X y))) q :=
    ContMDiffAt.clm_bundle_apply (hc.contMDiffAt univ_mem) hq1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hq2] with y hy
  simp only [hy]

/-- The metric pairing of fields smooth near `p` is smooth near `p`. -/
theorem VReg.g {p : M} {X Y : Π x : M, TangentSpace I x}
    (hX : VReg p X) (hY : VReg p Y) : FReg I p (fun y ↦ S.g y (X y) (Y y)) := by
  filter_upwards [hX, hY] with q h1 h2
  have h3 : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Trivial M ℝ) y (S.g y (X y) (Y y))) q :=
    ContMDiffAt.clm_bundle_apply₂ (F₁ := E) (F₂ := E) S.contMDiff.contMDiffAt h1 h2
  simp only [contMDiffAt_totalSpace] at h3
  exact h3.2

theorem d_g {q : M} {X Y : Π x : M, TangentSpace I x}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) (v : TangentSpace I q) :
    d% (fun y ↦ S.g y (X y) (Y y)) q v
      = S.g q (S.connection X q v) (Y q) + S.g q (X q) (S.connection Y q v) :=
  S.metric_compatible X Y q hX hY v

end ZerothLaw
