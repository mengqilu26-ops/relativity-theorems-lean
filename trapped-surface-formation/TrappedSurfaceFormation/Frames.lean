import TrappedSurfaceFormation.Defs

/-!
# Coordinate frames on `𝓜 = ℝ × ℝ × S²`

Basic facts on the vector fields used in the computations: the extension `fld p z` of a tangent
vector `z ∈ T_p 𝓜` with constant coordinates in the chart at `p`.

The computations go through two facts. The differential of the chart at `p` maps `fld p z` to the
constant `z` (`frames_mfderiv_fld`), and it is block diagonal with respect to `ℝ × ℝ × S²`
(`frames_mfderiv_extChartAt`), so the components of `fld p z` along `ℝ × ℝ` are constant
(`frames_fld_eq`).
-/

open Bundle Set Filter Topology VectorField
open scoped Manifold ContDiff

noncomputable section

namespace ShortPulse

open Lorentzian

/-- The vector field with constant coordinates, in the chart at `p`, extending `z ∈ T_p 𝓜`. -/
def fld (p : Cyl) (z : TangentSpace IC p) : Π q : Cyl, TangentSpace IC q :=
  FiberBundle.extend (ℝ × ℝ × E2) z

theorem fld_self (p : Cyl) (z : TangentSpace IC p) : fld p z p = z := by
  simp [fld]

/-- The domain of the chart at `p` is `ℝ × ℝ × U`, with `U` the domain of the chart of `S²`. -/
theorem frames_mem_source {p q : Cyl} :
    q ∈ (chartAt (ModelProd ℝ (ModelProd ℝ E2)) p).source ↔
      q.2.2 ∈ (chartAt E2 p.2.2).source := by
  simp [prodChartedSpace_chartAt]

/-- The value at `p` in the trivialization at `p`. -/
theorem frames_triv_self (p : Cyl) (z : TangentSpace IC p) :
    (trivializationAt (ℝ × ℝ × E2) (TangentSpace IC : Cyl → Type _) p ⟨p, z⟩).2 = z := by
  exact (tangentBundleCore IC Cyl).coordChange_self (achart _ p) p (mem_chart_source _ p) z

/-- `fld p z` is the field whose image under the differential of the chart at `p` is `z`. -/
theorem frames_mfderiv_fld (p : Cyl) (z : TangentSpace IC p) {q : Cyl}
    (hq : q ∈ (chartAt (ModelProd ℝ (ModelProd ℝ E2)) p).source) :
    mfderiv IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) q (fld p z q) = z := by
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hq]
  have hq' : q ∈ (trivializationAt (ℝ × ℝ × E2) (TangentSpace IC : Cyl → Type _) p).baseSet := hq
  have := (trivializationAt (ℝ × ℝ × E2)
    (TangentSpace IC : Cyl → Type _) p).continuousLinearMapAt_symmL
    (R := ℝ) hq' z
  conv_rhs => rw [← this]
  unfold fld FiberBundle.extend
  rw [frames_triv_self]
  exact congrArg _ (Trivialization.symmL_apply (R := ℝ) _ hq' z).symm

/-- The chart at `p` is the product of the identities and the chart of `S²` at `p.2.2`. -/
theorem frames_extChartAt (p q : Cyl) :
    extChartAt IC p q = (q.1, q.2.1, extChartAt (𝓡 2) p.2.2 q.2.2) := by
  simp

/-- The differential of the chart at `p` is block diagonal. -/
theorem frames_mfderiv_extChartAt {p q : Cyl}
    (hq : q.2.2 ∈ (chartAt E2 p.2.2).source) (a b : ℝ) (c : TangentSpace (𝓡 2) q.2.2) :
    mfderiv IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) q ((a, b, c) : ℝ × ℝ × E2) =
      ((a, b, mfderiv (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) p.2.2) q.2.2 c) : ℝ × ℝ × E2) := by
  have h : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) p.2.2) q.2.2 _ :=
    (mdifferentiableAt_extChartAt hq).hasMFDerivAt
  have h1 : HasMFDerivAt IC 𝓘(ℝ, ℝ) (fun q : Cyl ↦ q.1) q
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × E2)) := hasMFDerivAt_fst q
  have h2 : HasMFDerivAt IC (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q : Cyl ↦ q.2) q
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2)) :=
    hasMFDerivAt_snd q
  have h3 : HasMFDerivAt IC 𝓘(ℝ, ℝ) (fun q : Cyl ↦ q.2.1) q _ :=
    (hasMFDerivAt_fst q.2).comp q h2
  have h4 : HasMFDerivAt IC (𝓡 2) (fun q : Cyl ↦ q.2.2) q _ :=
    (hasMFDerivAt_snd q.2).comp q h2
  have h5 : HasMFDerivAt IC 𝓘(ℝ, E2) (fun q : Cyl ↦ extChartAt (𝓡 2) p.2.2 q.2.2) q _ :=
    h.comp q h4
  have h6 : HasMFDerivAt IC 𝓘(ℝ, ℝ × ℝ × E2)
      (fun q : Cyl ↦ (q.1, q.2.1, extChartAt (𝓡 2) p.2.2 q.2.2)) q
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × E2)).prod
        (((ContinuousLinearMap.fst ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2))).prod
          (ContinuousLinearMap.comp
            (show E2 →L[ℝ] E2 from mfderiv (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) p.2.2) q.2.2)
            ((ContinuousLinearMap.snd ℝ ℝ E2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E2)))))) :=
    ⟨h1.1.prodMk (h3.1.prodMk h5.1), h1.2.prodMk (h3.2.prodMk h5.2)⟩
  have h7 : (extChartAt IC p : Cyl → ℝ × ℝ × E2) =
      fun q : Cyl ↦ (q.1, q.2.1, extChartAt (𝓡 2) p.2.2 q.2.2) :=
    funext (frames_extChartAt p)
  rw [h7, h6.mfderiv]
  rfl


/-- `fld p z` in the product decomposition: the components of `z` along `ℝ × ℝ` are unchanged. -/
theorem frames_fld_eq (p : Cyl) (z : ℝ × ℝ × E2) {q : Cyl}
    (hq : q.2.2 ∈ (chartAt E2 p.2.2).source) (c : TangentSpace (𝓡 2) q.2.2)
    (hc : mfderiv (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) p.2.2) q.2.2 c = z.2.2) :
    fld p z q = ((z.1, z.2.1, c) : ℝ × ℝ × E2) := by
  have hq' := frames_mem_source.2 hq
  have hinj : Function.Injective (mfderiv IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) q) :=
    (isInvertible_mfderiv_extChartAt (I := IC) (by simpa using hq)).injective
  apply hinj
  rw [frames_mfderiv_fld p z hq', frames_mfderiv_extChartAt hq, hc]

theorem frames_eventually_source (p : Cyl) :
    ∀ᶠ q : Cyl in 𝓝 p, q.2.2 ∈ (chartAt E2 p.2.2).source := by
  have h := (chartAt (ModelProd ℝ (ModelProd ℝ E2)) p).open_source.mem_nhds (mem_chart_source _ p)
  filter_upwards [h] with q hq using frames_mem_source.1 hq

theorem contMDiffAt_fld (p : Cyl) (z : TangentSpace IC p) :
    ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
      (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (fld p z q))
      p :=
  FiberBundle.contMDiffAt_extend IC (ℝ × ℝ × E2) z

theorem fld_dv (p : Cyl) : ∀ᶠ q in 𝓝 p, fld p (dv p) q = dv q := by
  filter_upwards [frames_eventually_source p] with q hq
  exact frames_fld_eq p (0, 1, 0) hq 0 (map_zero _)

theorem fld_du (p : Cyl) : ∀ᶠ q in 𝓝 p,
    fld p (((1, 0, 0) : ℝ × ℝ × E2) : TangentSpace IC p) q = ((1, 0, 0) : ℝ × ℝ × E2) := by
  filter_upwards [frames_eventually_source p] with q hq
  exact frames_fld_eq p (1, 0, 0) hq 0 (map_zero _)

theorem fld_ang (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2) (u v : ℝ) :
    fld p (ang p w) (u, v, p.2.2) = ang (u, v, p.2.2) w := by
  refine frames_fld_eq p (0, 0, w) (q := (u, v, p.2.2)) (mem_chart_source _ _) w ?_
  exact congrArg (fun L : E2 →L[ℝ] E2 ↦ L w) (mfderiv_extChartAt_self (I := 𝓡 2) (x := p.2.2))

theorem fld_ang_tangent (p : Cyl) (w : TangentSpace (𝓡 2) p.2.2) :
    ∀ᶠ q in 𝓝 p, ∃ w' : TangentSpace (𝓡 2) q.2.2, fld p (ang p w) q = ang q w' := by
  filter_upwards [frames_eventually_source p] with q hq
  obtain ⟨w', hw'⟩ : ∃ w' : TangentSpace (𝓡 2) q.2.2,
      mfderiv (𝓡 2) 𝓘(ℝ, E2) (extChartAt (𝓡 2) p.2.2) q.2.2 w' = (w : E2) :=
    (isInvertible_mfderiv_extChartAt (I := 𝓡 2) (by simpa using hq)).surjective _
  exact ⟨w', frames_fld_eq p (0, 0, w) hq w' hw'⟩

/-- The constant vector field `z` on the model space. -/
def framesConst (z : ℝ × ℝ × E2) : Π x : ℝ × ℝ × E2, TangentSpace 𝓘(ℝ, ℝ × ℝ × E2) x :=
  fun _ ↦ z

/-- `fld p z` is the pullback, under the chart at `p`, of the constant field `z`. -/
theorem frames_fld_eq_mpullback (p : Cyl) (z : TangentSpace IC p) {q : Cyl}
    (hq : q ∈ (chartAt (ModelProd ℝ (ModelProd ℝ E2)) p).source) :
    fld p z q = mpullback IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) (framesConst z) q := by
  have hinv : (mfderiv IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) q).IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := IC) (by simpa using hq)
  rw [mpullback_apply]
  exact ((hinv.inverse_apply_eq).2 (frames_mfderiv_fld p z hq).symm).symm

/-- Constant vector fields commute. -/
theorem frames_mlieBracket_const (z z' : ℝ × ℝ × E2) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ × E2) (framesConst z) (framesConst z') = 0 := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  ext1 x
  have h (z : ℝ × ℝ × E2) : fderivWithin ℝ (fun _ : ℝ × ℝ × E2 ↦ z) univ x = 0 :=
    fderivWithin_const_apply z
  change fderivWithin ℝ (fun _ : ℝ × ℝ × E2 ↦ z') univ x z -
    fderivWithin ℝ (fun _ : ℝ × ℝ × E2 ↦ z) univ x z' = 0
  rw [h, h, _root_.zero_apply, _root_.zero_apply, sub_zero]

/-- Constant vector fields are differentiable. -/
theorem frames_mdifferentiableAt_const (z x : ℝ × ℝ × E2) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × E2) (𝓘(ℝ, ℝ × ℝ × E2).prod 𝓘(ℝ, ℝ × ℝ × E2))
      (fun y ↦ TotalSpace.mk' (ℝ × ℝ × E2) y (framesConst z y)) x := by
  have hx : x ∈ (trivializationAt (ℝ × ℝ × E2) (TangentSpace 𝓘(ℝ, ℝ × ℝ × E2)) x).baseSet := by
    simp
  rw [(trivializationAt (ℝ × ℝ × E2) (TangentSpace 𝓘(ℝ, ℝ × ℝ × E2))
    x).mdifferentiableAt_section_iff 𝓘(ℝ, ℝ × ℝ × E2) (framesConst z) hx]
  simp only [trivializationAt_model_space_apply]
  exact mdifferentiableAt_const (c := z)

/-- The pullbacks of constant fields under the chart at `p` commute. -/
theorem frames_mlieBracket_mpullback (p : Cyl) (z z' : ℝ × ℝ × E2) {q : Cyl}
    (hq : q ∈ (chartAt (ModelProd ℝ (ModelProd ℝ E2)) p).source) :
    mlieBracket IC (mpullback IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) (framesConst z))
      (mpullback IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) (framesConst z')) q = 0 := by
  have hf : ContMDiffAt IC 𝓘(ℝ, ℝ × ℝ × E2) ∞ (extChartAt IC p) q :=
    contMDiffAt_extChartAt' hq
  rw [← mpullback_mlieBracket (frames_mdifferentiableAt_const z _)
    (frames_mdifferentiableAt_const z' _) hf (by simp), frames_mlieBracket_const, mpullback_zero]
  rfl

theorem mlieBracket_fld (p : Cyl) (z z' : TangentSpace IC p) :
    ∀ᶠ q in 𝓝 p, mlieBracket IC (fld p z) (fld p z') q = 0 := by
  have hs := (chartAt (ModelProd ℝ (ModelProd ℝ E2)) p).open_source
  filter_upwards [hs.mem_nhds (mem_chart_source _ p)] with q hq
  have hev (z : TangentSpace IC p) : fld p z =ᶠ[𝓝 q]
      mpullback IC 𝓘(ℝ, ℝ × ℝ × E2) (extChartAt IC p) (framesConst z) := by
    filter_upwards [hs.mem_nhds hq] with q' hq' using frames_fld_eq_mpullback p z hq'
  rw [(hev z).mlieBracket_vectorField_eq (hev z')]
  exact frames_mlieBracket_mpullback p z z' hq

theorem contMDiff_dv :
    ContMDiff IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
      (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (dv q)) := by
  intro p
  refine (contMDiffAt_fld p (dv p)).congr_of_eventuallyEq ?_
  filter_upwards [fld_dv p] with q hq
  rw [hq]

theorem contMDiff_sphereAt (u v : ℝ) : ContMDiff (𝓡 2) IC ∞ (sphereAt u v) :=
  contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)

theorem mfderiv_sphereAt (u v : ℝ) (θ : S2) (w : TangentSpace (𝓡 2) θ) :
    mfderiv (𝓡 2) IC (sphereAt u v) θ w = ang (u, v, θ) w := by
  have h : HasMFDerivAt (𝓡 2) IC (sphereAt u v) θ _ :=
    (hasMFDerivAt_const u θ).prodMk ((hasMFDerivAt_const v θ).prodMk (hasMFDerivAt_id θ))
  rw [h.mfderiv]
  rfl

theorem isEmbedding_sphereAt (u v : ℝ) : Topology.IsEmbedding (sphereAt u v) :=
  (isEmbedding_prodMkRight u).comp (isEmbedding_prodMkRight v)

/-- The derivative of a function in the direction `∂_v`. -/
theorem mfderiv_dv {F : Cyl → ℝ} {p : Cyl} (hF : MDifferentiableAt IC 𝓘(ℝ, ℝ) F p) :
    HasDerivAt (fun s ↦ F (p.1, s, p.2.2)) (mfderiv IC 𝓘(ℝ, ℝ) F p (dv p)) p.2.1 := by
  have h : HasMFDerivAt 𝓘(ℝ, ℝ) IC (fun s : ℝ ↦ ((p.1, s, p.2.2) : Cyl)) p.2.1 _ :=
    (hasMFDerivAt_const p.1 p.2.1).prodMk
      ((hasMFDerivAt_id p.2.1).prodMk (hasMFDerivAt_const p.2.2 p.2.1))
  have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ F (p.1, s, p.2.2)) p.2.1 _ :=
    HasMFDerivAt.comp p.2.1 (g := F) hF.hasMFDerivAt h
  let L : ℝ →L[ℝ] ℝ := (mfderiv IC 𝓘(ℝ, ℝ) F p).comp
    ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E2)))
  have h'' : HasFDerivAt (fun s ↦ F (p.1, s, p.2.2)) L p.2.1 := h'.hasFDerivAt
  exact h''.hasDerivAt

variable (S : Spacetime IC Cyl)

/-- The metric product of two smooth vector fields is smooth. -/
theorem contMDiffAt_metric {X Y : Π q : Cyl, TangentSpace IC q} {p : Cyl}
    (hX : ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
      (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (X q)) p)
    (hY : ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ × ℝ × E2)) ∞
      (fun q ↦ TotalSpace.mk' (ℝ × ℝ × E2) (E := (TangentSpace IC : Cyl → Type _)) q (Y q)) p) :
    ContMDiffAt IC 𝓘(ℝ, ℝ) ∞ (fun q ↦ S.g q (X q) (Y q)) p := by
  have : ContMDiffAt IC (IC.prod 𝓘(ℝ, ℝ)) ∞
      (fun q ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial Cyl ℝ) q (S.g q (X q) (Y q))) p := by
    exact ContMDiffAt.clm_bundle_apply₂ (F₁ := ℝ × ℝ × E2) (F₂ := ℝ × ℝ × E2) (F₃ := ℝ)
      (E₁ := (TangentSpace IC : Cyl → Type _)) (E₂ := (TangentSpace IC : Cyl → Type _))
      (E₃ := Bundle.Trivial Cyl ℝ) (b := fun q ↦ q) (ψ := fun q ↦ S.g q) (v := X) (w := Y)
      (S.contMDiff p) hX hY
  simp only [contMDiffAt_totalSpace] at this
  exact this.2

/-- At a fixed `θ`, the Gram matrix of the induced metric is smooth in `(u, v)`. -/
theorem contDiff_gram (θ : S2) (i j : Fin 2) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ gram S (z.1, z.2, θ) i j) := by
  rw [contDiff_iff_contDiffAt]
  intro z₀
  let p : Cyl := (z₀.1, z₀.2, θ)
  have hg := contMDiffAt_metric S (contMDiffAt_fld p (ang p (bas θ i)))
    (contMDiffAt_fld p (ang p (bas θ j)))
  have hι : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) IC ∞ (fun z : ℝ × ℝ ↦ ((z.1, z.2, θ) : Cyl)) z₀ :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (contDiff_snd.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
  have h := (ContMDiffAt.comp z₀ (g := fun q : Cyl ↦ S.g q (fld p (ang p (bas θ i)) q)
    (fld p (ang p (bas θ j)) q)) hg hι).contDiffAt
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  change S.g (z.1, z.2, θ) (ang (z.1, z.2, θ) (bas θ i)) (ang (z.1, z.2, θ) (bas θ j)) =
    S.g (z.1, z.2, θ) (fld p (ang p (bas θ i)) (z.1, z.2, θ))
      (fld p (ang p (bas θ j)) (z.1, z.2, θ))
  have h1 := fld_ang p (bas θ i) z.1 z.2
  have h2 := fld_ang p (bas θ j) z.1 z.2
  exact (congrArg₂ (fun a b ↦ S.g (z.1, z.2, θ) a b) h1 h2).symm

end ShortPulse
