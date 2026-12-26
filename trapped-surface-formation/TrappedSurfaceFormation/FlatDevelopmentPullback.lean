import MathlibExt.Geometry.Manifold.Lorentzian.Curvature

/-!
# Pullback of a flat spacetime under a local diffeomorphism

Let `Φ : M → V` be a smooth map into a vector space whose differential is invertible at every point,
and `η` a constant form of signature `(-,+,…,+)` on `V`. The pullback of `η` and of the flat
connection of `V` is a `Spacetime` structure on `M`, and its Ricci tensor vanishes.
-/

open Bundle Filter Set VectorField
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ShortPulse.FlatPull

open Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The differential of `f` at `x`, read in the trivialization of the tangent bundle at `x₀`. -/
def rd (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (f : M → V) (x₀ x : M) : E →L[ℝ] V :=
  (mvfderiv I f x).comp ((trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ x)

theorem contMDiffAt_rd {f : M → V} {x₀ : M} (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f x₀) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞ (rd I f x₀) x₀ := by
  have h := hf.mfderiv_const (m := ∞) (by simp)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
  ext v
  simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    TangentBundle.continuousLinearMapAt_model_space]
  rfl

theorem rd_triv (f : M → V) {x₀ x : M}
    (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet)
    (v : TangentSpace I x) :
    rd I f x₀ x ((trivializationAt E (TangentSpace I : M → Type _) x₀ ⟨x, v⟩).2) =
      mvfderiv I f x v := by
  have h := (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL_continuousLinearMapAt
    (R := ℝ) hx v
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply,
    ite_eq_left hx] at h
  exact congrArg (mvfderiv I f x) h

theorem ev_base (x₀ : M) :
    ∀ᶠ x in 𝓝 x₀, x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet :=
  (trivializationAt E (TangentSpace I : M → Type _) x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)

/-- The image `x ↦ dΦ_x (Y x)` of a vector field. -/
def hat (Φ : M → V) (Y : Π x : M, TangentSpace I x) (x : M) : V := mvfderiv I Φ x (Y x)

theorem hat_eventuallyEq (Φ : M → V) (Y : Π x : M, TangentSpace I x) (x₀ : M) :
    hat Φ Y =ᶠ[𝓝 x₀] fun x ↦ rd I Φ x₀ x
      ((trivializationAt E (TangentSpace I : M → Type _) x₀ ⟨x, Y x⟩).2) := by
  filter_upwards [ev_base (I := I) x₀] with x hx
  exact (rd_triv Φ hx (Y x)).symm

theorem contMDiffAt_hat {Φ : M → V} {Y : Π x : M, TangentSpace I x} {x₀ : M}
    (hΦ : ContMDiffAt I 𝓘(ℝ, V) ∞ Φ x₀) (hY : CMDiffAt ∞ (T% Y) x₀) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ (hat Φ Y) x₀ :=
  ((contMDiffAt_rd hΦ).clm_apply (contMDiffAt_totalSpace.1 hY).2).congr_of_eventuallyEq
    (hat_eventuallyEq Φ Y x₀)

theorem mdifferentiableAt_hat {Φ : M → V} {Y : Π x : M, TangentSpace I x} {x₀ : M}
    (hΦ : ContMDiffAt I 𝓘(ℝ, V) ∞ Φ x₀) (hY : MDiffAt (T% Y) x₀) :
    MDifferentiableAt I 𝓘(ℝ, V) (hat Φ Y) x₀ :=
  (((contMDiffAt_rd hΦ).mdifferentiableAt (by simp)).clm_apply
    ((mdifferentiableAt_totalSpace _ _).1 hY).2).congr_of_eventuallyEq
    (hat_eventuallyEq Φ Y x₀)

/-- `Φ` is smooth with invertible differential. -/
structure IsLocal (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (Φ : M → V) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, V) ∞ Φ
  inv : ∀ x, (mvfderiv I Φ x).IsInvertible

variable {Φ : M → V}

/-- The pullback connection: `dΦ (∇_v Y) = D_v (dΦ Y)`. -/
def conn (hΦ : IsLocal I Φ) : CovariantDerivative I E (TangentSpace I : M → Type _) where
  toFun Y x := (mvfderiv I Φ x).inverse.comp (mvfderiv I (hat Φ Y) x)
  isCovariantDerivativeOnUniv :=
    { add := by
        intro Y Z x hY hZ _
        have h : hat Φ (Y + Z) = hat Φ Y + hat Φ Z := by
          funext y; exact map_add (mvfderiv I Φ y) (Y y) (Z y)
        rw [h, mvfderiv_add (mdifferentiableAt_hat (hΦ.smooth x) hY)
          (mdifferentiableAt_hat (hΦ.smooth x) hZ), ContinuousLinearMap.comp_add]
      leibniz := by
        intro Y f x hY hf _
        have h : hat Φ (f • Y) = f • hat Φ Y := by
          funext y; exact map_smul (mvfderiv I Φ y) (f y) (Y y)
        rw [h, mvfderiv_smul hf (mdifferentiableAt_hat (hΦ.smooth x) hY)]
        ext v
        have h2 : (mvfderiv I Φ x).inverse (hat Φ Y x) = Y x :=
          (hΦ.inv x).inverse_apply_eq.2 rfl
        simp [h2] }

theorem conn_apply (hΦ : IsLocal I Φ) (Y : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    conn hΦ Y x v = (mvfderiv I Φ x).inverse (mvfderiv I (hat Φ Y) x v) := rfl

/-- The defining property of the pullback connection. -/
theorem d_conn (hΦ : IsLocal I Φ) (Y : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) :
    mvfderiv I Φ x (conn hΦ Y x v) = mvfderiv I (hat Φ Y) x v := by
  rw [conn_apply]
  exact ((hΦ.inv x).inverse_apply_eq.1 rfl).symm

theorem conn_smooth [CompleteSpace V] (hΦ : IsLocal I Φ) :
    (conn hΦ).ContMDiffCovariantDerivative ∞ where
  contMDiff := by
    refine ⟨fun {Y} hY ↦ ?_⟩
    intro x₀ _
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hY' : CMDiffAt ∞ (T% Y) x₀ := (contMDiffOn_univ.1 hY x₀).of_le (by simp)
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hmem := FiberBundle.mem_baseSet_trivializationAt' (F := E)
      (E := (TangentSpace I : M → Type _)) x₀
    have ha := contMDiffAt_rd (hΦ.smooth x₀)
    have hb := contMDiffAt_rd (contMDiffAt_hat (hΦ.smooth x₀) hY')
    have hrd : ∀ (f : M → V) (x : M) (hx : x ∈ (trivializationAt E (TangentSpace I : M → Type _) x₀).baseSet),
        rd I f x₀ x = (mvfderiv I f x).comp
          (((trivializationAt E (TangentSpace I : M → Type _) x₀).continuousLinearEquivAt ℝ x
            hx).symm : E →L[ℝ] TangentSpace I x) := by
      intro f x hx
      rw [rd, Trivialization.symm_continuousLinearEquivAt_eq']
    have hinv : (rd I Φ x₀ x₀).IsInvertible := by
      rw [hrd Φ x₀ hmem]
      exact (hΦ.inv x₀).comp ContinuousLinearMap.isInvertible_equiv
    have hc : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] E) ∞ (fun x ↦ (rd I Φ x₀ x).inverse) x₀ :=
      ContMDiffAt.comp x₀ (hinv.contDiffAt_map_inverse).contMDiffAt ha
    refine (hc.clm_comp hb).congr_of_eventuallyEq ?_
    filter_upwards [ev_base (I := I) x₀] with x hx
    rw [ContinuousLinearMap.inCoordinates_eq hx hx, hrd Φ x hx, hrd (hat Φ Y) x hx,
      ContinuousLinearMap.inverse_comp_equiv]
    ext v
    rfl

theorem hat_mpullback (hΦ : IsLocal I Φ) (c : V) :
    hat Φ (mpullback I 𝓘(ℝ, V) Φ fun _ ↦ c) = fun _ ↦ c := by
  funext x
  exact ((hΦ.inv x).inverse_apply_eq.1 rfl).symm

theorem conn_mpullback (hΦ : IsLocal I Φ) (c : V) :
    conn hΦ (mpullback I 𝓘(ℝ, V) Φ fun _ ↦ c) = 0 := by
  funext x
  ext v
  rw [conn_apply, hat_mpullback hΦ, mvfderiv_const]
  exact map_zero _

theorem contMDiff_const_field (c : V) (y : V) :
    ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞
      (fun z ↦ TotalSpace.mk' V (E := (TangentSpace 𝓘(ℝ, V) : V → Type _)) z c) y :=
  contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const

theorem contMDiff_mpullback (hΦ : IsLocal I Φ) (c : V) (x : M) :
    CMDiffAt ∞ (T% (mpullback I 𝓘(ℝ, V) Φ fun _ ↦ c)) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (contMDiff_const_field c (Φ x)).mpullback_vectorField_preimage (hΦ.smooth x) (hΦ.inv x)
    (by simp)

theorem bracket_mpullback [CompleteSpace V] (hΦ : IsLocal I Φ) (c d : V) (x : M) :
    mlieBracket I (mpullback I 𝓘(ℝ, V) Φ fun _ ↦ c) (mpullback I 𝓘(ℝ, V) Φ fun _ ↦ d) x = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I (minSmoothness ℝ 3) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [← mpullback_mlieBracket ((contMDiff_const_field c _).mdifferentiableAt (by simp))
    ((contMDiff_const_field d _).mdifferentiableAt (by simp)) (hΦ.smooth x) (by simp)]
  have h : mlieBracket 𝓘(ℝ, V) (fun x : V ↦ (show TangentSpace 𝓘(ℝ, V) x from c))
      (fun x : V ↦ (show TangentSpace 𝓘(ℝ, V) x from d)) = 0 := by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    funext y
    simp [lieBracketWithin]
    rfl
  rw [h, mpullback_zero]
  rfl

theorem mpullback_self (hΦ : IsLocal I Φ) (x : M) (v : TangentSpace I x) :
    mpullback I 𝓘(ℝ, V) Φ (fun _ ↦ mvfderiv I Φ x v) x = v :=
  (hΦ.inv x).inverse_apply_eq.2 rfl

theorem conn_torsion [CompleteSpace V] (hΦ : IsLocal I Φ) (x : M) : (conn hΦ).torsion x = 0 := by
  ext u v
  have h := (conn hΦ).torsion_apply
    ((contMDiff_mpullback hΦ (mvfderiv I Φ x u) x).mdifferentiableAt (by simp))
    ((contMDiff_mpullback hΦ (mvfderiv I Φ x v) x).mdifferentiableAt (by simp))
  rw [mpullback_self hΦ, mpullback_self hΦ, conn_mpullback hΦ, conn_mpullback hΦ,
    bracket_mpullback hΦ] at h
  rw [h]
  simp

/-- A constant form of Lorentzian signature. -/
structure IsMink (η : V →L[ℝ] V →L[ℝ] ℝ) : Prop where
  symm : ∀ v w, η v w = η w v
  sig : ∃ v, η v v < 0 ∧ ∀ w, η v w = 0 → w ≠ 0 → 0 < η w w

/-- The pullback of the form `η`. -/
def form (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (Φ : M → V) (η : V →L[ℝ] V →L[ℝ] ℝ)
    (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let A : E →L[ℝ] V := mvfderiv I Φ x
  show E →L[ℝ] E →L[ℝ] ℝ from η.bilinearComp A A

theorem form_apply (η : V →L[ℝ] V →L[ℝ] ℝ) (x : M) (v w : TangentSpace I x) :
    form I Φ η x v w = η (mvfderiv I Φ x v) (mvfderiv I Φ x w) := rfl

theorem form_smooth (hΦ : IsLocal I Φ) (η : V →L[ℝ] V →L[ℝ] ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (form I Φ η x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have ha := contMDiffAt_rd (hΦ.smooth x₀)
  have hB : ContDiff ℝ ∞ (fun a : E →L[ℝ] V ↦ η.bilinearComp a a) := by
    have : (fun a : E →L[ℝ] V ↦ η.bilinearComp a a) = fun a ↦
        ((ContinuousLinearMap.compL ℝ E V ℝ).flip a).comp (η.comp a) := by
      funext a; ext v w; rfl
    rw [this]
    exact ((ContinuousLinearMap.compL ℝ E V ℝ).flip.contDiff).clm_comp
      (contDiff_const.clm_comp contDiff_id)
  refine (ContMDiffAt.comp x₀ hB.contMDiff.contMDiffAt ha).congr_of_eventuallyEq ?_
  filter_upwards [ev_base (I := I) x₀] with x hx
  ext v w
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hx, ← Trivialization.symmL_apply (R := ℝ) _ hx]
  rfl

theorem mfderiv_form_aux (η : V →L[ℝ] V →L[ℝ] ℝ) {f g : M → V} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (hg : MDifferentiableAt I 𝓘(ℝ, V) g x)
    (v : TangentSpace I x) :
    (mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ η (f y) (g y)) x v : ℝ) =
      η (mvfderiv I f x v) (g x) + η (f x) (mvfderiv I g x v) := by
  let Df : E →L[ℝ] V := mvfderiv I f x
  let Dg : E →L[ℝ] V := mvfderiv I g x
  have h1 : HasMFDerivAt I 𝓘(ℝ, V) f x Df := hf.hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ, V) g x Dg := hg.hasMFDerivAt
  have h4 : HasFDerivAt (fun p : V × V ↦ η p.1 p.2) (η.deriv₂ (f x, g x)) (f x, g x) :=
    η.isBoundedBilinearMap.hasFDerivAt (f x, g x)
  have h5 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun y ↦ η (f y) (g y)) x
      ((η.deriv₂ (f x, g x)).comp (Df.prod Dg)) :=
    HasMFDerivAt.comp x (g := fun p : V × V ↦ η p.1 p.2) h4.hasMFDerivAt ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have h6 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h5.mfderiv
  exact h6.trans (add_comm _ _)

/-- **The pullback of a flat spacetime.** -/
def spacetime [CompleteSpace V] (hΦ : IsLocal I Φ) {η : V →L[ℝ] V →L[ℝ] ℝ} (hη : IsMink η)
    (T : V) (hT : η T T < 0) : Spacetime I M where
  g := form I Φ η
  symm _ v w := hη.symm _ _
  exists_timelike_posDef x := by
    obtain ⟨t, h1, h2⟩ := hη.sig
    obtain ⟨v, rfl⟩ := (hΦ.inv x).surjective t
    refine ⟨v, h1, fun w hw hne ↦ h2 _ hw fun h0 ↦ hne ?_⟩
    exact (hΦ.inv x).injective (h0.trans (map_zero _).symm)
  contMDiff := form_smooth hΦ η
  connection := conn hΦ
  connection_contMDiff := conn_smooth hΦ
  torsion_eq_zero := conn_torsion hΦ
  metric_compatible := by
    intro Y Z x hY hZ v
    have h1 := mdifferentiableAt_hat (hΦ.smooth x) hY
    have h2 := mdifferentiableAt_hat (hΦ.smooth x) hZ
    refine Eq.trans ?_ (congrArg₂ (fun a b : V ↦ η a (hat Φ Z x) + η (hat Φ Y x) b)
      (d_conn hΦ Y x v) (d_conn hΦ Z x v)).symm
    exact mfderiv_form_aux η h1 h2 v
  timeOrientation := mpullback I 𝓘(ℝ, V) Φ fun _ ↦ T
  timeOrientation_contMDiff := contMDiff_mpullback hΦ T
  timeOrientation_timelike x := by
    have h := congrFun (hat_mpullback hΦ T) x
    change η (hat Φ (mpullback I 𝓘(ℝ, V) Φ fun _ ↦ T) x)
      (hat Φ (mpullback I 𝓘(ℝ, V) Φ fun _ ↦ T) x) < 0
    rw [h]
    exact hT

end ShortPulse.FlatPull
