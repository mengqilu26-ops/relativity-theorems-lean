import ZerothLaw.Main
import ZerothLaw.FlatSpace

/-!
# Sanity check: the Rindler horizon of flat spacetime

The hypotheses of `zeroth_law` can be met, and the surface gravity they produce is the expected one.
In Minkowski space `ℝ⁴` with coordinates `(t, x, y, z)`, the boost field `K = x ∂_t + t ∂_x` has the
Killing horizon `{t = x, x > 0}`, with surface gravity `1`; the vacuum tensor `T = 0` satisfies the
dominant energy condition and Einstein's equation.
-/

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ZerothLaw.Rindler

open Lorentzian ZerothLaw

/-- The manifold `ℝ⁴`. -/
abbrev V : Type := Fin 4 → ℝ

/-- The Minkowski form `-v₀w₀ + v₁w₁ + v₂w₂ + v₃w₃`. -/
def eta : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun v w : V ↦ -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3)
        (by intro a b c; simp only [Pi.add_apply]; ring)
        (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (by intro a b c; simp only [Pi.add_apply]; ring)
        (by intro a b c; simp only [Pi.smul_apply, smul_eq_mul]; ring))

theorem eta_apply (v w : V) :
    eta v w = -(v 0 * w 0) + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 := rfl

/-- The unit vector `∂_t`. -/
def dt : V := ![1, 0, 0, 0]

theorem isMinkowski_eta : Flat.IsMinkowski eta where
  symm v w := by simp only [eta_apply]; ring
  sig := by
    refine ⟨dt, by simp [eta_apply, dt], fun w h hw ↦ ?_⟩
    have h0 : w 0 = 0 := by simpa [eta_apply, dt] using h
    rw [eta_apply, h0]
    by_contra hcon
    have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    have h2 : w 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    have h3 : w 3 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
    apply hw
    funext i
    fin_cases i <;> assumption

/-- Minkowski spacetime. -/
def minkowski : Spacetime 𝓘(ℝ, V) V :=
  Flat.spacetime isMinkowski_eta dt (by simp [eta_apply, dt])

/-- The boost `(t, x, y, z) ↦ (x, t, 0, 0)`. -/
def boostMap : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![v 1, v 0, 0, 0]
      map_add' := by intro a b; funext i; fin_cases i <;> simp
      map_smul' := by intro a b; funext i; fin_cases i <;> simp }

theorem boostMap_apply (v : V) : boostMap v = ![v 1, v 0, 0, 0] := rfl

/-- The boost Killing field `K = x ∂_t + t ∂_x`. -/
def K (x : V) : TangentSpace 𝓘(ℝ, V) x := boostMap x

theorem connection_K (x : V) (v : TangentSpace 𝓘(ℝ, V) x) :
    minkowski.connection K x v = boostMap v := by
  change fderiv ℝ boostMap x v = boostMap v
  rw [boostMap.fderiv]

theorem g_eq (x : V) (v w : TangentSpace 𝓘(ℝ, V) x) : minkowski.g x v w = eta v w := rfl

theorem isKillingField_K : IsKillingField minkowski K where
  contMDiff := contMDiff_vectorSpace_iff_contDiff.2 boostMap.contDiff
  killing x u v := by
    have key : ∀ u v : V, eta (boostMap u) v + eta u (boostMap v) = 0 := by
      intro u v
      rw [eta_apply, eta_apply, boostMap_apply, boostMap_apply]
      simp
    rw [connection_K, connection_K]
    exact key u v

/-- The future Rindler horizon `{t = x, x > 0}`. -/
def horizon : Set V := {p | p 0 = p 1 ∧ 0 < p 1}

/-- The defining function `t - x`. -/
def f : V →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1

theorem f_apply (v : V) : f v = v 0 - v 1 := rfl

theorem mfderiv_f (q v : V) : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f q v : ℝ) = f v :=
  congrArg (fun L : V →L[ℝ] ℝ ↦ L v) f.hasFDerivAt.hasMFDerivAt.mfderiv

theorem isLocalDefiningFunction_f :
    IsLocalDefiningFunction 𝓘(ℝ, V) horizon {p | 0 < p 1} f where
  isOpen := isOpen_lt continuous_const (continuous_apply 1)
  contMDiffOn := f.contDiff.contMDiff.contMDiffOn
  mem_iff q hq := by
    rw [f_apply, sub_eq_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq⟩⟩
  mfderiv_ne_zero q _ _ h := by
    have h2 := mfderiv_f q dt
    rw [h] at h2
    have h3 : (0 : ℝ) = f dt := h2
    simp [f_apply, dt] at h3

theorem isKillingHorizon : IsKillingHorizon minkowski K horizon where
  killing := isKillingField_K
  hypersurface p hp := ⟨_, _, hp.2, isLocalDefiningFunction_f⟩
  null p hp := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have h1 : boostMap p 0 = 0 := congrFun h 0
      rw [boostMap_apply] at h1
      exact hp.2.ne' (by simpa using h1)
    · rw [g_eq]
      change eta (boostMap p) (boostMap p) = 0
      rw [eta_apply, boostMap_apply]
      simp [hp.1]
  normal p hp v hv := by
    rw [isTangentTo_iff isLocalDefiningFunction_f hp.2 hp] at hv
    have key : ∀ v : V, f v = 0 → eta (boostMap p) v = 0 := by
      intro v h2
      rw [f_apply] at h2
      rw [eta_apply, boostMap_apply]
      simp [hp.1]
      linear_combination (-p 1) * h2
    exact key v ((mfderiv_f p v).symm.trans hv)

/-- The surface gravity of the boost field on the Rindler horizon is `1`. -/
theorem surfaceGravity_eq_one {p : V} (hp : p ∈ horizon) : surfaceGravity minkowski K p = 1 := by
  refine isKillingHorizon.surfaceGravity_eq hp ?_
  rw [IsSurfaceGravityAt, connection_K, one_smul]
  change boostMap (boostMap p) = boostMap p
  rw [boostMap_apply, boostMap_apply]
  funext i
  fin_cases i <;> simp [hp.1]

theorem isConnected_horizon : IsConnected horizon := by
  refine ⟨⟨![1, 1, 0, 0], by simp [horizon]⟩, Convex.isPreconnected ?_⟩
  intro a ha b hb s t hs ht hst
  refine ⟨by simp [ha.1, hb.1], ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs
  · have : t = 1 := by linarith
    subst this; simpa using hb.2
  · have h1 := mul_pos hs ha.2
    have h2 := mul_nonneg ht hb.2.le
    linarith

theorem ricci_minkowski (x : V) (v w : TangentSpace 𝓘(ℝ, V) x) : minkowski.ricci x v w = 0 :=
  Flat.ricci_eq_zero isMinkowski_eta dt _ x v w

/-- Einstein's equation holds in Minkowski space with `T = 0`. -/
theorem einsteinEquation_minkowski : EinsteinEquation minkowski (fun _ ↦ 0) := by
  intro x v w
  have h : scalarCurvature minkowski x = 0 := by
    simp only [scalarCurvature, ricci_minkowski]
    have : (Matrix.of fun _ _ : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, V) x)) ↦ (0 : ℝ)) = 0 :=
      rfl
    rw [this, Matrix.mul_zero, Matrix.trace_zero]
  rw [ricci_minkowski, h]; simp

/-- The vacuum tensor obeys the dominant energy condition. -/
theorem dominantEnergyCondition_zero : DominantEnergyCondition minkowski (fun _ ↦ 0) :=
  fun _ _ _ ↦ ⟨0, by simp, Or.inl rfl⟩

/-- All the hypotheses of `zeroth_law` hold in this example. -/
example : ∀ p ∈ horizon, ∀ q ∈ horizon,
    surfaceGravity minkowski K p = surfaceGravity minkowski K q :=
  zeroth_law einsteinEquation_minkowski dominantEnergyCondition_zero isKillingHorizon
    isConnected_horizon

end ZerothLaw.Rindler

#print axioms ZerothLaw.Rindler.isKillingHorizon
#print axioms ZerothLaw.Rindler.surfaceGravity_eq_one
#print axioms ZerothLaw.Rindler.einsteinEquation_minkowski
