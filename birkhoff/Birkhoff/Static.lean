import Birkhoff.ManifoldTools
/-! # The Schwarzschild form is static where `r > 2m` -/
open scoped Manifold ContDiff RealInnerProductSpace Topology
noncomputable section
namespace Birkhoff
set_option synthInstance.maxHeartbeats 200000

namespace StaticAux

/-- the translation `t ↦ t + s` of `(ℝ × ℝ) × S²` -/
def shift (s : ℝ) (z : (ℝ × ℝ) × S2) : (ℝ × ℝ) × S2 := (z.1 + (s, 0), z.2)

theorem shift_zero (z : (ℝ × ℝ) × S2) : shift 0 z = z := by
  ext <;> simp [shift]

theorem shift_shift (s s' : ℝ) (z : (ℝ × ℝ) × S2) : shift s (shift s' z) = shift (s + s') z := by
  refine Prod.ext ?_ rfl
  simp only [shift]
  ext <;> simp
  ring

theorem contMDiff_shift :
    ContMDiff (𝓘(ℝ, ℝ).prod JW) JW ∞ (fun x : ℝ × ((ℝ × ℝ) × S2) ↦ shift x.1 x.2) := by
  refine ContMDiff.prodMk ?_ (contMDiff_snd.comp contMDiff_snd)
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod JW) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun x : ℝ × ((ℝ × ℝ) × S2) ↦ x.2.1) := contMDiff_fst.comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod JW) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun x : ℝ × ((ℝ × ℝ) × S2) ↦ ((x.1, 0) : ℝ × ℝ)) := by
    have h3 : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)) := by fun_prop
    exact h3.contMDiff.comp contMDiff_fst
  exact h1.add h2

theorem mfderiv_shift (s : ℝ) (z : (ℝ × ℝ) × S2) (u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (mfderiv JW JW (shift s) z u : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) = u := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ × ℝ ↦ x + (s, 0)) z.1
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id z.1).add_const _).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) (id : S2 → S2) z.2 (ContinuousLinearMap.id ℝ _) :=
    hasMFDerivAt_id z.2
  have h3 := HasMFDerivAt.prodMap (p := z) h1 h2
  rw [h1.mfderiv, h2.mfderiv] at h3
  have h4 : HasMFDerivAt JW JW (shift s) z _ := h3
  rw [h4.mfderiv]
  rfl

theorem mfderiv_shift_time (s : ℝ) (z : (ℝ × ℝ) × S2) :
    (mfderiv 𝓘(ℝ, ℝ) JW (fun s ↦ shift s z) s (1 : ℝ) : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) =
      ((1, 0), 0) := by
  have h0 : HasFDerivAt (fun s : ℝ ↦ z.1 + ((s, 0) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.const_add z.1
  have h1 := h0.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun _ : ℝ ↦ z.2) s 0 := hasMFDerivAt_const z.2 s
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) JW (fun s ↦ shift s z) s _ := h1.prodMk h2
  rw [h3.mfderiv]
  rfl

theorem contMDiff_time : ContMDiff JW 𝓘(ℝ, ℝ) ∞ (fun z : (ℝ × ℝ) × S2 ↦ z.1.1) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ x.1) := contDiff_fst
  exact h.contMDiff.comp contMDiff_fst

theorem mfderiv_time (z : (ℝ × ℝ) × S2) (w : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (mfderiv JW 𝓘(ℝ, ℝ) (fun z : (ℝ × ℝ) × S2 ↦ z.1.1) z w : ℝ) = w.1.1 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ × ℝ ↦ x.1) z.1
      (ContinuousLinearMap.fst ℝ ℝ ℝ) := hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt JW 𝓘(ℝ, ℝ × ℝ) (Prod.fst : (ℝ × ℝ) × S2 → ℝ × ℝ) z _ :=
    hasMFDerivAt_fst z
  have h3 : HasMFDerivAt JW 𝓘(ℝ, ℝ) (fun z : (ℝ × ℝ) × S2 ↦ z.1.1) z _ := h1.comp z h2
  rw [h3.mfderiv]
  rfl

section LocalInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem exists_inverse {f : M → N} {p : M} (h : IsLocalDiffeomorphAt I J ∞ f p) :
    ∃ (U : Set M) (O : Set N) (f' : N → M), IsOpen U ∧ IsOpen O ∧ p ∈ U ∧ Set.MapsTo f U O ∧
      Set.MapsTo f' O U ∧ (∀ q ∈ U, f' (f q) = q) ∧ (∀ z ∈ O, f (f' z) = z) ∧
      (∀ q ∈ U, ContMDiffAt I J ∞ f q) ∧ ∀ z ∈ O, ContMDiffAt J I ∞ f' z := by
  obtain ⟨Ψ, hp, he⟩ := h
  have hΨ (q : M) (hq : q ∈ Ψ.source) : f q = Ψ.toPartialEquiv q := he hq
  refine ⟨Ψ.source, Ψ.target, Ψ.toPartialEquiv.symm, Ψ.open_source, Ψ.open_target, hp, ?_,
    fun z hz ↦ Ψ.toPartialEquiv.map_target hz, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rw [hΨ q hq]
    exact Ψ.toPartialEquiv.map_source hq
  · intro q hq
    rw [hΨ q hq]
    exact Ψ.toPartialEquiv.left_inv hq
  · intro z hz
    rw [hΨ _ (Ψ.toPartialEquiv.map_target hz)]
    exact Ψ.toPartialEquiv.right_inv hz
  · intro q hq
    exact ((Ψ.contMDiffOn_toFun.congr he) q hq).contMDiffAt (Ψ.open_source.mem_nhds hq)
  · intro z hz
    exact (Ψ.contMDiffOn_invFun z hz).contMDiffAt (Ψ.open_target.mem_nhds hz)
end LocalInverse

theorem warpedMetric_schwarzschild (m : ℝ) (z : (ℝ × ℝ) × S2)
    (u v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :
    warpedMetric (schwarzschildPlane m) (fun x ↦ x.2) z u v =
      -(1 - 2 * m / z.1.2) * (u.1.1 * v.1.1) + (1 - 2 * m / z.1.2)⁻¹ * (u.1.2 * v.1.2) +
        z.1.2 ^ 2 * ⟪dι z.2 u.2, dι z.2 v.2⟫ := by
  simp only [warpedMetric, schwarzschildPlane, planarForm_apply]
  ring

theorem warpedMetric_shift (m s : ℝ) (z : (ℝ × ℝ) × S2)
    (u v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :
    warpedMetric (schwarzschildPlane m) (fun x ↦ x.2) (shift s z) u v =
      warpedMetric (schwarzschildPlane m) (fun x ↦ x.2) z u v := by
  rw [warpedMetric_schwarzschild, warpedMetric_schwarzschild]
  simp [shift]
end StaticAux

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]

open StaticAux in
/-- A metric locally isometric to the Schwarzschild metric at a point with `r > 0`, `r > 2m` is static
near that point, with time function `t` (`φ_s` is the translation `t ↦ t + s`). -/
theorem isStaticNear_of_isLocalIsometry {g : LorentzMetric M} {p : M} {Φ : M → (ℝ × ℝ) × S2}
    {D : Set (ℝ × ℝ)} {m : ℝ}
    (hΦ : IsLocalIsometryToWarped g p Φ D (schwarzschildPlane m) (fun x ↦ x.2))
    (hr : 0 < (Φ p).1.2) (hf : 0 < 1 - 2 * m / (Φ p).1.2) : IsStaticNear g p (fun q ↦ (Φ q).1.1) := by
  obtain ⟨hloc, hiso⟩ := hΦ
  obtain ⟨U, O, Φ', hU, hO, hpU, hUO, hOU, hleft, hright, hsm, hsm'⟩ := exists_inverse hloc
  let φ : ℝ → M → M := fun s q ↦ Φ' (shift s (Φ q))
  have hshift : ContMDiff (𝓘(ℝ, ℝ).prod JW) JW ∞ (fun x : ℝ × ((ℝ × ℝ) × S2) ↦ shift x.1 x.2) :=
    contMDiff_shift
  -- the inner map `(s, q) ↦ shift s (Φ q)` is smooth over `U`
  have hin (x : ℝ × M) (hx : x.2 ∈ U) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) JW ∞ (fun x : ℝ × M ↦ shift x.1 (Φ x.2)) x :=
    ContMDiffAt.comp (g := fun x : ℝ × ((ℝ × ℝ) × S2) ↦ shift x.1 x.2)
      (f := fun x : ℝ × M ↦ (x.1, Φ x.2)) x (hshift _)
      (contMDiffAt_fst.prodMk ((hsm x.2 hx).comp x contMDiffAt_snd))
  have hφ0 (q : M) (hq : q ∈ U) : φ 0 q = q := by
    show Φ' (shift 0 (Φ q)) = q
    rw [shift_zero, hleft q hq]
  -- the good set of `(s, q)`
  have hgood : ∀ᶠ x : ℝ × M in 𝓝 (0, p), x.2 ∈ U ∧ shift x.1 (Φ x.2) ∈ O := by
    refine (continuousAt_snd.eventually_mem (hU.mem_nhds hpU)).and ?_
    refine (hin (0, p) hpU).continuousAt.eventually_mem (hO.mem_nhds ?_)
    show shift 0 (Φ p) ∈ O
    rw [shift_zero]; exact hUO hpU
  have hφsm (x : ℝ × M) (h1 : x.2 ∈ U) (h2 : shift x.1 (Φ x.2) ∈ O) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun x : ℝ × M ↦ φ x.1 x.2) x :=
    (hsm' _ h2).comp x (hin x h1)
  have hφc : Filter.Tendsto (fun x : ℝ × M ↦ φ x.1 x.2) (𝓝 (0, p)) (𝓝 p) := by
    have h := hgood.self_of_nhds
    have h3 := (hφsm (0, p) h.1 h.2).continuousAt
    rwa [ContinuousAt, show φ (0, p).1 (0, p).2 = p from hφ0 p hpU] at h3
  -- the derivative of the flow, read through `Φ`
  have hΦφ (s : ℝ) (q : M) (h2 : shift s (Φ q) ∈ O) : Φ (φ s q) = shift s (Φ q) := hright _ h2
  have hcd (s : ℝ) (q : M) (h1 : q ∈ U) (h2 : shift s (Φ q) ∈ O) (u : TangentSpace (𝓡 4) q) :
      (mfderiv (𝓡 4) JW Φ (φ s q) (mfderiv (𝓡 4) (𝓡 4) (φ s) q u) :
        (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) = mfderiv (𝓡 4) JW Φ q u := by
    have hφs : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (φ s) q :=
      ContMDiffAt.comp (g := fun x : ℝ × M ↦ φ x.1 x.2) (f := fun q : M ↦ (s, q)) q
        (hφsm (s, q) h1 h2) (contMDiffAt_const.prodMk contMDiffAt_id)
    have hsh : ContMDiff JW JW ∞ (shift s) :=
      ContMDiff.comp (g := fun x : ℝ × ((ℝ × ℝ) × S2) ↦ shift x.1 x.2)
        (f := fun z : (ℝ × ℝ) × S2 ↦ (s, z)) hshift (contMDiff_const.prodMk contMDiff_id)
    have hd := mfderiv_comp_apply (g := Φ) q
      ((hsm _ (hOU h2)).mdifferentiableAt (by simp)) (hφs.mdifferentiableAt (by simp)) u
    have hd' := mfderiv_comp_apply (g := shift s) (f := Φ) q
      ((hsh _).mdifferentiableAt (by simp)) ((hsm q h1).mdifferentiableAt (by simp)) u
    have he : Φ ∘ φ s =ᶠ[𝓝 q] shift s ∘ Φ := by
      have : ∀ᶠ q' in 𝓝 q, shift s (Φ q') ∈ O :=
        (hsh.continuous.continuousAt.comp (hsm q h1).continuousAt).eventually_mem (hO.mem_nhds h2)
      filter_upwards [this] with q' hq'
      exact hΦφ s q' hq'
    refine hd.symm.trans (Eq.trans ?_ (hd'.trans (mfderiv_shift s (Φ q) _)))
    rw [he.mfderiv_eq]
    rfl
  -- the generator of the flow, read through `Φ`
  have hK (q : M) (h1 : q ∈ U) :
      (mfderiv (𝓡 4) JW Φ q (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s : ℝ ↦ φ s q) 0 (1 : ℝ) : E4) :
        (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) = ((1, 0), 0) := by
    have h2 : shift 0 (Φ q) ∈ O := by rw [shift_zero]; exact hUO h1
    have hφq : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 4) ∞ (fun s ↦ φ s q) 0 :=
      ContMDiffAt.comp (g := fun x : ℝ × M ↦ φ x.1 x.2) (f := fun s : ℝ ↦ (s, q)) 0
        (hφsm (0, q) h1 h2) (contMDiffAt_id.prodMk contMDiffAt_const)
    have hsh : ContMDiff 𝓘(ℝ, ℝ) JW ∞ (fun s ↦ shift s (Φ q)) :=
      ContMDiff.comp (g := fun x : ℝ × ((ℝ × ℝ) × S2) ↦ shift x.1 x.2)
        (f := fun s : ℝ ↦ (s, Φ q)) hshift (contMDiff_id.prodMk contMDiff_const)
    have hd := mfderiv_comp_apply (g := Φ) (f := fun s ↦ φ s q) (0 : ℝ)
      ((hsm _ (hOU h2)).mdifferentiableAt (by simp)) (hφq.mdifferentiableAt (by simp)) (1 : ℝ)
    have he : Φ ∘ (fun s ↦ φ s q) =ᶠ[𝓝 0] fun s ↦ shift s (Φ q) := by
      have : ∀ᶠ s in 𝓝 (0 : ℝ), shift s (Φ q) ∈ O :=
        hsh.continuous.continuousAt.eventually_mem (hO.mem_nhds h2)
      filter_upwards [this] with s hs
      exact hΦφ s q hs
    have h3 : (mfderiv (𝓡 4) JW Φ (φ 0 q) : E4 →L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡 4) JW Φ q := by rw [hφ0 q h1]
    refine Eq.trans ?_ (hd.symm.trans (Eq.trans ?_ (mfderiv_shift_time 0 (Φ q))))
    · exact (congrArg (fun L : E4 →L[ℝ] (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        L (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun s : ℝ ↦ φ s q) 0 (1 : ℝ) : E4)) h3).symm
    · rw [he.mfderiv_eq]
      rfl
  have ht (q : M) (h1 : q ∈ U) (v : TangentSpace (𝓡 4) q) :
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun q ↦ (Φ q).1.1) q v : ℝ) =
        (mfderiv (𝓡 4) JW Φ q v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)).1.1 := by
    refine Eq.trans ?_ (mfderiv_time (Φ q) (mfderiv (𝓡 4) JW Φ q v))
    exact mfderiv_comp_apply (g := fun z : (ℝ × ℝ) × S2 ↦ z.1.1) (f := Φ) q
      ((contMDiff_time _).mdifferentiableAt (by simp)) ((hsm q h1).mdifferentiableAt (by simp)) v
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgood] with x hx
    exact hφsm x hx.1 hx.2
  · filter_upwards [hU.mem_nhds hpU] with q hq
    exact (contMDiff_time _).comp q (hsm q hq)
  · filter_upwards [hU.mem_nhds hpU] with q hq
    exact hφ0 q hq
  · have h1 : Filter.Tendsto (fun x : ℝ × ℝ × M ↦ x.2) (𝓝 (0, 0, p)) (𝓝 (0, p)) :=
      continuousAt_snd
    filter_upwards [h1.eventually hgood] with x hx
    show Φ' (shift x.1 (Φ (φ x.2.1 x.2.2))) = Φ' (shift (x.1 + x.2.1) (Φ x.2.2))
    rw [hΦφ _ _ hx.2, shift_shift]
  · filter_upwards [hgood, hφc.eventually hiso, continuousAt_snd.eventually hiso] with x hx h1 h2
    intro u v
    rw [h1.2, h2.2]
    refine Eq.trans ?_ (warpedMetric_shift m x.1 (Φ x.2) _ _)
    rw [hcd _ _ hx.1 hx.2, hcd _ _ hx.1 hx.2, hΦφ _ _ hx.2]
  · have hc : ContinuousAt (fun q ↦ (Φ q).1.2) p :=
      (continuous_snd.comp continuous_fst).continuousAt.comp (hsm p hpU).continuousAt
    have hc2 : ContinuousAt (fun q ↦ 1 - 2 * m / (Φ q).1.2) p :=
      continuousAt_const.sub (continuousAt_const.div hc hr.ne')
    filter_upwards [hU.mem_nhds hpU, hiso, hc2.eventually (lt_mem_nhds hf)] with q hq h1 h2
    intro K
    have hKK : (mfderiv (𝓡 4) JW Φ q K : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) = ((1, 0), 0) :=
      hK q hq
    refine ⟨?_, ?_, fun v hv ↦ ?_⟩
    · rw [h1.2]
      refine (warpedMetric_schwarzschild m (Φ q) _ _).trans_lt ?_
      rw [hKK]
      simp
      linarith
    · rw [ht q hq]
      exact congrArg (fun w : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦ w.1.1) hKK
    · have hv' := (ht q hq v).symm.trans hv
      rw [h1.2]
      refine (warpedMetric_schwarzschild m (Φ q) _ _).trans ?_
      rw [hKK, hv']
      simp

end Birkhoff
