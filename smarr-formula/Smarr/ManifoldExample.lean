import Smarr.Manifold
import Smarr.Schwarzschild
/-!
# From a coordinate region to a spacetime manifold

An open set `U ⊆ ℝ⁴` with a black hole in the sense of `IsVacuumBlackHole` is an oriented spacetime
manifold carrying a black hole in the sense of `OrientedSpacetime.IsVacuumBlackHole`, with the same
`Ω` and `κ`.  So the manifold theorem applies whenever the coordinate theorem does, and Schwarzschild satisfies
its hypotheses.  That the fluxes and the area agree in the two versions is not proved here.
-/
open Matrix MeasureTheory Filter Topology TopologicalSpace
open scoped ContDiff Manifold
noncomputable section
namespace Smarr
namespace OfCoord

/-- The bilinear form with matrix `G`. -/
def bil (G : Mat4) : R4 →L[ℝ] R4 →L[ℝ] ℝ :=
  ∑ a, ∑ b, G a b • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) a).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) b)

lemma bil_apply (G : Mat4) (u v : R4) : bil G u v = ip G u v := by
  simp only [bil, ip, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `dx⁰∧dx¹∧dx²∧dx³`. -/
def stdVol : R4 [⋀^Fin 4]→L[ℝ] ℝ :=
  { Matrix.detRowAlternating (R := ℝ) (n := Fin 4) with
    cont := by
      change Continuous fun v : Fin 4 → R4 => Matrix.det v
      exact Continuous.matrix_det continuous_id }

lemma stdVol_apply (v : Fin 4 → R4) : stdVol v = (Matrix.of v).det := rfl

lemma ip_eq_mul (G : Mat4) (v : Fin 4 → R4) :
    (Matrix.of fun i j => ip G (v i) (v j)) = Matrix.of v * G * (Matrix.of v)ᵀ := by
  ext i j
  simp only [ip, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

section
variable {U : Opens R4}

/-- All charts of the open submanifold `U` are the inclusion `U → ℝ⁴`. -/
lemma chart_spec {e : OpenPartialHomeomorph U R4} (he : e ∈ atlas R4 U) :
    (∀ p : U, e = chartAt R4 p) ∧ (∀ p : U, e p = p) ∧ e.target = U := by
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp he
  rw [Set.mem_singleton_iff] at hx
  subst hx
  refine ⟨fun p => rfl, fun p => rfl, ?_⟩
  simp [OpenPartialHomeomorph.subtypeRestr_def, mfld_simps]

lemma symm_val {e : OpenPartialHomeomorph U R4} (he : e ∈ atlas R4 U) {y : R4} (hy : y ∈ U) :
    (e.symm y : R4) = y := by
  have h := chart_spec he
  have := e.right_inv (h.2.2 ▸ hy : y ∈ e.target)
  rwa [h.2.1] at this

lemma dchs_eq {e : OpenPartialHomeomorph U R4} (he : e ∈ atlas R4 U) {y : R4} (hy : y ∈ U)
    (v : R4) : Mfd.dchs e y v = v := by
  have h := chart_spec he
  have h1 := Mfd.dchs_chartAt (e.symm y) v
  rwa [← h.1 (e.symm y), h.2.1, symm_val he hy] at h1

lemma dch_eq {e : OpenPartialHomeomorph U R4} (he : e ∈ atlas R4 U) (p : U)
    (v : R4) : Mfd.dch e p v = v := by
  have h1 := Mfd.dch_chartAt p v
  rwa [← (chart_spec he).1 p] at h1

end
/-! ### Coordinate expressions depend only on germs -/

lemma pd_congr {f f' : R4 → ℝ} {x : R4} (h : f =ᶠ[𝓝 x] f') (a : Fin 4) : pd a f x = pd a f' x := by
  unfold pd; rw [h.fderiv_eq]

lemma entry_congr {g g' : R4 → Mat4} {x : R4} (h : g =ᶠ[𝓝 x] g') (a b : Fin 4) :
    (fun y => g y a b) =ᶠ[𝓝 x] fun y => g' y a b := h.mono fun y hy => by simp only [hy]

lemma lieMetric_congr {g g' : R4 → Mat4} {ξ ξ' : R4 → R4} {x : R4} (h : g =ᶠ[𝓝 x] g')
    (h' : ξ =ᶠ[𝓝 x] ξ') (a b : Fin 4) : lieMetric g ξ a b x = lieMetric g' ξ' a b x := by
  have h2 : ∀ c, (fun y => ξ y c) =ᶠ[𝓝 x] fun y => ξ' y c := fun c =>
    h'.mono fun y hy => by simp only [hy]
  unfold lieMetric
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [pd_congr (entry_congr h a b), pd_congr (h2 c), pd_congr (h2 c), h.eq_of_nhds, h'.eq_of_nhds]

lemma christoffel_congr {g g' : R4 → Mat4} {x : R4} (h : g =ᶠ[𝓝 x] g') (a b c : Fin 4) :
    christoffel g a b c x = christoffel g' a b c x := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr (entry_congr h d c), pd_congr (entry_congr h d b), pd_congr (entry_congr h b c),
    h.eq_of_nhds]

lemma ricci_congr {g g' : R4 → Mat4} {x : R4} (h : g =ᶠ[𝓝 x] g') (b c : Fin 4) :
    ricci g b c x = ricci g' b c x := by
  have h1 : ∀ a b c, christoffel g a b c =ᶠ[𝓝 x] christoffel g' a b c := fun a b c =>
    (eventually_eventually_nhds.mpr h).mono fun y hy => christoffel_congr hy a b c
  unfold ricci
  simp only [pd_congr (h1 _ _ _), christoffel_congr h]

section
variable {U : Opens R4} {g : R4 → Mat4} {ξ ψ : R4 → R4} {N : Set R3} {Φ : R3 → R4} {Ω κ : ℝ}

/-- `√|det g|` times the standard volume form squares to `-det g(vᵢ,vⱼ)`. -/
lemma vol_sq_aux (h : Smarr.IsVacuumBlackHole U g ξ ψ N Φ Ω κ) {x : R4} (hx : x ∈ U)
    (v : Fin 4 → R4) :
    (dens g x * stdVol v) ^ 2 = -(Matrix.of fun i j => bil (g x) (v i) (v j)).det := by
  have : (Matrix.of fun i j => bil (g x) (v i) (v j)) =
      Matrix.of v * g x * (Matrix.of v)ᵀ := by
    rw [← ip_eq_mul]; simp only [bil_apply]
  rw [this, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, stdVol_apply, mul_pow,
    dens_sq h hx]
  ring

lemma metricIn_eq (g : R4 → Mat4) {e : OpenPartialHomeomorph U R4} (he : e ∈ atlas R4 U) {y : R4}
    (hy : y ∈ U) : metricIn (fun p : U => bil (g p)) e y = g y := by
  ext i j
  change bil (g (e.symm y : R4)) (Mfd.dchs e y (Pi.single i 1)) (Mfd.dchs e y (Pi.single j 1)) = _
  rw [dchs_eq he hy, dchs_eq he hy, symm_val he hy, bil_apply]
  simp [ip, Pi.single_apply]

lemma fieldIn_eq (ξ : R4 → R4) {e : OpenPartialHomeomorph U R4} (he : e ∈ atlas R4 U) {y : R4}
    (hy : y ∈ U) : fieldIn (fun p : U => ξ p) e y = ξ y := by
  change Mfd.dch e (e.symm y) (ξ (e.symm y : R4)) = _
  rw [dch_eq he, symm_val he hy]

/-- The spacetime manifold `(U, g)`, with volume form `√|det g| dx⁰∧dx¹∧dx²∧dx³`. -/
def spacetime (h : Smarr.IsVacuumBlackHole U g ξ ψ N Φ Ω κ) : OrientedSpacetime U where
  g p := bil (g p)
  vol p := dens g p • stdVol
  lorentzian p := by
    obtain ⟨P, -, hP⟩ := h.lorentzian p p.2
    refine ⟨fun i => Pᵀ i, fun i j => ?_⟩
    have h1 := congrFun (congrFun (ip_eq_mul (g p) (fun i => Pᵀ i)) i) j
    rw [Matrix.of_apply] at h1
    change bil (g p) (Pᵀ i) (Pᵀ j) = _
    rw [bil_apply, h1, ← hP]
    rfl
  vol_sq p v := vol_sq_aux h p.2 v
  smooth_g e he i j := by
    rw [(chart_spec he).2.2]
    exact (h.smooth_g i j).congr fun y hy => by rw [metricIn_eq g he hy]
  smooth_vol e he := by
    rw [(chart_spec he).2.2]
    refine (smooth_dens h).congr fun y hy => ?_
    change dens g (e.symm y : R4) * stdVol (fun i => Mfd.dchs e y (Pi.single i 1)) = _
    simp only [dchs_eq he hy, symm_val he hy]
    have : (Matrix.of fun i : Fin 4 => (Pi.single i 1 : R4)) = 1 := by
      ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [stdVol_apply, this, Matrix.det_one, mul_one]

/-- The slice as a map into the manifold `U`. -/
def liftSlice (p₀ : U) (Φ : R3 → R4) : R3 → U := fun x => (chartAt R4 p₀).symm (Φ x)

lemma liftSlice_val (h : Smarr.IsVacuumBlackHole U g ξ ψ N Φ Ω κ) (p₀ : U) {x : R3} (hx : x ∈ N) :
    (liftSlice p₀ Φ x : R4) = Φ x := symm_val (chart_mem_atlas R4 p₀) (h.mapsTo hx)

lemma contMDiffOn_liftSlice (h : Smarr.IsVacuumBlackHole U g ξ ψ N Φ Ω κ) (p₀ : U) :
    ContMDiffOn 𝓘(ℝ, R3) 𝓘(ℝ, R4) ∞ (liftSlice p₀ Φ) N := by
  have h1 := contMDiffOn_chart_symm (I := 𝓘(ℝ, R4)) (n := ∞) (x := p₀)
  refine h1.comp h.smooth_Φ.contMDiffOn fun x hx => ?_
  rw [(chart_spec (chart_mem_atlas R4 p₀)).2.2]
  exact h.mapsTo hx

lemma push_liftSlice (h : Smarr.IsVacuumBlackHole U g ξ ψ N Φ Ω κ) (p₀ : U) {x : R3} (hx : x ∈ N)
    (u : R3) : (OrientedSpacetime.push (liftSlice p₀ Φ) x u : R4) = fderiv ℝ Φ x u := by
  have he := chart_mem_atlas R4 p₀
  have hN := h.isOpen_N.mem_nhds hx
  have hΦ : DifferentiableAt ℝ Φ x :=
    ((h.smooth_Φ x hx).contDiffAt hN).differentiableAt (by simp)
  have hy : Φ x ∈ (chartAt R4 p₀).target := by
    rw [(chart_spec he).2.2]; exact h.mapsTo hx
  have h1 : MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, R4) (chartAt R4 p₀).symm (Φ x) :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ, R4)) (n := ∞) (x := p₀)).contMDiffAt
      ((chartAt R4 p₀).open_target.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp x h1 hΦ.mdifferentiableAt
  have h3 : (OrientedSpacetime.push (liftSlice p₀ Φ) x u : R4) =
      Mfd.dchs (chartAt R4 p₀) (Φ x) (mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, R4) Φ x u) :=
    congrArg (fun L => L u) h2
  exact h3.trans ((dchs_eq he (h.mapsTo hx) _).trans
    (congrArg (fun L : R3 →L[ℝ] R4 => L u) mfderiv_eq_fderiv))

/-- The differential of `g(χ,χ)`, computed on the manifold `U`. -/
lemma mfderiv_norm (h : Smarr.IsVacuumBlackHole U g ξ ψ N Φ Ω κ) (p₀ : U) {x : R3} (hx : x ∈ S2)
    (v : R4) :
    (mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) (fun p : U => (spacetime h).g p (ξ p + Ω • ψ p) (ξ p + Ω • ψ p))
      (liftSlice p₀ Φ x) v : ℝ) =
      -2 * κ * ip (g (Φ x)) (horizonField ξ ψ Ω (Φ x)) v := by
  have hxN : x ∈ N := h.ext_subset (le_of_eq (Eq.symm hx))
  have hyU := h.mapsTo hxN
  have hnh := h.isOpen_U.mem_nhds hyU
  set p := liftSlice p₀ Φ x with hp
  have hpv : (p : R4) = Φ x := liftSlice_val h p₀ hxN
  have he := chart_mem_atlas R4 p
  let F : R4 → ℝ := fun y => ip (g y) (horizonField ξ ψ Ω y) (horizonField ξ ψ Ω y)
  have hF : (fun p : U => (spacetime h).g p (ξ p + Ω • ψ p) (ξ p + Ω • ψ p)) =
      F ∘ (chartAt R4 p) := by
    funext q
    change bil (g q) _ _ = F (chartAt R4 p q)
    rw [bil_apply, (chart_spec he).2.1]
    rfl
  have hep : chartAt R4 p p = Φ x := by rw [(chart_spec he).2.1, hpv]
  have hFd : DifferentiableAt ℝ F (Φ x) := by
    have h1 : ∀ a, DifferentiableAt ℝ (fun y => horizonField ξ ψ Ω y a) (Φ x) := fun a => by
      simp only [horizonField_apply]
      exact (((h.smooth_ξ a _ hyU).contDiffAt hnh).differentiableAt (by simp)).add
        ((((h.smooth_ψ a _ hyU).contDiffAt hnh).differentiableAt (by simp)).const_mul Ω)
    refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ => ?_
    exact ((((h.smooth_g a b _ hyU).contDiffAt hnh).differentiableAt (by simp)).mul (h1 a)).mul
      (h1 b)
  have h1 : MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, R4) (chartAt R4 p) p :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, R4)) (n := ∞) (x := p)).contMDiffAt
      ((chartAt R4 p).open_source.mem_nhds (mem_chart_source R4 p))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) F (chartAt R4 p p) := by
    rw [hep]; exact hFd.mdifferentiableAt
  have h3 := mfderiv_comp p h2 h1
  have h4 : (mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, ℝ) (F ∘ chartAt R4 p) p v : ℝ) =
      fderiv ℝ F (chartAt R4 p p) (Mfd.dch (chartAt R4 p) p v) :=
    (congrArg (fun L => L v) h3).trans
      (congrArg (fun L : R4 →L[ℝ] ℝ => L (Mfd.dch (chartAt R4 p) p v)) mfderiv_eq_fderiv)
  rw [hF]
  refine h4.trans ?_
  rw [hep, dch_eq he, Mfd.fderiv_eq_sum_pd]
  have h5 : ∀ b, pd b F (Φ x) = -2 * κ * flat g (horizonField ξ ψ Ω) b (Φ x) :=
    h.surface_gravity x hx
  simp only [h5, flat, ip, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [((h.lorentzian _ hyU).isSymm).apply a b]
  ring_nf
  rfl

/-- **Transfer theorem.** A vacuum black hole in a coordinate region is a vacuum black hole on the
corresponding spacetime manifold. -/
theorem isVacuumBlackHole (h : Smarr.IsVacuumBlackHole U g ξ ψ N Φ Ω κ) (p₀ : U) :
    (spacetime h).IsVacuumBlackHole (fun p : U => ξ p) (fun p : U => ψ p) N (liftSlice p₀ Φ) Ω κ := by
  have hS2 : S2 ⊆ N := fun x hx => h.ext_subset (le_of_eq (Eq.symm hx))
  have hnhds : ∀ {y : R4}, y ∈ U → (U : Set R4) ∈ 𝓝 y := fun hy => U.isOpen.mem_nhds hy
  have hm : ∀ {e : OpenPartialHomeomorph U R4}, e ∈ atlas R4 U → ∀ {y : R4}, y ∈ U →
      metricIn (spacetime h).g e =ᶠ[𝓝 y] g := fun he y hy => by
    filter_upwards [hnhds hy] with z hz using metricIn_eq g he hz
  have hf : ∀ (ζ : R4 → R4) {e : OpenPartialHomeomorph U R4}, e ∈ atlas R4 U → ∀ {y : R4}, y ∈ U →
      fieldIn (fun p : U => ζ p) e =ᶠ[𝓝 y] ζ := fun ζ e he y hy => by
    filter_upwards [hnhds hy] with z hz using fieldIn_eq ζ he hz
  have hg : ∀ {x : R3}, x ∈ N → ∀ u v : R4,
      (spacetime h).g (liftSlice p₀ Φ x) u v = ip (g (Φ x)) u v := fun hx u v => by
    change bil (g (liftSlice p₀ Φ _ : R4)) u v = _
    rw [bil_apply, liftSlice_val h p₀ hx]
  have hχ : ∀ {x : R3}, x ∈ N → (ξ (liftSlice p₀ Φ x : R4) + Ω • ψ (liftSlice p₀ Φ x : R4)) =
      horizonField ξ ψ Ω (Φ x) := fun hx => by rw [liftSlice_val h p₀ hx]; rfl
  constructor
  · intro e he i
    rw [(chart_spec he).2.2]
    exact (h.smooth_ξ i).congr fun y hy => by rw [fieldIn_eq ξ he hy]
  · intro e he i
    rw [(chart_spec he).2.2]
    exact (h.smooth_ψ i).congr fun y hy => by rw [fieldIn_eq ψ he hy]
  · intro e he y hy a b
    rw [(chart_spec he).2.2] at hy
    rw [lieMetric_congr (hm he hy) (hf ξ he hy)]
    exact h.killing_ξ y hy a b
  · intro e he y hy a b
    rw [(chart_spec he).2.2] at hy
    rw [lieMetric_congr (hm he hy) (hf ψ he hy)]
    exact h.killing_ψ y hy a b
  · exact h.isOpen_N
  · exact h.ext_subset
  · exact contMDiffOn_liftSlice h p₀
  · intro x hx e he _ b c
    have hxN := h.ext_subset hx
    rw [(chart_spec he).2.1, liftSlice_val h p₀ hxN, ricci_congr (hm he (h.mapsTo hxN))]
    exact h.vacuum x hx b c
  · intro x hx
    have := hg (hS2 hx) (ξ (liftSlice p₀ Φ x : R4) + Ω • ψ (liftSlice p₀ Φ x : R4))
      (ξ (liftSlice p₀ Φ x : R4) + Ω • ψ (liftSlice p₀ Φ x : R4))
    refine this.trans ?_
    rw [hχ (hS2 hx)]
    exact h.null x hx
  · intro x hx u hu
    have := hg (hS2 hx) (ξ (liftSlice p₀ Φ x : R4) + Ω • ψ (liftSlice p₀ Φ x : R4))
      (OrientedSpacetime.push (liftSlice p₀ Φ) x u)
    refine this.trans ?_
    rw [hχ (hS2 hx), push_liftSlice h p₀ (hS2 hx)]
    exact h.normal x hx u hu
  · intro x hx v
    have hxN := hS2 hx
    exact (mfderiv_norm h p₀ hx v).trans (by
      rw [← hχ hxN]
      exact congrArg (fun t => -2 * κ * t) (hg hxN _ v).symm)
  · intro x hx
    have := hg (hS2 hx) (ξ (liftSlice p₀ Φ x : R4) + Ω • ψ (liftSlice p₀ Φ x : R4))
      (OrientedSpacetime.push (liftSlice p₀ Φ) x x)
    refine lt_of_lt_of_eq ?_ this.symm
    rw [hχ (hS2 hx), push_liftSlice h p₀ (hS2 hx)]
    exact h.outward x hx
  · intro x hx
    have hxN := hS2 hx
    have h1 : 0 < dens g (Φ x) * (Matrix.of ![horizonField ξ ψ Ω (Φ x),
        fderiv ℝ Φ x (Pi.single 0 1), fderiv ℝ Φ x (Pi.single 1 1),
        fderiv ℝ Φ x (Pi.single 2 1)]).det :=
      mul_pos (dens_pos h (h.mapsTo hxN)) (h.oriented x hx)
    rw [← hχ hxN, ← push_liftSlice h p₀ hxN, ← push_liftSlice h p₀ hxN,
      ← push_liftSlice h p₀ hxN, ← liftSlice_val h p₀ hxN] at h1
    exact h1

end
end OfCoord

namespace Schwarzschild

/-- The region `r > 0` of Schwarzschild in Kerr–Schild coordinates. -/
def region : Opens R4 := ⟨{x | 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2}, isOpen_lt continuous_const (by fun_prop)⟩

/-- The hypotheses of the manifold theorem `OrientedSpacetime.smarr_formula` are satisfied by the
Schwarzschild spacetime of mass `m > 0`, with `Ω_H = 0` and `κ = 1/(4m)`. -/
theorem isVacuumBlackHole_manifold {m : ℝ} (hm : 0 < m) (p₀ : region) :
    (OfCoord.spacetime (U := region) (isVacuumBlackHole hm)).IsVacuumBlackHole
      (fun p => dt p) (fun p => dφ p) {x | 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2}
      (OfCoord.liftSlice p₀ (slice m)) 0 (1 / (4 * m)) :=
  OfCoord.isVacuumBlackHole (U := region) (isVacuumBlackHole hm) p₀

end Schwarzschild
end Smarr
