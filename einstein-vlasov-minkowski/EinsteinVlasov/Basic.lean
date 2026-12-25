/-
Einstein–Vlasov system near Minkowski space: definitions and the stability statement.
-/
import Mathlib

/-!
# The Einstein–Vlasov system in global coordinates `(t, x)` on `ℝ × ℝ³`

Conventions: signature `(-,+,+,+)`, units `G = c = 1`, rest mass `m ≥ 0`.

* A spacetime metric is a field of bilinear forms `g : ℝ × ℝ³ → Bil(ℝ × ℝ³)`.
* Christoffel symbols, Ricci, scalar curvature and the Einstein tensor are defined from the
  components of a metric in a basis by the usual coordinate formulas (`Coord.*`), in any
  dimension, so that the same definitions serve the spacetime and the initial slice.
* The mass shell `g(p,p) = -m²`, `p` future directed, is parametrised by the spatial
  contravariant components `(p¹,p²,p³)`; `energy m g z p` is the resulting `p⁰`.
* `T_{μν} = ∫ f p_μ p_ν √|det g| / (-p₀) dp¹ dp² dp³`.
* The Vlasov equation is `p^μ ∂_{x^μ} f - Γ^i_{αβ} p^α p^β ∂_{p^i} f = 0`.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped RealInnerProductSpace ContDiff ENNReal

noncomputable section

namespace EinsteinVlasov

/-- Physical space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Spacetime `ℝ × ℝ³` with global coordinates `(t, x)`. The same type is used for tangent
vectors: `v = (v⁰, (v¹,v²,v³))`. -/
abbrev Spacetime := ℝ × Space

/-- Bilinear forms on a normed space. -/
abbrev Bil (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V →L[ℝ] ℝ

/-! Shortcut instances: they only speed up type class search. -/

instance instNACGSpacetime : NormedAddCommGroup Spacetime := inferInstance
instance instNSSpacetime : NormedSpace ℝ Spacetime := inferInstance
instance instNACGBil : NormedAddCommGroup (Bil Spacetime) := inferInstance
instance instNSBil : NormedSpace ℝ (Bil Spacetime) := inferInstance
instance instNACGDBil : NormedAddCommGroup (Spacetime →L[ℝ] Bil Spacetime) := inferInstance
instance instNSDBil : NormedSpace ℝ (Spacetime →L[ℝ] Bil Spacetime) := inferInstance
instance instNACGDDBil : NormedAddCommGroup (Spacetime →L[ℝ] Spacetime →L[ℝ] Bil Spacetime) :=
  inferInstance
instance instNSDDBil : NormedSpace ℝ (Spacetime →L[ℝ] Spacetime →L[ℝ] Bil Spacetime) :=
  inferInstance

/-! ## Coordinate tensor calculus -/

namespace Coord

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The coordinate partial derivative `∂_μ φ`. -/
def pd (b : ι → V) (μ : ι) (φ : V → ℝ) (z : V) : ℝ := fderiv ℝ φ z (b μ)

/-- Components `g_{μν}`. -/
def gDown (b : ι → V) (g : V → Bil V) (z : V) : Matrix ι ι ℝ :=
  Matrix.of fun μ ν => g z (b μ) (b ν)

/-- Components `g^{μν}` of the inverse metric. -/
def gUp (b : ι → V) (g : V → Bil V) (z : V) : Matrix ι ι ℝ := (gDown b g z)⁻¹

/-- `Γ^μ_{αβ} = ½ g^{μν} (∂_α g_{βν} + ∂_β g_{αν} - ∂_ν g_{αβ})`. -/
def christoffel (b : ι → V) (g : V → Bil V) (μ α β : ι) (z : V) : ℝ :=
  (1 / 2) * ∑ ν, gUp b g z μ ν *
    (pd b α (fun y => gDown b g y β ν) z + pd b β (fun y => gDown b g y α ν) z
      - pd b ν (fun y => gDown b g y α β) z)

/-- `R_{αβ} = ∂_μ Γ^μ_{αβ} - ∂_β Γ^μ_{αμ} + Γ^μ_{μν} Γ^ν_{αβ} - Γ^μ_{βν} Γ^ν_{αμ}`. -/
def ricci (b : ι → V) (g : V → Bil V) (α β : ι) (z : V) : ℝ :=
  ∑ μ, (pd b μ (christoffel b g μ α β) z - pd b β (christoffel b g μ α μ) z)
    + ∑ μ, ∑ ν, (christoffel b g μ μ ν z * christoffel b g ν α β z
      - christoffel b g μ β ν z * christoffel b g ν α μ z)

/-- Scalar curvature `R = g^{αβ} R_{αβ}`. -/
def scalar (b : ι → V) (g : V → Bil V) (z : V) : ℝ :=
  ∑ α, ∑ β, gUp b g z α β * ricci b g α β z

/-- Einstein tensor `R_{αβ} - ½ R g_{αβ}`. -/
def einstein (b : ι → V) (g : V → Bil V) (α β : ι) (z : V) : ℝ :=
  ricci b g α β z - (1 / 2) * scalar b g z * gDown b g z α β

/-- Trace `g^{ij} k_{ij}`. -/
def trace (b : ι → V) (g k : V → Bil V) (z : V) : ℝ :=
  ∑ i, ∑ j, gUp b g z i j * k z (b i) (b j)

/-- `|k|²_g = g^{ia} g^{jb} k_{ij} k_{ab}`. -/
def normSq (b : ι → V) (g k : V → Bil V) (z : V) : ℝ :=
  ∑ i, ∑ j, ∑ a, ∑ c, gUp b g z i a * gUp b g z j c * k z (b i) (b j) * k z (b a) (b c)

/-- Covariant derivative `∇_i k_{jl}` of a two-tensor. -/
def covDeriv (b : ι → V) (g k : V → Bil V) (i j l : ι) (z : V) : ℝ :=
  pd b i (fun y => k y (b j) (b l)) z
    - ∑ n, (christoffel b g n i j z * k z (b n) (b l) + christoffel b g n i l z * k z (b j) (b n))

/-- Divergence `g^{il} ∇_i k_{lj}`. -/
def div (b : ι → V) (g k : V → Bil V) (j : ι) (z : V) : ℝ :=
  ∑ i, ∑ l, gUp b g z i l * covDeriv b g k i l j z

end Coord

/-! ## Spacetime coordinates and the Minkowski metric -/

/-- The coordinate basis `∂_{x¹}, ∂_{x²}, ∂_{x³}` of space. -/
def spaceBasis (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- The coordinate basis `∂_t, ∂_{x¹}, ∂_{x²}, ∂_{x³}` of spacetime. -/
def stBasis : Fin 4 → Spacetime := Fin.cons (1, 0) fun i => (0, spaceBasis i)

/-- The coordinate time direction `∂_t`. -/
def dt : Spacetime := (1, 0)

/-- Components `(v⁰,v¹,v²,v³)` of a spacetime vector. -/
def comp (v : Spacetime) : Fin 4 → ℝ := Fin.cons v.1 fun i => v.2 i

/-- The Euclidean metric on space. -/
def euclid : Bil Space := innerSL ℝ

/-- The Minkowski metric `η = -dt² + |dx|²`. -/
def eta : Bil Spacetime :=
  (euclid.bilinearComp (ContinuousLinearMap.snd ℝ ℝ Space) (ContinuousLinearMap.snd ℝ ℝ Space) :
      Bil Spacetime)
    - ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
      (ContinuousLinearMap.fst ℝ ℝ Space) (ContinuousLinearMap.fst ℝ ℝ Space) : Bil Spacetime)

theorem eta_apply (u v : Spacetime) : eta u v = -(u.1 * v.1) + ⟪u.2, v.2⟫ := by
  simp only [eta, euclid, sub_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.mul_apply']
  rw [innerSL_apply_apply]
  ring

/-! ## Geodesics, the mass shell, and the Vlasov equation -/

/-- Geodesic acceleration `-Γ^μ_{αβ} v^α v^β` as a spacetime vector. -/
def accel (g : Spacetime → Bil Spacetime) (z v : Spacetime) : Spacetime :=
  ∑ μ, (-∑ α, ∑ β, Coord.christoffel stBasis g μ α β z * comp v α * comp v β) • stBasis μ

/-- `v` is a future directed causal vector at `z` (the coordinate `t` is the time function). -/
def FutureCausal (g : Spacetime → Bil Spacetime) (z v : Spacetime) : Prop :=
  g z v v ≤ 0 ∧ 0 < v.1

/-- `(γ, P)` solves the geodesic equation up to a reparametrisation with speed `lam > 0`:
`γ' = lam P`, `P' = -lam Γ(P,P)`. With `lam = 1` this is the affine geodesic equation, with
`lam = 1 / P⁰` the curve is parametrised by coordinate time. -/
def IsPregeodesicOn (g : Spacetime → Bil Spacetime) (lam : ℝ → ℝ) (γ P : ℝ → Spacetime)
    (S : Set ℝ) : Prop :=
  ∀ s ∈ S, HasDerivWithinAt γ (lam s • P s) S s ∧
    HasDerivWithinAt P (lam s • accel g (γ s) (P s)) S s

/-- Affinely parametrised geodesics: `γ' = P`, `P'^μ = -Γ^μ_{αβ} P^α P^β`. -/
def IsGeodesicOn (g : Spacetime → Bil Spacetime) (γ P : ℝ → Spacetime) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, HasDerivWithinAt γ (P s) S s ∧ HasDerivWithinAt P (accel g (γ s) (P s)) S s

/-- Future causal geodesic completeness of `{t ≥ 0}`: every future directed causal initial
velocity at a point with `t ≥ 0` is the initial velocity of a geodesic which is defined for all
affine parameters `s ≥ 0` and stays in `{t ≥ 0}`. -/
def FutureCausallyGeodesicallyComplete (g : Spacetime → Bil Spacetime) : Prop :=
  ∀ z v : Spacetime, 0 ≤ z.1 → FutureCausal g z v →
    ∃ γ P : ℝ → Spacetime, γ 0 = z ∧ P 0 = v ∧ IsGeodesicOn g γ P (Ici 0) ∧
      ∀ s ∈ Ici (0 : ℝ), 0 ≤ (γ s).1

/-- The energy `p⁰ > 0` determined by `g(p,p) = -m²` from the spatial components `p`. -/
def energy (m : ℝ) (g : Spacetime → Bil Spacetime) (z : Spacetime) (p : Space) : ℝ :=
  (g z dt (0, p) + √((g z dt (0, p)) ^ 2 - g z dt dt * (g z (0, p) (0, p) + m ^ 2)))
    / (-(g z dt dt))

/-- The four-momentum `(p⁰, p)` on the mass shell. -/
def mom (m : ℝ) (g : Spacetime → Bil Spacetime) (z : Spacetime) (p : Space) : Spacetime :=
  (energy m g z p, p)

/-- The Vlasov operator (geodesic spray on the mass shell)
`X_g f = p^μ ∂_{x^μ} f - Γ^i_{αβ} p^α p^β ∂_{p^i} f`. -/
def vlasovOp (m : ℝ) (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ)
    (z : Spacetime) (p : Space) : ℝ :=
  fderiv ℝ (fun y => f y p) z (mom m g z p)
    + fderiv ℝ (fun q => f z q) p (accel g z (mom m g z p)).2

/-- `T_{μν}(z) = ∫ f p_μ p_ν √|det g| / (-p₀) dp¹ dp² dp³`, where `p_μ = g_{μν} p^ν`. For
`m = 1` the measure is the volume form induced on the mass shell. -/
def energyMomentum (m : ℝ) (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ)
    (μ ν : Fin 4) (z : Spacetime) : ℝ :=
  ∫ p : Space, f z p * g z (mom m g z p) (stBasis μ) * g z (mom m g z p) (stBasis ν)
    * (√|(Coord.gDown stBasis g z).det| / (-(g z (mom m g z p) dt)))

/-- `f` is a classical solution of the Vlasov equation on `{t ≥ 0}`. For `m = 0` the zero
section `p = 0` is not part of the mass shell and is excluded. -/
structure IsVlasovSolution (m : ℝ) (g : Spacetime → Bil Spacetime)
    (f : Spacetime → Space → ℝ) : Prop where
  differentiable : ∀ z p, 0 ≤ z.1 → (0 < m ∨ p ≠ 0) →
    ContDiffAt ℝ 1 (fun y : Spacetime × Space => f y.1 y.2) (z, p)
  vlasov : ∀ z p, 0 ≤ z.1 → (0 < m ∨ p ≠ 0) → vlasovOp m g f z p = 0

/-- `g` is a Lorentzian metric at `z` for which `∂_t` is timelike and `{t = const}` is
spacelike. -/
structure IsLorentzAt (g : Spacetime → Bil Spacetime) (z : Spacetime) : Prop where
  symm : ∀ u v, g z u v = g z v u
  timelike : g z dt dt < 0
  orthogonal_pos : ∀ v, v ≠ 0 → g z dt v = 0 → 0 < g z v v
  slice_pos : ∀ x : Space, x ≠ 0 → 0 < g z (0, x) (0, x)

/-- Classical solutions `(g, f)` of the Einstein–Vlasov system
`R_{μν} - ½ R g_{μν} = 8π T_{μν}`, `X_g f = 0`, `f ≥ 0`, on `{t ≥ 0}`. -/
structure IsEinsteinVlasovSolution (m : ℝ) (g : Spacetime → Bil Spacetime)
    (f : Spacetime → Space → ℝ) : Prop extends IsVlasovSolution m g f where
  smooth : ∀ z, 0 ≤ z.1 → ContDiffAt ℝ 2 g z
  lorentz : ∀ z, 0 ≤ z.1 → IsLorentzAt g z
  nonneg : ∀ z p, 0 ≤ z.1 → 0 ≤ f z p
  einstein : ∀ z, 0 ≤ z.1 → ∀ μ ν,
    Coord.einstein stBasis g μ ν z = 8 * Real.pi * energyMomentum m g f μ ν z

/-! ## Initial data -/

/-- Initial data `(ḡ, k, f₀)` on `ℝ³`. -/
structure InitialData where
  /-- Riemannian metric on the slice. -/
  gbar : Space → Bil Space
  /-- Second fundamental form, with the sign convention `∂_t g_{ij} = -2 a k_{ij}`. -/
  k : Space → Bil Space
  /-- Initial particle distribution, a function of position and spatial momentum `p^i`. -/
  f0 : Space → Space → ℝ

namespace InitialData

variable (D : InitialData)

/-- Volume density `√det ḡ`. -/
def vol (x : Space) : ℝ := √(Coord.gDown spaceBasis D.gbar x).det

/-- Energy density `ρ = T(n,n)` measured by the normal observers. -/
def rho (m : ℝ) (x : Space) : ℝ :=
  ∫ p : Space, D.f0 x p * √(m ^ 2 + D.gbar x p p) * D.vol x

/-- Momentum density `j_i`. -/
def current (i : Fin 3) (x : Space) : ℝ :=
  ∫ p : Space, D.f0 x p * D.gbar x p (spaceBasis i) * D.vol x

/-- Smooth data satisfying the Einstein–Vlasov constraint equations
`R̄ + (tr k)² - |k|² = 16π ρ`, `div k_j - ∂_j tr k = 8π j_j`. -/
structure IsAdmissible (m : ℝ) : Prop where
  smooth_gbar : ContDiff ℝ ∞ D.gbar
  smooth_k : ContDiff ℝ ∞ D.k
  smooth_f0 : ContDiff ℝ ∞ fun y : Space × Space => D.f0 y.1 y.2
  symm_gbar : ∀ x u v, D.gbar x u v = D.gbar x v u
  pos_gbar : ∀ x v, v ≠ 0 → 0 < D.gbar x v v
  symm_k : ∀ x u v, D.k x u v = D.k x v u
  nonneg_f0 : ∀ x p, 0 ≤ D.f0 x p
  hamiltonian : ∀ x, Coord.scalar spaceBasis D.gbar x + (Coord.trace spaceBasis D.gbar D.k x) ^ 2
    - Coord.normSq spaceBasis D.gbar D.k x = 16 * Real.pi * D.rho m x
  momentum : ∀ x j, Coord.div spaceBasis D.gbar D.k j x
    - Coord.pd spaceBasis j (Coord.trace spaceBasis D.gbar D.k) x = 8 * Real.pi * D.current j x

/-- `f₀` is supported in `|x| ≤ K`, `|p| ≤ K'`. -/
def SupportedIn (K K' : ℝ) : Prop := ∀ x p, D.f0 x p ≠ 0 → ‖x‖ ≤ K ∧ ‖p‖ ≤ K'

/-- Smooth cutoff, `0` for `s ≤ 1/2` and `1` for `s ≥ 3/4`. -/
def cutoff (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 2)

/-- `h¹ = ḡ - (1 + χ(r) M / r) δ`, the metric perturbation without its Schwarzschild tail. -/
def h1 (M : ℝ) (x : Space) : Bil Space :=
  D.gbar x - (1 + cutoff ‖x‖ * M / ‖x‖) • euclid

/-- The data are asymptotically flat with mass `M ≥ 0` and their size, measured in the weighted
Sobolev norms of Lindblad–Taylor of order `N` with weight `γ`, is at most `ε`:
`Σ_{j ≤ N} (‖(1+r)^{1/2+γ+j} ∇^{j+1} h¹‖_{L²} + ‖(1+r)^{1/2+γ+j} ∇^j k‖_{L²})
  + Σ_{j ≤ N} ‖∇^j_{x,p} f₀‖_{L²} + M ≤ ε`. -/
def SmallAF (N : ℕ) (γ ε : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧
    (fun x => D.h1 M x) =o[cocompact Space] (fun x => ‖x‖ ^ (-1 - γ)) ∧
    D.k =o[cocompact Space] (fun x => ‖x‖ ^ (-2 - γ)) ∧
    ∑ j ∈ Finset.range (N + 1),
        (eLpNorm (fun x => (1 + ‖x‖) ^ (1 / 2 + γ + j) *
            ‖iteratedFDeriv ℝ (j + 1) (D.h1 M) x‖) 2 volume
          + eLpNorm (fun x => (1 + ‖x‖) ^ (1 / 2 + γ + j) * ‖iteratedFDeriv ℝ j D.k x‖) 2 volume
          + eLpNorm (iteratedFDeriv ℝ j fun y : Space × Space => D.f0 y.1 y.2) 2
              (volume.prod volume))
      + ENNReal.ofReal M ≤ ENNReal.ofReal ε

end InitialData

/-- `(g, f)` attains the data on `{t = 0}`: the shift vanishes there, `g_{ij} = ḡ_{ij}`,
`∂_t g_{ij} = -2 a k_{ij}` with lapse `a = √(-g₀₀)`, and `f = f₀`. -/
structure Attains (D : InitialData) (g : Spacetime → Bil Spacetime)
    (f : Spacetime → Space → ℝ) : Prop where
  shift : ∀ x u : Space, g (0, x) dt (0, u) = 0
  metric : ∀ x u v : Space, g (0, x) (0, u) (0, v) = D.gbar x u v
  second : ∀ x u v : Space, fderiv ℝ (fun z => g z (0, u) (0, v)) (0, x) dt
    = -2 * √(-(g (0, x) dt dt)) * D.k x u v
  matter : ∀ x p : Space, f (0, x) p = D.f0 x p

/-! ## Decay to Minkowski space -/

/-- The decay rates of the metric perturbation `h = g - η` of small data solutions in wave
coordinates (Lindblad–Taylor, Theorem 1.2 and Propositions 6.1–6.3), in terms of a size `ε` and a
small loss `δ`, with `r = |x|`:

* `|h| ≤ ε (1+t)^δ / (1+t+r)`;
* `|∂h| ≤ ε (1+t)^δ / ((1+t+r) (1+|t-r|))`;
* `|∂²h| ≤ ε (1+t)^δ / ((1+t+r) (1+|t-r|)²)`;
* `|∂h(T,U)| ≤ ε / (1+t+r)` without loss, if `T` is tangent to the outgoing light cone;
* `|S h|, |Ω h| ≤ ε (1+t)^δ / (1+t+r)` for the scaling and rotation vector fields. -/
structure MetricDecay (g : Spacetime → Bil Spacetime) (ε δ : ℝ) : Prop where
  symm : ∀ z, 0 ≤ z.1 → ∀ u v, g z u v = g z v u
  smooth : ∀ z, 0 ≤ z.1 → ContDiffAt ℝ 2 g z
  h_le : ∀ (t : ℝ) (x : Space), 0 ≤ t → ‖g (t, x) - eta‖ ≤ ε * (1 + t) ^ δ / (1 + t + ‖x‖)
  dh_le : ∀ (t : ℝ) (x : Space), 0 ≤ t →
    ‖fderiv ℝ g (t, x)‖ ≤ ε * (1 + t) ^ δ / ((1 + t + ‖x‖) * (1 + |t - ‖x‖|))
  ddh_le : ∀ (t : ℝ) (x : Space), 0 ≤ t →
    ‖fderiv ℝ (fderiv ℝ g) (t, x)‖ ≤ ε * (1 + t) ^ δ / ((1 + t + ‖x‖) * (1 + |t - ‖x‖|) ^ 2)
  dh_good : ∀ (t : ℝ) (x : Space), 0 ≤ t → x ≠ 0 → ∀ w T U : Spacetime,
    T.1 * ‖x‖ = ⟪x, T.2⟫ → |fderiv ℝ g (t, x) w T U| ≤ ε / (1 + t + ‖x‖) * ‖w‖ * ‖T‖ * ‖U‖
  scaling : ∀ (t : ℝ) (x : Space), 0 ≤ t →
    ‖fderiv ℝ g (t, x) (t, x)‖ ≤ ε * (1 + t) ^ δ / (1 + t + ‖x‖)
  rotation : ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ a b : Space,
    ‖fderiv ℝ g (t, x) (0, ⟪a, x⟫ • b - ⟪b, x⟫ • a)‖
      ≤ ε * (1 + t) ^ δ / (1 + t + ‖x‖) * ‖a‖ * ‖b‖

/-! ## The theorem -/

/-- Decay exponent of the energy-momentum tensor: `t⁻³` for massive particles, and `t^{-2+κ}`
with an arbitrarily small loss `κ` for massless particles. -/
def matterRate (m κ : ℝ) : ℝ := if 0 < m then -3 else -2 + κ

/-- **Statement of the global nonlinear stability of Minkowski space for the Einstein–Vlasov
system** (Taylor for `m = 0`, Lindblad–Taylor for `m > 0`; compactly supported `f₀`): for every
weight `γ ∈ (0,1)`, loss `κ > 0` and support sizes `K, K'` there are `ε₀ > 0` and `C` such that all
admissible data of size `ε ≤ ε₀` have a global development on `{t ≥ 0}` which solves the
Einstein–Vlasov system, attains the data, is future causally geodesically complete, converges to
Minkowski space, and whose energy-momentum tensor decays.

This is a definition, not a theorem of this development: see `minkowskiStability_of_globalDecay`
for what is proved. -/
def MinkowskiStability (m : ℝ) : Prop :=
  ∀ γ κ K K' : ℝ, 0 < γ → γ < 1 → 0 < κ → 0 < K → 0 < K' →
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (D : InitialData) (ε : ℝ), D.IsAdmissible m → D.SupportedIn K K' → 0 < ε → ε ≤ ε₀ →
        D.SmallAF 11 γ ε →
        ∃ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ),
          IsEinsteinVlasovSolution m g f ∧ Attains D g f ∧
          FutureCausallyGeodesicallyComplete g ∧
          (∀ (t : ℝ) (x : Space), 0 ≤ t →
            ‖g (t, x) - eta‖ ≤ C * ε * (1 + t) ^ (C * ε) / (1 + t + ‖x‖)) ∧
          (∀ F₀ : ℝ, (∀ x p, D.f0 x p ≤ F₀) → ∀ (t : ℝ) (x : Space), 0 ≤ t → ∀ μ ν,
            |energyMomentum m g f μ ν (t, x)| ≤ C * F₀ * (1 + t) ^ matterRate m κ)

/-- **The analytic core that is not proved here** (Lindblad–Taylor, Theorem 1.2; for `m = 0` the
analogous small data result in wave gauge): small admissible data have a global development in
coordinates in which the metric perturbation has the decay rates `MetricDecay`. It contains no
statement about geodesics or about the decay of the matter. -/
def GlobalDecayingDevelopment (m : ℝ) : Prop :=
  ∀ γ K K' : ℝ, 0 < γ → γ < 1 → 0 < K → 0 < K' →
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (D : InitialData) (ε : ℝ), D.IsAdmissible m → D.SupportedIn K K' → 0 < ε → ε ≤ ε₀ →
        D.SmallAF 11 γ ε →
        ∃ (g : Spacetime → Bil Spacetime) (f : Spacetime → Space → ℝ),
          IsEinsteinVlasovSolution m g f ∧ Attains D g f ∧ MetricDecay g (C * ε) (C * ε)

end EinsteinVlasov
