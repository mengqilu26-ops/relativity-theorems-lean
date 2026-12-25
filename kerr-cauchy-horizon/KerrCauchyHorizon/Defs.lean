import Mathlib

/-!
# C⁰-stability of the Kerr Cauchy horizon: definitions

Signature `(-,+,+,+)`, units `G = c = 1`.

This file contains the main definitions used in the statements of the development (the spacetimes
`kerrInterior`, `kerrOutgoing` and the open regions as manifolds are defined in `Main.lean`, with
`LorentzMetric.ofField` from `Mfd.lean`):

* Lorentzian forms and `C^k` Lorentzian metrics on 4-manifolds, isometric embeddings and
  `C⁰`-extendibility (the notion used in the `C⁰` formulation of strong cosmic censorship);
* the Kerr metric in Kerr–Schild Cartesian coordinates, in the two versions `σ = 1` (ingoing,
  regular at the event horizon) and `σ = -1` (outgoing, regular at the Cauchy horizon that
  emanates from future timelike infinity);
* the Kerr metric in Boyer–Lindquist coordinates, to certify that the above is Kerr;
* the coordinate Ricci tensor;
* advanced time, principal null rays, and the a priori decay hypothesis for perturbed metrics.

Not defined here, and not used in any statement: initial data for the Einstein equations, globally
hyperbolic developments, double null gauges.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

namespace KerrCH

/-! ## Lorentzian geometry -/

/-- The model space `ℝ⁴`; index `0` is time, indices `1, 2, 3` are space. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere `S²`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- Continuous bilinear forms on `ℝ⁴`. -/
abbrev Form : Type := E4 →L[ℝ] E4 →L[ℝ] ℝ

/-- The diagonal entries `(-1, 1, 1, 1)` of the Minkowski metric. -/
def etaSign : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- A bilinear form is Lorentzian if it is symmetric and has signature `(-,+,+,+)`, i.e. it admits
an orthonormal basis `e₀, e₁, e₂, e₃` with `B(e₀,e₀) = -1` and `B(eᵢ,eᵢ) = 1` for `i ≥ 1`. -/
def IsLorentzForm {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  (∀ v w, B v w = B w v) ∧
    ∃ e : Module.Basis (Fin 4) ℝ V, ∀ i j, B (e i) (e j) = if i = j then etaSign i else 0

/-- A `C^k` Lorentzian metric on a smooth 4-manifold: a `C^k` section of the bundle of bilinear
forms on the tangent bundle that is Lorentzian at every point. For `k = 0` it is a continuous
Lorentzian metric. -/
structure LorentzMetric (k : ℕ∞ω) (M : Type*) [TopologicalSpace M] [ChartedSpace E4 M]
    [IsManifold (𝓡 4) ∞ M] where
  /-- The metric at each point. -/
  form (x : M) : TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ
  lorentz (x : M) : IsLorentzForm (form x)
  contMDiff : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) k
    (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) x (form x))

section Extendible

variable {k k' : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N]

/-- `ι : (M, g) → (N, g')` is a smooth isometric embedding onto an open subset. -/
structure IsIsometricEmbedding (g : LorentzMetric k M) (g' : LorentzMetric k' N) (ι : M → N) :
    Prop where
  contMDiff : ContMDiff (𝓡 4) (𝓡 4) ∞ ι
  isOpenEmbedding : Topology.IsOpenEmbedding ι
  isometry (x : M) (v w : TangentSpace (𝓡 4) x) :
    g'.form (ι x) (mfderiv (𝓡 4) (𝓡 4) ι x v) (mfderiv (𝓡 4) (𝓡 4) ι x w) = g.form x v w

/-- A spacetime `(M, g)` is `C⁰`-extendible if it embeds isometrically, as a proper subset, into a
connected (Hausdorff, second countable) smooth 4-manifold with a *continuous* Lorentzian metric. -/
def C0Extendible (g : LorentzMetric k M) : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E4 N) (_ : IsManifold (𝓡 4) ∞ N)
    (_ : T2Space N) (_ : SecondCountableTopology N) (_ : ConnectedSpace N)
    (g' : LorentzMetric 0 N) (ι : M → N),
    IsIsometricEmbedding g g' ι ∧ range ι ≠ univ

end Extendible

/-- The components, in the standard chart of `ℝ⁴`, of a metric on an open subset `U ⊆ ℝ⁴`
(extended by `0` outside `U`). -/
def LorentzMetric.toField {k : ℕ∞ω} {U : TopologicalSpace.Opens E4} (g : LorentzMetric k U) :
    E4 → Form :=
  open Classical in fun p ↦ if h : p ∈ U then g.form ⟨p, h⟩ else 0

/-! ## Curvature in coordinates -/

/-- The `i`-th coordinate vector. -/
def dir (i : Fin 4) : E4 := EuclideanSpace.single i 1

/-- Partial derivative `∂ᵢ f`. -/
def pd (i : Fin 4) (f : E4 → ℝ) (p : E4) : ℝ := fderiv ℝ f p (dir i)

/-- Metric components `g_{ij}`. -/
def comp (g : E4 → Form) (i j : Fin 4) (p : E4) : ℝ := g p (dir i) (dir j)

/-- Inverse metric components `g^{ij}`. -/
def compInv (g : E4 → Form) (i j : Fin 4) (p : E4) : ℝ :=
  (Matrix.of fun i j ↦ comp g i j p)⁻¹ i j

/-- Christoffel symbols `Γᵏᵢⱼ = ½ gᵏᵐ (∂ᵢ gⱼₘ + ∂ⱼ gᵢₘ - ∂ₘ gᵢⱼ)`. -/
def christoffel (g : E4 → Form) (k i j : Fin 4) (p : E4) : ℝ :=
  (1 / 2) * ∑ m, compInv g k m p *
    (pd i (comp g j m) p + pd j (comp g i m) p - pd m (comp g i j) p)

/-- The Ricci tensor `Rᵢⱼ = ∂ₖΓᵏᵢⱼ - ∂ⱼΓᵏᵢₖ + Γᵏₖₘ Γᵐᵢⱼ - Γᵏⱼₘ Γᵐᵢₖ`. -/
def ricci (g : E4 → Form) (i j : Fin 4) (p : E4) : ℝ :=
  ∑ k, pd k (christoffel g k i j) p - ∑ k, pd j (christoffel g k i k) p
    + ∑ k, ∑ m, (christoffel g k k m p * christoffel g m i j p
        - christoffel g k j m p * christoffel g m i k p)

/-- The vacuum Einstein equations `Ric(g) = 0` on a set. -/
def IsVacuumOn (g : E4 → Form) (U : Set E4) : Prop := ∀ p ∈ U, ∀ i j, ricci g i j p = 0

/-- The norm squared `g⁻¹(df, df)` of the differential of a function. -/
def gradNormSq (g : E4 → Form) (f : E4 → ℝ) (p : E4) : ℝ :=
  ∑ i, ∑ j, compInv g i j p * pd i f p * pd j f p

/-! ## The Kerr metric -/

/-- `Δ = r² - 2Mr + a²`. -/
def Delta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The event horizon radius `r₊ = M + √(M² - a²)`. -/
def rPlus (M a : ℝ) : ℝ := M + √(M ^ 2 - a ^ 2)

/-- The Cauchy horizon radius `r₋ = M - √(M² - a²)`. -/
def rMinus (M a : ℝ) : ℝ := M - √(M ^ 2 - a ^ 2)

/-- The Kerr radius `r` as a function on Kerr–Schild space: the nonnegative solution of
`r⁴ - (x² + y² + z² - a²) r² - a² z² = 0`, i.e. `(x² + y²)/(r² + a²) + z²/r² = 1`. -/
def kerrR (a : ℝ) (p : E4) : ℝ :=
  √((p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2
      + √((p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * p 3 ^ 2)) / 2)

/-- The angular position `n ∈ S²` on Kerr–Schild space: `n₂ = cos θ = z / r`, and `(n₀, n₁)` is
determined by `x + i y = (r + i σ a)(n₀ + i n₁)`. -/
def kerrN (σ a : ℝ) (p : E4) : E3 :=
  !₂[(kerrR a p * p 1 + σ * a * p 2) / (kerrR a p ^ 2 + a ^ 2),
     (kerrR a p * p 2 - σ * a * p 1) / (kerrR a p ^ 2 + a ^ 2),
     p 3 / kerrR a p]

/-- The point of Kerr–Schild space with time `t`, Kerr radius `r` and angular position `n`. -/
def ksPt (σ a t r : ℝ) (n : E3) : E4 :=
  !₂[t, r * n 0 - σ * a * n 1, r * n 1 + σ * a * n 0, r * n 2]

/-- `1/Σ`, where `Σ = r² + a² cos² θ`. -/
def kerrS (a : ℝ) (p : E4) : ℝ := (kerrR a p ^ 2 + a ^ 2 * (p 3 / kerrR a p) ^ 2)⁻¹

/-- The Kerr–Schild scalar `H = 2 M r / Σ`. -/
def kerrH (M a : ℝ) (p : E4) : ℝ := 2 * M * kerrR a p * kerrS a p

/-- The coordinate differential `dxⁱ`. -/
def dx (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The Kerr–Schild null covector `ℓ = σ dt + n₀ dx + n₁ dy + n₂ dz`. -/
def kerrL (σ a : ℝ) (p : E4) : E4 →L[ℝ] ℝ :=
  σ • dx 0 + kerrN σ a p 0 • dx 1 + kerrN σ a p 1 • dx 2 + kerrN σ a p 2 • dx 3

/-- The product `α ⊗ β` of two covectors, `(α ⊗ β)(v, w) = α(v) β(w)`. -/
def tens (α β : E4 →L[ℝ] ℝ) : Form := α.smulRight β

/-- The Minkowski metric `η = -dt² + dx² + dy² + dz²`. -/
def eta : Form := ∑ i, etaSign i • tens (dx i) (dx i)

/-- The Kerr metric in Kerr–Schild Cartesian coordinates, `g = η + H ℓ ⊗ ℓ`.

For `σ = 1` these are the ingoing coordinates, regular at the future event horizon of the black
hole; for `σ = -1` the outgoing ones, regular at the Cauchy horizon component that emanates from
future timelike infinity (reached in the black hole interior as the advanced time tends to `∞`). -/
def kerrG (σ M a : ℝ) (p : E4) : Form := eta + kerrH M a p • tens (kerrL σ a p) (kerrL σ a p)

/-- The Kerr metric of the reference page, in Boyer–Lindquist coordinates
`q = (t, r, θ, φ)`, with `Σ = r² + a² cos² θ`:
`g = -(1 - 2Mr/Σ) dt² - (4Mar sin²θ/Σ) dt dφ + (Σ/Δ) dr² + Σ dθ²
    + (r² + a² + 2Ma²r sin²θ/Σ) sin²θ dφ²`. -/
def kerrBL (M a : ℝ) (q : E4) : Form :=
  let r := q 1
  let θ := q 2
  let Sig := r ^ 2 + a ^ 2 * Real.cos θ ^ 2;
  -(1 - 2 * M * r / Sig) • tens (dx 0) (dx 0)
    - (2 * M * a * r * Real.sin θ ^ 2 / Sig) • (tens (dx 0) (dx 3) + tens (dx 3) (dx 0))
    + (Sig / Delta M a r) • tens (dx 1) (dx 1)
    + Sig • tens (dx 2) (dx 2)
    + ((r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * Real.sin θ ^ 2 / Sig) * Real.sin θ ^ 2)
        • tens (dx 3) (dx 3)

/-! ## Tortoise coordinate, advanced time and coordinate changes in the interior -/

/-- `T(r) = ∫ 2Mr/Δ dr`, explicitly
`2M/(r₊ - r₋) (r₊ log|r - r₊| - r₋ log|r - r₋|)`. -/
def timeShift (M a r : ℝ) : ℝ :=
  2 * M / (rPlus M a - rMinus M a) *
    (rPlus M a * Real.log (r - rPlus M a) - rMinus M a * Real.log (r - rMinus M a))

/-- `A(r) = ∫ a/Δ dr = a/(r₊ - r₋) (log|r - r₊| - log|r - r₋|)`. -/
def angleShift (M a r : ℝ) : ℝ :=
  a / (rPlus M a - rMinus M a) * (Real.log (r - rPlus M a) - Real.log (r - rMinus M a))

/-- The tortoise coordinate `r_* = r + T(r)`, with `dr_*/dr = (r² + a²)/Δ`. In the interior it
decreases from `∞` at `r₋` to `-∞` at `r₊`. -/
def tortoise (M a r : ℝ) : ℝ := r + timeShift M a r

/-- The map from Boyer–Lindquist coordinates `(t, r, θ, φ)` to Kerr–Schild coordinates:
time `t + σ T(r)`, angular position `(sin θ cos φ̃, sin θ sin φ̃, cos θ)` with `φ̃ = φ + σ A(r)`. -/
def blToKS (σ M a : ℝ) (q : E4) : E4 :=
  ksPt σ a (q 0 + σ * timeShift M a (q 1)) (q 1)
    !₂[Real.sin (q 2) * Real.cos (q 3 + σ * angleShift M a (q 1)),
       Real.sin (q 2) * Real.sin (q 3 + σ * angleShift M a (q 1)),
       Real.cos (q 2)]

/-- The region `r > 0` of Kerr–Schild space (the complement of the closed disc spanned by the ring
singularity). It contains both horizons. -/
def kerrDomain (a : ℝ) : Set E4 := {p | 0 < kerrR a p}

/-- The region `r₋ < r < r₊` between the horizons, the Kerr black hole interior. -/
def interior (M a : ℝ) : Set E4 := {p | rMinus M a < kerrR a p ∧ kerrR a p < rPlus M a}

/-- The hypersurface `r = r₋`. In outgoing Kerr–Schild coordinates it is the component of the Kerr
Cauchy horizon that emanates from future timelike infinity; see `tendsto_advancedTime`. -/
def cauchyHorizon (M a : ℝ) : Set E4 := {p | kerrR a p = rMinus M a}

/-- The transition map of the interior from ingoing to outgoing Kerr–Schild coordinates:
`(t, r, n) ↦ (t - 2T(r), r, n)` with the angular position rotated by `-2A(r)`. -/
def inToOut (M a : ℝ) (p : E4) : E4 :=
  let r := kerrR a p
  let n := kerrN 1 a p
  let ψ := -2 * angleShift M a r
  ksPt (-1) a (p 0 - 2 * timeShift M a r) r
    !₂[Real.cos ψ * n 0 - Real.sin ψ * n 1, Real.sin ψ * n 0 + Real.cos ψ * n 1, n 2]

/-- The advanced time `v = t + r` in ingoing Kerr–Schild coordinates, an Eddington–Finkelstein type
coordinate (`v = t_BL + r_*` in Boyer–Lindquist time). It is finite on the event horizon. -/
def advancedTime (a : ℝ) (p : E4) : ℝ := p 0 + kerrR a p

/-! ## Perturbations of the interior: a priori decay along the Cauchy horizon -/

/-- The retarded coordinate `u = r - t` in outgoing Kerr–Schild coordinates (`u = r_* - t_BL` in
Boyer–Lindquist time). It is constant along the outgoing principal null rays. In the interior
`u → -∞` at the component of the event horizon on which `v` is finite, and at future timelike
infinity; `u` is finite on `r = r₋`. For `a ≠ 0` it is neither a null coordinate nor a time
function: `g⁻¹(du, du) = a² sin² θ / Σ ≥ 0`. -/
def retardedU (a : ℝ) (p : E4) : ℝ := kerrR a p - p 0

/-- The outgoing principal null ray of the Kerr metric with retarded coordinate `u` and angle `n`,
parametrized by the Kerr radius. -/
def ray (a u r : ℝ) (n : E3) : E4 := ksPt (-1) a (r - u) r n

/-- The radius in the interior at which `2 r_* = s`. -/
def radiusOf (M a s : ℝ) : ℝ :=
  Function.invFunOn (fun r ↦ 2 * tortoise M a r) (Ioo (rMinus M a) (rPlus M a)) s

/-- The same null ray, parametrized by the advanced time `v = 2 r_* - u`. As `v → ∞` it tends to
the Cauchy horizon. -/
def rayV (M a u v : ℝ) (n : E3) : E4 := ray a u (radiusOf M a (u + v)) n

/-- The region `{r₋ < r < r₀, u < u_f}` of the interior (for `r₋ < r₀ < r₊`), in outgoing
Kerr–Schild coordinates. It is a neighbourhood, inside the black hole, of the part `u < u_f` of the
Cauchy horizon. It plays the role of the region `u < u_f, u + u̲ ≥ C_R` of Theorem 4.24 of
Dafermos–Luk but is not the same set: their `u, u̲` are Pretorius–Israel null coordinates, which
agree with our `u/2, v/2` only up to bounded functions. In particular their boundary `u = u_f` is
null, while ours is timelike away from the axis. -/
def devRegion (M a r₀ uf : ℝ) : Set E4 :=
  {p | rMinus M a < kerrR a p ∧ kerrR a p < r₀ ∧ retardedU a p < uf}

/-- The region `{r₋/2 < r < r₀, u < u_f}`, which reaches beyond the hypersurface `r = r₋`. -/
def extRegion (M a r₀ uf : ℝ) : Set E4 :=
  {p | rMinus M a / 2 < kerrR a p ∧ kerrR a p < r₀ ∧ retardedU a p < uf}

/-- **The a priori decay hypothesis** on the difference `h = g - g_Kerr` of a metric and the Kerr
metric on `devRegion M a r₀ uf`, measured in the frame that is regular at the Cauchy horizon:

* `h` is `ε`-small on one slice `r = r₁`, uniformly in `u` (no decay as `u → -∞` is assumed, unlike
  in the data assumptions (4.2)–(4.3) of Dafermos–Luk);
* along every outgoing principal null ray of the background Kerr metric, the derivative of `h` with
  respect to the advanced time `v` is `ε`-small in the weighted space `L²((1+|v|)^{1+2δ} dv)`.

The weight `v^{1/2+δ}` in `L²` along the outgoing null direction is the integrable polynomial decay
rate that appears in the energies of Dafermos–Luk (their Section 4.6). The hypothesis is modelled on
their estimates but is not one of them: they control Ricci coefficients, curvature and metric
components in a double null gauge of the *perturbed* metric, mostly in `L²` on spheres, while here we
ask for a bound, uniform in the angle, on the components of `h` in a fixed Kerr–Schild frame.

No bound is assumed on derivatives with respect to coordinates regular at the Cauchy horizon: there
`∂_r h` is allowed to blow up (the blue-shift effect), and `exists_perturbation_with_blowup` shows
that this really happens within the class. -/
structure AprioriDecay (M a δ r₀ uf ε : ℝ) (h : E4 → Form) : Prop where
  initial : ∃ r₁ ∈ Ioo (rMinus M a) r₀, ∀ u < uf, ∀ n : S2, ‖h (ray a u r₁ n)‖ ≤ ε
  decay : ∀ u < uf, ∀ n : S2, ∃ h' : ℝ → Form,
    ContinuousOn h' (Ioi (2 * tortoise M a r₀ - u)) ∧
    (∀ v > 2 * tortoise M a r₀ - u, HasDerivAt (fun v ↦ h (rayV M a u v n)) (h' v) v) ∧
    ∀ v₁ v₂, 2 * tortoise M a r₀ - u < v₁ → v₁ ≤ v₂ →
      ∫ v in v₁..v₂, (1 + |v|) ^ (1 + 2 * δ) * ‖h' v‖ ^ 2 ≤ ε ^ 2

end KerrCH
