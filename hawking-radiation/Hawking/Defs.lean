import Mathlib

/-!
# Hawking radiation in gravitational collapse: definitions

Units `G = c = ℏ = k_B = 1`, signature `(-,+,+,+)`.

Outside the star the metric is Schwarzschild.  With `r = r(x)` the areal radius as a function of the
tortoise coordinate `x = r_*`, `u = t - x` (retarded time) and `v = t + x` (advanced time), the
`(ℓ,m)` mode `Φ = r⁻¹ h(u,v) Y_{ℓm}` of a massless field obeys `4 ∂_u ∂_v h + V_ℓ(x) h = 0`.
-/

open MeasureTheory Filter Topology Complex Set

noncomputable section

namespace Hawking

/-! ## Schwarzschild geometry -/

/-- The Schwarzschild function `f(r) = 1 - 2M/r`. -/
def lapse (M r : ℝ) : ℝ := 1 - 2 * M / r

/-- Surface gravity `κ = f'(2M)/2` of the horizon `r = 2M`. -/
def surfaceGravity (M : ℝ) : ℝ := deriv (lapse M) (2 * M) / 2

/-- The tortoise coordinate `r_*(r) = r + 2M log(r/2M - 1)`. -/
def tortoise (M r : ℝ) : ℝ := r + 2 * M * Real.log (r / (2 * M) - 1)

/-- The areal radius as a function of the tortoise coordinate: the inverse of `tortoise M` on
`(2M, ∞)`. -/
def radius (M x : ℝ) : ℝ := Function.invFunOn (tortoise M) (Ioi (2 * M)) x

/-- The barrier `V_ℓ(r) = (1 - 2M/r)(ℓ(ℓ+1)/r² + 2M/r³)`. -/
def barrier (M : ℝ) (l : ℕ) (r : ℝ) : ℝ :=
  (1 - 2 * M / r) * ((l * (l + 1) : ℝ) / r ^ 2 + 2 * M / r ^ 3)

/-- The barrier as a function of the tortoise coordinate. -/
def potential (M : ℝ) (l : ℕ) (x : ℝ) : ℝ := barrier M l (radius M x)

/-- What the scattering theory uses about the potential. -/
structure ShortRange (V : ℝ → ℝ) : Prop where
  cont : Continuous V
  nonneg : ∀ x, 0 ≤ V x
  bdd : ∃ C, ∀ x, V x ≤ C
  integrable : Integrable V
  left_tail : IntegrableOn (fun x => (∫ y in Iic x, V y) ^ 2) (Iic 0)
  right_tail : IntegrableOn (fun x => (∫ y in Ioi x, V y) ^ 2) (Ici 0)

/-! ## Stationary scattering -/

/-- Picard iterates for the Volterra equation of the Jost solution normalised at the horizon. -/
def picard (V : ℝ → ℝ) (ω : ℝ) : ℕ → ℝ → ℂ
  | 0, _ => 1
  | n + 1, x => ∫ y in Iic x,
      (1 - cexp (-(2 * I * ω * (x - y)))) / (2 * I * ω) * V y * picard V ω n y

/-- The solution of `-ψ'' + V ψ = ω² ψ` with `ψ ~ e^{iωx}` as `x → -∞` (at the horizon). -/
def jost (V : ℝ → ℝ) (ω x : ℝ) : ℂ := cexp (I * ω * x) * ∑' n, picard V ω n x

/-- `jost = e^{iωx} A + e^{-iωx} B`: the coefficient `A`. -/
def coefA (V : ℝ → ℝ) (ω x : ℝ) : ℂ :=
  1 + 1 / (2 * I * ω) * ∫ y in Iic x, cexp (-(I * ω * y)) * V y * jost V ω y

/-- `jost = e^{iωx} A + e^{-iωx} B`: the coefficient `B`. -/
def coefB (V : ℝ → ℝ) (ω x : ℝ) : ℂ :=
  -(1 / (2 * I * ω)) * ∫ y in Iic x, cexp (I * ω * y) * V y * jost V ω y

/-- `jost ~ α e^{iωx} + β e^{-iωx}` as `x → +∞`: the coefficient `α`. -/
def alpha (V : ℝ → ℝ) (ω : ℝ) : ℂ :=
  1 + 1 / (2 * I * ω) * ∫ y : ℝ, cexp (-(I * ω * y)) * V y * jost V ω y

/-- `jost ~ α e^{iωx} + β e^{-iωx}` as `x → +∞`: the coefficient `β`. -/
def beta (V : ℝ → ℝ) (ω : ℝ) : ℂ :=
  -(1 / (2 * I * ω)) * ∫ y : ℝ, cexp (I * ω * y) * V y * jost V ω y

/-- Transmission amplitude. -/
def transT (V : ℝ → ℝ) (ω : ℝ) : ℂ := 1 / alpha V ω

/-- Reflection amplitude. -/
def reflR (V : ℝ → ℝ) (ω : ℝ) : ℂ := beta V ω / alpha V ω

/-- The greybody factor `Γ(ω)`: the transmission probability through the barrier. -/
def greybody (V : ℝ → ℝ) (ω : ℝ) : ℝ := ‖transT V ω‖ ^ 2

/-! ## Wave packets -/

/-- `∫ c(ω) e^{-iωs} dω`. -/
def wp (c : ℝ → ℂ) (s : ℝ) : ℂ := ∫ ω : ℝ, c ω * cexp (-(I * ω * s))

/-- Admissible frequency profile: continuous, compactly supported in `ω > 0`. -/
structure IsPacket (c : ℝ → ℂ) : Prop where
  cont : Continuous c
  compact : HasCompactSupport c
  pos : tsupport c ⊆ Ioi 0

/-- The solution of the mode equation whose data are the outgoing packet `wp c (u - u₀)` at future
null infinity and `0` on the future horizon. -/
def outPacket (V : ℝ → ℝ) (c : ℝ → ℂ) (u₀ u v : ℝ) : ℂ :=
  ∫ ω : ℝ, c ω * transT V ω * cexp (I * ω * u₀) * cexp (-(I * ω * ((u + v) / 2)))
    * jost V ω ((v - u) / 2)

/-- `∂_u outPacket`. -/
def outPacketDu (V : ℝ → ℝ) (c : ℝ → ℂ) (u₀ u v : ℝ) : ℂ :=
  ∫ ω : ℝ, c ω * transT V ω * (-(I * ω)) * cexp (-(I * ω * (u - u₀))) * coefA V ω ((v - u) / 2)

/-- `∂_v outPacket`. -/
def outPacketDv (V : ℝ → ℝ) (c : ℝ → ℂ) (u₀ u v : ℝ) : ℂ :=
  ∫ ω : ℝ, c ω * transT V ω * (-(I * ω)) * cexp (-(I * ω * (v - u₀))) * coefB V ω ((v - u) / 2)

/-! ## Solutions of the mode equation outside the star -/

/-- `h` solves `4 ∂_u ∂_v h + V((v-u)/2) h = 0` on `{v > vs}`, with `p = ∂_u h`, `q = ∂_v h`. -/
structure IsModeSolution (V : ℝ → ℝ) (vs : ℝ) (h p q : ℝ → ℝ → ℂ) : Prop where
  cont : ContinuousOn (Function.uncurry h) {z | vs < z.2}
  contp : ContinuousOn (Function.uncurry p) {z | vs < z.2}
  contq : ContinuousOn (Function.uncurry q) {z | vs < z.2}
  du : ∀ u v, vs < v → HasDerivAt (fun u' => h u' v) (p u v) u
  dv : ∀ u v, vs < v → HasDerivAt (fun v' => h u v') (q u v) v
  dvdu : ∀ u v, vs < v → HasDerivAt (fun v' => p u v') (-(V ((v - u) / 2) / 4 : ℝ) * h u v) v
  dudv : ∀ u v, vs < v → HasDerivAt (fun u' => q u' v) (-(V ((v - u) / 2) / 4 : ℝ) * h u v) u

/-- The complex vector space of solutions of the mode equation on `{v > vs}`. -/
def modeSpace (V : ℝ → ℝ) (vs : ℝ) : Submodule ℂ (ℝ → ℝ → ℂ) where
  carrier := {h | ∃ p q, IsModeSolution V vs h p q}
  zero_mem' := ⟨0, 0, by
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, ?_, ?_, ?_, ?_⟩ <;>
      intro u v _ <;> simpa using hasDerivAt_const _ (0 : ℂ)⟩
  add_mem' := by
    rintro h₁ h₂ ⟨p₁, q₁, H₁⟩ ⟨p₂, q₂, H₂⟩
    refine ⟨p₁ + p₂, q₁ + q₂, H₁.cont.add H₂.cont, H₁.contp.add H₂.contp, H₁.contq.add H₂.contq,
      fun u v hv => (H₁.du u v hv).add (H₂.du u v hv),
      fun u v hv => (H₁.dv u v hv).add (H₂.dv u v hv), fun u v hv => ?_, fun u v hv => ?_⟩
    · convert (H₁.dvdu u v hv).add (H₂.dvdu u v hv) using 1
      simp only [Pi.add_apply]; ring
    · convert (H₁.dudv u v hv).add (H₂.dudv u v hv) using 1
      simp only [Pi.add_apply]; ring
  smul_mem' := by
    rintro a h ⟨p, q, H⟩
    refine ⟨a • p, a • q, H.cont.const_smul a, H.contp.const_smul a, H.contq.const_smul a,
      fun u v hv => (H.du u v hv).const_smul a,
      fun u v hv => (H.dv u v hv).const_smul a, fun u v hv => ?_, fun u v hv => ?_⟩
    · convert (H.dvdu u v hv).const_smul a using 1
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    · convert (H.dudv u v hv).const_smul a using 1
      simp only [Pi.smul_apply, smul_eq_mul]; ring

/-! ## The quantum field and its states -/

/-- Klein–Gordon product `i ∫ (ḡ₁ g₂' - ḡ₁' g₂) du` of data on the null line `v = v₁`. -/
def kgNull (g₁ g₂ : ℝ → ℂ) : ℂ :=
  I * ∫ u, (starRingEnd ℂ (g₁ u) * deriv g₂ u - starRingEnd ℂ (deriv g₁ u) * g₂ u)

/-- The mode solution `h` is localised at the horizon: on `v ≥ v₁` it vanishes for `u ≤ u₁` (so it
has no data at past null infinity) and its data on the null line `v = v₁` have compact support. -/
structure HorizonLocalized (u₁ v₁ : ℝ) (h : ℝ → ℝ → ℂ) : Prop where
  zero : ∀ u v, u ≤ u₁ → v₁ ≤ v → h u v = 0
  compact : HasCompactSupport (fun u => h u v₁)

/-- The `(ℓ,m)` mode of the quantized field outside the star, in a state.
`A` is the `*`-algebra of the field, `φ` the state, and `a h = (h, Φ)` the Klein–Gordon product of
the solution `h` with the field: the annihilator of the mode `h`. -/
structure ModeFieldState (V : ℝ → ℝ) (vs u₁ v₁ : ℝ) (A : Type*) [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] where
  /-- the state -/
  φ : A →ₗ[ℂ] ℂ
  normalized : φ 1 = 1
  nonneg : ∀ x : A, 0 ≤ (φ (star x * x)).re
  real : ∀ x : A, (φ (star x * x)).im = 0
  /-- the annihilators -/
  a : modeSpace V vs →ₛₗ[starRingEnd ℂ] A
  /-- canonical commutation relations, for solutions localised at the horizon -/
  ccr : ∀ h₁ h₂ : modeSpace V vs, HorizonLocalized u₁ v₁ h₁.1 → HorizonLocalized u₁ v₁ h₂.1 →
    a h₁ * star (a h₂) - star (a h₂) * a h₁ =
      algebraMap ℂ A (kgNull (fun u => h₁.1 u v₁) (fun u => h₂.1 u v₁))

section
variable {V : ℝ → ℝ} {vs u₁ v₁ : ℝ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- Expectation of the number operator `N(h) = a(h)* a(h)`. -/
def ModeFieldState.number (F : ModeFieldState V vs u₁ v₁ A) (h : modeSpace V vs) : ℝ :=
  (F.φ (star (F.a h) * F.a h)).re

/-- The Kruskal coordinate `U = -e^{-κu}`, regular across the future horizon `U = 0`. -/
def kruskalU (κ u : ℝ) : ℝ := -Real.exp (-(κ * u))

/-- **Hadamard condition at the horizon.**  Near the sphere where the star crosses `r = 2M`, the
symmetrized two-point function of the mode field on the null line `v = v₁` is
`2 (-(1/4π) log |U - U'| + w(U,U'))` with `w` of class `C²` up to and across the horizon `U = 0`. -/
def ModeFieldState.HadamardAtHorizon (F : ModeFieldState V vs u₁ v₁ A) (κ : ℝ) : Prop :=
  ∃ w : ℝ → ℝ → ℂ,
    (∃ O : Set (ℝ × ℝ), IsOpen O ∧ Icc (kruskalU κ u₁) 0 ×ˢ Icc (kruskalU κ u₁) 0 ⊆ O ∧
      ContDiffOn ℝ 2 (Function.uncurry w) O) ∧
    ∀ h : modeSpace V vs, HorizonLocalized u₁ v₁ h.1 →
      F.φ (star (F.a h) * F.a h + F.a h * star (F.a h)) =
        ∫ u, ∫ u', deriv (fun s => h.1 s v₁) u * starRingEnd ℂ (deriv (fun s => h.1 s v₁) u') *
          (8 * (((-(1 / (4 * Real.pi)) * Real.log |kruskalU κ u - kruskalU κ u'| : ℝ) : ℂ)
            + w (kruskalU κ u) (kruskalU κ u')))

/-- Late incoming solutions.  The solutions `k u₀` have the positive-frequency packet
`wp ρ (v - u₀)` as data at past null infinity (`u → -∞`, `v ≥ v₁`), which moves off to late advanced
time as `u₀ → ∞`, and their data on the null line `v = v₁` tend to zero in `H¹`, apart from the
corner value `wp ρ (v₁ - u₀)` (itself tending to zero) shared with past null infinity. -/
structure LateIncoming (u₁ v₁ : ℝ) (ρ : ℝ → ℂ) (k : ℝ → modeSpace V vs) : Prop where
  scri : ∀ u₀ v, v₁ ≤ v → Tendsto (fun u => (k u₀).1 u v) atBot (𝓝 (wp ρ (v - u₀)))
  integrable : ∀ u₀, Integrable (fun u =>
    ‖(k u₀).1 u v₁ - (Iic u₁).indicator (fun _ => wp ρ (v₁ - u₀)) u‖ ^ 2)
  integrable_deriv : ∀ u₀, Integrable (fun u => ‖deriv (fun s => (k u₀).1 s v₁) u‖ ^ 2)
  tendsto : Tendsto (fun u₀ => ∫ u,
    ‖(k u₀).1 u v₁ - (Iic u₁).indicator (fun _ => wp ρ (v₁ - u₀)) u‖ ^ 2) atTop (𝓝 0)
  tendsto_deriv : Tendsto (fun u₀ => ∫ u, ‖deriv (fun s => (k u₀).1 s v₁) u‖ ^ 2) atTop (𝓝 0)

/-- **No incoming radiation at late times**: the state contains no quanta in late incoming
modes. -/
def ModeFieldState.NoIncomingRadiation (F : ModeFieldState V vs u₁ v₁ A) : Prop :=
  ∀ ρ : ℝ → ℂ, IsPacket ρ → ∀ k : ℝ → modeSpace V vs, LateIncoming u₁ v₁ ρ k →
    Tendsto (fun u₀ => F.number (k u₀)) atTop (𝓝 0)

/-- Incoming radiation with `n ω` quanta per mode of frequency `ω`: the replacement of
`NoIncomingRadiation` for, say, a star formed in a heat bath. -/
def ModeFieldState.IncomingOccupation (F : ModeFieldState V vs u₁ v₁ A) (n : ℝ → ℝ) : Prop :=
  ∀ ρ : ℝ → ℂ, IsPacket ρ → ∀ k : ℝ → modeSpace V vs, LateIncoming u₁ v₁ ρ k →
    Tendsto (fun u₀ => F.number (k u₀)) atTop (𝓝 (4 * Real.pi * ∫ ω, ω * n ω * ‖ρ ω‖ ^ 2))

/-- Late incoming modes are asymptotically uncorrelated with modes localised at the horizon. -/
def ModeFieldState.IncomingUncorrelated (F : ModeFieldState V vs u₁ v₁ A) : Prop :=
  ∀ ρ : ℝ → ℂ, IsPacket ρ → ∀ k g : ℝ → modeSpace V vs, LateIncoming u₁ v₁ ρ k →
    (∀ u₀, HorizonLocalized u₁ v₁ (g u₀).1) → (∃ C, ∀ᶠ u₀ in atTop, F.number (g u₀) ≤ C) →
    Tendsto (fun u₀ => F.φ (star (F.a (g u₀)) * F.a (k u₀))) atTop (𝓝 0)

end

/-! ## The Planck factor -/

/-- `ω / (e^{2πω/κ} - 1)`. -/
def planckWeight (κ ω : ℝ) : ℝ := ω / (Real.exp (2 * Real.pi * ω / κ) - 1)

/-- `(1/2π) ∫ g(u) e^{iωu} du`, inverse to `wp`. -/
def ft (g : ℝ → ℂ) (ω : ℝ) : ℂ := 1 / (2 * Real.pi) * ∫ u : ℝ, g u * cexp (I * ω * u)

end Hawking
