import ZerothLaw.Killing
import ZerothLaw.Tangent
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Geometry of a Killing horizon

On a Killing horizon `𝓗` of `K` we prove: `K^⊥ = T𝓗`; hypersurface orthogonality
`K_{[μ} ∇_ν K_{ρ]} = 0` (Frobenius), used in the equivalent form `nabla_form`; existence and
uniqueness of the surface gravity `κ`; and the identity `dκ(w) = - g(∇²_{w,n} K, K)` for `w`
tangent to `𝓗` and `g(K, n) = 1`, which `ZerothLaw.Main` turns into `dκ(w) = - Ric(K, w)`.
-/

open Bundle FiberBundle Filter Set
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace ZerothLaw

open Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {S : Spacetime I M}

/-! ### Linear algebra of a nonzero vector -/

theorem exists_pair_one {p : M} {k : TangentSpace I p} (hk : k ≠ 0) :
    ∃ n : TangentSpace I p, S.g p k n = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, S.g p k m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hk (S.nondegenerate p k hcon)
  exact ⟨(S.g p k m)⁻¹ • m, by simp [hm]⟩

/-- A vector orthogonal to `k^⊥` is a multiple of `k`. -/
theorem eq_smul_of_orthogonal {p : M} {k n : TangentSpace I p} (hn : S.g p k n = 1)
    {a : TangentSpace I p} (ha : ∀ z, S.g p k z = 0 → S.g p a z = 0) : a = S.g p a n • k := by
  refine sub_eq_zero.1 (S.nondegenerate p _ fun x ↦ ?_)
  have h1 := ha (x - S.g p k x • n) (by simp [hn])
  simp only [map_sub, map_smul, smul_eq_mul, sub_apply, smul_apply] at h1 ⊢
  linarith

/-! ### First-order geometry -/

section FirstOrder

variable [T2Space M] [I.Boundaryless] {K : Π x : M, TangentSpace I x} {𝓗 : Set M}

theorem IsKillingHorizon.normal_of_defining (h : IsKillingHorizon S K 𝓗) {U : Set M} {f : M → ℝ}
    (hf : IsLocalDefiningFunction I 𝓗 U f) {p : M} (hpU : p ∈ U) (hpH : p ∈ 𝓗)
    {v : TangentSpace I p} (hv : d% f p v = 0) : S.g p (K p) v = 0 :=
  h.normal p hpH v ⟨U, f, hpU, hf, hv⟩

/-- On a Killing horizon the tangent space of `𝓗` is the orthogonal complement of `K`. -/
theorem IsKillingHorizon.tangent_iff (h : IsKillingHorizon S K 𝓗) {U : Set M} {f : M → ℝ}
    (hf : IsLocalDefiningFunction I 𝓗 U f) {p : M} (hpU : p ∈ U) (hpH : p ∈ 𝓗)
    (v : TangentSpace I p) : d% f p v = 0 ↔ S.g p (K p) v = 0 := by
  refine ⟨h.normal_of_defining hf hpU hpH, fun hv ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_pair_one (S := S) (h.null p hpH).1
  have hfn : d% f p n ≠ 0 := by
    intro h0
    have := h.normal_of_defining hf hpU hpH h0
    rw [hn] at this
    exact one_ne_zero this
  have h1 : d% f p (v - (d% f p v / d% f p n) • n) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfn, sub_self]
  have h2 := h.normal_of_defining hf hpU hpH h1
  rw [map_sub, map_smul, hv, hn, smul_eq_mul, mul_one, zero_sub, neg_eq_zero, div_eq_zero_iff] at h2
  exact h2.resolve_right hfn

/-- `∇K` vanishes on `T𝓗 × T𝓗` (Frobenius and Killing's equation). -/
theorem IsKillingHorizon.nabla_tangent (h : IsKillingHorizon S K 𝓗) {p : M} (hpH : p ∈ 𝓗)
    {y z : TangentSpace I p} (hy : S.g p (K p) y = 0) (hz : S.g p (K p) z = 0) :
    S.g p (S.connection K p y) z = 0 := by
  obtain ⟨U, f, hpU, hf⟩ := h.hypersurface p hpH
  have hKr := h.killing.vreg p
  have hfr := hf.freg hpU
  obtain ⟨n, hn⟩ := exists_pair_one (S := S) (h.null p hpH).1
  have hfn : d% f p n ≠ 0 := by
    intro h0
    have := h.normal_of_defining hf hpU hpH h0
    rw [hn] at this
    exact one_ne_zero this
  have hf2 : CMDiffAt 2 f p := by simpa using hfr.contMDiffAt 2
  have he : ∀ v : TangentSpace I p, MDiffAt (fun q ↦ d% f q (extend E v q)) p := fun v ↦
    mdifferentiableAt_mvfderiv_extend hf2 v
  have ha : ∀ v : TangentSpace I p, FReg I p (fun q ↦ S.g q (K q) (extend E v q)) := fun v ↦
    hKr.g S (vreg_extend v)
  -- the symmetric second fundamental form
  have key : ∀ a b : TangentSpace I p, S.g p (K p) a = 0 → S.g p (K p) b = 0 →
      d% (fun q ↦ S.g q (K q) (extend E a q)) p b * d% f p n
        = d% (fun q ↦ d% f q (extend E a q)) p b := by
    intro a b ha0 hb0
    have hfa := (h.tangent_iff hf hpU hpH a).2 ha0
    have hfb := (h.tangent_iff hf hpU hpH b).2 hb0
    have hc : ∀ v : TangentSpace I p, CMDiffAt 1 (fun q ↦ d% f q (extend E v q)) p := fun v ↦
      contMDiffAt_mvfderiv_extend hf2 v
    have hc' : ∀ v : TangentSpace I p, CMDiffAt 1 (fun q ↦ S.g q (K q) (extend E v q)) p :=
      fun v ↦ by simpa using (ha v).contMDiffAt 1
    have hvan : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → ((fun q ↦ S.g q (K q) (extend E a q)) *
        (fun q ↦ d% f q (extend E n q)) - (fun q ↦ S.g q (K q) (extend E n q)) *
        (fun q ↦ d% f q (extend E a q))) q = 0 := by
      filter_upwards [hf.isOpen.mem_nhds hpU] with q hqU hqH
      have := h.normal_of_defining hf hqU hqH
        (v := d% f q (extend E n q) • extend E a q - d% f q (extend E a q) • extend E n q)
        (by simp only [map_sub, map_smul, smul_eq_mul]; ring)
      simp only [map_sub, map_smul, smul_eq_mul] at this
      simp only [Pi.sub_apply, Pi.mul_apply]
      linarith
    have h0 := tangent_deriv_eq_zero hf hpU hpH (φ := (fun q ↦ S.g q (K q) (extend E a q)) *
        (fun q ↦ d% f q (extend E n q)) - (fun q ↦ S.g q (K q) (extend E n q)) *
        (fun q ↦ d% f q (extend E a q)))
      (((hc' a).mul (hc n)).sub ((hc' n).mul (hc a))) hvan b hfb
    rw [mvfderiv_sub ((ha a).mdiffAt.mul (he n)) ((ha n).mdiffAt.mul (he a)),
      mvfderiv_mul (ha a).mdiffAt (he n), mvfderiv_mul (ha n).mdiffAt (he a)] at h0
    simp only [sub_apply, add_apply, smul_apply, extend_apply_self, smul_eq_mul, hn, hfa, ha0]
      at h0
    linarith
  have hcomm := mvfderiv_extend_comm hf2 z y
  have h1 := key y z hy hz
  have h2 := key z y hz hy
  have h3 : d% (fun q ↦ S.g q (K q) (extend E y q)) p z
      = d% (fun q ↦ S.g q (K q) (extend E z q)) p y := by
    apply mul_right_cancel₀ hfn
    rw [h1, h2, hcomm]
  rw [d_g S hKr.mdiffAt (vreg_extend y).mdiffAt, d_g S hKr.mdiffAt (vreg_extend z).mdiffAt] at h3
  have h4 := (cov_extend_comm S p z y).self_of_nhds
  simp only [extend_apply_self] at h3 h4
  rw [h4] at h3
  have h5 := h.killing.killing p y z
  rw [S.symm p y] at h5
  linarith

/-- `K` is an eigenvector direction: `∇_w K` is proportional to `K` for `w` tangent to `𝓗`. -/
theorem IsKillingHorizon.nabla_eq_smul (h : IsKillingHorizon S K 𝓗) {p : M} (hpH : p ∈ 𝓗)
    {n w : TangentSpace I p} (hn : S.g p (K p) n = 1) (hw : S.g p (K p) w = 0) :
    S.connection K p w = S.g p (S.connection K p w) n • K p :=
  eq_smul_of_orthogonal hn fun _ hz ↦ h.nabla_tangent hpH hw hz

/-- The form of `∇K` on `𝓗`: `g(∇_y K, z) = θ(y) g(K, z) - θ(z) g(K, y)`. -/
theorem IsKillingHorizon.nabla_form (h : IsKillingHorizon S K 𝓗) {p : M} (hpH : p ∈ 𝓗)
    {n : TangentSpace I p} (hn : S.g p (K p) n = 1) (y z : TangentSpace I p) :
    S.g p (S.connection K p y) z
      = S.g p (K p) z * S.g p (S.connection K p (y - S.g p (K p) y • n)) n
        - S.g p (K p) y * S.g p (S.connection K p (z - S.g p (K p) z • n)) n := by
  have h0 := h.nabla_tangent hpH (y := y - S.g p (K p) y • n) (z := z - S.g p (K p) z • n)
    (by simp [hn]) (by simp [hn])
  have h1 := h.killing.killing p n n
  have h2 := h.killing.killing p n z
  rw [S.symm p n] at h1 h2
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h0 ⊢
  linear_combination h0 - (S.g p (K p) y * S.g p (K p) z / 2) * h1 + S.g p (K p) y * h2

/-- Existence and uniqueness of the surface gravity at each point of a Killing horizon. -/
theorem IsKillingHorizon.existsUnique_surfaceGravity (h : IsKillingHorizon S K 𝓗) {p : M}
    (hpH : p ∈ 𝓗) : ∃! κ : ℝ, IsSurfaceGravityAt S K p κ := by
  obtain ⟨n, hn⟩ := exists_pair_one (S := S) (h.null p hpH).1
  refine ⟨_, h.nabla_eq_smul hpH hn (h.null p hpH).2, fun κ hκ ↦ ?_⟩
  have h1 : S.g p (S.connection K p (K p)) n = S.g p (κ • K p) n := by rw [hκ]
  simpa [hn] using h1.symm

theorem IsKillingHorizon.surfaceGravity_spec (h : IsKillingHorizon S K 𝓗) {p : M}
    (hpH : p ∈ 𝓗) : IsSurfaceGravityAt S K p (surfaceGravity S K p) := by
  have hex := (h.existsUnique_surfaceGravity hpH).exists
  rw [surfaceGravity, dite_eq_left hex]
  exact hex.choose_spec

theorem IsKillingHorizon.surfaceGravity_eq (h : IsKillingHorizon S K 𝓗) {p : M}
    (hpH : p ∈ 𝓗) {κ : ℝ} (hκ : IsSurfaceGravityAt S K p κ) : surfaceGravity S K p = κ :=
  (h.existsUnique_surfaceGravity hpH).unique (h.surfaceGravity_spec hpH) hκ

/-- The two definitions of the surface gravity agree: at a point of a Killing horizon,
`K^ν ∇_ν K^μ = κ K^μ` if and only if `∇_μ (K^ν K_ν) = -2 κ K_μ`. -/
theorem IsKillingField.isSurfaceGravityAt_iff (h : IsKillingField S K) (p : M) (κ : ℝ) :
    IsSurfaceGravityAt S K p κ ↔
      ∀ v : TangentSpace I p, d% (fun q ↦ S.g q (K q) (K q)) p v = -2 * κ * S.g p (K p) v := by
  have key : ∀ v : TangentSpace I p, d% (fun q ↦ S.g q (K q) (K q)) p v
      = -2 * S.g p (S.connection K p (K p)) v := by
    intro v
    rw [d_g S (h.vreg p).mdiffAt (h.vreg p).mdiffAt]
    have h1 := h.killing p (K p) v
    rw [S.symm p (S.connection K p v)]
    linarith
  constructor
  · intro hκ v
    rw [key, hκ]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  · intro hv
    refine sub_eq_zero.1 (S.nondegenerate p _ fun w ↦ ?_)
    have := hv w
    rw [key] at this
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    linarith

/-! ### Second-order geometry -/

/-- `∇²K` vanishes on `T𝓗 × T𝓗 × T𝓗`: the derivative along `𝓗` of `K_{[μ} ∇_ν K_{ρ]} = 0`. -/
theorem IsKillingHorizon.nabla2_tangent (h : IsKillingHorizon S K 𝓗) {p : M} (hpH : p ∈ 𝓗)
    {w y z : TangentSpace I p} (hw : S.g p (K p) w = 0) (hy : S.g p (K p) y = 0)
    (hz : S.g p (K p) z = 0) : S.g p (nabla2 S K p w y) z = 0 := by
  obtain ⟨U, f, hpU, hf⟩ := h.hypersurface p hpH
  have hKr := h.killing.vreg p
  obtain ⟨n, hn⟩ := exists_pair_one (S := S) (h.null p hpH).1
  have ha : ∀ v : TangentSpace I p, FReg I p (fun q ↦ S.g q (K q) (extend E v q)) := fun v ↦
    hKr.g S (vreg_extend v)
  have hF : ∀ u v : TangentSpace I p,
      FReg I p (fun q ↦ S.g q (S.connection K q (extend E u q)) (extend E v q)) := fun u v ↦
    ((vreg_extend u).cov S hKr).g S (vreg_extend v)
  have hda : ∀ v : TangentSpace I p, d% (fun q ↦ S.g q (K q) (extend E v q)) p w
      = S.g p (S.connection K p w) v + S.g p (K p) (S.connection (extend E v) p w) := by
    intro v
    rw [d_g S hKr.mdiffAt (vreg_extend v).mdiffAt, extend_apply_self]
  have hdF : ∀ u v : TangentSpace I p,
      d% (fun q ↦ S.g q (S.connection K q (extend E u q)) (extend E v q)) p w
      = S.g p (S.connection (fun q ↦ S.connection K q (extend E u q)) p w) v
        + S.g p (S.connection K p u) (S.connection (extend E v) p w) := by
    intro u v
    rw [d_g S ((vreg_extend u).cov S hKr).mdiffAt (vreg_extend v).mdiffAt]
    simp only [extend_apply_self]
  have hvan : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 →
      ((fun q ↦ S.g q (K q) (extend E n q))
          * (fun q ↦ S.g q (S.connection K q (extend E y q)) (extend E z q))
        + (fun q ↦ S.g q (K q) (extend E y q))
          * (fun q ↦ S.g q (S.connection K q (extend E z q)) (extend E n q))
        + (fun q ↦ S.g q (K q) (extend E z q))
          * (fun q ↦ S.g q (S.connection K q (extend E n q)) (extend E y q))) q = 0 := by
    refine Eventually.of_forall fun q hq ↦ ?_
    obtain ⟨m, hm⟩ := exists_pair_one (S := S) (h.null q hq).1
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [h.nabla_form hq hm (extend E y q) (extend E z q),
      h.nabla_form hq hm (extend E z q) (extend E n q),
      h.nabla_form hq hm (extend E n q) (extend E y q)]
    ring
  have hreg : ∀ {k : M → ℝ}, FReg I p k → CMDiffAt 1 k p := fun hk ↦ by
    simpa using hk.contMDiffAt 1
  have h0 := tangent_deriv_eq_zero hf hpU hpH (φ :=
      (fun q ↦ S.g q (K q) (extend E n q))
          * (fun q ↦ S.g q (S.connection K q (extend E y q)) (extend E z q))
        + (fun q ↦ S.g q (K q) (extend E y q))
          * (fun q ↦ S.g q (S.connection K q (extend E z q)) (extend E n q))
        + (fun q ↦ S.g q (K q) (extend E z q))
          * (fun q ↦ S.g q (S.connection K q (extend E n q)) (extend E y q)))
    ((((hreg (ha n)).mul (hreg (hF y z))).add ((hreg (ha y)).mul (hreg (hF z n)))).add
      ((hreg (ha z)).mul (hreg (hF n y)))) hvan w ((h.tangent_iff hf hpU hpH w).2 hw)
  rw [mvfderiv_add (((ha n).mdiffAt.mul (hF y z).mdiffAt).add
      ((ha y).mdiffAt.mul (hF z n).mdiffAt)) ((ha z).mdiffAt.mul (hF n y).mdiffAt),
    mvfderiv_add ((ha n).mdiffAt.mul (hF y z).mdiffAt) ((ha y).mdiffAt.mul (hF z n).mdiffAt),
    mvfderiv_mul (ha n).mdiffAt (hF y z).mdiffAt, mvfderiv_mul (ha y).mdiffAt (hF z n).mdiffAt,
    mvfderiv_mul (ha z).mdiffAt (hF n y).mdiffAt] at h0
  simp only [add_apply, smul_apply, smul_eq_mul, hda, hdF, extend_apply_self, hn, hy, hz] at h0
  have h1 := h.nabla_tangent hpH hy hz
  have h2 := h.nabla_tangent hpH hw hy
  have h3 := h.nabla_tangent hpH hw hz
  have h4 := h.nabla_form hpH hn (S.connection (extend E y) p w) z
  have h5 := h.nabla_form hpH hn y (S.connection (extend E z) p w)
  have h6 := h.killing.killing p n y
  rw [S.symm p n] at h6
  simp only [hy, hz, zero_smul, sub_zero, zero_mul, zero_sub] at h4 h5
  simp only [nabla2, map_sub, sub_apply]
  rw [h1, h2, h3] at h0
  rw [h4]
  rw [h5] at h0
  linear_combination h0 - S.g p (K p) (S.connection (extend E z) p w) * h6

/-- The derivative of the surface gravity along `𝓗`: if `∇_K K = κ K` on `𝓗` near `p` with `κ`
smooth near `p`, then `dκ(w) = - g(∇²_{w,n} K, K)` for `w` tangent to `𝓗` and `g(K, n) = 1`. -/
theorem IsKillingHorizon.d_surfaceGravity (h : IsKillingHorizon S K 𝓗) {p : M} (hpH : p ∈ 𝓗)
    {κ : M → ℝ} (hκr : FReg I p κ)
    (hκ : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → IsSurfaceGravityAt S K q (κ q))
    {n w : TangentSpace I p} (hn : S.g p (K p) n = 1) (hw : S.g p (K p) w = 0) :
    d% κ p w = - S.g p (nabla2 S K p w n) (K p) := by
  obtain ⟨U, f, hpU, hf⟩ := h.hypersurface p hpH
  have hKr := h.killing.vreg p
  have hcn := (vreg_extend n).cov S hKr
  have h1 : FReg I p (fun q ↦ S.g q (S.connection K q (extend E n q)) (K q)) := hcn.g S hKr
  have h2 : FReg I p (fun q ↦ S.g q (K q) (extend E n q)) := hKr.g S (vreg_extend n)
  -- `g(∇_n K, K) = - κ g(K, n)` on `𝓗`
  have hvan : ∀ᶠ q in 𝓝 p, q ∈ 𝓗 → ((fun q ↦ S.g q (S.connection K q (extend E n q)) (K q))
      + κ * (fun q ↦ S.g q (K q) (extend E n q))) q = 0 := by
    filter_upwards [hκ] with q hq hqH
    have h3 := h.killing.killing q (extend E n q) (K q)
    rw [hq hqH] at h3
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [map_smul, smul_eq_mul, S.symm q (extend E n q)] at h3
    exact h3
  have hreg : ∀ {k : M → ℝ}, FReg I p k → CMDiffAt 1 k p := fun hk ↦ by
    simpa using hk.contMDiffAt 1
  have h0 := tangent_deriv_eq_zero hf hpU hpH
    (φ := (fun q ↦ S.g q (S.connection K q (extend E n q)) (K q))
      + κ * (fun q ↦ S.g q (K q) (extend E n q)))
    ((hreg h1).add ((hreg hκr).mul (hreg h2))) hvan w ((h.tangent_iff hf hpU hpH w).2 hw)
  rw [mvfderiv_add h1.mdiffAt (hκr.mdiffAt.mul h2.mdiffAt), mvfderiv_mul hκr.mdiffAt h2.mdiffAt,
    add_apply, add_apply, smul_apply, smul_apply, d_g S hcn.mdiffAt hKr.mdiffAt,
    d_g S hKr.mdiffAt (vreg_extend n).mdiffAt] at h0
  simp only [extend_apply_self, smul_eq_mul, hn] at h0
  have hκp := hκ.self_of_nhds hpH
  have hE : ∀ v : TangentSpace I p, S.g p (S.connection K p v) (K p)
      = - κ p * S.g p (K p) v := by
    intro v
    have h3 := h.killing.killing p v (K p)
    rw [hκp, map_smul, smul_eq_mul, S.symm p v] at h3
    linarith
  have h4 := h.nabla_eq_smul hpH hn hw
  have h5 : S.g p (S.connection K p n) (S.connection K p w)
      = S.g p (S.connection K p w) n * (- κ p) := by
    conv_lhs => rw [h4]
    rw [map_smul, smul_eq_mul, hE, hn, mul_one]
  have h6 := hE (S.connection (extend E n) p w)
  simp only [nabla2, map_sub, sub_apply]
  linear_combination h0 - h5 - h6

end FirstOrder

end ZerothLaw
