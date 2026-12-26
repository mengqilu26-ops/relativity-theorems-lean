# Strong shocks have no smooth profile in sharply causal conformal BDNK fluids

Paper proof, 26 December 2026, by Claude, an AI model. The theorem is proved in Lean in `BDNK/Shock/`
(`BDNK.Shock.no_profile_of_strong_shock`). Section 8 treats the end point `e = 1`, where every shock has a smooth profile; this is proved in Lean in
`BDNK/Shock/E1/`. Nothing here has been peer reviewed. We are not aware of an earlier proof of either result; a literature search found none,
but some related work could not be opened (Physica D 133829 and 133856, and a paper by Freistühler and Pellhammer announced as in preparation).

The Lean proof follows the same steps with two simplifications. On `Γ = 0` the sign of `Φ` comes from an identity, so section 3 needs no limit at
infinity. And the profile is followed from its last point at the upstream state, so section 4 needs no uniqueness theorem.

## 1. Statement

Minkowski space, dimension 1+3, signature (-,+,+,+). The fluid has energy density `ε = θ⁴`, pressure `ε/3`, shear
viscosity `θ³` (constants scaled to one), unit velocity `u`, and stress tensor

    T^{ab} = (ε + 𝒜) u^a u^b + ((ε + 𝒜)/3) Δ^{ab} - 2 θ³ σ^{ab} + u^a 𝒬^b + u^b 𝒬^a,
    𝒜   = χ θ³ (3 u·∂ ln θ + ∂·u),        𝒬^a = λ θ³ (u·∂ u^a + Δ^{ab} ∂_b ln θ),
    χ   = 4/e,   λ = 12/(4 - e),   0 < e < 1.

Here `Δ^{ab} = g^{ab} + u^a u^b` and `σ^{ab} = ½Δ^{ac}Δ^{bd}(∂_c u_d + ∂_d u_c - ⅔Δ_{cd} ∂·u)`. This is the conformal BDNK fluid in the
*sharply causal* case: in the rest frame the squared characteristic speeds are `1` and `(1-e)/9` (sound) and `(4-e)/12 < 1` (shear).
In the notation of Freistühler (arXiv:2103.16661), with `η = 1`, `μ = χ/3` and `ν = λ`; sharp causality is condition (1.13) there. The
parameter `e = 4η/(3μ)` is that of Pellhammer's thesis, (7.28). The end point `e = 1`, excluded here, is `μ = 4η/3`, `ν = 4η`; see section 8.

A *standing shock* is a pair of distinct constant states `(θ₋, v₋)`, `(θ₊, v₊)`, with `u = (√(1+v²), v, 0, 0)`, `v₋ > v₊ > 0`, having
equal ideal fluxes `T^{01}`, `T^{11}`; the fluid enters at `x = -∞`. A *C¹ profile* is a pair of C¹ functions `(θ, v)(x)` on ℝ,
`θ > 0`, with `T^{01}`, `T^{11}` constant and limits `(θ₋, v₋)` at `-∞`, `(θ₊, v₊)` at `+∞`.

**Theorem.** For every `e ∈ (0,1)` there is `v*(e)` such that no standing shock with `v₋ > v*(e)` has a C¹ profile.

(`v` is the spatial part of the four-velocity; `v₋ → ∞` means that the upstream speed tends to that of light.)

## 2. The equations

Let `F(θ,v) = (θ⁴(4v²+1)/3, (4/3)θ⁴ v√(1+v²))` be the ideal fluxes `(T^{11},T^{01})`. The full fluxes are `F + θ³B(v)ψ'`, where
`ψ = (ln θ, v)` and `B` is given below. So for a profile `θ³B(v)ψ' = k - F(θ,v)` with a constant vector `k`.

**Claim: `k = F(θ₋,v₋)`.** As `x → -∞`, `B(v) → B(v₋)`, which is invertible by (1), because `v₋² > 1/2 > w_s` (see "Rest points"). So `ψ'` has a
limit. Since `ψ` converges, this limit is 0. Hence `k = F(θ₋,v₋)`, which equals `F(θ₊,v₊)` by the definition of a shock.

Replacing `θ` by a constant multiple and rescaling `x`, we may assume `k = (1,q)`. Write `w = v²`, `α = θ⁴`, `h = √(w(1+w))`, `c = e + 8`,

    S₅ = 2cw + 5e + 4,   S₃ = 2cw + 3e,   P₀ = (e+2)cw + (1-e)(4-e),   P₁ = (e+2)cw + e² + e + 16,
    R₁ = 1 - α(4w+1)/3,  R₂ = q - 4αh/3.

The flux conditions are linear: `θ³ B (ln θ, v)' = (R₁, R₂)`, with `B = B(v)`. Direct computation gives

    det B = 16 (c w - (1-e)) / (e(4-e)√(1+w)),        B₁₁ = 4 √w S₅ / (e(4-e)) > 0.          (1)

So `B` is singular exactly at `w = w_s := (1-e)/(8+e) > 0`, and `det B > 0` for `w > w_s`. Multiplying by `adj B` gives, on `w > w_s`,

    α' = 2gαΦ,   w' = 3gwΓ,   g = 1/(6√w (cw - (1-e)) θ³) > 0,                                   (2)
    Φ = eαw((e+2)w + e - 7) + wP₁ - q h P₀,
    Γ = -eα(1+w)(2w-1) + q h S₅ - (1+w)S₃.

Below, a dot is the `x`-derivative divided by `g > 0`, so `α̇ = 2αΦ` and `ẇ = 3wΓ`.
Precisely, with `n = e(4-e)`: `(adj B·R)₁ = 4Φ/(3n√w√(1+w))` and `(adj B·R)₂ = 4Γ/(n√(1+w))`. Two identities:

    B₁₁ (adj B·R)₁ + B₁₂ (adj B·R)₂ = det B · R₁,                                               (3)
    Φ + ((e+2)/2) Γ = Ψ := eα((e/2-8)w + (e+2)/2) + (3/2)e( c(qh - w) - (e+2) ).                (4)

By (4) and (2), `(ln(α w^{(e+2)/3}))˙ = 2Ψ`.                                                    (5)

**Rest points.** `R₁ = R₂ = 0` iff `α = α₁(w) := 3/(4w+1)` and `q² = 16w(1+w)/(4w+1)² = 1 + (8w-1)/(4w+1)²`. The right side
increases on `(0,1/2)` and decreases on `(1/2,∞)`, to the limit 1. So there are two rest points, `w₊ < 1/2 < w₋`. If
`w₋ → ∞` then `q → 1` from above and `w₊ → 1/8` from above. Hence `w₊ > 1/8 > w_s`. Also

    0 < κ := q - 1 ≤ (q²-1)/2 ≤ 1/(4w₋).                                                        (6)

## 3. The nullcline Γ = 0 for w > 1/2

There `Γ < 0` iff `α > N(w) := (q h S₅ - (1+w)S₃) / (e(1+w)(2w-1))`, and `∂Γ/∂α = -e(1+w)(2w-1) < 0`.

At a point with `Γ = 0`, (3) shows that `Φ` has the sign of `R₁`, that is, of `α₁(w) - N(w)`. If `N(w) = α₁(w)` then `Γ = 0` and
`R₁ = 0`, so `(adj B·R)₂ = B₁₁R₂ = 0` and the point is a rest point. So `α₁ - N` has constant sign on `(1/2, w₋)` and
on `(w₋, ∞)`.

* On `(w₋, ∞)`: as `w → ∞`, `N → cκ/e > 0` and `α₁ → 0`. So `Φ < 0` on the nullcline.
* On `(1/2, w₋)`: by (7) below `N(w₋/2) < 0` for large `w₋`. So `Φ > 0` on the nullcline (also where `N = 0`, on the axis `α = 0`).

**Lower bound for -Γ.** For `w ≥ 1/2`, using `h ≤ w + 1/2` and (6),

    -Γ ≥ eα(1+w)(2w-1) + (4-e)(w - 1/2) - (w + 1/2)S₅/(4w₋).                                    (7)

Indeed `(1+w)S₃ - (w+1/2)S₅ = (4-e)(w - 1/2)`. For `w ≤ w₋/2` the last term of (7) is at most `(c/4)w + C`, and
`4 - e - c/4 = 2 - 5e/4 > 3/4`. So, with `C` an absolute constant,

    -Γ ≥ (3/4)w - C      for 1/2 ≤ w ≤ w₋/2,  every α ≥ 0.                                      (8)

**Upper bound for Ψ.** For `1/2 ≤ w ≤ w₋`: `qh - w ≤ 1/2 + κ(w+1/2) ≤ 1`, so, dropping a negative term,

    Ψ ≤ e(e+2)α/2 + 9e.                                                                          (9)

## 4. The profile near the upstream state

Let `(θ,v)` be a C¹ profile, `w₋ > 2` large, and let `x₀ ≤ ∞` be the first point where `w = w_s` (`x₀ = ∞` if there is none). On
`(-∞,x₀)` equations (2) hold, and `Γ` is C¹ along the profile. Where `Γ = 0` we have `ẇ = 0` and `Γ̇ = 2αΦ ∂_αΓ`, so by section 3, if `w > 1/2`:

(N) at a zero of `Γ`, `Γ̇ < 0` if `w < w₋`, and `Γ̇ > 0` if `w > w₋`.

Choose `X` with `w > 1/2` on `(-∞,X]`.

(i) No `y ≤ X` has `w(y) < w₋` and `Γ(y) ≥ 0`. Otherwise, by (N), `Γ > 0` just to the left of `y`. Let `(z,y)` be the largest
interval on which `Γ > 0`. There `w` increases, so `w < w(y) < w₋`. If `z > -∞` then `Γ(z) = 0` and `w(z) < w₋`, so `Γ̇(z) < 0` by
(N), which is impossible as `Γ > 0` to the right of `z`. So `z = -∞` and `w ≤ w(y) < w₋` on `(-∞,y)`, contradicting `w → w₋`.

(ii) In the same way no `y ≤ X` has `w(y) > w₋` and `Γ(y) ≤ 0`.

(iii) No `y ≤ X` has `w(y) = w₋`. If `Γ(y) ≠ 0`, points just to the left of `y` violate (i) or (ii). If `Γ(y) = 0`, then
`α(y) = N(w₋) = α₁(w₋)`, so the profile is at the rest point, and by uniqueness for the ODE it is constant on `(-∞,x₀)`. Then `x₀ = ∞`,
contradicting `w → w₊` at `+∞`.

So on `(-∞,X]` either `w > w₋` and `Γ > 0` throughout, or `w < w₋` and `Γ < 0` throughout.

* In the first case (N) excludes a first zero of `Γ` later on. So `w` increases on `(-∞,x₀)`, `x₀ = ∞`, and `w` does not tend to `w₊`: a contradiction.
* In the second case (N) excludes a first zero of `Γ` as long as `w > 1/2`, so `w` is strictly decreasing there. Since `w` tends to `w₊ < 1/2` or
  reaches `w_s < 1/2`, it takes every value in `[1/2,w₋)`.

## 5. The second case: α is small when w reaches w₊ or w_s

`C, K` denote constants depending only on `e`. Order of choices: first `w₁ = w₁(e)`, then `m, M, δ` (depending on `e, w₁`), then `w₋ > 2w₁` large.
One may take `C = 5` in (8) and `C = 9` in Step 1. It suffices that `w₁ ≥ 20`, `ew₁ > 18`, `1-e > 3/(1+w₁)` and
`(1-e-3/(1+w₁))(ew₁/2-9) > 21e`. These conditions persist when `w₁` is increased.

**Step 1: `α(1+w) < 1` for `w₁ ≤ w < w₋`,** where `w₁ = w₁(e)`. As `x → -∞`, `α(1+w) → 3(1+w₋)/(4w₋+1) < 1`. At a first
point with `α(1+w) = 1`, (7) gives

    -Γ ≥ e(2w-1) + (4-e)(w-1/2) - (c/2)(w+1/2) - C ≥ (e/2)w - C,

because `2e + 4 - e - c/2 = e/2`. And, by (2) and (4),

    (ln(α(1+w)))˙ = 2Φ + 3wΓ/(1+w) = 2Ψ + (1 - e - 3/(1+w)) Γ.

By (9), `Ψ ≤ 11e`. So the right side is negative once `w ≥ w₁`, as `1 - e > 0`; but at a first point it is `≥ 0`.

**Step 2: `α ≤ K w₋^{-(1-e)/3}` at `w = w₁`.** On `w₁ ≤ w ≤ w₋/2`, with `w₁` enlarged, (8) gives `-Γ ≥ w/2`. By (5), (9) and
`ẇ = 3wΓ`,

    d ln(α w^{(e+2)/3}) / d(-ln w) = 2Ψ/(-3Γ) ≤ C/w.

Integrating from `w₋/2` to `w₁` costs at most `C/w₁`. At `w₋/2`, Step 1 gives
`α w^{(e+2)/3} ≤ w^{(e+2)/3 - 1} = (w₋/2)^{-(1-e)/3}`.

The values `w₋/2` and `w₁` are taken, by section 4.

**Step 3: from `w₁` to `w_s`.** At `α = 0`, `q = 1`, `Γ = Γ₀(w) := hS₅ - (1+w)S₃`. This is negative for `w ≥ w_s`: after squaring
and dividing by `1+w` it says that

    wS₅² - (1+w)S₃² = 4(e-4)(e+8)w² + 4(e²-14e+4)w - 9e²

is negative. This is concave in `w`; at `w_s` its value is `-9e(e+2)²/(e+8)` and its derivative is `-4(e+2)²`. So on the compact
interval `[w_s, w₁]` we have `Γ₀ ≤ -m < 0`. There are `M, δ > 0`, depending on `e`, such that `-Γ ≥ m/2` and `|Φ| ≤ M` when
`w ∈ [w_s,w₁]`, `0 ≤ α ≤ δ`, `κ ≤ δ`. While this holds,
`|d ln α / d ln w| ≤ 4M/(3m)`, so `α ≤ K α(w₁) ≤ K' w₋^{-(1-e)/3}`. For `w₋` large this is less than `δ`, so the condition persists:
`0 < α ≤ δ` and `Γ ≤ -m/2` as long as `w₁ ≥ w ≥ w_s`.

## 6. Conclusion

Let `x₁` be the point where `w = w₁`. If `x₀ = ∞`, then `w_s < w ≤ w₁` and `Γ ≤ -m/2` on `[x₁,∞)`. Letting `x → ∞` gives `Γ ≤ -m/2` at
`(θ₊,v₊)`. But this is a rest point, where `Γ = 0`: a contradiction.

If `x₀ < ∞`, then `v(x₀) = √w_s > 0`, `θ(x₀) > 0`, and `Γ ≤ -m/2` there by continuity. The equation `θ³Bψ' = R` holds at `x₀` with `ψ` of class C¹. Multiplying by
`adj B` gives `adj B·R = θ³ det B ψ' = 0` at `x₀`. But `(adj B·R)₂ = 4Γ/(n√(1+w)) < 0` there. This is a contradiction. ∎

## 7. Remarks

1. `e < 1` is used in three places: `w_s > 0`; the coefficient `1-e` of `Γ` in Step 1; the exponent `(1-e)/3` in Step 2. The case `e = 1` is
   different, see section 8.
2. Numerics (not part of the proof): breakdown first appears at `log₁₀ w₋ ≈ 2.0, 1.5, 3.1, 4.7, 18.7` for `e = 0.01, 0.1, 0.5, 0.64, 0.9`. The
   threshold grows very fast as `e → 1`. No uniformity in `e` is claimed.
3. Earlier work. The rest points and the saddle property are in Freistühler (arXiv:2103.16661); `det B` is in Pellhammer (arXiv:2301.11743).
   Freistühler proved non-existence for some shocks in the strictly causal case and left the sharply causal case open. Pellhammer proved that in
   the sharply causal case there is always a range of shocks with an oscillatory profile or none. Pellhammer's thesis (Konstanz 2024) reports the breakdown at
   `det B = 0` numerically in its outlook and leaves the analysis to future work. It also proves (Prop. 7.4.5) that a fixed shock has a profile once
   `e` is below a bound depending on the shock. This is consistent with the theorem, where `e` is fixed first, and it forces `v*(e) → ∞` as `e → 0`.
   The numerical study arXiv:2104.00804 gives evidence that arbitrarily strong shocks are smoothly resolved when the maximal characteristic speed
   is that of light or larger. The theorem shows that this extrapolation fails when the two speeds are equal. It does not conflict with their data: for their
   frame B (`e = 0.64`) breakdown appears numerically only above upstream speed about `0.99999`, beyond their strongest example `0.9999`.
4. The theorem excludes C¹ profiles only. It says nothing about discontinuous or weak travelling waves.

## 8. The end point `e = 1`

**Theorem.** For `e = 1` every standing shock has a C^∞ profile, and every C¹ profile of it is a translate of this one.

*Equations.* Put `V = v/√(1+v²)`, `s = V²`, `a = ε/T¹¹`, `q = T⁰¹/T¹¹`. For `v > 0` constant fluxes are equivalent to

    V' = κ M,   a' = κ 4VaN/(1-s),   M = -a(3s-1) + 9qV(1+s) - 3(1+5s),   N = a(3s-2) + 3s + 6 - 9qV,

with `κ = T¹¹ √(1-s) / (36 η₀ ε^{3/4} s) > 0`. The downstream and upstream values `p < m` of `V` satisfy `3pm = 1`, `1/3 < p < 1/√3 < m < 1`,
`q = 4p/(1+3p²) ∈ (1, 2/√3)`. The rest points are `P₊`, `P₋` with `a = 3(1-s)/(1+3s)`.

*Funnel.* Let `W` be the set `p ≤ V ≤ m`, `M ≤ 0`, `a ≤ 3-3qV`, `4Va ≥ (1-s)(V+2)`. An orbit in `W` can leave it only through `V = p`:

- where `M = 0`, `p < V < m`, one has `M' < 0`; and `M < 0` on `3s = 1`;
- where `a = 3-3qV`, `(a-3+3qV)'` is `κM(3q(1+s)-6V)/(1-s) < 0`;
- where `4Va = (1-s)(V+2)`, the derivative of the difference is affine in `q`, and positive at `q = 1` and at `q = 4V/(1+3s)`. At `q = 1` this is
  `-3V⁵+18V⁴+3V³+7V²-9V+2 > 0`.

*The orbit from `P₋`.* Start orbits in `W` at points that tend to `P₋`. Each reaches a fixed line `V = c < 1/√3`, since otherwise it would tend to a rest
point in between. The closer the start, the longer the orbit takes. So by a nested
intersection of compact sets there is a point on the line whose whole backward orbit lies in `W`. Along it `V` is
monotone, so it tends to `P₋` as `x → -∞`. This replaces the unstable manifold theorem.

*After `V = p`.* If the orbit stays in `V > p`, it tends to `P₊`. Otherwise use, for `3s < 1`, `Z = a/((1-s)(1-3s))`, `L = (1-s)(1-3s)²`,

    V' = κL(Z - F(V)),   Z' = -κLG(V)Z,   F = (3(1+5s)-9qV(1+s))/L,   G = 36s(1+3s)(4V/(1+3s)-q)/((1-s)(1-3s)³),
    E = Z - F(p) ln Z + ∫_p^V G,   E' = -κLG(V)(F(V)-F(p)) ≤ 0,

because `G` and `F(V)-F(p)` both have the sign of `V-p`. At the first point with `V = p` the lower barrier gives `Z > 21/8 > F(1/4)`. As `E` decreases,
every later downward crossing of `V = p` has at least this value of `Z`, and `Z` increases while `V < p`. So `V' > 0` would hold at `V = 1/4`, and this
value is never reached. The orbit stays in a compact set, and `E` decreases strictly except on `V = p`. So it tends to `P₊`.

*Uniqueness.* The signs of `M'` show that a C¹ profile starts with `V < m`, `M < 0`; the other side leads away from `p`. It also starts with `a < 3-3qV`: otherwise
`a/(1-s)` would decrease from its value at `P₋`, and that contradicts `a ≥ 3-3qV`. Near `V = m` two profiles are graphs over `V`. In this region the slope of `a/(1-s)`
as a function of `V` increases with `a`. So the squared difference of the two graphs does not decrease in `V`, and it tends to `0` as `V → m`. Hence it is `0`, the
profiles meet, and they are translates by uniqueness for ordinary differential equations.

*Consequence, not in Lean.* Freistühler proved that in the strictly causal case, for `μ, ν > 0`, some shocks have no profile. So `μ = 4η/3`, `ν = 4η` is the only causal choice of
positive coefficients for which all shocks have C¹ profiles.
