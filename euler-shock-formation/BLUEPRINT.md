# Blueprint: finite-time breakdown and shocks for relativistic Euler (Lean 4.35 + Mathlib)

Notation: `nb` background density, bars = values at `nb`; σ = c̄_s = `eos.cs nb`; h, p, c²=`cs2`.
Facts: h' > 0, p' = n h', c² = n h'/h ∈ (0,1), ρ' = h, p = n h − ρ, ρ̄ + p̄ = n̄ h̄.
g = lorentz U = √(1+|U|²), a = U·ω.

## EOSLemmas
`p_sub_le`: φ(m) = p(m) − n h(m)²/(2h(n)) has φ' = h'(m) h(m) (m/h(m) − n/h(n)), sign of (m−n) since m/h
increasing, so φ(nb) ≥ φ(n).
`rho_tangent`: ρ convex (ρ''=h'>0).
`relEnergyS_nonneg`: J⁰(g) = n h g² − h̄ n g + p̄ − p = n(g−1)(h(g+1) − h̄) + j(n), j(n) = ρ−ρ̄−h̄(n−n̄) ≥ 0. If 2h ≥ h̄ done.
Else complete the square: J⁰ ≥ −n h̄²/(4h) + p̄ − p and p̄ − p ≥ n(h̄²−h²)/(2h) ≥ n h̄²/(4h).

## PointwiseGlobal  (K = 2σ, s = 1)
Exact identity (uses σ² = c²(n̄), ρ̄+p̄ = n̄h̄):  prodS = n h (y + σ h̄/h)² + q(n),  y = a − σ g,
  q(n) = (1−σ²)(p − p̄) + σ² h̄ (n̄ − n h̄/h).
q(n̄)=0 and q'(n) = ((1−c²)(1−σ²)/h)(κ(n) − κ̄) with κ = 1/F = h²c²/(1−c²). F antitone ⇒ q' has the sign of n−n̄
⇒ q ≥ 0, q decreasing on (0,n̄], increasing on [n̄,∞). F'(n̄)<0 ⇒ q''(n̄)>0 ⇒ q ≥ c₀ (n−n̄)² near n̄, hence (monotonicity)
q ≥ q₀ > 0 outside any neighbourhood of n̄.
Let X = √(n h)(y+σh̄/h), so X² ≤ Q := prodS and q ≤ Q. With K' = 2σ+λ:
  densS(K') = g√(nh) X + σ[h̄(n g − n̄) + p − p̄] − λ J⁰.
Want: ∃λ,C: densS(K') ≤ 0 or densS(K')² ≤ 4 C Q (this is equivalent to `∀ m ≥ 0, m·D ≤ Q + C m²`).
 * n ≥ 2n̄: h ≥ h(2n̄) > h̄, J⁰ ≥ c₂ n h g² (from j(n) ≥ n(h−h̄)²/(2h) and n(g−1)(h(g+1)−h̄) ≥ n(g−1)h g),
   D ≤ C n h g², so D ≤ 0 for λ large.
 * n̄/2 ≤ n ≤ 2n̄: 2h − h̄ ≥ δ₂ > 0 (since n/h strictly increasing, h(n̄/2) > h̄/2), |X| ≤ 2g√(nh)+C, so
   D ≤ √(nh) X + (g−1)[√(nh)X + σh̄n − λ n (h(g+1) − h̄)] + σ[h̄(n−n̄)+p−p̄] − λ j; the bracket is ≤ 0 for λ large;
   the rest is ≤ C(|X| + |n−n̄|) ≤ C√Q.
 * n ≤ n̄/2: Q ≥ q(n̄/2) > 0 and D ≤ C (since J⁰ ≥ ½ n h g² − C, D₀ ≤ 2 n h g² + C, λ ≥ 4), so D² ≤ C²Q/q(n̄/2).

## PointwiseLocal
Let x = n − n̄. Near (n̄, g=1), with b² := g²−1 = |U|², a² ≤ b²:
 prodS is, to second order, n̄h̄[ s((1−σ²)a² − σ²(b²−a²)) + s·((c²)'(n̄)/(2 n̄)) x² + (K/(2σ))( (σ x/n̄ − σ a)² + σ²(b²−a²) ) ]
 Where the K term vanishes, the rest is a positive multiple of −s·dH/dn > 0; so for K large
 it is ≥ c₁(x² + b²). Cubic errors ≤ C(|x|+b)(x²+b²) are absorbed for δ small. densS(K') ≤ C(|x| + b) (take K' = K).
 dH/dn = −(2c²/(n h²))·[(1−c²) + (n/(2c²)) (c²)'].
 h, p are C² near n̄, c² is C¹ so p, h have second order Taylor expansions with o(x²) (or continuity-of-derivative) errors.

## Calculus: standard. Use hasDerivAt_integral_of_dominated_loc_of_deriv_le with the bound `C·1_{closedBall 0 R}`,
integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable for ∫∂_i G = 0.

## VolumeRiccati
cap: rotate ω to a basis vector by a linear isometry (measure preserving). With coordinate y along ω: q+r ≤ y ≤ 1+r and
|x_⊥|² ≤ (1+r)² − max(q+r,0)² ≤ 4(1+r). Box volume ≤ 2·(4√(1+r))² = 32(1+r).
riccati: m=0 ⇒ Z' ≥ 0 ⇒ Z ≥ Z(0). m = Z/(4A(1+σt)) ⇒ Z' ≥ Z²/(16A(1+σt)) ⇒ 1/Z + log(1+σt)/(16Aσ) antitone ⇒
log(1+σt) ≤ 16Aσ/Z(0) for t<T, then t→T.

## Conservation: chain rule and linear combinations. Particle: ∂_μ(n u^μ)=0. Momentum: T^{μi} = n u^μ(hU_i) + pδ^{μi}, so
0 = hU_i ∂_μ(nu^μ) + n u^μ∂_μ(hU_i) + n h' ∂_i n; divide by n. ∂_t g = U·∂_tU/g.

## FiniteSpeed
Let ν = n − n̄, ε = ½((σ²/n̄²)ν² + |U|²), flux F = (σ²/n̄) ν U, |F| ≤ σ ε. From the primitive equations
 ∂_tν + n̄ div U = R₁, ∂_tU_i + (σ²/n̄)∂_i n = R₂ᵢ with |R| ≤ C(|ν|+|U|) on compact sets of the slab:
 R₁ = (1−g)∂_t n − U·∇n − nU·∂_tU/g + (n̄−n)div U;
 R₂ᵢ = (1−g)∂_tU_i − U·∇U_i − U_i(h'/h)(g∂_t n+U·∇n) + (σ²/n̄ − h'/h)∂_i n,  h'/h = c²/n is locally Lipschitz, equals σ²/n̄ at n̄.
 Hence ∂_tε + div F ≤ Cε on compacts. Fix (t₀,x₀) with |x₀| > 1+σt₀, 0<t₀<T, φ = max(σ²(t₀−t)²−|x−x₀|²,0)² (C¹).
 e(t) = ∫φ ε dx satisfies e(0)=0, e ≥ 0, and by `balance` e' = ∫(∂_tφ ε + ∇φ·F) + φ(∂_tε+div F) ≤ C e on (0,t₀)
 because ∂_tφ ε+∇φ·F = −4max(..)[σ²(t₀−t)ε + (x−x₀)·F] ≤ 0 on the cone. Gronwall ⇒ e = 0 ⇒ ε(t,x₀)=0 for t<t₀,
 then t→t₀ by continuity; the boundary case |x₀| = 1+σt₀ by continuity in x (or moving t). t₀=0 is the data.

## Uniqueness (light cone)
Same proof with a second solution (n₂,U₂) as background. ν=n₁−n₂, w=U₁−U₂, all coefficients at state 2 (n,U,g,h,h'):
 2ε = (h'g/n)ν² + 2h'ν(U·w)/g + h g G(w),  G(w)=|w|²−(U·w)²/g²,
 2F_j = (h'U_j/n)ν² + 2h'ν w_j + h U_j G(w).
 This is the symmetrisation: particle eq × (h'/n)ν + momentum eq_i × (δ_ik − U_kU_i/g²) w_k.
 For |e| ≤ 1: ε − F·e ≥ 0: with z = U/g − e, (g−U·e)[(h'/n)ν²+hG(w)] + 2h'ν(w·z) ≥ 0, since
 (w·z)² ≤ G(w)(|z|²+(U·z)²), |z|²+(U·z)² = |e|²−1+(g−U·e)² ≤ (g−U·e)², and c² = nh'/h < 1.
 Coercive: 2ε ≥ (1−c)[(h'g/n)ν² + h g G(w)], G(w) ≥ |w|²/g².
 ∂_tε+div F = O(ν²+|w|²) on compacts (subtract the two primitive systems; coefficient differences are O(|ν|+|w|)).

## Breakdown
Given (K,K',C,P,s). Z(t) = ∫ φ·chargeDens(s,K) with φ = max(x·ω − q − σt, 0)². finite_speed ⇒ spatially compact.
`balance`+`charge_conservation` ⇒ Z' = ∫ 2ζ₊(ω·F − σ dens) = ∫ 2ζ₊ prodS, ζ = x·ω−q−σt ≤ 1−q ≤ 2 on the support |x| ≤ 1+σt.
KeyIneq with m=0 ⇒ prodS ≥ 0, and 2ζ₊ ≥ ζ₊² ⇒ Z' ≥ ∫ζ₊² prodS ≥ ∫ζ₊²(m dens(K') − C m²1_{|x|≤1+σt})
 ≥ m(Z − 4(K'−K)E) − 4C m²·64(1+σt), where E=∫relEnergy is constant in time (`balance` with φ=1, charge with s=0,K=−1)
 and relEnergy ≥ 0, ζ₊² ≤ 4.
Z(0) = s·shock − K∫ζ₊²relEnergy ≥ s·shock − 4K E. With Λ = 8K+8(K'−K)·2+1 or larger: Z(0) ≥ ½ s·shock, 4(K'−K)E ≤ Z(0)/2.
`riccati` with A = 256C ⇒ log(1+σT) ≤ 16Aσ/Z(0) ≤ 32Aσ/(s·shock).

## Potential
u·u = −1. With β_μ = ∂_μφ = −h u_μ: (n/h)∂^μφ = −n u^μ, so wave eq ⇔ particle conservation. Given it, energy-momentum
follows from closedness ∂_μβ_ν=∂_νβ_μ (φ is C²) and h² = −β·β: ∂_μT^{μν} = n u^μ∂_μ(hu^ν)+∂^νp and h∂_νh = −β^μ∂_νβ_μ.
G = n/h as a function of h²: ∂_μ(Gβ^μ) = G(η^{μν} − (1/c²−1)u^μu^ν)∂_μβ_ν.

## PlaneWave
θ = rapidity, θ' = c/n, λ = (v+c)/(1+vc), v = tanh θ (λ = tanh(θ+artanh c)). Λ = λ∘N is C¹, |Λ|<1.
X(t,ξ) = ξ + tΛ(ξ), ∂_ξX = 1+tΛ' > 0 for 0 ≤ t < Ts (convex combination of 1 and 1+TsΛ' ≥ 0), also for t slightly < 0
 locally; X(t,·) strictly increasing and onto (|X−ξ| ≤ |t|). w = inverse; C¹ on the slab by the implicit/inverse function theorem for
 (t,ξ) ↦ (t,X(t,ξ)) at points of the slab (as a local inverse near t=0, use that w agrees with the local inverse on the slab, or extend).
 w_x = 1/(1+tΛ'), w_t = −Λ w_x. With n=N(w), U=(sinh θ,0,0), g=cosh θ: every function f(w) satisfies ∂_tf = −Λ∂_1f, and the Euler
 equations reduce to: −λ d(n g)+d(n U₁) = 0, −λ d(T⁰⁰)+d(T⁰¹)=0, −λ d(T⁰¹)+d(T¹¹)=0 along dθ = c dn/n, dp = nh'dn = h c² dn.

## ShockDefs
plane_eikonal: κ = 1/c²−1, g = cosh θ, U = (sinh θ,0,0), v = tanh θ, λ = (v+c)/(1+vc). pd of −w is −pd w.
 Σ g^{0ν}∂_νw = w_x[λ(1+κg²) − κ g sinh θ] = w_x/c, so inverseDensity(−w) = c/w_x = c q.
 Eikonal: −w_t²+w_x²−κ(g w_t+sinhθ w_x)² = w_x²[1−λ²−κ g²(v−λ)²] = 0 since 1−λ² = (1−v²)(1−c²)/(1+vc)², λ−v = c(1−v²)/(1+vc), g²=1/(1−v²).
Smoothness: h = ρ', c² = n h'/h, cs = √(c²) with c²>0, θ' = cs/m. contDiffOn_infty_iff_deriv_of_isOpen or similar on the open set Ioi 0.
## ShockProfile
β(y) = expNegInvGlue(1−y²)/expNegInvGlue 1: smooth, β(0)=1, 0≤β≤1, β(y)=1 ⇒ y=0, yβ'(y) ≤ 0 (expNegInvGlue is monotone), β=0 for |y|≥1.
ψ(y) = −yβ(y): |ψ| ≤ 1, ψ(0)=0, ψ' = −β − yβ' ≥ −β ≥ −1, > −1 for y ≠ 0, ψ'(0) = −1.
charSpeed is smooth near nb with nonzero derivative (deriv_charSpeed_ne_zero_iff), so it has a smooth local inverse ν near λ̄ = charSpeed nb,
ν(λ̄)=nb. N(ξ) = ν(λ̄ + δ ψ(16ξ/δ)) for small δ ≤ 1: charSpeed(N ξ) = λ̄+δψ(16ξ/δ), derivative 16ψ'(16ξ/δ).
sinh∘rapidity is continuous and vanishes at nb.
## ShockCutoff
χ : ContDiffBump centred at 0 with rIn = 1/2, rOut = 1 (=1 on closedBall 1/2, 0 off ball 1, 0≤χ≤1; ‖fderiv χ‖ ≤ M by compact support).
n₀ = nb + χ(x)(N(x₀)−nb); P(ξ) = ∫_0^ξ h(N)·sinh θ(N); Φ₀ = −χ(x)P(x₀); U₀ i = −∂_iΦ₀ / h(n₀).
For ‖x‖ ≤ 1: |P(x₀)| ≤ h_max δ, with h bounded above/below on [nb/2, 3nb/2] (take δ ≤ nb/2). So ‖U₀‖ ≤ Cδ. On ‖x‖<1/2 χ is locally 1.
## ShockPlane
simple_wave with Ts=1/16; u = −w; γ(t) = (tΛ(0),0,0), w(t,γ t)=0, |Λ|<1. pd 1 n = N'(w)·pd 1 w, on γ equal to N'(0)/(1−16t).
inverseDensity = cs(N w)(1+tΛ'(w)) by plane_eikonal, on γ → 0. Continuity at (Ts,γTs) within the slab: w → 0 there: for e>0,
 X(Ts,±e) with X(t,ξ)=ξ+tΛ(ξ) strictly increasing in ξ (derivative 1+tΛ' > 0 for ξ≠0), so X(t,−e) < x₀ < X(t,e) near the point, hence |w|<e
 (monotonicity of X(t,·) and the characterisation of w).
## Shock (Theorem C)
Take N from exists_profile (with the δ of exists_cutoff_data as its ε), data from exists_cutoff_data, plane wave from plane_formsShock. For a C¹ solution on
slab T and ‖x‖+t<1/2, t<min(T,1/16): lightcone_uniqueness with vertex (t,x) (both restricted to the slab min T 1/16) gives equality with the plane wave.
Transfer FormsShock (all items are local in the region ‖x‖+t<1/2, which is relatively open, and γ stays in it). If T>1/16, restrict to 1/16: blowup
contradicts continuity of pd 1 n at the interior point (1/16, γ(1/16)) of slab T.
