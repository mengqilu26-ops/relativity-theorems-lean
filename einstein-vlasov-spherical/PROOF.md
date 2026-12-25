# Mathematics behind the proof

Working notes: the argument module by module, in the notation of `EV/Red.lean` (`rho`, `prs`, `JJ`, `PP`, `mm`, `DD`, `AA`, `Kt`, `Kc`).

Slice `g(x,v)`, r=|x|, x̂=x/r, w=x̂·v, E=en v. ρ=rho g, p=prs g, J=JJ g (=j x̂), PP g = p x, M=mm g=m/r³,
D=DD g=1-2r²M=e^{-2λ}, A=AA g=e^{λ+μ}=exp(-4π∫_r^∞ s(ρ+p)/D ds), a=AD=e^{μ-λ}, q=∫(|v|²-w²) g dv/E.
Characteristic system: x' = a v/E, v' = A[4π(J·v)x - E(Mx+4πp x)].
Derivatives (x-gradient applied to y):
 ∇(r²... ): M'(r) = (4πρ-3M)/r;  ∇D·y = (2M-8πρ)(x·y);  ∇A·y = 4πA(ρ+p)/D (x·y) with p(x·y)=PP·y;
 ∇a·y = A[2M+4π(p-ρ)](x·y).
Bounds: |J| ≤ ρ, 0≤p≤ρ, r^k M ≤ (4π/3)Θ S^k (k≤3) if ρ≤Θ and supp ρ ⊂ {r≤S}; 0<D≤1, 0<A≤1.

### Flow
Standard. Global existence: Picard on small intervals of fixed length 1/(2(L+1)) and gluing, or contraction in a
weighted norm, or use `IsPicardLindelof` on closed balls; uniqueness from Mathlib's Gronwall lemmas
(Mathlib/Analysis/ODE/Gronwall.lean, ExistUnique.lean). C¹ dependence: W(s) solves the linear variational equation
(global solution in the Banach space E →L E, coefficient bounded by L); Gronwall with the remainder
‖K_s(y')-K_s(y)-DK_s(y)(y'-y)‖ ≤ ε‖y'-y‖, uniform for s in a compact interval because DK is jointly continuous and
the trajectory is compact. Joint continuity of Φ in (s,t,y): Φ s t y = Φ s 0 (Φ 0 t y), Lipschitz dependence.
transport: f(t,y)=f0(Φ 0 t y). ∂ₜ: from Φ 0 (t+h) y = Φ 0 t (Φ t (t+h) y) and Φ t (t+h) y = y - hK(t,y)+o(h). Joint C¹
from continuous partial derivatives (see Mathlib/Analysis/Calculus/FDeriv/Partial.lean) .

### QL
Existence by iteration on [0,T0]: f₀(t,z)=g0(z); given fₙ (jointly C¹, class on [0,T0]) let Kₙ(t,z)=𝒦(fₙ(clamp T0 t))(z)
(jointly continuous with derivative: h3, h4 and uniform continuity / compact support h0), Φₙ its flow (exists_flow),
fₙ₊₁(t,z)=g0(Φₙ(0,t,z)) (IsFlow.transport). Class is preserved: hstab for Adm, ‖DΦₙ(0,t)‖≤e^{CT0}≤2 for the derivative.
 (i) sup|fₙ₊₁-fₙ| ≤ G·sup|Φₙ-Φₙ₋₁| ≤ G C' T0 sup|fₙ-fₙ₋₁| ≤ ½ sup|fₙ-fₙ₋₁| on [0,T0].
 (ii) approximate modulus: ∀ε ∃N ∀n ∀t∈[0,T0]: ‖Dfₙ(t,z)-Dfₙ(t,z')‖ ≤ ε+N‖z-z'‖. (Uniformly continuous bounded functions
 satisfy such bounds.) Induction: Dfₙ₊₁=Dg0(Φ)∘W, ‖W_z-W_z'‖ ≤ c T0(ε'+(N'+1)·2‖z-z'‖) by h4 with g=g'; choose ε'=4ε₀ and N'
 large, with T0 small only depending on C, G.
 (iii) Dfₙ is uniformly Cauchy: e_{n,m}=sup‖Dfₙ-Dfₘ‖ ≤ o(1)+Cε+½ e_{n-1,m-1} by h4 with two functions, (i) and (ii).
 (iv) the limit f is C¹ in z (hasFDerivAt_of_tendstoUniformly), in the class (hlim, limits of bounds), Φₙ→Φ, so
 f(t,z)=g0(Φ(0,t,z)) with Φ the flow of K(t,z)=𝒦(f(clamp T0 t))(z); transport gives joint C¹ and the equation.
Uniqueness: along a characteristic c of 𝒦(f_s), d/ds (f'-f)(s,c(s)) = Df'·(𝒦(f)-𝒦(f')), so
u(t)=sup_z|f_t-f'_t| satisfies u(t) ≤ GC∫₀ᵗu, hence u=0. (Can also be done by iterating: sup over [0,t] of u ≤ (GCt)^n/n!·const,
or on successive small intervals.)

### Moments
Dominated convergence with the bound `const·1_{|v|≤P}`; for hasFDerivAt_vint use the compactness of the ball in v (tube
lemma) to bound H' near q. Symmetry: change of variables v↦Av (LinearIsometryEquiv.measurePreserving). exists_rotation:
reflection in the bisector hyperplane (Submodule.reflection, `reflection_sub`) or e.g. Mathlib lemma. JJ_eq, PP_eq:
equivariance under the reflection fixing x. prs: PP g x · x = r² p.

### Fields
mm_eq: substitution; massIn_eq: integral_fun_norm_addHaar + radial_eq. hasFDerivAt_DD: DD radial function of r with
r(1-D)=2m, m'=4πr²ρ, or via fderiv_mm; at x=0 use r²·continuous. hasFDerivAt_AA: FTC for x≠0, at 0 |A(x)-A(0)|≤Cr².
Kt_c1: derivative formulas are continuous since ρ,PP,J,mm are C¹ or continuous. Families: joint continuity in (t,z) via
continuous_vint etc.; for ContDiffOn on I×univ including t=0 use: interior derivative + continuity up to the boundary
(`hasFDerivWithinAt_closure_of_tendsto_fderiv`, or ContDiffOn from partial derivatives continuous on I×univ). A clean way:
prove that a function u on I×E3 which is continuous on I×univ, differentiable for t>0, whose derivative
extends continuously to I×univ, is ContDiffOn ℝ 1. For A use ∂ₜ and ∇ of exp(-4π∫_r^∞ s(ρ+p)/D ds) (finite range of s,
bounded by the support radius).

### Estimates
K = (a(x)ψ₁(v), T(x)ψ..) polynomial in A, D, 1/D, M, J, PP, x, v, E, 1/E, χ. On ‖z‖≤Q+1 every factor is bounded, on the outside
Kc=0. Suggested bookkeeping: relation `Near ε N F G :⇔ ∀ z z' in the ball, ‖F z - G z'‖ ≤ ε+N‖z-z'‖`, stable under sums,
products/bilinear maps of bounded functions, composition; then: moments of (g,g') are Near with constant·(ε, N+1); Dmm via
fderiv_mm; DA, DD via their formulas (no derivative of g). Conclude by assembling fderiv (Kt g) from the product rule.

### Equiv
Mass balance: for x≠0 and generic b,c with ∂ₜf = -a (v/E)·∂ₓf + (b w + cE) x̂·∂ᵥf one has (integration by parts in v)
 ∂ₜρ = -a div J - b(ρ+p) - 2 c j, with div J = tr DJ = j'+2j/r. With ṁ=4π∫₀^r s²∂ₜρ ds, N:=ṁ+4πr²a j and c = aμ', μ'+λ'=4πr(ρ+p)/D,
 (r² a j)' = a (r²j)' + r²j a(μ'-λ'):  N' = -4πr²(ρ+p)[b + 4πrA j].
 (⇒ reduced to original) b=-4πrAj gives N'=0, N(0)=0, so ṁ=-4πr²a j, hence λ̇=(1/D)ṁ/r=-4πrAj and ∂ₜD=8πa x·J.
 (original to reduced) b=λ̇=(1/D)ṁ/r gives N'=-4πr(1/D)(ρ+p)N, N(0)=0 ⇒ N=0. 
From the field equations: (r(1-e^{-2λ}))'=8πr²ρ ⇒ e^{-2λ}=D; (λ+μ)'=4πr(ρ+p)/D and λ+μ→0 ⇒ e^{λ+μ}=A.
Force identity for x≠0: (λ̇ w + aμ'E)x̂ = -(v'-component of Kt), as J=j x̂, 4πA(J·v)x=-λ̇ w x̂, A(Mx+4πPP)=aμ' x̂.
At x=0 extend by continuity (ContDiffOn). C¹ regularity of lamOf, muOf on I×[0,∞) from DD_c1, AA_c1 composed with r↦r•e0.
At t=0 the Vlasov equation follows by continuity of both sides (one-sided derivative from ContDiffOn).

### RedLocal
red_local: apply ql_exists with E=E3×E3, 𝒦 h = Kc Q (cur h), Adm = Adm F (R+1) (P+1) (δ/2), Init g = Slice F R P (cur g) ∧ δ≤DD,
Q = max(R+1,P+1)+1, constants from `estimates` with G := 2G+1. hstab: |c'|≤C gives the support for t≤1/C; symmetry by backward
uniqueness (ode_unique) and Kt_symm, chi_symm; DD by abs_DD_sub_le and |g0(ζz)-g0(z)|≤G C t. On the support of f
χ=1, so Kc and Kt give the same equation (Df_t(z)=0 off the closed support ball).
red_unique: ql_unique on [0,T] for t<T in I∩I', bounds from Fam.sliceFam, exists_le_DD made uniform in t by compactness/
continuity in t (abs_DD_sub_le + uniform continuity of f in t).
red_rep: flow of Kc Q (f(clamp t s)); by exists_norm_Kt_snd_le and |x'|≤1, trajectories from ‖z‖<B stay in ‖·‖<Q for Q large depending
on B, t (Gronwall for en), there Kc=Kt near the trajectory. f(s,Φ s z) is constant.

### Trick
At time t write (X,V)=c t, (y,u)=w t, η=good = u - 4π(E/D)(X·y)J(X), E=en V. The derivative of w is (y',u')=DKt(c)(y,u).
(1) y' = (∇a·y) V/E + a velD(V)u, and u = η + 4π(E/D)(X·y)J. So e = (∇a·y)V/E + a velD(V)(4π(E/D)(X·y)J).
(2) u' = D_vF·u + D_xF·y, F=v'-component = A[4π(J·v)x - E(Mx+4πPP)].
   D_vF·u = A[4π(J·u)x - (v·u/E)(M+4πp)x].
   D_xF·y = (4πA(ρ+p)/D)(x·y)[4π(J·v)x-E(M+4πp)x] + A[4π(J·v)y - E(M+4πp)y - E(4πρ-3M)(x̂·y)x̂] + LOSS,
   LOSS = 4πA[ (DJ y·v) x - E(DPP y - p y) ],  where DPP y - p y = (∇p·y)x for x≠0.
(3) d/ds of 4π(E/D)(X·y)J(s,X(s)): E'=V·V'/E; (1/D)'=-(∂ₜD+∇D·X')/D² with ∂ₜD=8πa X·J (Equiv: hasDerivAt_DD),
   ∇D·X'=(2M-8πρ)X·X'; (X·y)'=X'·y+X·y'; and d/ds J(s,X)=∂ₜJ+DJ X', DJ X'=(a/E)DJ V.
(4) ∂ₜJ(x) = -a N(x) + A[8π|J|²-(ρ+p)(M+4πp)] x, N(x)=∫ (D_x g(x,v)·v/E) v dv   (from the Vlasov equation and
   integration by parts in v: ∫ v (F·∂_v g) dv = -∫ g(F + v div_v F) dv, div_vF=A[4πJ·x-(v·x/E)(M+4πp)], (J·x)J=|J|²x).
(5) Since a/D=A the derivative terms combine to 4πA·Δ,
   Δ = (DJ y·v)x - E(∇p·y)x + E(x·y)N - (x·y)DJ v.
   For x≠0: J=j(r)x̂ gives DJ y = j'(x̂·y)x̂+(j/r)(y-(x̂·y)x̂). N is equivariant, so N=(x·N)x/r², and
   x·N = tr(DPP) - ∫|v|²g/E dv = r p'+2p-q (trace of h ↦ DPP h = ∫ ((h·v)g + (x·v)D_xg·h)/E v dv; DPP h=(∇p·h)x+p h).
   Hence Δ=(x̂·stuff) without derivatives: |Δ| ≤ C E ρ |y|. For x=0 both LOSS and (x·y) terms vanish.
   A slick alternative to components: for y=x̂-part and y⊥x separately (everything is linear in y): for y=αx all of Δ is computed from
   DJ x, DPP x; for y⊥x use DJ y = ((x·J)/r²) y, DPP y = p y (derivative along a rotation).
Bounds: |J|,p,ρ ≤ Θ and vanish for r>S, r^kM ≤ (4π/3)ΘS^k, 1/D ≤ κ, A,D,a ≤ 1, E≥1.

### SmallData
Let Θ(t)=sup_x ρ(f t). Constants c_i depend only on R,P. Bootstrap assumption on [0,T]⊂I: ρ(f s) ≤ η/(1+s)³ for s≤T, η≤η0(R,P) small.
 supports: |x|≤R+s (red_supp). Θ S ≤ c η(1+s)⁻², so DD ≥ 1/2 (r²M≤cΘS²≤cη), |v'| ≤ cη(1+s)⁻²E (exists_norm_Kt_snd_le), so along any
 characteristic |V(s)-V(t)| ≤ cη and |V| ≤ P+1 on the support (E changes by a factor ≤ e^{cη}).
 A ≥ 1-cη: from AA_ge with Θ,R:=R+s at fixed time s (4πΘR²/δ ≤ cη). So a = AD ≥ 1-cη.
 Dispersion: fix t∈[0,T], x, and v1,v2 with f t x v_i ≠0 (so |v_i|≤P+1; the segment stays in that ball). Take red_rep at t
 with B large (B>|x|+P+2). For z=(x,v) on the segment and h: w(s)=W s z (0,h)=(y,u), y(t)=0,u(t)=h. By `trick` with S=R+s, κ=2:
   |y' - a velD(V)η̃| ≤ cη(1+s)⁻²|y|, |η̃'| ≤ cη[(1+s)⁻³|y|+(1+s)⁻²|η̃|], η̃(t)=h.
 Continuity argument backward from t: |y(s)|≤2(t-s)|h|, |η̃(s)|≤2|h|, improved: |η̃-h|≤cη|h|, |y(s)-(s-t)velD(v)h| ≤ cη(t-s)|h|,
 because ∫_s^t(1+σ)⁻²(t-σ)dσ ≤ t-s, velD is Lipschitz on bounded sets, |V(σ)-v|≤cη, |a-1|≤cη.
 So ⟪D_vX(0;t,x,v)h,h⟫ ≤ -t(inner_velD_ge ≥ c|h|²)+cηt|h|² ≤ -c't|h|². Integrate along the segment (or mean value theorem applied to
 θ ↦ ⟪X(0;t,x,v1+θ(v2-v1)), v2-v1⟫): |X(0;t,x,v1)-X(0;t,x,v2)| ≥ c't|v1-v2|. Both X(0;..) lie in |x|≤R, so |v1-v2|≤2R/(c't).
 exists_rho_le_diam (for t≥1) and exists_rho_le (for t≤1): ρ(f t) ≤ C*ε(1+t)⁻³, C* depending only on R,P. With ε0 := η0/(2C*+1) the bootstrap closes:
 the set of T∈I on which the assumption with η0 holds on [0,T] is nonempty, closed and open in I (ρ is jointly continuous, Fam.rho_c1, with
 supports in a compact set, so an estimate with 1/2η0 at T persists for a short time). 

### Geodesic
Let λ=lamOf(f t), μ=muOf(f t), D,M,A,p,ρ those of f t, r=|x|. e^{-2λ}=D, e^{2λ}-1=2r²M/D, e^{2μ}=A²D. So
 metric = -A²D u₀w₀ + u·w + (2M/D)(x·u)(x·w) (also at x=0), which is C¹ on region (Fam.mm_c1, DD_c1, AA_c1).
 ∇μ = (1/D)(M+4πp)x (from ∇A, ∇D).
Covariant momentum of γ'=(ṫ,ẋ): P₀=-A²Dṫ, P=ẋ+(2M/D)(x·ẋ)x; inverse ẋ=P-2M(x·P)x. H=½(-e^{-2μ}P₀²+|P|²-2M(x·P)²).
Euler–Lagrange ⇔ Hamilton: P'=-V0²∇μ+(x·P)²∇M+2M(x·P)P with V0=e^{μ}ṫ; H is conserved; V0²=k+|P|²-2M(x·P)², k=-g(γ',γ')≥0.
First order system on (t,x,P): t'=e^{-μ}V0, x'=P-2M(x·P)x, P'=as above with V0:=√(k+|P|²-2M(x·P)²). The right side is locally Lipschitz:
(x·P)²∇M=(4πρ-3M)(x·P)²x/r² is a product of a C¹ function and a function homogeneous of degree 1 in x (Lipschitz). V0 is locally Lipschitz
as well (for k=0: V0=√(quadratic form in P that is C¹ in (t,x) and ≥D|P|²), away from P=0 it is C¹, and P≠0 on the relevant set as V0>0).
Extend t to negative values by clamp. A priori bounds: 1/2≤D, e^{-μ} bounded (AA_ge uniform in t by hrho), |P'| ≤ CΘS(V0²+|P|²) ≤ C'(1+t)⁻²V0² and t'≥V0
so |dP/dt| ≤ C'(1+t)⁻²V0, V0≤√k+|P|: P and V0 stay bounded, t(s),|x(s)| ≤ C(1+s). So solutions of the system
cut off outside a large ball exist globally (exists_global_solution) and never see the cutoff up to a given s; union over s gives a global
solution (uniqueness: ode_unique). Then verify the Euler–Lagrange equations for all w including the time component: for the time component use
conservation of g(γ',γ') and ṫ>0. `extend`: a given geodesic on [0,b) satisfies the first order system (H conserved: d/ds of g⁻¹(P,P) vanishes by
the equation), then uniqueness. At points with t=0 use derivatives within region.
