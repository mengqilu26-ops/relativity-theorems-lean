# Blueprint: Larson–Penston self-similar collapse (Guo–Hadžić–Jang 2021), elementary proof

Reduced system (independent variable q>0, param lam = sonic radius y*):
  2q M' = M(1-lam M) + 2M³(1-P)/(M²-q)      (fM = M')
  2q P' = P(lam M - 1)                       (fP = P')
sonic point q=1, M=P=1.  Meaning: q=(y/lam)², M=1/(lam ω), ω=(ũ+y)/y, P=y²ωg, g=2πρ̃.
Equivalent form, with P = q G:  2q M' = M(3-lam M) + 2Mq(1-M²G)/(M²-q),  2q G' = G(lam M-3).
Numerically the true lam is 2.3411, G(0)=1.5217.  Friedman solution: M=3/lam const, P M²=q.

## Critical point identity (Invariants.lean)
At a point where M'=0: (M')' = M³(1-P)(q-PM²)/(q²(M²-q)²) <0 if lam M<3 and either
(P<1, q<M²) or (P>1, M²<q): every critical point of M is a strict local MAX.

## PolySeries
Recursion c i 0 = m i 0 * g i, c i (n+1) = m i (n+1) * coeff_n (p_i evaluated at the power series c).
Existence: coeff_n of aeval c p only depends on coefficients ≤ n of c. (Construct by strong recursion, or
by Picard iterates of power series ψ^(0)=0, ψ^(j+1)=Φ(ψ^(j)), coeff_n stabilises for j>n.)
Majorant: let M=|G|+1, N(p)=Σ_σ |coeff_σ p| M^{|σ|}, r>0 with r·N(p_i) ≤ 1 for all i.  Then by induction on N
  Σ_{n<N} |c_{i,n}| r^n ≤ M,
because partial sums satisfy Σ_{n<N}|(ab)_n| r^n ≤ (Σ_{n<N}|a_n|r^n)(Σ_{n<N}|b_n|r^n) and
|c_{i,0}|≤G, |c_{i,n+1}| r^{n+1} ≤ r·|coeff_n p_i(c)| r^n.
So |c_{i,n}| ≤ M r^{-n}; f_i(t)=Σ c_{i,n} t^n converges for |t|<r and is uniformly convergent on |t|≤r/2 (return r/2 or
smaller as the radius). Coefficients are continuous in l∈Λ by induction, so f is jointly continuous (M-test).
Evaluation: Σ_n coeff_n(p_i(c)) t^n = p_i(f(t)) (Cauchy products of absolutely convergent series; induct on p).
Then: m=1 → f=g+t p(f);  m=1/(n+a) → t f' + a f = g + t p(f);  m(0)=1,m(n+1)=1/(n+1) → f'=p(f).
NB the variable t itself, and parameters, are encoded as extra unknowns: t: g=0, p=C 1, m=1 (gives f=t);
a parameter lam: g=lam, p=0, m=1.

## AnalyticODE
Existence of an analytic local solution with the same value at t₀ by polySeries_family (regular case, Λ=Unit, g=w t₀),
uniqueness by Mathlib's ODE_solution_unique_of_eventually (polynomial map is C¹, locally Lipschitz).
analyticAt_of_solAt: use unknown vector (M, P, Q=1/q, H=1/(M²-q)):
 M' = ½Q[M(1-lam M)+2M³(1-P)H], P' = ½QP(lam M-1), Q'=-Q², H'=-H²(2M M'-1): polynomial.

## Sonic
t=q-1, b=lam-1∈[1,2], X=t. Write P=1+Xp, M=1+Xμ, p=b/2+Xπ, μ=(1-b)/2+Xα, α=β-π,
Q=1/q=1-XQ,  H=1/(b-2Xα-Xμ²) i.e. H=1/b+X·(1/b)H(2α+μ²).   Note M²-q = X(2μ-1+Xμ²) = -X/H.
Equations: (Xp)'=½QP(lam M-1), (Xμ)'=½Q[M(1-lam M)+2M³pH].
With Z=b+lam Xμ (=lam M-1):  QPZ = b+X[lam μ + pZ - QPZ] hence
  Xπ'+2π = ½{ (b²/2+lam(1-b)/2-b) + X[...] }   where in general  Xπ'+2π=½[pb+lam μP-QPZ] , pb+lam μP - QPZ = known const + X·poly
E = -lam μ - bμ - lam Xμ² + H(2α+μ²) + 2πH + 2(3μ+3Xμ²+X²μ³)pH;  M(1-lam M)+2M³pH = (1-b)+X E =: Z2
  Xα'+2α = ½[E - Q Z2].
Leading order of E contains (2α+2π)/b = 2β/b; adding the two equations gives (diagonal!)
  Xβ'+(2-1/b)β = ½[(E-2β/b) - Q Z2] + ½[pb+lam μP-QPZ] = const(b) + X·poly, 2-1/b ≥ 1.
So unknown vector for polySeries_family: (X, b, 1/b, π, β, Q, H) with Λ = Icc 2 3, multipliers 1,1,1,1/(n+2),1/(n+2-1/b),1,1.
(p must not depend on lam: lam=b+1 and 1/b are unknown components; constants g_i(lam) are continuous.)
At lam=2: b=1, μ(0)=0, α(0)=-1/8 so M = 1 - t²/8 + O(t³) <1 for t<0 small (field `crit`); π(0)=-1/8.
Signs: M²-q = -X/H, H(0)=1/b>0; pick r small uniformly in lam using joint continuity on the compact set [2,3]×[-r',r'].

## LeftFlow
s: any small s<r. min over [2,3]×[1-s,1] of M is > sqrt(1-s) since M²>q≥1-s for q<1 and M=1 at q=1: gives c with c²>1-s, c<M.
Take also M<2 there (s small, M continuous, M(1)=1).
On q ≤ q0:=1-s use τ=-log q ≥ τ0; field dM/dτ = -½[M̄(1-lam M̄)+2M̄³(1-P̄)/(M̄²-q̄)], dP/dτ=-½P̄(lam M̄-1), with
M̄=clamp M to [c,2], P̄=clamp P to [0,1], q̄=min(e^{-τ},q0): bounded and globally Lipschitz uniformly in τ (M̄²-q̄≥c²-q0>0).
Treat lam as a third state variable with lam'=0 (clamped to [2,3]) so continuous dependence on lam is continuous
dependence on initial data (dist_global_solution_le).  P>0: P' = -½P̄(...) with 0≤P̄≤|P|..., P cannot reach 0 (uniqueness /Gronwall).
Glue with the sonic family at q0 (derivatives from both sides agree since at q0 the sonic value lies in the box; careful: P≤1 at q0
because P is increasing there—choose s small enough that P(lam,q)<1 for q∈[1-s,1) (dP_one>0, use fP>0 as lam M>1)).

## Shooting
w=(m,p) from LeftFlow. On any interval [q1,1] on which c<m and lam m ≤3 (so m ≤3/2): lam m>1 so p is increasing: p<1 for q<1, SolAt holds.
A={lam∈[2,3] : ∃q∈(0,1), lam·m(q)>3 ∧ ∀x∈[q,1], c<m x}
B={lam∈[2,3] : ∃ d<q1≤1, 0<d, m(d)<m(q1) ∧ ∀x∈[d,1], c<m x ∧ lam·m x<3}
Both relatively open (joint continuity, tube lemma on compact [d,1]); 3∈A (m'(1)=-1/2), 2∈B (`crit`).
Disjoint: if lam∈B, MVT gives q2∈(d,q1) with m'(q2)>0.  Going left from q2, m' stays >0 as long as SolAt, m>c.. holds: at the first
zero q3 of m' to the left, (m')'(q3)<0 by the critical point identity (lam m(q3)<3 since m<m(q2)), but m'>0 just right of q3: contradiction.
Hence m ≤ m(q2) <3/lam further left (as long as m>c), so lam∉A.  (If the A-point lies to the right of d it contradicts lam m<3 on [d,1].)
[2,3] connected ⇒ ∃ lam∉A∪B, so lam∈(2,3).  For it: let q0=inf{q: c<m on [q,1]}: there lam m≤3 (∉A).
lam m=3 at an interior q<1 is impossible: it is a max of m so m'=0, then crit_relation gives p m²=q, i.e. the
Friedman solution (m=3/lam, p=q lam²/9) and ODE uniqueness on [q,1) forces m≡3/lam up to q→1, contradicting m(1)=1, lam<3.
So lam m<3, and ∉B gives m antitone on (q0,1], so m≥m(1)=1>c, hence q0=0.  Done.

## RightFlow
Use coordinates (M,G), P=qG, τ=log q: dM/dτ=½[M(3-lam M)+2Mq(1-M²G)/(M²-q)], dG/dτ=½G(lam M-3); clamp M to [1/3,1], G to [0,1] (G≤1, decreasing)
for q≥q1=1+s: bounded, globally Lipschitz (q-M²≥s, q/(q-M²) bounded). exists_global_solution. Then first-exit argument on q≥1 (start from sonic
family near 1, where M'<0 as M'(1)=1-lam/2<0, P'>0): the set where M'<0, 1/lam<M<1, P>1 persists:
 - first zero of M' : (M')'<0 by crit_neg_right, contradiction with M'<0 before;
 - M=1/lam: M'=2M³(P-1)/(q-M²)/(2q)>0 contradiction;  - P'>0 since lam M>1; G'<0 since lam M<3, G>0 linear ODE.
Glue at q1 as in LeftFlow (or solve from a point and use uniqueness).

## RightAsymptotics (W=1/M∈(1,lam), Z=lam-W, R=PM/q)
P increasing. M decreasing bounded so W→W∞≤lam.  M'<0 means 2qW' = lam-3W+2qW²(W-R)/(qW²-1) > 0, so W(W-R)/(qW²-1) > (3W-lam)/(2q W) ≥ (3-lam)/(2q)·..., R'/R=-W(W-R)/(qW²-1)
⇒ R→0 (like q^{-(3-lam)/2}).  Then 2qW' → lam-W∞, so W∞=lam (else W unbounded like log q). So Z→0.
P'/P=Z/(2qW).  Y=√q Z satisfies Y' = W(P-1)/(√q(qW²-1)) >0.  Once Z≤1/2: P≤C q^{1/4}, so Y' ≤ C' q^{-5/4}: Y bounded, then P'/P ≤ C'' q^{-3/2}: P bounded.
Both monotone & bounded ⇒ converge; limits positive (P≥1; Y increasing, Y(1)=lam-1>0).

## CenterSeries
M=(3-Xj)/lam, G=G0+Xγ, γ=κ+(G0/3)j, h=1/(M²-X)= (lam²/9)(1+X h(1+(6j-Xj²)/lam²)), X=q.
 2qj'+5j = X j² - 2(3-Xj)(1-M²G)h =: Rj  (leading const -6(1-9G0/lam²)(lam²/9))
 2qκ'+2κ = -Xjγ - (G0/3) Rj.
polySeries_family with unknowns (X,j,κ,h), Λ=Unit, multipliers 1, 1/(n+5/2), 1/(n+1), 1.

## Center
Bounds: P≤... 2qP'=P(lam M-1)≥P(lam-1) ; M'≤0 (antitone) gives  (lam M-1)(M²-q) ≥ 2M²(1-P), so with J=3-lam M≥0: J ≤ 2(M²P-q)/(M²-q) ≤ 2M²P/(M²-q) ≤ 4P for q≤1/2 (M≥1).
G=P/q: 2qG'=-GJ ≤0; P≤C q^{(lam-1)/2} so J/(2q) integrable at 0: G bounded, monotone ⇒ G→G0>0; then P≤G0 q, J≤4G0 q, |G-G0|≤Cq.
Uniqueness vs the series solution (m̂,ĝ) with the same G0: Δ=m-m̂ (=O(q)), d=G-ĝ (=O(q)), E=Δ²/q+d².
Using the (M,G) form: E' ≤ C E on (0,ε) and E→0 as q→0+ ⇒ E≡0.
(2qΔ' = Δ(3-lam(m+m̂)) + O(q)(|Δ|+|d|), 3-lam(m+m̂)→-3;  2q d' = d(lam m-3)+ĝ lam Δ, lam m-3=O(q).)

## PDE
Y=|x|²/t²; near every point (t,x), t<0, ρ = g(Y)/(2πt²), u=(1-w(Y))x/t, Φ(t,x)=F(Y), F'=g w (F(Y)=∫_0^Y).  F is analytic near [0,∞).
∇Φ=2F'(Y)x/t², ΔΦ=(4Y F''+6F')/t², and h1,h2 (extended to Y=0 by continuity) give the PDEs.
