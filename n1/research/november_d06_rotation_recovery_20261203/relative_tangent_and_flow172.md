# R172: relative soft tangents and absolute deep cutoff flow

D06 Issue #300 / PR #303, operator Renko6626, original thermal AP/P
Wilson–Majorana, input 819da2414083d24bdc9bfaa2db5f4513d02b82bc.
Use \(H,P,G,r_v,M_u,n,q,\kappa\) from
[the oriented source note](oriented_soft_differential172.md).
This controls several actual directions and the absolute positive
flow, not the signed Wilson stress/shear target or a tuned margin.

## 1. A relative spectral tangent avoids the inverse physical scale

Suppose a real tangent J has, on an orthonormal eigenbasis ψ_i
of H, bounds |〈ψ_i,Jψ_i〉|≤L_*|λ_i|+τ, where λ_i is the
corresponding signed eigenvalue. The trace uses only this
diagonal, no need for a matrix block decomposition. Then
\[
 \frac{G}{M_u}|d r_v[J]|
 \le C\left[L_*\,(q+n\kappa)
              +\frac{\tau}{u}(1+n\kappa)\right].             \tag{1}
\]
Proof on the invertible set: the coefficient of τ is bounded
by a half trace norm of S_1. The small block costs C/u using
h 2^(1−h); the high block at most nκ/u. For the relative
part insert |λ|, so the scalar budget is (|P|/M_u) Σ f_v(s_i²).
For each small pair, a_i f_v≤q since y/(1+y^(2ℓ))≤1
for y=s_i/v. Other small factors contribute 2^(1−h).
Large pairs each cost ≤κ. This gives (1).
The same proof holds at singular fields obeying the diagonal
criterion in the continuous sense, for example actual
commutator/anticommutator tangents below or a uniform
criterion on nearby invertible fields. More directly the
zero-eigenspace polynomial cofactor only couples that block;
if a singular eigenbasis is chosen, one may use the diagonal
criterion in a basis also diagonalizing the cofactor there.
No universal diagonal assumption in an arbitrary degeneracy is made.

A sufficient exact decomposition is
\(J=[H,X]+\tfrac12\{H,Y\}+E\),
with the given tangent Hermitian. The commutator trace vanishes
identically; the relative term satisfies
\[
 G\,d r_v\big[[H,X]+\tfrac12\{H,Y\}\big]
             =\tfrac12 P \operatorname{Tr}(f_v(H^2)Y).
\]
At a singular field this holds by the polynomial extension and
the identity (P H^-1)H=P I, also valid at zero. Residual E costs
τ/u(1+nκ) with τ=||E||, and L_*=||Y||.
Actual site gauge-conjugation tangents are pure commutators
and cancel, and uniform relative dilation J=H costs O(q+nκ).
For Wilson J=γ5(W+m), scaling the spin-scalar part of D with
its mass, at arbitrary fields and nonnegative real mass profile,
W+m is positive and commutes with γ5. Thus its eigenvector
diagonal is bounded by 〈ψ,(W+m)ψ〉≤|λ|, by Re D=W+m
and ||Dψ||=|λ| for Hψ=λψ. For negative m, using
|W+m|≤W+m+2||m_-|| yields the concrete residual
τ=2||m_-||, too large at a physical u~a when m~1/β.
This is a controlled local regulator direction, not the R160
global affine source or a recommendation to change regulators.

For the identity-link Wilson field (trivial holonomy), homogeneous mass m=0
and additive homogeneous mass derivative J=γ5, the verdict is
stronger: {H,γ5}=2W, so a flat momentum eigenvector at λ≠0
has |〈γ5〉|=W/|λ|≤|λ|/2. Here the exact dispersion
λ²=2Σ x_i+2Σ_{i<j}x_i x_j with x_i=1−cos p_i and W=Σ x_i
is valid on the original thermal seam, which has no exact p=0.
Thus the flat mass tangent pays the first term alone. No extension
to fluctuating, signed, Ward-tuned mass/shear is implicit.
Even flat nontrivial holonomy can defeat the uniform relative diagonal
inference; see [the actual flat witness](flat_holonomy_and_held172.md).

## 2. Positive and signed log-cutoff derivatives use the same favorable products

For ξ_v=Σ_i f_v(s_i²)=∂_{log v}log G, let ε=κ/(2ℓ).
At any field including singulars,
\[
 \frac{|P|}{M_u}\xi_v\le Cq+n\kappa,\qquad
 \frac{G}{M_u}\xi_v\le C e^{n\varepsilon}(q+n\kappa).
                                                               \tag{2}
\]
The first was just shown. For the second use instead
d_i=g_v(s_i)/max(s_i,u). On the small block d_i≤3/4 and its
one marked product d_i f_v=q(1+(s_i/v)^(2ℓ))^(1/(2ℓ)−1)≤q;
sum h (3/4)^(h−1) and multiply the larger block ≤e^(nε).
Each large pair has f_v≤κ, and the entire product≤e^(nε).
This is the logarithmic component of \(G\,\partial_{\log v}r_v
=-P\xi_v\), so no cutoff derivative of the physical sign is
needed. For any fixed nonnegative integer j≥1 the same reasoning
bounds \(G \xi_v^j/M_u\) by \(C_j(q+n\kappa)\) when nκ≤1:
for a summand using a small pair take its single marked q and
bound the other j−1 powers by (h+nκ)^(j−1); the extra geometric
factor controls this polynomial in h. For terms using only
large pairs use (nκ)^j≤nκ. The constants depend on j, not V.

Hence for uniformly bounded fixed tests F,G_obs the actual
absolute log-cutoff cumulant integral below v0 obeys
\[
 \int_0^{v_0} |\kappa_3^{\nu_v}(F,G_{\rm obs},\xi_v)|\,dv/v
 \le C\|F\|_\infty\|G_{\rm obs}\|_\infty\,
           {\cal B}_u [\,q_0+n(2q_0)^{2\ell}/(2\ell)\,]
\]
if n(2q0)^(2ℓ)≤1 and q0=v0/u≤1/4, with
\({\cal B}_u=Z_u^\mathrm{sharp}/Z\).
Indeed expand the centered cumulant and bound by
8||F||||G_obs|| E_{ν_v} ξ_v, integrate (2) using Z_v≥Z.
Equivalently for a single bounded angular B, integrate
|Cov(B,ξ_v)| with 2||B||. This strengthens the R171
net-band statement to an absolute positive flow for fixed
bounded tests. The pressure endpoint difference itself also
implies the integrated first-moment version by positivity;
(2) additionally supplies pointwise and fixed positive
higher score-moment control. At the R171 growing geometry,
u=λa and ℓ=5 at v0=(log N)^2/N_min give the same O(B_u a log²N)
budget. No coefficient blow-up, altered mass or contact
derivative is absorbed without its own estimate. These
are not estimates for the normalized signed covariance at v0.

## 3. The squared derivative scale cannot vanish just by normalizing at a zero

On the elementary one-pair skew fixture A=tJ_0 with real oriented
P=t, G=(t^(2ℓ)+v^(2ℓ))^(1/(2ℓ)), at t=0 one has
r'_v=1/v and G/M_u=v/u. Thus
\((G/M_u)|r'_v|^2=1/(uv)\) exactly at this simple zero.
It illustrates why replacing the dimensional \(1/(uv)\)
squared-gradient price by \(1/u^2\) with only algebraic
clipped normalization is false even in rank two. This is
not a literal Wilson field and does not address the rooted
factor in (2) of the companion note or averaged positivity.
