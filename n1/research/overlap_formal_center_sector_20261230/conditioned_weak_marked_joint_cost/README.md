# The marked cost of the coherent Green matrix

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· original adjoint overlap, D11/A09 · 30 December 2026 UTC
· Renko6626, human operator · OpenAI Codex · [verification](receipt.md)

**Partial result.** A conditional determinant comparison gives
a vanishing bound on marked sites where a local comparison
ratio exceeds an explicit inverse power of $N$. A simultaneous
three-site test pays for a union over all origins without
moving the kernel mark. Separate estimates use both chiral
bands of the true operator, one coherent majority line and
successive observed rings. These are bounds on the proposed
matrix itself. We have no proof of full weighted coverage.

WR denotes conditioned_weak_response_concentration at
`b70d138cc8388abcc1c2ef87309e2c3b9f4bdf36`.
KC denotes conditioned_kernel_curvature_concentration at
`48d02c84725342207a30d78d77b8f49d644c28cc`.
SD denotes conditioned_exterior_signed_difference at
`09ccd76a858ba8696a23f844847ec09f1d4e8987`.
The inputs are read-only. See [receipt](receipt.md) for
source pins, preconditions and exact replay.

## What is measured

Use $V=N^4$ on equal even sides $N=32\cdot3^i$ and
$a^{-1}=32\cdot3^j$ with $aN$ fixed and sufficiently large.
Refine first along the given trajectory with
$\beta\asymp\log N$. Use the original fit where assumed.
For closed binary $B$ and flux periods $b_{ij}$ let
$$
 h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2,\quad
 r=h+2,\quad \rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor,
 \qquad t=(a\rho^2)^{r/2}.
$$
Work separately in each of 36 even and 28 odd flux labels.
Fix a sign $\chi$. Let $\mathcal I=\{|\nu|=2h\}$,
$\mathcal A=\{\nu=2\chi r\}$, with the fixed removals on
$\mathcal A$ of PI/odds and CE/README when testing the residual.
These can include the eligible connected masks through
$10\log N/\log\log N$ edges and translated Dirichlet boxes
of $o(\beta)$ edges under PI's stated hypotheses, at its
$\theta=0$ and fitted slope, in both minimal signs. No removals
from $\mathcal I$. Use exactly the same sets for the entire sweep.
The estimates also specify which results allow no removals or
other fixed measurable restrictions.

The actual one-Majorana density at the top height on $T$ is
$$
 P_T=\frac{\mathbf1_T w\,d\mu_B}{\int_T w\,d\mu_B},\qquad
 w=t^{-k}\prod_{j=1}^{6V}\max(t,\sigma_j)
   =\prod_{i=1}^{3V}\max(t^2,a_i),\qquad
 k=h,r\quad(T=\mathcal I,\mathcal A).
$$
Use increasing singular values $\sigma_j$ once per skew pair.
The $a_i$ are squared heights on the opposite Weyl space once
per quaternion line, choosing either fixed chirality at index
zero. If $2s$ complex zero modes occur there are $(s-k)/2$
zero heights on this space. They are all retained. The identity
is CE/defects (C1). Work after positivity of the two endpoint
integrals. In particular there is no division by a vanishing
fieldwise vacuum.

For $0\le x=1-y^2/t^2\le1$ use
$$
 d_i(x)=\min(x,(1-a_i/t^2)_+),\quad U_l=\sum_i d_i^l,\qquad
 g_{T,j}=[z^j]\log E_T\prod_i(1-z d_i).
$$
This is one fixed law per event. Put
$\|f\|=|f(0)|+\int_0^1|f'(x)|\,dx$ on absolutely continuous
functions. By CE (C6),
$$
 \Delta_1=g_{\mathcal A,1}-g_{\mathcal I,1}
   =E_{\mathcal I}U_1-E_{\mathcal A}U_1,\qquad
 2g_{T,2}=\operatorname{Var}_T U_1-E_T U_2 .
$$
The first requested estimate is $\|\Delta_1\|=O(1)$.

## The actual matched target

Use $X\sim P_\mathcal I,Y\sim P_\mathcal A$ independently
**before** observations. Write $G$ for normalized pure corrected
gauge measure in this flux. We use CF/probes (H1),
$$
 \int (dP_T/dG)^2\,dG\le e^{C V s_*},\qquad
             s_*=(1+\log\beta)^{33}\beta^{-3/2},
$$
including its lower tube assumptions. For the cross estimate of SD/root (R4)
we also use the stronger CE/defects (C4) pressure input. No order-one matching is assumed in either bound.

Use one positive direction and fixed transverse parities,
$d=V/8$ parallel links. At each take the conditional pure
gauge CDF of a specified incident **corrected** plaquette
trace given the links off this class. No face contains two
class links. Hence the continuous ranks are conditionally
independent uniform under $G$. Keep the same $q$ dyadic
equal-probability bins and rank functions at every length.
Independence after applying the index and spectral weights
is never assumed.

In the design formulas only, $a$ denotes a growth exponent.
Use $a>0,b\ge0,a+b<1/2$ and
$2\le q\le C\beta^b$ a power of two. For fixed $D_0>0$ use
$$
 m_*=\lceil\beta^a\rceil,\quad
 n=2\left\lceil\frac{8(D_0+40)}{1/2-a-b}
             \frac{\log N}{\log\beta}\right\rceil,\qquad
 m_j=m_*(1+j^2),\ 0\le j\le n .
$$
For a uniform ordered $m$-subset $S$ independent of the fields,
read the individual bins $H_S$. Define the matched measure
and expectation by
$$
 d\Omega_m=q^m\mathbf1_{H_S(X)=H_S(Y)}\,dS\,dP_\mathcal I\,dP_\mathcal A,
 \quad P(m)=\Omega_m[1],\quad E_m=\Omega_m/P(m).
$$

## The marked part of the signed target

Work at $m=m_*$. SD/root (R1) gives the comparison with the
two exterior averages of CM/prediction (S6) after integrating
them in their respective original matched marginals. The full
reading is $E_m[U_1(X)-U_1(Y)]$ up to $o_{\rm AC}(1)$.
There is no change of law to make exteriors agree.

Use the projection $P_0^+$ onto the whole majority-chirality
kernel of $Y$ and denote the opposite chirality projection of
field $T$ by $M_T$, choosing one convention at zero index. Set
$$
 \begin{aligned}
 \tau_Y(z)&=\operatorname{tr}P_0^+(z,z)/\operatorname{Tr}P_0^+,\\
 u_T(w,x)&=\tfrac12\operatorname{tr}
    [M_T\min(xI,(I-D_T^*D_T/t^2)_+)](w,w),\\
 L_0(w)&=\sum_{z\in B_R(w)}\tau_Y(z),\quad
 R=\lfloor\beta\rfloor,\qquad J=V\beta^{-4-1/100000}.
 \end{aligned}
$$
Thus $\tau_Y$ is a probability even with extra zeros, and
$\sum_w u_T(w,x)=U_1(T,x)$. The local signed term is
$$
 E_m\sum_z\tau_Y(z)\sum_{w\in B_R(z)}
                 [u_X(w,\cdot)-u_Y(w,\cdot)] .
$$
The entire $X$ term costs $o(\beta^{-1/100000})$ by SD (R4).
On $Y$ the sites with $L_0(w)\le H/J$ cost $o(1)$ for fixed
$H\ge1$ by interchanging the sums and using
$E_m U_1(Y,1)=o(J)$ from the same proof. What remains is
a genuine coincidence problem in a single protected field.

## The part left by the first derivative

Let $P=P_0^+$, $M=M_Y$, $F=D|_M$ and $S$ be its input
projection through singular value $t$. For a positive link with
tail in $B_R(z)$ take its three right Lie derivatives. Form
$$
 B_{ei}=P\partial_{ei}F\,S,\quad
 G_z=\sum_{e,i}a_{z,e}^2B_{ei}^*B_{ei},\quad
 S_x=\mathbf1_{[0,t^2(1-x))}(F^*F),\quad H_{zx}=S_xG_zS_x .
$$
Use KC/probes (P2) link weights, or its unit-slack choice
under the stated extra hypotheses. On $S_x$ take
$J_{zx}=\min(I,N^{1/5}H_{zx})$, extended by zero.
Put $\mathcal W=S_x-J_{zx}$ and let $W$ be the projection onto
its support, the weak subspace. None of these operations require
a soft basis diagonalizing another compression. With $C_R$
the spatial cut to the ball on $M$, write
$$
 b(z,x)=\tfrac12\operatorname{Tr} C_R\mathcal W,\qquad
 \mathfrak B=E_m\sum_z\tau_Y(z)\int_0^1 b(z,x)\,dx.
$$
This positive quantity enters the signed local derivative with
a **minus** sign. It retains exact opposite zeros and the whole
majority projector including accidental kernels. The complementary
$J_{zx}$ part already costs at most $2+o(1)$ in even parity and
$o(1)$ in odd by KC (P9). We continue with the sufficient matrix
criterion in the last section of WR/README.

## Which matrix is being estimated?

Use WR's fixed exclusions (S5) and (W2) with their hypotheses.
On excluded centers and fields set the test matrix to zero.
Take the actual multiplier $F_0(w)=\mathbf1_{\{L_0(w)>1/J\}}
(1-\omega_w)$ on the ball with $\omega_w$ of WR/local (C6).
The estimates below allow **any** site multiplier in $[0,1]$,
including this one. Thus evaluation of the previous color
error certificate is optional for upper bounds.

Write $C_R$ for restriction to the minority coordinates of
$B_R(z)$, with adjoint extension by zero. Use the dyadic
radii from $s_0=\lceil N^{49/50}\rceil$ through $N^{99/100}$.
For the unit majority kernel vector $u$ maximizing the norm on
$B_{s_0}(z)$ take the good scales $\mathcal J$ of WR/coarse,
with at least $19/20$ of those radii. At such a scale use a
site cutoff $\zeta_s$ equal to one on $B_s$, tapering to zero
at $3s/2$, and $\varphi_s=\zeta_s u/\|\zeta_su\|$.
Let $D_s$ be the signed half-overlap with the Wilson sign
series through $\lfloor s/32\rfloor$. On the minority domain
supported on $B_{2s}$ use the full output in
$$
 \begin{split}
 T_s&=D_s|_{\mathcal D_s},\qquad
 U_s=(a_{z,e}\operatorname{proj}_{\varphi_s\mathbb H}
                        \partial_{ei} D_s|_{\mathcal D_s})_{e,i},\\
 A_s&=I+s^2T_s^*T_s+N^{1/10}U_s^* U_s,\qquad K_s=C_R A_s^{-1} C_R^*,\\
 K&=\left(|\mathcal J|^{-1}\sum_{s\in\mathcal J}K_s^{-1}\right)^{-1},
 \qquad K_0=F_0^{1/2}K F_0^{1/2}.
 \end{split}
$$
All the $K_s$ are invertible on the core, $0\le K_0\le I$.
The target here is the actual **complex** trace
$$
 \mathfrak T=E_\bullet\int_0^1\operatorname{Tr}T\,dx,\qquad
 T=K_0\mathbf1_{(R^{-4},1]}(K_0),\qquad
 E_\bullet f=E_m\sum_z\tau_Y(z) f(Y,z).
$$
Quaternion trace units in the individual notes are half
of these units. WR (S8) dominates the weak compression by
$C K$ before applying $F_0$. The trace through $R^{-4}$
costs $O(1)$ by spatial rank. Bounded $\mathfrak T$ is
therefore sufficient for the local score with WR's separate
bounds. We do not assume the converse.

## New bounds

**One site in the marked law.** In [contact](contact.md)
(J1)–(J8), fix a small mask of variable links touching a
tested site $w$. At its given exterior, $L_S$ is the least
clipped product times the localized inverse price among
admissible comparison fillings. The conditional mean of the
clipped product relative to this upper bound, keeping the
actual origin and likelihood, gives $c_{S,z}\in[0,1]$ in
(J5). Equivalently use the reciprocal moment of the clipped
product under the true marked conditional. Maximize over the
listed masks to obtain $c(z,w)$. We prove
$$
 E_\bullet\int_0^1\sum_{w\in B_R(z)}
   c(z,w)\operatorname{tr} T(w,w)\,dx
           \le N^{-1.979+o(1)} .
$$
Thus the whole score on sites with $c(z,w)\ge N^{-\theta}$
vanishes for any fixed $\theta<1.979$. This uses the harmonic
mean of the actual kinetic forms, a clipped complementary
minor and gauge disintegration with the original determinant.
There is no union over the possible origins. The conditional
ratio measures the availability of alternatives carrying that
origin, independently of the matrix being tested.

**Three sites with no origin comparison.** In (J9)–(J12)
one can instead use the unmarked conditional ratio $c_S$,
with threshold $\theta<1.937$, for simultaneous triples of
quaternion coordinates. Each passing class of sites costs
at most four complex trace units on average, up to a vanishing
error. In particular (J10) certifies this for a class in which
each triple admits just one comparison filling with stated
angular slack, chart radius, gauge action and localized inverse
price on its mask. This includes actual open exterior sets in
each protected label. Their bulk frequency is unknown.
The number of such classes needed to cover the remaining
sites is a concrete random variable on the original field.
The triple sum pays the error once, even with an adaptive cover.

**Two spectral bands.** [Probes](probes.md) (D4)–(D10)
keeps all hard columns in estimating transitions between
the input and output bands through $N^{-0.976}$, including
heights above $t$. The resulting positive penalty on the
average of the extensions costs at most two quaternion
lines in even parity and eight in odd, up to $o(1)$, using
(D10)'s penalty exponent $0.004$ and its stated weights.
The stacked response bound fails with probability at most
$N^{-0.735+o(1)}$ and $N^{-0.023+o(1)}$ respectively.
The certificate version applies to the retained event itself.
For unit weights on slack links use the ratio qualification
of (D2). These are auxiliary tests on the specified $K_0$.
In particular the bounded difference of traces does not
itself bound the trace with the penalty.

**The coherent majority line.** [Local](local.md) (L1)–(L8)
uses the original incoming and outgoing derivatives and one
unexpanded Wilson resolvent leg. The full diagonal contribution
on sites at depth $C_D\log\beta$ in either of two explicitly
tested regions at even one coherent scale costs
$O(\beta^{-D})$ for any fixed $D>0$. The rank-three test
needs no further curvature hypothesis. The rank-two test
allows holes of fixed covering radius with a correspondingly
small chord threshold. No typicality of these tests is assumed.

**Information from smaller rings.** [Coarse](coarse.md)
(E4)–(E15) tests transmission to the same core across disjoint
rings from radius $\lceil\beta^2\rceil$ through $N^{1/2}$.
In particular define the success at a ring of radius $l_i$
by at most $H$ quaternion minority singular values below
$\delta/l_i$ on the indicated interior with unrestricted
output, for fixed $\delta>0$. Under the actual filtered law
including the sampled origin, an average predicted success
probability of at least $C_\delta(\log\beta)/\beta$ suffices
on the histories meeting that threshold. Their contribution
costs at most $2H+o(1)$ complex units. A different threshold
works with the unmarked predictors. There is no independence
assumption across rings.

## A remaining joint condition

For example, remove histories covered by (E15) at a fixed
$H$. On the others omit sites bounded by (L3) and (J8).
For the remaining quaternion coordinate rows form the minimum
cover size $n_z$ in (J12) at a fixed $\theta<1.937$,
using zero for the omitted histories. The three disjoint
spatial charges and the history estimate give
$$
                   \mathfrak T\le 2H+4E_\bullet\int n_z\,dx+o(1).
$$
This uses positive diagonal costs and no commutation of the
core multiplier with spectral projections. Bounded expected
cover size would suffice. One can instead bound contributions
in the remaining histories directly, using the penalized
matrices of (D9) or the smaller spatial tests of (E12).
The frequency and overlap of persistent failures of these
tests under the true marked law remain open. The previous rare
fields do not decide that frequency. No bound on the signed
far contribution or on an unconditioned physical-source
coefficient is inferred.

## Original normalization and scope

Integrate periodic fundamental $SU(2)$ links with probability
Haar at zero angle, using all components and
$$
 d\mu_B=\prod_p W_\beta((-1)^{B_p}U_p)\,dU,\qquad
 W_\beta(X)=e^{\beta\operatorname{Tr}X/2}
                \int f(Y)f(X^{-1}Y)\,dY ,
$$
where $f(Y)=e^{-1/(1-v)}$ for
$v=240^2(2-\operatorname{Tr}Y)<1$, zero otherwise,
with ordinary fundamental trace. Use all four AP seams in the
adjoint shifts before the mass-one Wilson sign. The operator,
index and oriented polynomial are
$$
 D=(1+\Gamma\operatorname{sign}H_W)/2,\quad
 \nu=\operatorname{Tr}\Gamma(1-D),\quad
 C=J_{\rm spin}^{-1}\Gamma,\quad p(m)=\operatorname{Pf}(C[D+m(1-D)]) .
$$
Keep the positive Berezin exponent, site-spin-color order,
$\operatorname{Pf}C=1$ and $s\equiv\nu/2\equiv h\bmod2$.
Then $c_h=[m^h]p=\prod_{j>h}\sigma_j$, $z_h=\int c_h\,d\mu_B$
and $p(0)=0$ identically for odd parity. Keep the undivided
saturation polynomials, left odd sources and original equation
subtraction of F/sources. No sea mass is introduced. A central
link lift with compensating coboundary preserves the corrected
plaquettes and adjoint shifts, pulling back all spectators.
Moving a spin cut conjugates by site signs acting also on rows.
Holonomy and flux remain distinct. No relative vacuum equality
or new target selection is used.

The necessary first-coefficient test for the particular
sufficient connected series CE/defects (C9) differs from
the integrated excess-count comparison. The latter can
benefit from cancellations beyond (T4). Neither the full
series, the single-sector (C7) input, the clipped index
odds of PI/odds (O1), the protected weight nor the physical
row estimate low_list/words (R8) follows here. No change
of mass or fitted target, cutoff limit or volume result
is claimed.

For the finite replay in this directory run
`python3 -I -B -W error replay.py` with Lean 4.19.0 or 4.32.0
and SymPy 1.14.0. [Receipt](receipt.md) includes the exact
source checks and scope review.
