# What the protected kernel sees in a ball of radius β

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· original adjoint overlap, D11/A09 · 30 December 2026 UTC
· Renko6626, human operator · OpenAI Codex · [verification](receipt.md)

**Partial result for the signed first reading.** The raw
curvature budget in SD/root (R3) is generally too small.
A sparse-link integral gives a growing lower bound at **all**
origins in the full law. For the fixed removals the bound
comes with an explicit odds correction, and a second
bound on a geometric safety event. A different local trace
estimate uses signed averages of the represented links.
A response calculation bounds a positive portion of the
marked trace under the actual retained law. The entire local
mean and the far contribution remain open.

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

## Results

1. [Transfer](transfer.md) proves for the specified PI removals
   $\mathcal U$ from $\mathcal A^*$ that
   $Q_{\mathcal U}(y)/Q_{\mathcal I}(y)\le N^{-51/100+o(1)}$
   uniformly through $0\le y\le1$ in the respective units
   divided by the forced power. At zero this is relative
   to $z_h$. Averaging eight directed sweeps and integrating
   fixed tree rotations reduces the irregular-mask loss to
   $m'/12$ free edges for a mask of $m'$ edges. A clipped
   chiral determinant comparison handles both minimal signs.
   At $D_*=Q_\mathcal A(t)/Q_\mathcal I(t)>0$ the price
   for transferring a positive native estimate to the residual
   is at most $1+N^{-51/100+o(1)}/D_*$. This estimate does not
   require any lower bound on $D_*$. Its usefulness depends
   on the size of the transferred error.

2. [Curvature](coarse.md) shows that for $\mathcal E_R(z)$,
   the sum of squared local plaquette maxima from SD/ball,
   **small** values are rare at this radius. With
   $\eta=Q_\mathcal A(t)/Q_{\mathcal A^*}(t)$ one has
   $$
     E_m\sum_z\tau_Y(z)\mathbf1_{\{\mathcal E_R(z)\le v^2\beta^2\}}
       \le \Pr_m\{\min_z\mathcal E_R(z)\le v^2\beta^2\}
       \le \min(1,\eta^{-1}(Cv)^{n_0}),\qquad n_0\asymp\beta^4
   $$
   for $0<v\le1$. Thus for $-\log\eta=O(\beta^4)$ the
   actual marked mean of $\mathcal E_R$ is at least $c\beta^2$.
   This includes no removals and, by (T7), the regime
   $D_*\ge e^{-C\beta^4}$. For smaller retention the lower
   threshold $c\beta^2\eta^{2/n_0}$ remains valid with
   exceptional probability $e^{-c'\beta^4}$. Independently
   (N2) gives a $c\beta(\log\beta)^2$ lower threshold on the
   geometric safety part of the true retained law, with no
   retention loss. (N8)–(N9) constrain even the radius
   at which the raw budget can hold. In each case an event
   of probability $\epsilon$ costs at most $C\beta^4\epsilon$
   in the actual marked local trace or raw energy. These
   are obstructions to a **raw energy upper bound**. They
   do not imply divergence of the spectral mean or of the
   joint high-energy and high-kernel test in SD (R3).

3. [Signed link averages](local.md) gives a local soft trace
   bound using the dyadic means of represented link deviations
   in local frames. The first variation keeps cancellation.
   All higher terms use two insertions and the gapped endpoint
   resolvents. This gives an order-one bound at every root
   with bounded cost (L4) or (L17), even in large raw energy.
   (L15) exhibits such fields in every flux and protected
   sign with energy at least $c\beta^3$ at **all** roots and
   matched probability between $e^{-CV}$ and $e^{-cV}$.
   This is a strict separation of the two tests on actual
   fields, with negligible integrated effect. The eighth
   moments (L14) at the true random origin would suffice
   through scales $O(\sqrt\beta)$ for $p=1$. They are open.

4. [Response](probes.md) bounds the part of the local trace
   detected by derivatives into the **exact** kernel over
   all links of the ball. Use (P2)'s weights in the actual
   retained law. The resulting positive contribution costs
   at most $2+N^{-2/15+o(1)}$ in even parity or
   $N^{-1/20+o(1)}$ in odd parity. With unit weights on all
   links with angular slack $\ge\beta^{-B}$, for any fixed
   $B>0$, these estimates hold if $D_*\ge N^{-51/100}$
   or there are no removals. Indeed (T7) proves (P7).
   We do not assume typical slack or uniform certificate
   sizes.

## A remaining test in finite observables

For each root define
$$
 C(Y,z)=\min\left(\mathcal E_R(z),\mathcal M_R^+(z),
                  \mathcal B_R(z)\right)
$$
as in SD/ball, (L15) and (L17).
Use any allowed weights in (P2). Take the matrices $S_x,H_{zx}$
of (P9) and define $W(Y,z,x)$ as the quaternionic dimension
of the space in $S_x$ with $H_{zx}$ eigenvalues below
$N^{-1/5}$. This dimension can overcount spatially irrelevant
lines. Let $D(Y,z)$ count sites $w\in B_R(z)$ with
$L_0(w)>1/J$. For a positive integer $j$ measure
$$
 p_j= E_m\sum_z \tau_Y(z)\int_0^1
   \mathbf1_{\{ C(Y,z)>2^j,\ D(Y,z)>2^j,\ W(Y,z,x)>2^j\}}\,dx .
$$
After the cross bound and the low-$L_0$ bound above, remove
the controlled positive part (P9) on the remaining spatial
sites. The leftover derivative is nonnegative and at most
$C'(1+\min(C(Y,z), D(Y,z), W(Y,z,x)))$ at each root and
almost every $x$. Indeed the three bounds follow respectively
from the local trace estimates on $\Pi_t$, the site cap
three, and the weak-response subspace containing the remainder.
They require no commutation of spatial and spectral cuts.
Since $D(Y,z)\le |B_R|$, the remaining AC cost is at most
$$
 C''\left(1+\sum_{1\le j\le \lceil\log_2 |B_R|\rceil}
                       2^j p_j\right)
$$
by summing dyadic indicators. One can replace $W$ here
by the rank of the spatial restriction of that weak subspace.
Thus $p_j\le C 2^{-j}(1+j)^{-1-\epsilon}$, $\epsilon>0$,
would be enough. This is a sufficient joint test on
kernel mass, link means and a derivative spectrum. Neither
the individual curvatures nor separate pressure estimates
supply this joint tail.

The full local signed comparison, the annular comparison of
SD/root (R5), the remaining moments of SD/probes and the
first reading in CF/matching (T4) are open. The positive
subtrace estimates work without claiming the controlled
portions typical or exhausting the physical score.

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
