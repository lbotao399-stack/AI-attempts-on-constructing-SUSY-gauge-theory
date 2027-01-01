# Weak response at a protected kernel origin

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· original adjoint overlap, D11/A09 · 30 December 2026 UTC
· Renko6626, human operator · OpenAI Codex · [verification](receipt.md)

**Partial result and a pointwise counterexample.**
After subtracting the strong response to the exact majority
kernel, a second-order calculation bounds the part of the
remaining marked score seen by a Schur complement. A magnetic
construction in every protected label shows why it cannot cover
all positive-weight origins pointwise. We also bound a part
detected by misalignment of the two real color densities, and
give a local matrix test across scales. The full integrated
weak contribution is open.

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
$o(1)$ in odd by KC (P9). This packet targets $\mathfrak B$.

## What can be controlled

1. [Quadratic response](probes.md), (W2) and (W12).
   For any real unit combination of all ball links with the
   indicated weights, take the second coefficient of $F$ after
   eliminating the fixed hard block. Its projection from $W$
   to $P$, divided by a localized inverse cost, has second
   quaternion singular value at most
   $C(1+\log N)^C N^{-1/40}$ simultaneously for every center,
   cut and combination, except on probability at most
   $N^{-31/80+o(1)}$ in even parity or $N^{-211/80+o(1)}$
   in odd. This uses the true clipped density in an eighth
   determinant coefficient and keeps the nonzero first derivative
   terms. A normalized positive subtrace at scale $N^{-1/50}$
   costs at most $1+N^{-1/100+o(1)}$. For unit weights on
   links with at least $\beta^{-B}$ angular slack, $B>0$ fixed,
   these rates use no removals or the ratio condition in §3
   of that note. For arbitrary fixed removals use the
   retained-law certificates (W3)–(W4). Neither version assumes
   those certificates or the slack are large everywhere.

2. [Magnetic patches](patches.md), (A1)–(A2).
   In **every** label and protected sign there are actual
   positive-weight origins with $b(z,x)\ge c\beta^3$ throughout
   $0\le x\le1/2$, yet **all** normalized quadratic responses
   are at most $N^{-1}$, even with unit weights and the sharper
   (W12) cost. The full first Gram trace is at most $N^{-2}$.
   Under the pressure inputs and the indicated PI exclusions,
   the joint probability of the constructed fields and good
   origins is at least $\exp[-o(V\beta^{-3-1/100000})]$ and at
   most $\exp[-cN^3\beta^{16/3}\log N]$. Thus a uniform
   two-line detection implication fails, and treating **all**
   failures as exponentially rare on the former pressure scale
   also fails. The event exhibited is still negligible for
   the order-one mean. Its kernel weights can be extremely
   small. It need not pass the high-$L_0$ cut above.
   Section 6 gives a weaker exponential-volume variant for
   more general removals.

3. [Color densities](local.md), (C1)–(C12).
   The two directed link variations average to a color
   commutator current with a second-difference error. The
   squared current is half the product of local densities
   times their misalignment $d_w$. The actual part weighted
   by $\omega_w$ of (C6), using the majority density and
   error-corrected misalignment, costs
   $N^{-1/5+\sigma+o(1)}$ for $0<\sigma<1/5$.
   The local second-difference bound (C7) then yields (C12)
   using only majority regularity in the weight. It cannot
   presume that a large $\tau_Y(z)$ supplies a lower bound
   on the majority density at nearby minority sites.

4. [Simultaneous local modes](coarse.md), (S3) and (S8).
   Outside $O(N^{-1/50})$ origin mass on **each** field, a
   large weak score forces local trial spaces of both chiralities
   on at least nine tenths of the tested scales between
   $N^{49/50}$ and $N^{99/100}$. The trial constraints include
   minority mass inside the original ball and small derivative
   couplings. A harmonic mean $K$ of local Green matrices
   bounds the compressed weak operator in positive order up
   to a constant. The subtrace on eigenvalues of $K$ through
   $H/R^4$ costs $O(H)+o(1)$ for fixed $H>0$.

## A joint test that remains

Here is one way of using the results together. Exclude the
exceptional centers of (S5) and fields of (W2), paying $o(1)$
in $\mathfrak B$ by the site cap. Discard the low-$L_0$ sites
as above. Use on the ball the site multiplier
$$
             F_0(w)=\mathbf1_{\{L_0(w)>1/J\}}(1-\omega_w)
$$
with (C6)'s error correction. Its omitted color portion also
costs $o(1)$. For the remaining centers take $K$ of (S8).
With $Z$ of probes §5 for one measurable velocity, first
charge $\mathcal W^{1/2} Z\mathcal W^{1/2}$ against this
multiplier, at cost at most $1+o(1)$ since $0\le F_0\le I$.
The rest is bounded in positive order after compression by
$$
 C K_0,\qquad K_0=F_0^{1/2} K F_0^{1/2}.
$$
Indeed before applying the multiplier it is dominated by
$C_R\mathcal W C_R$ on the ball. These successive splittings
need no commuting cuts. The part through height $R^{-4}$ of
$K_0$ costs $O(1)$ by spatial rank. Thus one sufficient test
on the remaining roots and cuts is
$$
 E_m\sum_z\tau_Y(z)\int_0^1
       \operatorname{Tr}\!\left[K_0\mathbf1_{(R^{-4},1]}(K_0)\right]dx
          =O(1)
$$
with zero on the excluded sets. The matrix $K$ uses one
coherent majority trial across scales. It can also be tested
by the local supremum in the last section of coarse.md with the supplied weights,
taking care to maximize this compressed cost or its continuous
upper bound by the full trace. The joint test is open. In
particular an estimate on the separate unconditioned
curvatures or on the extensive pressure cannot be substituted
for this marked integral. Neither the full local nor the far
term of SD/root is closed.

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
