# Centering with a subset of the gauge squares

## A local positive decomposition

Use [the compact chart](exterior.md). The following improvement
keeps one fixed whitening polynomial for the integration measure.
The center of the comparison Gaussian solves a different problem,
with the squares next to flagged faces removed. This separates
large coarse holonomies from the logarithm, without interpolating
a shift across the boundary of a large set. Compare the
[taper method](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/reserve.md).

Use units of the kinetic norm on the free logarithms $v$.
For a kinetic orbit let $g_0$ be its own coupling,
$w=v/g_0$ and
$s_P=\|1-L(B_P)\|_{\rm HS}^2/g_0^2$ on the local lift of an
output face. Include all copies, transporting with the given
permutations. Use the torus as one block. For brevity in the
quadratic forms in this calculation a Euclidean square norm
sums over the indicated links, faces, orbits and their actual
real coordinates. In particular no bound on a coupling ratio
is implicit. Denote by $S$ the entire sum of the fine squared
chords in their respective units $g_0^{-2}$. There is a
decomposition on the chart

$$
 S=\tau\|w\|^2+\tau\sum_{\substack{P\\\mathrm{output\ faces,\ copies}}}s_P+
                   \sum_{\substack{\gamma\\\mathrm{local\ pieces}}}
                   \mathcal R_\gamma(w,B),\qquad
 \mathcal R_\gamma\ge0 .
$$

Here are explicit choices proving also the needed off-shell
positivity. For each cell $X$ let $I_X$ be the incoming faces
based there or in the four forward neighbors, with multiplicities.
Use half the sum of incoming squares as individual pieces.
For each $X$ and orbit use one tenth of the sum on $I_X$ minus
the two $\tau$ terms based in $X$, as one further piece. Each
input is counted five times. The maximum of the square roots
of the incoming squares on $I_X$, taking the combined Euclidean
norm of all copies of that orbit at a face, controls:

* each hard $|w_e|$ in $X$ by $C\cdot216$ times that maximum,
  by the single-crossing filling, with $C$ bounding the norm
  of a free logarithm divided by its chord on the chart,
* each output $\sqrt{s_P}$ in $X$ by 81 times that maximum,
  by the full square filling.

For the smaller quotient charts take the lifts of the actual
group words. The products comparing a closed edge or square
on its two sides can differ upstairs only by a kernel element.
At zero displacements the identities on nondouble crossings
are exact and the double crossing carries the given small lift.
Vary the hard displacements continuously from zero within
the chart. All conjugations act unambiguously on the cover
and the discrepancy is discrete. This proves the identities
on the whole chart. For $SU(3)$ one may take $C=3$ in the
kinetic metric, using the angle bound up to log radius $5/2$.
Increase $C$ to at least three.

Define $F_P$ by projecting $(L(B_P)-1)/g_0$ onto the
represented Lie algebra and undoing its differential. Then

$$
 s_P\ge |F_P|^2/2,\qquad
 0\le s_P-|F_P|^2/2\le C' g_0^2s_P^2 .
$$

Indeed the norm of the normal remainder of a unitary
representation at the identity is bounded by a constant
times the squared chord by Taylor expansion. The local
chart is compact and the same inequality holds off the
smaller neighborhood by increasing that constant.
The factor $1/2$ is the kinetic metric conversion.

Form $Q_\gamma(w,f)$ by using the quadratic parts on
**independent** output Lie entries $f_P$. Explicitly each
fine squared chord is replaced by half the square of the
sum of the transported signed $w$ of its four edges and,
only at a double crossing, the corresponding $f_P$.
Each $s_P$ becomes $|f_P|^2/2$. Use the actual edge
rotations of $U^0$ in the ordered product. The linear
nondouble crossings at $U^0$ still bound $|w_e|$ by
$216C$ times the maximum incoming linearized length:
the derivatives of conjugators multiply the identity and
cancel. A double crossing bounds $|f_P|$ by
$(2+4\cdot216C)$ times that maximum. Hence with
$M=216C$ and

$$
 \tau=\frac1{20[1+3(9^4-1)M^2+6(2+4M)^2]}
$$

both the actual pieces and every $Q_\gamma$ are
nonnegative. The positive subtraction pieces also retain
at least one twentieth of their input sum. Whenever
$\|w\|_{\rm loc}$ and all local $\sqrt{s_P}$ are bounded
by $D$, the error in one scaled piece obeys

$$
 |\mathcal R_\gamma(w,B)-Q_\gamma(w,F)|
                    \le C_b g_0 (1+D)^3
$$

for $g_0(1+D)$ sufficiently small. Expand the finite
exponential product through first order, then square,
using the normal remainder above. This argument treats
the rotations as bounded coefficients before evaluation.
With derivatives scaled by $g_0$ the centered Taylor
identity retains the same three factors, each bounded by
$C g_0(1+D)$, for any fixed jet order. No independent
choice of a real logarithm at a rough face is differentiated.

## Two different positive matrices

Fix $R\ge1$. For every output face, flag it or leave it
unflagged with a smooth partition. Use the sum of $s_P$
over all orbit blocks on that face. The unflagged choice
equals one through $R^2$ and zero from $4R^2$. Let $D$
now denote a flag set, held fixed in differentiation.
The unflagged scaled entries are bounded by $2\sqrt2 R$.
Put $f_P=F_P$ there, zero on flags. A piece is active
if its local face list contains no flag. Include in the
list every $s_P$ and double crossing that occurs, also
for subtracted terms. Define $K_D,L_D$ by

$$
 \tau\|w\|^2+\sum_{\substack{\gamma\\\mathrm{active}}}
 Q_\gamma(w,f)
 =\tfrac12(w,K_D w)+(w,L_D f)+
   \sum_{\substack{\gamma\\\mathrm{active}}}Q_\gamma(0,f).
$$

Here $K=K_{\varnothing}$ uses every piece. These letters
refer only to the real gauge problem. All $K_D$ have
spectrum in $[2\tau,M_0-1]$ for $M_0$ one plus a common
absolute block-row bound on the local matrices. In
particular removal of any subset preserves the lower
bound. With $J$ a positive integer use

$$
 \begin{aligned}
 T&=M_0^{-1/2}
   \sum_{\substack{0\le j\le J\\\mathrm{binomial\ series}}}
   \binom{2j}{j}4^{-j}(1-K/M_0)^j,\qquad E=TKT-1,\\
 y&=-M_0^{-1}
   \sum_{\substack{0\le j\le J\\\mathrm{geometric\ series}}}
                (1-K_D/M_0)^j L_D f,\qquad u=T\phi,\qquad w=y+u,\\
 l&=K_D y+L_D f=(1-K_D/M_0)^{J+1}L_D f .
 \end{aligned}
$$

Use independent standard real Gaussian vectors $\phi_e$
per free link. In particular $T$ and $\det T$ do **not**
depend on the partition. The actual displacement in each
orbit is $g_0(y+u)$.

All dependence radii here are at most $C_b(1+J)$.
The row and column sums of $T$ and the map to $y$ are
uniformly bounded. Those of $E$ and the map to $l$ are
bounded by a polynomial in $1+J$ times
$(1-2\tau/M_0)^J$. For the latter take $\eta$ bounding
both those sums and $\sup_e |l_e|/R$. The same estimates
hold for every fixed number of derivatives of the matrices
with enlarged polynomials. Indeed a power of length $j$
has endpoint operator bound $(1-2\tau/M_0)^j$ and
$O((1+j)^4)$ possible endpoints. Mark the differentiated
positions and use the geometric bound on unmarked subwords.
The fixed-order sums over derivative locations introduce
only further powers of the ball size. For $E$ sum the
binomial tails of the exact inverse square root before
bounding the resulting finite matrix. These proofs are
uniform in the flag subset. Also $M_0^{-1}\|\phi\|^2
\le\|u\|^2\le(2\tau)^{-1}\|\phi\|^2$.

## Exact remainder and large-coordinate bound

Extract the always present $\tau\sum s_P$ as an action
and, for the given flags, the further nonnegative action

$$
 \tau\|y\|^2+\sum_{\substack{\gamma\\\mathrm{active}}}Q_\gamma(y,f).
$$

Let $P_\gamma(u)=Q_\gamma(u,0)$. After extracting Gaussian
probability, the remaining gauge factors have exponents

$$
 \begin{array}{ll}
 -\mathcal R_\gamma(y+u,B)+Q_\gamma(y+u,f)
                                      &(\gamma\ \mathrm{active}),\\
 -\mathcal R_\gamma(y+u,B)+P_\gamma(u)
                                      &(\gamma\ \mathrm{inactive}),\\
 -(l_e,u_e) &(\mathrm{free\ link}),\\
 -\tfrac12(\phi_i,E_{ij}\phi_j)&(\mathrm{ordered\ pair}).
 \end{array}
$$

Sum the linear parts using $K_D y+L_D f=l$.
All the pure quadratic parts occur, and
$\tau\|u\|^2+\sum_\gamma P_\gamma(u)
=(\phi,(1+E)\phi)/2$. This verifies the signs of the
two residual factors. In particular there is **no**
linear term from an omitted piece. Away from flags each
further extracted square agrees with its unflagged
version. Omit from the unflagged reference list every
square with a flag in its finite read set. Retain the
corresponding actual nonpositive exponents on the flag
support, omitting an inactive square altogether. No ratio
of two of these exponentials is evaluated on large data.

Here is a bound on an arbitrary selected union of entire
gauge factors. Include their Gaussian variables, padding
by zeros outside that union, and the Haar support at
any large argument. Require unflagged arguments which
are read to obey the unflagged bound (a smooth extension
up to $3R$ suffices). Split the permanent action in half
and use one half on flagged faces. With $n$ the number
of factors, for constants $A_1,C_1$ independent of $J,R$
and sufficiently small $g=\max g_0$,

$$
 \begin{aligned}
 \mathcal E \le
 -\frac{\tau}{2M_0}\|\phi\|^2
 -\frac{\tau}{2}\sum_{\substack{P\in D\\\mathrm{flagged\ faces}}}s_P
 +nC_1\left[g(1+A_1 R)^3+\eta^2R^2\right].
 \end{aligned}
$$

Here the left side includes the negative Gaussian exponent.
For an inactive piece discard $-\mathcal R_\gamma\le0$.
For an active piece with $\|u\|_{\rm loc}\le A_1 R$
use the Taylor bound and allow also $+P_\gamma(u)$.
Otherwise use positivity, leaving at most

$$
 P_\gamma(u)+C_2(R^2+R\|u\|_{\rm loc}).
$$

The constant follows from the bounded rows for $y$ and the
local form. With $I$ the maximum overlap of these local
$u$ neighborhoods take $A_1\ge 1+16 I C_2/\tau$.
The additional terms then total at most $\tau\|u\|^2/8$.
Linear residuals cost at most $\tau\|u\|^2/8+
2n\eta^2R^2/\tau$. The selected $P_\gamma$ cost no more
than their full sum, by positivity on independent entries.
The two possible quadratic errors cost at most
$\eta\|\phi\|^2$, so take $\eta M_0\le\tau/4$.
This proves the estimate. Padding does not change any
selected factor, and no estimate on the unobserved
variables is needed. The unflagged cutoffs and large
Haar supports used here are supplied in the
[component expansion](compact.md).
