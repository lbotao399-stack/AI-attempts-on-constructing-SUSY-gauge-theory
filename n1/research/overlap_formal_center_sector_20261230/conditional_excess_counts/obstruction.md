# A common exterior where the conditional excess diverges

Use PI = protected_index_weight at
2e90ae4cc365489f5bd511cdacfdc84745e7ccce and its pinned inputs
at main 2132234d97c878a75827fbc268fe8642d228f42d. Keep PI's
four AP seams, equal even sides, one massless adjoint half-overlap,
corrected $SU(2)$ gauge density, $V=N^4$, $r=h+2$ and
$t=\lambda^{r/2}$ with $\lambda=a\rho^2$ at fixed physical side.
Use PI/odds (O1), including its $C(y),P_y,n(y)$.
Take $I=\{|\nu|=2h\}$ and $A=\{\nu=2\chi r\}$ for either fixed
sign. One may also remove from $A$ the eligible unions of
PI/repair with a common $o(\beta)$ size bound and regional
energy tolerance $o(1)$. Use this same set at all heights.

Fix a mask $S$ and a common exterior $H$ of links off $S$.
Subscript $H$ on (O1) means integrating the remaining links in
probability Haar with the original weights, with **both** $I$
and $A$ conditioned on these same exterior data. In particular
$L_H(y)=\log(P_y(A\mid H)/P_y(I\mid H))$ and
$$
 D_H(t)=\int_0^t\left(
 \mathbb E_{P_y}[n(y)-h\mid I,H]-
 \mathbb E_{P_y}[n(y)-r\mid A,H]\right)\frac{dy}{y}.
$$
This is a conditional test. It also makes sense conditioning
on a measurable set of exteriors in place of a single exterior.

## Result

In **every binary class**, for all sufficiently fine cutoffs there
is a translate $S$ of a fixed finite Dirichlet box and an open
set $\mathcal H_N$ of exteriors with positive endpoint integrals
on both sides, such that
$$
 \begin{aligned}
 n(y)&\ge r &&\text{on every admitted completion},\quad
                            C_1/N^2\le y\le c_1/N,\\
 \mathbb E_{P_y}[n(y)-r\mid A,H]&\le C(Ny)^2
                            &&(0<y\le c_1/N),\\
 D_H(t)&\ge (4-r-o(1))\log N &&(H\in\mathcal H_N).                 \tag{X1}
 \end{aligned}
$$
In particular minimal completions with $c_h>0$ have a genuine
positive quartet at most $C_1/N^2$. If
$b_0=\liminf \beta/\log N$ satisfies $48\pi^2 b_0/25>2$, then
$$
              L_H(t)\ge(48\pi^2 b_0/25-2-o(1))\log N .             \tag{X2}
$$
At fitted slope the coefficient here is $94/25$. Both lower
bounds hold also when conditioning on $\mathcal H_N$ as one
event. Its probability satisfies
$$
 \log P_y(\mathcal H_N\mid T)=-9V\log N+O(V\log\beta),\qquad
 T=I,A,\quad C_1/N^2\le y\le c_1/N.                                \tag{X3}
$$
These results disprove a uniform bound on the integrated conditional excess
difference over common exteriors, even allowing null exceptions.
They do not disprove the unconditioned comparison of PI/odds.

## Constructing the exteriors

Use the protected smooth anchor $Q$ of PI/diffuse (F3). It has
exactly $2r$ complex kernel slots and gap at least $c/N$ thereafter.
The positive-slot count through $u$ is at most $CVu^4$.
Use the same fixed-smooth index and compactness inputs as there.
In a gauge frame take the open link ball about $Q$ of maximum
chord $\gamma/N$, with $\gamma>0$ sufficiently small. Include
all site rotations of this ball. Every field $Z$ in the resulting
tube has the same index, exact kernel rank and at least half
the anchor gap. Indeed the Wilson norm perturbation is $O(\gamma/N)$,
and so is that of $D$ by the gapped contour. The first $2r$
slots remain zero by index, and all the others keep at least
half their reference values. In particular
$$
 \|D_Z^+\|_{\rm HS}^2\le C V,\qquad H_r(Z)\ge e^{-CV}
$$
by summing the inverse square and negative log over dyadic bands.
Here $D_Z^+$ denotes the inverse on the kernel complement, zero
on the kernel.

The fixed box can be chosen large enough that a minimal completion
is available near this anchor at any of a positive fraction of the
lattice centers. We detail the direction of the topology change.
Use PI/islands with the **initial** smooth bundle now the protected
one and the target the minimal one with $\nu=2\chi h$. The same
two determinant-compatible bundles there differ by a single
second Chern unit in this orientation. For nonzero periods use
the determinant line of the minimal lift and the twisted rank-two
bundle specified there for the protected lift. At zero periods
use the protected degree-one bundle and the trivial target.
Inserting the reverse-degree clutch in a smooth patch gives
the minimal target bundle by the same unit-section obstruction.
As in PI/islands, flatten the background locally, paste the
cut BPST template and scale the replacement from one down to
$L/N$ for a fixed large integer $L$. At lattice spacing $1/N$
the face chords throughout this path are at most $C/L^2$.
At unit scale use the fixed smooth connection interpolation
to the minimal target. Choose $L$ so all these chords stay
strictly inside a fixed positive collar. One can move the
unit-scale center inside a smaller closed patch to use the same
final interpolation. At scale $L/N$ the new field agrees with
$Q$ off a box of $O(L)$ side, including the fundamental lifts
by the common determinant construction. Enlarge the box by
a fixed margin and take as $S$ all links incident to its
interior vertices. The two signs and other cochain representatives
use the same construction with the indicated orientation and
common link signs.

This gives a minimal-index completion at each candidate center.
Replacing its exterior by any within $\gamma/N$ of the anchor
and changing its interior within a small fixed ball keeps it
in a compact positive collar and in the same index by short
link paths. On this product neighborhood $c_h$ is real analytic
by the Wilson gap and nontrivial by continuation to the minimal
target just constructed. Thus almost every exterior in the
exterior ball has a completion with $c_h>0$ by Fubini and the
analytic zero-set theorem. The condition is open by continuity.
It extends to the gauge saturation up to a Haar null set since
the saturation has a countable subcover by translates of the
open ball. There is no assertion of spectral convergence for
the shrinking template.

For $K_S$ the exponential weight of PI/determinant (D1) and
$\Pi_Z$ the kernel projection, require a witness $Z$ in the tube
with exterior $H$ and
$$
 \|K_S\Pi_Z\|_{\rm HS}^2<C/V,\qquad
 \|D_Z^+ K_S\|_{\rm HS}^2<C .                                      \tag{X4}
$$
Every tube field has a positive fraction of the candidate centers
satisfying both for sufficiently large fixed $C$. This follows
by summing over the centers using $\sum_S K_S^2\le C'|S|\,1$, the fixed kernel rank
and the inverse bound above, then applying Markov. Consequently some
one center has the two properties on a fixed positive fraction of
the tube in product Haar. Fix that $S$ and take the projection
of the good open subset onto exteriors. Intersect with the open
condition of a positive minimal completion, losing only a null
set. This defines $\mathcal H_N$. All subsequent estimates are
uniform in the witness, so no measurable choice is needed.

## A weighted comparison inside this one box

Fix $H\in\mathcal H_N$ and a witness $Z$. For every admitted
completion $Y$, (D3) of PI/determinant gives
$D_Y-D_Z=K_S B K_S$ with $\|B\|\le C$. Thus
$\|D_Y\Pi_Z\|\le C_1/N^2$ by (X4). Min–max proves the first
line of (X1). For the upper estimates let $M=(1-\chi\Gamma)/2$
and restrict $A_Y=M D_Y M=M D_Y^\dagger D_Y M$ to its range.
The spectral pairing in PI/determinant (D5) gives exactly
$$
     C(y;Y)=y^{\chi\nu(Y)/2}
                 \sqrt{\det_{\mathbb C}\max(A_Y,y^2)} .            \tag{X5}
$$
Indeed this compression sees $s_Y-\chi\nu(Y)/2$ complex zero
slots when $\dim\ker D_Y=2s_Y$, and half the complex multiplicity
of each positive nonunit squared height. The maximum in (X5)
is spectral. The formula includes accidental kernels.

Write $y_0=2c_1/N$ below the uniform tube gap. Then $A_Z\ge y_0^2$
and $A_Y\le A_Z+C K_S^2$ on this chirality. Ordered eigenvalue
comparison followed by the positive determinant bound gives
$$
 \sqrt{\det\max(A_Y,y_0^2)}
 \le H_r(Z)\exp\!\left(\tfrac C2\operatorname{Tr}
                                  K_S A_Z^{-1}K_S\right)
 \le C' H_r(Z).                                                     \tag{X6}
$$
The trace is bounded by the second test of (X4). In particular
on $A$ this bounds $C(y_0;Y)/y_0^r$ uniformly.

There is a matching integrated lower bound on $A$ at every
$y\le y_0$. Remove the common exterior factors and $e^\beta$
per affected face from the gauge integral. By PI/repair §§2–3
the integral of the remaining density on all completions is
at most $C\beta^{-3d_S/2}$, using the Dirichlet forest and
successive mixed-face Haar integrations with $u=\beta$.
Here $d_S=(3l+1)(l-1)^3$ for box side $l$. Fix the forest links
at the witness values. The remaining links within
$\beta^{-1/2}$ of their witness values give integrated density
at least $c\beta^{-3d_S/2}$ because their number is fixed, all
affected chords are $O(\beta^{-1/2}+1/N)$ and the convolution
is uniformly positive there. The index is unchanged. These
fields stay in $A$ even after the allowed removals because on every
candidate mask of $o(\beta)$ links the regional deficit is
$O(|S|/\beta+o(\beta)/N^2)=o(1)$, excluding any low-energy
minimal filling there by PI/geometry (G2).

On this small box ball the bound on $B$ above improves to
$O(\beta^{-1/2})$. Indeed parametrize the ball by right Lie
logarithms scaled by one complex variable. Apply (D3) on
the disk of radius $c\sqrt\beta$ in PI/determinant (D7)
and the Schwarz bound to its weighted difference vanishing
at zero. This only uses the sign series on that disk. Hence
$\|A_Z^{-1/2}(A_Y-A_Z)A_Z^{-1/2}\|_1=O(\beta^{-1/2})$
by (X4), with trace norm on the left. By the determinant
identity and (X5), $C(y;Y)\ge c y^r H_r(Z)$ there.
The forest quotient is valid for these gauge-invariant integrals
since interior vertex rotations leave the exterior fixed.

On $A$, if $n=n(y)$ then
$C(y;Y)\le(y/y_0)^n C(y_0;Y)$. For $y/y_0\le1/2$,
$(n-r)(y/y_0)^{n-r}\le C(y/y_0)^2$ since $n-r$ is even
and nonnegative below unit height. Applying the common upper
and lower integrals proves the second bound in (X1) on that
interval. Now $tN\longrightarrow0$.
The integrated protected excess through $t$ costs at most
$C(Nt)^2$. The minimal excess is nonnegative everywhere and
at least two from $C_1/N^2$ to $t$. Thus
$$
     D_H(t)\ge 2\log(t N^2/C_1)-C(Nt)^2 .
$$
This proves (X1) since $\log t=-(r/2+o(1))\log N$.
The two conditional endpoint integrals are strictly positive,
so PI/odds (O1) applies with these same restrictions.

On $I$ put $q=(r-\chi\nu(Y)/2)/2\in\{1,2\}$. Comparing
$t$ to $y_0$ in (X5)–(X6) and using $n(t)\ge r$ gives
$C(t;Y)\le C t^r N^{2q}H_r(Z)$. By (G2) its affected Wilson
deficit is at least $(48\pi^2/25)q-O(N^{-2})$. Use this
cost directly with the bounded convolution factors and the
trivial Haar volume bound one. Relative to the lower integral
on $A$, this costs at most
$$
   C\beta^{3d_S/2}\sum_{q=1}^2 N^{2q}
          e^{-\beta(48\pi^2/25)q+O(\beta/N^2)} .
$$
This proves (X2). The conditional bounds persist for any
positive-measure family of these exteriors by integration of
the separate numerator and denominator inequalities.

## Size of the event

The full tube has product Haar volume at least
$\exp[-9V\log N-O(V)]$ by using a spanning tree to put its links
at the anchor values by Haar-preserving endpoint rotations,
then restricting the $3V+1$ remaining independent Haar links
to chord balls of radius $\gamma/N$. Projecting a fixed
positive fraction of this volume onto exteriors gives the
same lower rate. Conversely the site gauge group has a
maximum-chord $1/N$ net of cardinality at most $(CN^3)^V$.
For each net element the $4V-|S|$ exterior links are in
prescribed $O(1/N)$ balls, giving the matching upper rate
$\exp[-9V\log N+O(V)]$.

Cancel $e^{6\beta V}$ everywhere. On this exterior set the
unchanged faces have chord $O(1/N)$, so their product of
weights costs at most $O(V+\beta N^2)$ in negative log.
For $A$ use the small witness ball. For $I$ use the fixed
positive interior balls at the reverse clutches, with gauge
frames transformed along with the exteriors. Both choices
cost at most $O(V)$ in negative log including their volumes.
For all these completions $C(y;Y)\ge e^{-CV}$ throughout the
stated interval. Indeed $C(y;Z)\ge y^r H_r(Z)$ and the log
difference is bounded by $C|S|/y=O(N^2)$ using (D3),
$\|K_S\|_{\rm HS}^2=O(|S|)$ and the trace-norm Lipschitz
bound for clipped log singular values. Upper bounds cost
at most $O(V)$ in log by bounded convolution and $C(y)\le1$.

Finally the unrestricted sector integrals of $C(y)$ on
$T=I,A$ cost at most $O(V\log\beta)$ in negative log.
Use independent balls of radius $\beta^{-1/2}$ at the
corresponding fixed smooth anchors, preserving the index
and on the protected side avoiding all specified removals
by (G2). The collar and Wilson costs are $O(V)$ in negative
log and the Haar cost $O(V\log\beta)$. Only $O(1+V/\beta^2)$
complex slots of the anchor lie within twice the operator
perturbation bound $C/\sqrt\beta$ by the fixed-smooth counts.
They cost at most $O((1+V/\beta^2)\log N)$ in negative log
from the floor. Other slots retain at least half their
reference value, with total log loss $O(V)$. This proves
(X3). In particular this obstruction to a fiberwise estimate
does not supply a divergence after integration over all
exteriors.

## A failure of connected-coefficient control with bounded counts

On the same exteriors the **number** of lines under the floor
$t$ is uniformly bounded for both sectors. In fact
$A_Y\ge A_Z-C K_S^2$ in the fixed chirality of (X5). On the
spectral subspace of $A_Y$ through $t^2\le y_0^2/4$,
$C K_S^2\ge 3 A_Z/4$ in form sense. Apply $A_Z^{1/2}$ to
this subspace and compare with the trace of
$A_Z^{-1/2}K_S^2 A_Z^{-1/2}$, bounded by (X4). Its dimension
is therefore bounded. Since this dimension equals
$n(t)-\chi\nu(Y)/2$ by (X5)'s multiplicities, the same bound
up to an additive constant works for $n(t)$. All fixed count
moments are bounded even though (X1) holds.

In [defects](defects.md) (C2), condition the minimal law
additionally on one of these exteriors or their union. Then
$F_I(z,1)$ has degree bounded by a fixed $b$, constant term
one and
$$
             0<F_I(1,1)\le C_1^2/(N^4 t^2)\longrightarrow0 .
$$
Indeed at least one quaternion line on the side opposite the
minimal index has squared height at most $C_1^2/N^4$ by (X1).
The remaining factors are in $[0,1]$. Factoring the polynomial
as $\prod_\zeta(1-z/\zeta)$ gives a root approaching one since
some $|1-1/\zeta|$ is at most $F_I(1,1)^{1/b}$.

Consequently even the scalar version of (C7) at $x=1$
fails on these conditional laws for all sufficiently fine
cutoffs. Otherwise the polynomial $P$ of the proof of (C8)
has $B\le J_R\log R/5$ since $R|g_1|\le bR=o(J_R)$.
For $|z|\le2$ the Taylor agreement through $J_R>b$ gives
$$
   |F_I(z,1)e^{-P(z)}-1|
             \le (2/R)^{J_R+1}\exp(2B)=o(1)
                  \qquad(4\le R\le\beta^4).
$$
Here $F_I$ has no higher tail. This excludes the root just
found. The proof uses bounded degree on these exteriors and
does not invoke the unconditional pressure estimates on a
restricted exterior. The conclusion does not transfer to
(C7) on the full minimal gauge law by averaging.

## The full sweep can discard these particular histories

Despite (X1), the bad histories just constructed have negligible
effect on **both** integrated readings. This step uses (C4)
for the global events, never for one exceptional exterior.
It also explains why integrating over infinitely many smaller
thresholds creates no loophole in this example.

For any fixed measurable $E$ and a global event $T=I,A$
let $Q_T$ be the unnormalized divided integral of (C1).
Put $p(y)=Q_{T\cap E}(y)/Q_T(y)$ and
$\delta_T=P^T_t(E)Q_T(t)/Q_T(0)$. Each of the two integrals
is nondecreasing from its zero endpoint to $t$, and
$\sup p\le\delta_T$. The variation of their quotient on
$[0,t]$ is bounded by
$$
 \operatorname{Var}(p)
 \le \frac{Q_{T\cap E}(t)}{Q_T(0)}
        +Q_{T\cap E}(t)\left(\frac1{Q_T(0)}-\frac1{Q_T(t)}\right)
 \le 2\delta_T .
$$
Here variation means total variation of a function of height.
For $\delta_T<1$, the complementary zero endpoint is positive.
The log derivative of $1-p$ is the difference of the conditional
excess means for $T\setminus E$ and $T$. Consequently
$$
 \int_0^t |m_T(y)-m_{T\setminus E}(y)|\,\frac{dy}{y}
                 \le\frac{2\delta_T}{1-\delta_T}.                  \tag{X7}
$$
No lower bound on $Q_{T\cap E}(0)$ or equality of histories
at different heights is needed. In particular (X3) at $t$,
with (C4), permits deleting $\mathcal H_N$ in the calculation
of both $D$ and $D_+$ at absolute cost
$\le\exp[-9V\log N+O(V\log\beta)]$. This still holds for a
union over all translated boxes with the same upper bound
because the count of translates is $V$. The deleted histories
are precisely the small exterior events of (X3). There is no
corresponding estimate for the full tube in PI/diffuse or for
all histories admitting unusually small singular values.
