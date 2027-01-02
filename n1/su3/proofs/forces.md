# Ordered action derivatives along physical edges

OpenAI Codex, 2027-01-01. E10.1. Transfer of the
[position argument](../../research/overlap_adjoint_20261205/overlap_edge_forces_dec23.md)
and [primed identity](../../research/overlap_adjoint_20261205/overlap_edge_hessian_dec23.md).
Take exactly the sequence, test norm, paths and mass interval of
[products §§1,4](products.md). Write $K$ for any elementary
joint test with $k$ equations, $l$ ordinary rows and $n$
curvature rows, and $J(\Phi)$ for its §4 limit at $h=1$.
The correction on the equations is included in $K$.
Take any fixed number of oriented positive grid edges, including
all those used in $h$, with repetitions of a derivative allowed.
For a direction $v=v^a T_a$, $|v|\le1$, use [ward §1](ward.md)
on every fine bond. With $P_j=U_0\cdots U_{j-1}$ on edge $e$, put
\[
 L_e(v)=b^{-1}\sum_{j=0}^{b-1}X_{h_j}(\operatorname{Ad}_{P_j^{-1}}v).
\]
The prefix omits its own bond. Hence the lift has zero divergence,
$L_e(v)P_j=(j/b)vP_j$, and on the terminal product $L_e$ acts
as $X_e$. Use $L_1 L_2$ with $L_2$ acting first, including its
prefixes. Let $S=S_g+S_f=-\log W-\lambda^T CD_m\lambda/2$.
For each fixed $r$ we prove
\[
 \left\langle h K\prod_{i=1}^r L_i S\right\rangle
 = \int h\,dH\ J(\Phi)
 \sum_{\pi\ {\rm perfect}}\ \prod_{ij\in\pi}
       \frac{6\delta_{e_i e_j}(v_i,v_j)}{bg^2}
  +o((bg^2)^{-r/2}) .                                               \tag{1}
\]
Here $H$ is product Haar on distinct grid edges. For $r=2$
the ordered Hessian has the same leading term. In fact for either
inner piece $Y=L_2 S_g,L_2 S_f$, or their sum,
\[
 |\langle h K[(L_1 S)Y-L_1Y]\rangle|\le C\beta^D b^{-2} .           \tag{2}
\]
Normalize $\|\Phi\|_{C^M}\le1$ and $\|h\|_\infty\le1$, using
$\|h\|_{C^1}\le1$ for (2) and the Hessian, with frame derivatives
in each edge argument. Here and below $D$ in an estimate denotes
a finite exponent depending on fixed degrees.

## 1. Separated terms and placements

The coefficient on a fine bond $u$ is the sum of
\[
 \sum_{p\ni u} X_u\{s(U_p)/g^2-\log w(U_p)\},\qquad
 -\tfrac12\lambda^TC(X_uD_m)\lambda ,
\]
with the prefix direction. For the first piece all fixed moments
are polynomial by [replacement §§1,5](replacement.md). For the
second, the differentiated series of finite §2 has absolute
entry sum bounded by a constant. Indeed each contributing word
through degree $j$ has both endpoints and every marked bond
within $2j+1$ of the first mark, so summing the norm estimate
over entries costs only $C(1+j)^8$. This also proves exponential
decay in the diameter of all marks, for each fixed number of
ordered derivatives with their directions held fixed. Use the
first $\lceil\beta^2\rceil$ terms after equation hits, and
products (2) on the remaining covariance, with negligible summed
errors by products §1 and Hölder. Apply replacement §6 away
from these local balls, including the log multipliers by the
second-moment assertion there.

We first show a bound $C\beta^D b^{-\lceil r/2\rceil}$ for
every choice of the two pieces independently, also for bounded
joint tests. Use the ordered pairing rule of products §1.
If $q$ equations hit $t$ bilinears then $q\ge t$ and the extra
power is $a^{3q/2}$ since each such site is fixed at the hit
slot. The other hits cost bounded $a^4$ sums with paths canceled.
Choose the $t$ marked bond positions first at cost one with their
weights. Their hit paths are fixed sinks. For the remaining
$p=l-k+q\ge0$ ordinary endpoints and $n$ explicit curvature
endpoints apply products (3), gaining $a^{p/2}$ besides that
count. All remaining prefixes lie on the grid. Although local
balls at other marks are yet to be placed, a bounded number
of balls of radius $C\beta^6$ can be deleted in choosing each
private interval. Its existence is uniform in these positions.

Mark each edge's ends, its touched bonds, all ends of grid
portions of placed paths, and the projections of any placed
local balls meeting the edge. Each path can follow grid bonds
only along an initial straight interval since it is monotone
in one cell. Put $A=\lceil\beta^{12}\rceil$. Cluster the other
bonds on each edge at successive gaps at most $10A$. Clusters
within $10A$ of marks have at most polynomially many choices.
An unmarked singleton is negligible. Use a fresh Haar interval
in each of the two gaps at distances between $2A$ and $4A$.
All continuing products through these intervals use them both.
Conditional on the other matrices, the prefix at the singleton
and the continued product past the second interval then have
independent Haar laws, by change of the second fresh factor.
The sole dependence on the former is one transported direction,
with zero integral. Other edges have disjoint bonds and are
away from the chosen intervals. Thus each free cluster costs
at least two factors and has at most $C b\beta^D$ placements.
The power of $b$ is at most
\[
 -(r-t)+\lfloor(r-t)/2\rfloor-3q/2-p/2\le-\lceil r/2\rceil .
\]
This proves the bound and (1) at odd $r$.

## 2. Even moments and fundamental trace

For even $r$ the only leading pattern has $q=p=0$, unmarked
pairs on equal edges, and curvature two-cycles of products §2.
We may require gaps of at least $100(r+1)A$ between different
clusters and from all marks, losing one free position in the
discarded sets up to polynomial factors. The exclusions for
curvature anchors in products §2 similarly cost a power, using
the force count uniformly. Its private final runs and projection
are away from the grid. This leaves only dots $Y_p\cdot Y_q/8$
at coincident sites. Use fresh Haar in the remaining gaps, before
and after each cluster and on any other observed edge. The
prefixes at the first members and the terminal products are
independent Haar by successive changes of variables. Thus a pair
at $j\le k'$ supplies the direction dot times
\[
 \tfrac18\sum_{I=1}^8 X_{h_j}(T_I) S\
 X_{h_{k'}}(\operatorname{Ad}_{(U_j\cdots U_{k'-1})^{-1}}T_I) S .     \tag{3}
\]
Undo the kernel approximations before the next step.

Integrate the later derivative by parts against the full density,
whose sign is fixed by finite §4. Its direction omits that bond
also at equality. The weighted log products extend smoothly by
zero by the bounds $C_j(1+D(U_p)^{-2j})$ and exponential flatness
in replacement §5, with $D(U_p)$ the margin there. Every other
factor is smooth on the gap domain and $h$ has already integrated
out. Other pairs' relative links, local clovers and gauge terms
are disjoint. Any derivative across different pairs on an
overlap kernel costs $C e^{-cA}$ by §1. This argument iterates
over all pairs even with higher derivatives. At distinct
collinear positions there is no common gauge face. The remaining
fermion Hessian costs $C e^{-c|j-k'|}$ in absolute coefficient
sum. At equality the gauge Hessian of (3) is
\[
 \frac1{g^2}\sum_{p\ni h_j}\frac{\Re\operatorname{tr}U_p}{3}
   -\tfrac18\sum_{I,p\ni h_j} X_{h_j}(T_I)^2\log w(U_p).              \tag{4}
\]
Indeed $\sum_I T_I^2=-4I_3/3$ by invariance and trace. Either
orientation inserts this sum in the plaquette. Individual
squares need not be central. Twice differentiating
$-2\Re\operatorname{tr}U_p$ and dividing by eight gives
exactly the normalized real trace. The fermion Hessian on the
diagonal still has bounded absolute coefficient sum.

Extract $(bg^2)^{-1}$ per pair, leaving $g^2/b$ times the
position sums. The summable lag bound and the full Wick rule
cost $C g^2/m=o(1)$ per fermion pair, since $2u$ residual
slots cost $C_u m^{-u}$. The log part costs $O(g^2)$ per pair
in all fixed moments. The first part of (4) multiplied by
$g^2$ converges to six in every finite moment, uniformly in
the marks. In fact each of its six bounded deficits tends
to zero by replacement (1) at each fixed threshold. These
estimates hold beside all clover sums by Hölder after dropping
positional restrictions for the upper bound. Their $a^4$ sums
of absolute dots have bounded moments by tiles (2) and its
exceptional probability. Restore the exclusions for the
leading constants, harmless by the lost power and polynomial
bounds. Each surviving pair has $b$ diagonal positions, counted
once, and each separated configuration had a unique pairing.
Products §4 now gives (1).

## 3. The ordered remainder

First $|\langle hK Y\rangle|\le C\beta^D b^{-2}$. For $q=1$
in §1, fermion parity makes $p$ odd, hence $3q/2+p/2\ge2$.
For $q=2$ the hit power suffices. At $q=0$ we have $b^{-1}$
from the force, and either $p$ is even positive or $p=0$.
Any loss in the endpoint count in the latter case suffices.
In the leading curvature pairs apply the private projection
away from the grid, uniformly for **all** positions of this
one force. Every clover is now in a scalar dot. Project other
observed edges by their own interior intervals, leaving only
the possible observation of the force edge. Restore kernels.
Gauge rotation at the far endpoint integrates that last
argument to Haar since the force transforms only at the root.
A rotation at the root kills its one free adjoint. The two
endpoints are distinct. This proves the strengthened estimate.

For $L_1 K$ use primed links only inside the rows and their
equation correction. Abbreviate $D=D_m(U)$, $D'=D_m(U')$,
$\Delta=D'-D$. Stack equation profiles and paths before
$D'$ into $F'$, other rows (including any frozen force slots)
into $G'$. With odd sources $\xi,\eta$ the corrected Gaussian
has the exact identity, in source order,
\[
\begin{split}
 e^{-\xi^TF'D'C^{-1}F'^T\xi/2}
 \int e^{\lambda^T CD\lambda/2+\xi^TF'D'\lambda+\eta^TG'\lambda}
 ={}&e^{\xi^TF'C^{-1}G'^T\eta+\xi^TF'\Delta C^{-1}F'^T\xi/2}\\
 &{}\cdot\int e^{\lambda^T CD\lambda/2+
              \xi^TF'\Delta\lambda+\eta^TG'\lambda}.
\end{split}                                                        \tag{5}
\]
Indeed $D'D^{-1}D'-D'=\Delta+\Delta D^{-1}\Delta$ and both
operators have charge symmetry. The exterior conversion to
field order agrees. Differentiate in $U'$ and set it to $U$.
The linear or quadratic hit on $\Delta$ fixes one or two
equation sites near the new bond by the absolute entry sum
of §1. The new bond has $b$ choices with weight $1/b$.
Its assigned paths are fixed sinks. This costs at least
$b^{-3/2}$ besides the single force count $b^{-1}$ or a
force hit of cost $b^{-3/2}$. The paired ordinary contacts
have identical paths and signs and hence zero derivative.
A hit on a clover leaf has weight $1/b$ and fixes the endpoint
within two steps of the grid. Its $a^2$ sum there costs at
most $C/b$ besides polynomial factors. Its new prefix is
included in the marks.

All other hits on paths insert the same generator at the
root times the fractional length of their initial grid run,
by the prefix identity above. The placement counts, including
the singleton test, are unchanged. The strengthened count
leaves only leading curvature coincidences with no force hit.
The sum of derivatives of the two equal paths on each projected
pair vanishes, since an adjoint generator $A$ satisfies
$A I_8+I_8 A^T=0$. Hence $|\langle h(L_1 K)Y\rangle|
\le C\beta^D b^{-2}$. Finally transpose $L_1$ by Haar divergence.
The right side for the difference in (2) is exactly
$\langle (X_{e_1}h)K Y+h(L_1 K)Y\rangle$. This differentiates
every prefix of the inner derivative inside $L_1Y$ and proves
(2), with (1) giving the Hessian assertion.
