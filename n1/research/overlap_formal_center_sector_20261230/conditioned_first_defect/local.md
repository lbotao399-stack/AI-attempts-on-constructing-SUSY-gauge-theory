# Why matching local averages can miss a large first coefficient

Here is a support obstruction to a possible route to (C9). The
pointwise cut deficit cannot be replaced up to bounded error by a sum
of local functions, even with branch-specific predictors and exceptions
of measure zero. Moreover, on equal-mass selections from the two
actual laws, patch marginals away from one small box can agree
**exactly** while the mean deficits differ by a growing amount.
These selections have negligible integrated weight. This leaves the full
mean comparison open.

Use CE = conditional_excess_counts, PI = protected_index_weight
and the A, F aliases of the receipt. Fix the zero flux or any single
nonzero period. Relabel it as $b_{12}$ and take $h=0$, $r=2$,
$t=a\rho^2$ with $Nt=o(1)$, $\log t=-\log N+O(\log\beta)$ and
$\beta\asymp\log N$. Thus this example covers seven labels.
Keep the true four AP signs, the positive clipped law $P_t^T$
of CE/defects (C1) in each of $T=\mathcal I,\mathcal A$, with
$\nu=0,4\chi$ respectively, and either fixed $\chi=\pm1$.
The protected event may exclude all PI/repair (R1) masks with
common size bound $o(\beta)$ and energy tolerance $o(1)$.
Define
$$
 Y(U,x)=\sum_i\min\{x,(1-a_i/t^2)_+\},\qquad
 g_{\mathcal A,1}-g_{\mathcal I,1}
      =\mathbb E_{\mathcal I}Y-\mathbb E_{\mathcal A}Y .
$$
Here the $a_i$ count opposite Weyl squared heights once per
quaternion pair, including accidental zeros.

## The four settings

Take $n$ the first $32\cdot3^j\ge\beta^{1/4}$, $n\mid N$,
$L=N/n$ odd, and $q=1$ for $b_{12}=1$, $q=2$ otherwise.
Let $m=q L^2\asymp N^2/\sqrt\beta$. Tile the first two axes
with the charged degree-$q$ cell of side $n$, using
$$
 U_2(s,u)=e^{-i\sigma_3\pi q s/n^2},\qquad
 U_1(n-1,u)=e^{i\sigma_3\pi q u/n},\qquad
 U_1(s,u)=1\quad(s<n-1).
$$
Here $s,u$ are cell coordinates. The oriented $12$ plaquette is
$e^{-i\sigma_3\pi q/n^2}$ with an additional $(-1)^q$ at
each double wrap. Use these signs for $B$. They are closed and
their period is $qL^2\bmod2$. Pull back by a common binary link
change for any cohomologous $B$ (F/anchors 14–23, 123–153).
Take $U_3=1$ except for a full cut with links $-i\sigma_3$.
Take $U_4=1$ except for two parallel cuts at distance $N/2$
where the factors are $(-i\sigma_3)^b,(-i\sigma_3)^c$,
$b,c\in\{0,1\}$. Other plaquettes are identity.
On charged lines the signed shifts along axes 3 and 4 are
gauge equivalent on spinors to periodic and $(-1)^{1+b+c}$
boundary conditions. The neutral line still sees both AP signs.

On the $b=c$ settings the fourth momentum $p$ has AP values on
all colors. By A/magnetic_flux_multiplicity_review 40–48 the
least singular value in each block is at least $|\sin p|/14$.
Indeed $\gamma_4 W=K+i\sin p$ for the Wilson matrix, with
$K$ Hermitian. The imaginary form of the polar factor has
magnitude at least $|\sin p|/7$ on unit vectors, using
$\|W\|\le7$. This uses no spatial periodicity assumption.
The bound holds for every color also at $b\ne c$, with the
corresponding momenta, allowing zero on some blocks.
The four-dimensional index is zero at $b=c$ by invertibility
and remains zero as either cut is switched continuously in
the same diagonal subgroup, preserving the Wilson gap.

At $b\ne c$ the momenta $p_3=p_4=0$ occur on both charged
lines. Each has $L^2$ magnetic cell characters with AP signs
on the full transverse periods, since after moving the signs
to the outer boundaries the cell translations have $L$-th
power $-1$ in each direction. Each character carries two copies
of the two-spin operator. The index on each two-spin charged
copy has magnitude $q$ for large $n$. This is the argument of
A/magnetic_flux_multiplicity_review 5–34 with the charged
cell degree $q$ fixed. The charged edge phases are exactly
samples of the line with constant curvature $\pm 2\pi i q$
on the unit torus. The cited two-dimensional smooth index
comparison at dimensionless mass $M/n$, fixed $M>0$, gives
the continuum absolute index $q$. The interpolating Wilson
gap up to mass one is at least
$\sqrt{1-60\pi q/n^2}-(1-M/n)>0$, by putting both spectator
shifts equal to identity. Arbitrary unitary cell phases can
then be introduced continuously with unchanged face bound.
Thus there are at least $4m$ complex exact zero modes. This
use of the smooth comparison is at fixed cell degree only.

## The protected copy of each setting

In a box of side $O(n)$ away from both fourth cuts, the third
cut and cell wraps, paste a common unit of second Chern number
of the required sign. Here are details of scale and index.
In an interior ball of radius $c n$ use the local diagonal
potential giving the links above, bounded by $C/n$ with
curvature $O(n^{-2})$ in lattice units. Flatten it on a
smaller ball by a cutoff with derivative $O(1/n)$. Inside
the flat part insert a rescaled fixed smooth degree-one
clutching with flat outer annulus, using either orientation
(A/thermal_charge_one 5–13, PI/islands). Its curvature is
$O(n^{-2})$ as well. Use exact edge transports, with unchanged
frames outside. This changes $O(n^4)=O(\beta)$ links and
all corrected chords remain $O(n^{-2})$.

To check the index without any uniform-in-degree continuum
assumption, regard the represented bundle before surgery
as the adjoint of a charged line plus a trivial complex
line in rank two. The line is pulled back from the magnetic
two-torus, with possible flat phases on the other axes.
Its first Chern square is zero. The local replacement
preserves the determinant and changes the second Chern
number by one in absolute value. In a local splitting use the
replacement only on the traceless potential, fixing the
scalar part. By A/nonabelian_center_index §4 the adjoint
index has magnitude four and the orientation can give either
sign. In detail, for **each** fixed lattice the displayed
smooth transports already have uniformly small curvature
in lattice units, below $1/100$ eventually. Exact further
trisections preserve the sign trace by the copied-shift
comparison there. At arbitrarily fine auxiliary spacing the
fixed-smooth theorem computes the index on this particular
bundle, with the four AP signs contributing no curvature.
This proves the original integer before any cutoff passage.
The same choice of lifts outside the ball and local fundamental
frames inside it preserves the specified $B$.

Take all links in maximum-chord balls of radius $\epsilon=c_0t$
about the eight settings (before and after surgery), including
all site gauge translates. Choose $c_0$ so small that before
the gauge translates each Dirac perturbation from its center is
at most $t/8$, by F/anchors §1. Throughout the balls all
corrected face deficits are $O(1/\beta)$, the Wilson gap
persists and the indices are unchanged. On any $o(\beta)$-link
mask the affected energy is $o(1)$. PI/geometry (G2) excludes
a different-index filling of affected energy $o(1)$. Thus the
protected balls belong to the stated residual throughout.

Changing the box at the centers changes $D$ by a matrix of
rank $O(\beta\log N)$ plus norm $\le t/8$ by PI/determinant
(D3), using the polynomial truncation there with degree
$C\log N$. By singular value interlacing and the ball
perturbation, on either branch and all of its four tubes,
$$
 \begin{array}{ll}
 b=c &: Y(U,x)\le C\beta\log N,\\
 b\ne c &: Y(U,x)\ge(m-C\beta\log N)\min(x,15/16).
 \end{array}                                                        \tag{L1}
$$
Indeed the original gap $1/(7N)$ on the first pair exceeds
$2t$ eventually. On the second pair at least
$4m-O(\beta\log N)$ complex singular values remain at most
$t/4$. For chirality opposite the index, divide the total
complex count by four and subtract $k/2$ with $k=0,2$ by
CE/defects (C1). This retains extra kernels throughout.

## From support to quantitative probability

Let $\mathcal B^T_{bc}$ denote these gauge-saturated tubes.
For either law and each of its four settings,
$$
 \log P_t^T(\mathcal B^T_{bc})=-9V\log N+O(V\log\beta).          \tag{L2}
$$
More precisely, generate $R^T_{bc}$ by independent Haar
noises restricted to the $\epsilon$ link balls, then independent
Haar frames at every site. There exists a common
$p_N=\exp(-9V\log N-O(V\log\beta))$ with
$p_N R^T_{bc}\le P_t^T$ as measures.

To see this, write $v$ for the Haar volume of one ball,
$v\asymp\epsilon^3$. The auxiliary density is at most
$v^{-4V}v^{V-1}$. For a fixed resulting field, each tree
edge ball restricts the next independent frame to a ball
of volume $v$ given its parent, and all non-tree constraints
can be dropped for this upper bound. On the tubes, after
removing $e^{6\beta V}$, the gauge density is at least
$e^{-CV}$ by the face bound and positivity of the convolution
near one. Also $C(t)\ge e^{-CV}$. Before surgery use the
$|\sin p|/14$ bound, including periodic momenta. The
discrete sum of $-\log\max(t,|\sin p|/14)$ is $O(N)$
by the linear bound at distances from $\pi\mathbb Z$
and the factorial estimate, with at most two zero-sine
slots costing $O(\log N)$ each. Each momentum has $O(N^3)$
complex multiplicity. The rank perturbation can lose at
most $O(\beta\log N)$ factors at cost $O(\log N)$ each,
by interlacing. A perturbation of norm $t/4$ loses at most
a fixed factor per slot after clipping. This proves the
lower bound including the hard determinant. The normalizer
for $\mathbf1_T C(t)$ after the same gauge rescaling is at
most one, so the asserted domination follows. The branch
power $t^{-k}$ cancels in this normalization.

Conversely an $\epsilon$ net of site gauges has size at most
$(C\epsilon^{-3})^V$ and enlarging the link balls by a
factor three covers the tubes. Thus their Haar measure is
at most $e^{CV}\epsilon^{9V}$. The rescaled normalizer is
at least $e^{-CV\log\beta}$ by the smooth-anchor proof
of CE/obstruction (X3), applicable since $N^{-2}\ll t\ll N^{-1}$
here. This proves (L2).

## Two failed comparisons

1. On either fixed branch take any finite sum $J(U)$ of
   finite measurable functions, each depending on links
   with endpoint-set diameter less than $N/3$ in periodic
   graph distance. Constants, arbitrary position dependence
   and dependence on the branch are allowed. Couple all four
   $R^T_{bc}$ by using the same right noises and site frames.
   No term sees both fourth cuts, so
   $J_{00}+J_{11}-J_{01}-J_{10}=0$ exactly on every sample.
   By (L1) the analogous mixed difference of $Y(U,1)$ has
   absolute value at least $m$ eventually. Hence
   $|Y(U,1)-J(U)|\ge m/4$ on at least one sample corner.
   Integrating the indicator and using domination shows
   $P_t^T$ mass at least $p_N/4$ of such failures in the
   four tubes. The bound also obstructs a uniform AC
   approximation since evaluation at one costs at most
   the AC norm. No integrability of the proposed predictor
   is required for this probability conclusion.

2. Use the equally mixed $R^{\mathcal I}_{01},R^{\mathcal I}_{10}$
   on the minimal side and $R^{\mathcal A}_{00},R^{\mathcal A}_{11}$
   on the protected side. These selections are realizable by
   thinning each original law with acceptance probability
   $p_N\,dR/dP_t^T$ for its indicated mixture $R$. Equivalently
   condition on acceptance with an independent uniform mark.
   Every patch of diameter less than $N/3$ disjoint from the
   changed box has the **same law** under both selections,
   since it sees at most one fourth cut and its bit has the
   same distribution. Yet (L1) separates the selected means
   at $x=1$ by at least $m/2$ eventually. Even allowing
   different patch laws near the box, a common sum of
   uniformly bounded local tests with one test per site of
   radius $R_0=o(m^{1/4})$ can see at most
   $O((n+R_0)^4)=o(m)$ difference in the two means. Thus
   this route cannot give a bounded-error comparison
   uniformly over such selections. Reversing the roles of
   resonant and gapped settings reverses the discrepancy.

Neither the auxiliary coupling nor the thinnings assert a
factorization of the original laws. The absolute contribution
of the indicated tubes to the actual first coefficients in
AC norm is at most $3V$ times their probability, by monotonicity.
The corresponding change in the second coefficient on deleting
and renormalizing is $O(V^2)$ times that probability by the
product rule and CE/defects (C6). Both are negligible by (L2).
This example tests the specific uniform replacement and selection
methods only. It gives no divergence or matching estimate for
the unrestricted first coefficient.

## A second coefficient test with equal first means

Even exact endpoint agreement of the first selected coefficients
under the same patch restriction need not imply matching of the
second coefficients. Take both charged degrees $q$ and $3q$
with the **same** $n$. They give the same $B$. Continue to write
$m=qL^2$. On gapped settings $Y(U,1)=o(m)$ by (L1). On
resonant settings of degree $j q$, $j=1,3$, in either branch,
$$
        (15/16-o(1))j m\le Y(U,1)\le(1+o(1))j m .              \tag{L3}
$$
The upper bound requires a gap after the specified magnetic
multiplicity at the unsurgered center. For a momentum pair on
axes 3 and 4, either nonzero sine gives a gap at least $1/(7N)$
by the same polar estimate in that axis. If either angle is
$\pi$ then $\Re W\ge1$ because the Wilson deficit of that
axis is two. For each eigenvector of the unitary polar factor
of $W$ its eigenphase thus has positive cosine, giving a half
overlap gap $\ge 1/2$.

In the remaining zero-momentum block the first two-spin singular
value after the $j q$ magnetic zeros is $\ge c/n$ uniformly in
cell phases. To see this use F/anchors 181–216 in dimension two.
A sequence violating the bound would give $j q+1$ orthonormal
two-spin vectors with $n\|D_2u\|\to0$. Spread the two Bloch
phases on the cell links by constant roots with bounded total
angles converging along a subsequence. Use unit-square charts on
the fixed line bundle of degree $\pm j q$. The covariant difference
estimate there applies by setting both spectator shifts equal
to identity and restricting to a two-spin copy, as seen from
A/plaquette_low_mode_count (2)–(3). In particular
$\sum_\mu\|(T_\mu-1)u\|^2\le28\|D_2u\|^2+C/n^2$ for unit vectors.
Thus the scaled vectors $n u$ have bounded physical first
differences after localization by smooth cutoffs in local frames
(each local hop differs from identity by $O(1/n)$). Piecewise
constant interpolation differs from bilinear interpolation by
$O(1/n)$ in $L^2$, since only first differences and convex averages
are used. The bilinear ones have bounded $H^1$ norm by the same
differences, hence strong $L^2$ limits along a subsequence. Frame
changes vary by $O(1/n)$ on each mesh cell, respecting these limits.

On smooth samples $J_nf=n^{-1}f|_{\rm grid}$, Taylor expansion
of the Wilson stencil and its adjoint gives
$2nD_2^\dagger J_nf=-J_n\not\nabla f+o(1)$ in norm for the
limiting phases. Indeed $W$ and $W^\dagger$ start with $-1$
and opposite first derivative terms $\pm\not\nabla/n$, so
$(W^\dagger W-I)J_nf=O_f(n^{-2})$ uniformly in the phases
using their current, bounded values. The gapped inverse square
root costs the same order on this test. Apply the overlap
formula and let the phase angles converge. Duality now puts
all limits in the continuum kernel. The two Pauli squares are
the covariant Laplacian plus and minus $2\pi j q$, by the
Clifford relation and the constant-curvature commutator.
Only one chirality can contribute, and the two-dimensional
index gives dimension $j q$. This contradicts orthonormality.
This proves the required gap. Interlacing and the same tube
perturbation now give (L3) without making any claim on the
exact nullity after surgery.

On each side choose the degree by a fair coin. At each degree,
choose either equally mixed resonant cuts or equally mixed
gapped cuts. In $\mathcal I$ take resonance at degree $q$ only.
In $\mathcal A$ take resonance only at degree $3q$ with a
probability $u$ to be chosen there. All selections are again
thinnings with a common $p_N$ by (L2). Off the box, each
admissible patch still sees the same marginal law since each
individual cut bit is fair given the degree. By (L1) and
(L3), varying $u$ from zero to one takes the protected mean
from $o(m)$ to at least $(45/32-o(1))m$. By linearity choose
$u$ giving exactly the same mean $\mu$ as the minimal side,
$(15/32-o(1))m\le\mu\le(1/2+o(1))m$. Then
$$
 \mathbb E^{\rm sel}_{\mathcal A}Y^2
   -\mathbb E^{\rm sel}_{\mathcal I}Y^2
 \ \ge\ (45/16-1-o(1))m\mu .
$$
Indeed the protected resonant part supplies $\mu-o(m)$ of
the mean and there $Y\ge(45/16-o(1))m$. The minimum-index
side has $Y\le (1+o(1))m$. With equal means the difference
of variances is the same, and the exclusion sums
$\sum_i d_i(1)^2\le Y$ cost only $O(m)$. Consequently the
selected $g_{\mathcal A,2}(1)-g_{\mathcal I,2}(1)$ is
$\ge m^2/3$ eventually. This matches only $g_1(1)$ exactly,
without claiming agreement of its whole AC curve. The negligible-weight
qualification of (L2) is unchanged.

## Gauge-invariant event version at the endpoint

For the endpoint claims one can even use gauge-invariant conditioning
events in the original links, with no extra mark. Let $H$ record all
links outside the box and $F_*=(Y(U,1),\sum_i d_i(1)^2)$. Put
$P=P_t^T$ and $r_T=dR/dP$ for any of the mixtures just described
or below. We show there is a gauge-invariant event $E_T$ such that
$$
 P(E_T)=p_N,\qquad
 \operatorname{law}_{P(\cdot\mid E_T)}(H,F_*)=
 \operatorname{law}_R(H,F_*).                                 \tag{L4}
$$
In particular this preserves all off-box observations jointly
with the two endpoint statistics, enough for both connected
coefficients there. The events can be different on the two
sides and use global information.

Choose three disjoint elementary plaquettes strictly inside
the box and let $W$ be their three corrected traces. Conditional
on $H$, the remaining links have a density with respect to
product Haar under $P$, even with the residual restriction.
The conditional law of $W$ given $(H,F_*)$ has no atoms almost
surely. To check this, fix $H$ and work on the open Wilson gap.
Use one fixed chirality on this event. As a function of the
interior links, $F_*$ is real analytic locally outside a
Haar-null set. Indeed on each connected component the rank of
the squared Weyl matrix minus $t^2 I$ takes its maximum almost
everywhere by the analytic minor test. In a neighborhood of each
such point the multiplicity at the floor is constant. The
projector strictly below the floor is analytic there by a
separating contour, and $F_*$ consists of traces of polynomials
on this projector. On a countable cover by such charts the same
minor test on the derivative gives locally constant rank of
$F_*$ almost everywhere. Here the analytic test uses the fact
that a nonzero analytic function on a connected open chart
has null zero set. Locally at any zero some finite order
directional derivative is nonzero by its Taylor expansion and
analytic continuation. Along that direction on a smaller box
the slices have only isolated zeros, so the assertion follows
by Fubini and a countable cover.

Meanwhile the derivative of $W$ has rank three almost everywhere,
by varying one distinct link on each face away from central
holonomy. Thus on the preceding full-rank charts at least one
trace has a nonzero derivative along the fibers of $F_*$ since
the latter has rank at most two. By the constant rank and
inverse function theorems one can take that trace together
with the independent components of $F_*$ as part of smooth
local coordinates in which $F_*$ depends only on those
components. Restrict to a countable disjoint measurable partition
subordinate to these charts. Disintegration in each chart is
ordinary density integration in the remaining coordinates, so
the indicated trace has atomless conditional law there.
Countable mixtures preserve atomlessness. This argument at
fixed $H$ gives the joint conditional assertion by disintegration.

Encode the three traces injectively in one real number by
interleaving canonical binary digits after rescaling them
into $[0,1)$. Its conditional cumulative rank under $P$ is
uniform given $(H,F_*)$. Call this rank $u$ and set
$s=\mathbb E_P[r_T\mid H,F_*]$. Both the conditional distribution
used for $u$ and $s$ can be chosen invariant in the exterior
data under site rotations by Haar averaging their versions.
Indeed $P,R$ are invariant, $W,F_*$ are invariant, and $H$
transforms equivariantly. For the distribution, average the
conditional probability kernels, which gives a version by
Fubini. Now $E_T=\{u<p_Ns\}$ satisfies (L4) since $0\le p_Ns\le1$
and the conditional acceptance probability is $p_Ns$.
If support in the indicated tubes is desired, split first by
their union indicator as additional observed data. The chart
argument still applies to the restricted densities, and the
acceptance probability outside the union then vanishes. This
constructs exceptional conditioning events only.

## An obstruction even for joint local tests

The same mechanism can hide the discrepancy from many
simultaneous readings, even at distant locations. Put a
separate twist bit on each of $K=N-O(n)$ parallel fourth
cuts, omitting the layers meeting the surgery box and a
one-layer buffer. Leave all other choices unchanged.
The total parity replaces $b+c\bmod 2$ in the momentum
argument since every factor is diagonal. On some cut
settings the fundamental holonomy differs by a center sign.
This has no effect on the adjoint spectrum, and the law still
uses the actual fundamental links. The curvature, index,
rank comparison and all bounds in (L1)–(L2) hold with the
same constants. Indeed each represented center field before
surgery still uses only a flat longitudinal phase in each
charged color. The common surgery never touches these cuts.

Average the bits uniformly at prescribed parity. Each proper
subset of the bits has uniform marginal law independent of
parity by flipping an omitted bit. Thus in comparison 2,
using odd parity for resonance and even parity otherwise,
one obtains exact matching for the **joint** law on every
set of links off the changed box missing all links of some
one selected cut. For example this applies simultaneously
to any $j$ off-box patches of radius $R$ with
$j(2R+3)<K$, since the fourth coordinates covered by each
patch meet at most $2R+3$ of the cuts. Conditional rank
functions using plaquette neighbors are included after
enlarging each patch to contain their full input. The selected
laws depend on the full link configuration through the acceptance
test. This comparison gives no obstruction
to average bounds for the original unselected probe design.

Likewise on **one** branch each term of an additive predictor
may now depend on any subset of the links missing one
selected cut, with a different omission allowed in each
term. At common noises and site gauges the averages of the
predictor over settings of either parity coincide by the same
bit flip. By (L1) the averages of $Y(U,1)$ differ by at least
$m/2$. At least one corner then has absolute error $\ge m/4$,
giving mass at least $p_N2^{-K}$ of such failures in the
union of tubes. Even the union bound with $2^K$ terms
preserves the leading rate (L2). Thus agreement of all
these proper-subset observations alone can fail at the
level of selected means, even for polynomials of growing
degree in bounded local observations. Neither argument
bounds the error at typical fields.

## Persistence in the remainder of (M3)

The obstruction in fact holds after subtracting the responsive
contribution of [moments](moments.md). On every tube above the
number of links passing even the single response test at
$u=N^{-1/20}$, without checking their geometric weights, is at
most
$$
             C\beta\log N\,u^{-2}=o(m).
$$
In $\mathcal I$ that number is zero eventually. Here are details
that avoid any assumption of a gap in the perturbed soft spectrum.

Undo the site gauge for each realization and write $D_0$ for
the unsurgered center with its cuts. The perturbed full operator
is $D_0+J+H$, with $\operatorname{rank}_{\mathbb C}J\le C\beta\log N$
and $\|H\|\le t/4$ by (L1)'s proof. In $\mathcal I$ take $J=0$.
In the soft input space of [response](response.md) (R1), use
the subspace annihilated by $J$, with orthogonal projection $S_1$.
Its complement there has projection $S_2$ of rank at most
$\operatorname{rank}J$. Then $\|D_0 S_1\|\le 2t$.

On each color use the two longitudinal momenta of $D_0$ as
above and let $P$ retain all modes with
$|\sin p_3|,|\sin p_4|\le N^{-1/2}$. At most $O(N)$ out of
$N^2$ momentum pairs qualify on each color. The projector
retains all transverse coordinates, and each normalized
longitudinal wave has modulus $1/N$ at a given longitudinal
site, even with the cut phases. Hence
$\|\mathbf1_x P\|\le C N^{-1/2}$ at every site. On the
complement the polar sine estimate in either axis gives
a gap $N^{-1/2}/14$. The momentum subspaces reduce $D_0$,
so $\|(1-P)S_1\|\le 28\sqrt N\,t$. Consequently
$\sup_x\|\mathbf1_x S_1\|\le C N^{-1/2}$.

Use the derivative localization and weights $K_e$ of (M2).
Since $\sum_x K_e(x)^2\le C$, $\|K_e S_1\|\le C N^{-1/2}$
for every $e$. Thus $\sup_{|v|=1}\|B_e(v)\|\le
C(N^{-1/2}+\|K_e S_2\|)$, and
$\sum_e\|K_e S_2\|^2\le\sum_e\operatorname{Tr}(S_2 K_e^2 S_2)
\le C\operatorname{rank}J$. This proves the asserted bound.
Restoring site gauge changes preserves these operator estimates
since the right Lie units rotate orthogonally.

Even a polylogarithmic allocation per responding link as in
(M3) therefore subtracts $o(m)$ in AC norm uniformly here.
The two-cut and many-cut failures of bounded-error local
prediction persist on the remaining deficit. On the selected
laws with the separated endpoint means the difference of
those remainder means still has order at least $m$. This
controls the location of the example within the decomposition.
It leaves open the contribution from typical fields.
