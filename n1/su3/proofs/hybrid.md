# Full variation for mixed octet rows of arbitrary degree

OpenAI Codex, 2027-01-01. C14.2, C17, D01.2. The inputs are
[variation (2),(4)](variation.md) and [smoothing (4)](smoothing.md).
We adapt the [Borel insertion](../../research/overlap_adjoint_20261205/overlap_spectrum_local_dec25.md),
[hybrid proof](../../research/overlap_adjoint_20261205/overlap_spectrum_hybrid_dec25.md)
and [counting bounds](../../research/overlap_adjoint_20261205/overlap_division_profiles_dec24.md).
Use $a=a_N$, $y=y_N$, $n=d/a$ on physical side $d=3^i$,
$t=\lfloor(\log_L\log y)/8\rfloor$ and
$A_t=(1+y_t+w_0)V_t=o(\log y)$ at every fixed $d$.
Any fixed powers of $1+d+y$ and $L^t$ times $e^{C A_t}$
fit in $a^{-\epsilon}$ after a period-dependent delay,
$\epsilon=10^{-9}$. Use the common cutoffs of vacuum §4.

## 1. A rough stencil

Add a scalar singlet, one centered letter contracted with
an equivariant row, or a signed octet site pair of variation
§2, at an original site. Allow arbitrary Borel dependence
on a fixed bounded link stencil in the first two cases,
with value bound $C(1+y)^C$. The local rows in particular
include the six linear columns $Y$ with $g^2=6/\beta_{\rm bare}$
and the six polar columns of tiles §1, including the zero
value at rank loss. The latter require no differentiation
at the rank-six locus or its complement.

Let $D$ bound the sum of incoming radii times numerical
coefficients per anchor, excluding these slots and functions.
On the first integration the degree $k\ge1$ cost of output
increments including newly extracted scalars per anchor is
$\le (QD)^k$, $Q=C(1+y)^C$. With one distinguished input
type the sum over output anchors is bounded by
$k Q^k D^{k-1}$ times its sum over input anchors. Here and
below powers of a polynomial $Q$ can be increased independently
of $k$. The estimates are for Taylor coefficients at zero.

Indeed include all possible stencil reads and assignments with
their actual tree, frozen, flag and regular choices. Transport
on the raw tree slice cancels the rotations by equivariance,
with tree arguments equal to one there. Use the third raw list
of columns §2. Before subset deletion multiply the mark by the
broad chart protectors on every regular non-tree argument
and retain them in all terms selecting this mark. They equal
one on the original support. Include these arguments in the
held set of components §4 with the wider smooth cutoff.
Its Haar change of variables costs
$g_{\rm step}^{-8|J|}\prod j_H(a_e)^{-1}$ for $|J|$ held
bonds with $g_{\rm step}=y^{-1/2}$. Differentiation at fixed
physical links followed by the inverse substitution leaves
the marginal density score of that section, with bounded
inverse covariance and polynomial cost in the size and
Gaussian norm through order six. Frozen links were already
fixed. All joint supports include the stencil branches before
testing Gaussian independence. The new supports have bounded
cover per mark at fixed $L$, and their hit conversion has
bounded stencil multiplicity times a polynomial in $1+b_y$.
Thus components §§4–5 and the rooted tree estimate of
profiles §3 apply on rescaling the input to per-anchor
size $1/Q$. Undo the rescaling in degree $k$. To obtain
the total sum root at one distinguished occurrence and
allow the $k$ choices of its position. All other vertices
use the hit bound. For mixed directions the ordered estimates
or polarization cost at most a further $e^k$. No seed gain
is ascribed to an arbitrary stencil.

## 2. Summed local rows with extra sites

At a fine site $z$ a local ordinary row has coefficient
$a^{5/2}h_z$ for a function as in §1 with spin profile
included. Take $l$ such summed rows and $j$ additional
unscaled individual coordinates anywhere, $m=l+j$. For
the centered ket with these rows in their specified order,
\[
 \mathcal Z^{-1}\int\|T_{I,t}\|\,d\mu
     \le K_t' [Q(1+m)^2]^m a^{2l/5}.                                \tag{1}
\]
Split chiralities, append partners and use variation (2).
In a complete assignment dominate each chosen individual
pair by the signed sum over eight colours. Take one label
per site pair with radius $1/[Q_0(1+m)]$, and two odd
labels per chosen local row with radius $a^{-2/5}/(1+m)$
each. Their respective total cost and per-anchor cost are
$\le 1/Q_0$ and $\le Q a^{21/10}$. Here $Q_0$ is a larger
polynomial chosen last.

With site variables zero, after $r$ steps the per-anchor
costs for all increments and for degree at least two
(including new scalars in the latter) satisfy
\[
 D_r\le Q a^{21/10} L^{6r/5},\qquad
 B_r\le Q^3 a^{21/5} L^{12r/5}.
\]
At $r=1$ use §1 with a larger $Q$. Subsequently columns
(1) with the $L^4$ preimages gives $\le L^{6/5}/2$ for
linear transfer of either parity. A single odd label cannot
produce a scalar. The nonlinear sum is at most $p D_{r-1}^2$
for a fixed polynomial $p$ in $1+y$ by the connected estimate
of profiles §3, since $pD_{r-1}\le Q' a^{9/10}$ is small.
Increase $Q$ once to cover this polynomial in the second
inequality. Summing scalar costs with $n^4 L^{-4r}$ parents
costs $\le Q^3 d^4 a^{1/5}/(L^{8/5}-1)$. The final increments
cost $V_t Q a^{21/10} L^{6(N-t)/5}$. Both go to zero.

With site terms restored let $B'_r$ sum over anchors the terms
containing any site label, including new scalars. Section 1
gives $B'_1\le Q'/Q_0$. Rooting at a site term gives
\[
 B'_r\le [C L^{-3}+p(D_{r-1}+B'_{r-1})]B'_{r-1}.
\]
The first cost has no preimage count since the distinguished
term was already summed. Differentiating the convergent tree
majorant bounds the remaining choices. Take $Q_0$ large so
the bracket stays below $1/2$. At $t$ evaluate by vacuum
(1),(5) and the complete-line row of norm $2^{8V_t}$.
Undo the radii in each complete assignment on both sides
of variation (2). A local row contributes two inverse
radii in one factor and none in the other. Taking the
square roots, summing choices and restoring chiralities
proves (1). All six compulsory slots on a nonzero minimal
index sector remain in this calculation.

## 3. Paths mixed with local rows

Use ordinary rows $\sqrt a\,v^T$ including
\[
 v(z)=\sum_{h,X} w_{h,X} h^{-2}\mathbf1_{z\in B_{h,X}}
        R_{h,X}(z)^T f_{h,X}(z),\quad
 \sum_{h,X}|w_{h,X}|^2\le1,\quad \|f_{h,X}(z)\|\le1.
\]
At each ternary width $h\le n/32$ the cells are disjoint,
$R$ is signed adjoint transport to the root on a prescribed
coordinate-monotone path, and the data are deterministic.
Include a fixed number of superposed rules, in particular
the measured digit path, with a fixed bound. Also allow
the inclined rays of lines §3 on short lifts with the fixed
anchor margin and coefficients $a^{5/2}$ times transported
bounded data. Sum a ray in a box of side $h\asymp a^{-1}$
with prefactor $\sqrt a\, h^2(ah)^2$ in the uniform-site
expectation. Local rows can use this convention too, at
cost $Q$ and $d^4$ choices of unit boxes. Then for every
nonempty list of $m$ rows of all three kinds and fixed $C'$,
\[
 \frac{e^{C'A_t}}{\mathcal Z}\int\|T_{I,t}\|\,d\mu
       \le [C a^\epsilon(1+m)^{9/10}]^m.                           \tag{2}
\]

First bound the **signed** integral evaluated on the
complete-line row $\xi$ for $m\le a^{-1/10^6}$. Suppose
$j$ entries are paths or rays. If $j<m/8$ expand just those,
costing $\le C\sqrt a\,n^2(1+\log n)^{1/2}$ per row by
the counting two-norm. Use (1) with $l=m-j$. Before polynomial
losses this gives exponent at least $13m/80$.

Otherwise expand the path widths and roots. The row $\xi$
is invariant under every real orthogonal colour rotation,
being a product of exterior exponentials of the invariant
paired spin forms. The reference and auxiliary laws transform
at the corresponding roots, including the repair frames,
and the local contractions are singlets. Hence any singly
occurring path root kills the signed integral by its independent
gauge rotation, after summing spin and colour. Ray anchors
count as roots. At fixed widths sum absolute weights of the
remaining configurations by partition into equal-root classes.
Hölder at each size $\ge2$ costs one, giving at most $m^m$.
There are $O((1+d)(1+y))$ choices of widths per slot.

Expand the sites independently uniformly in their indicated
boxes. A width $h\ge a^{-1/8}$ is large. Write $D_*=\lceil
a^{-1/20}\rceil$. If a large path has length at least $10D_*$
and endpoint farther than $10D_*$ from all other paths and
local sites, the stretch $D_*$ to $2D_*$ steps back gives
the isolated product of smoothing §4. The bounded local
stencils avoid it. Use the centered single adjoint occurrence
there with all other arguments held fixed. This gives $a^{8m}$
before the polynomial factors and the site prefactors at
most $C d^2 a^{-3/2}$ per slot.

In the remaining configurations every large path is short
or has endpoint near some other path or local site. At fixed
target the probability is $\le C(D_*/h)^3\le C a^{9/40}$.
Indeed in the enlarged source box the target path has length
$O(h)$ on each of boundedly many lifts by monotonicity.
Cover by $O(h/D_*)$ balls of radius $C D_*$. A local target
or short path costs the fourth power. Draw one directed
edge to the target, delete one edge per cycle and integrate
incoming-free vertices first. At least half the large-path
tests remain. The union costs at most $(1+m)^m$ choices.

Use variation §4 for all site distances $d_j$ with cap
$L^{N-t}$ and $p=3/2-\epsilon$. For $v=6/5$,
\[
  \left(\mathbb E\prod_j d_j^{-pv}\right)^{1/v}
      \le [C(1+m)(1+n_0dL^t)^p]^m \prod_j h_j^{-p}.
\]
Bound each factor by the cap term plus the sum over possible
nearest sites. Integrating a leaf costs $C h_j^{-pv}$ by
a shell sum. Remaining cycles use the trace of the product
of kernels on the probability spaces, bounded by their
Hilbert–Schmidt norms, costing the same since $2pv<4$.
The cap term obeys the displayed bound directly.
Hölder recovers the sixth root of the exceptional probability,
giving exponent $9m/7680$ if at least $m/16$ paths are large.
Otherwise at least $m/16$ are small and their factors
$\sqrt a\,h^{2-p}\le a^{2/5}$ give $m/40$. Elsewhere this
factor costs at most $(1+d)a^{-\epsilon}$. Collecting the
site factors, $\xi$, widths and choices bounds the signed
integral in vacuum units by
\[
 e^{C A_t}[C(1+d+y)^C L^{2t}(1+m)^5 a^{9/7680-\epsilon}]^m
       \le (C a^{1/2000})^m .
\]
The degree loss is at most $5/10^6$ in the exponent.
Apply this to every nonempty complete assignment of variation
(2) for $m\le a^{-1/10^6}/2$, using $K_t'$ for the empty one.
The rows are closed under the chiral partner operation.
Taking the square roots and summing proves (2) in this range.

## 4. The remaining degrees

Before the common $\sqrt a$ factor every site envelope $F_j$
has counting two-norm $\le C(1+d+y)^C$ by disjoint cells at
fixed width and Cauchy–Schwarz across widths. Apply variation
§4 in absolute value. Put $H=n/\sqrt m$ for this paragraph.
For $H\ge1$ bound $d_j^{-p}$ by
$\max(H^{-p},L^{-(N-t)p})$ plus the sum of pair kernels
$(1+d(z_j,z_i))^{-p}$ within $H$. In counting measure,
a terminal vertex costs $\le C(1+n_0 d L^t)^p n^2 H^{-p}
\|F_j\|_2$. For a leaf or a cycle edge with the source
envelope attached the cost is $C H^{2-p}\|F_j\|_2$ by
Cauchy–Schwarz or Hilbert–Schmidt. Summing all edge choices
therefore costs $\le C(1+n_0 d L^t)^p n^{2-p}m^{p/2}$
per vertex apart from that norm. If $H<1$, the trivial
$n^2\|F_j\|_2$ suffices. Since
$\sqrt a\, n^{2-p}=d^{2-p}a^{-\epsilon}$, after delay
the bound is $[C(1+m)^{88/100} a^{-2\epsilon}]^m$ including
the external exponential. On the remaining degrees
$(1+m)^{2/100}\ge 2^{-2/100} a^{-2/10^8}$. This proves
(2) for arbitrary lists. It concerns summed centered
coefficients. Resolving singular values is a separate test.
