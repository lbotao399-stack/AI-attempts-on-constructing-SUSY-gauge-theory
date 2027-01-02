# Gluino products, currents and differentiated slots

## The simultaneous extension

Use [the elementary domain and joint ball](endpoints.md).
At one position insert the ordered invariant tensor

$$
 a^{4-3q/2-2s}\,
 T(\lambda,\ldots,\lambda;Y_p^{[s]}),\qquad
 1\le q\le4d,\qquad s=0,1 .
$$

The tensor can use all invariant contractions including those
mixing factors, with arbitrary external spin slots. The current
uses $q=s=1$ and the sum of $\gamma_r\gamma_s\gamma_\mu$ on
increasing planes, hence $a^{1/2}S_\mu/g_0$ per block.
For differentiated vertices without curvature allow every ordered
stencil in $T_\mu-1,1-T_\mu^*$ on each slot. If slot orders are
$r_i$ and their sum at the vertex is $h$, multiply by $a^{-h}$.
At separated stencil sites the slot count is only restricted by
the Grassmann algebra there. Expand the actual shifts in order
with their signs, including every distinct loop at equal displacement.

First consider field pairings. Label the nonequation slots including
ordinary spectators. For each partial matching $L$ on those slots
insert [the polynomial covariance](endpoints.md) in the indicated
order, including the two short stencil matrices. Move each selected
pair to the front preserving its internal order and the order of
the unpaired list, using the exterior permutation sign. Keep all
remaining fields and the full equation correction in the original
integral. On the joint test use the operator

$$
 C_L=\sum_{\substack{F\subseteq L\\\mathrm{submatchings}}}
                        (-1)^{|L|-|F|}R_F .
$$

Define $R_F$ on the graph of the indicated edges and independent
position vertices. A loop sets it to zero. Otherwise for each
nontrivial component with $t$ vertices, $e$ edges, $z$ local product
vertices and their complete stencil orders use the degree

$$
 j=3e+2z+\sum_{\substack{i\\\mathrm{component\ vertices}}}h_i
                -4(t-1).
$$

For $j<0$ use identity. Otherwise take identity minus the Taylor
polynomial through total degree $j$ in displacements from the
arithmetic centroid. Explicitly evaluate the test at the original
arguments minus the sum of its derivatives of orders zero through
$j$, each divided by its factorial, at $u=0$ on the line
$X_i(u)=\bar X+u(X_i-\bar X)$ in this component only.
Take the product over disjoint components. The empty graph uses
identity. Never change a gauge argument in this test operation.

After equation hits each selected or residual pair has the same
kernel in estimates up to the negligible error of endpoints.md.
For a final field matching $G$ the signs are equal since contracted
pairs pass each other evenly. Every subset occurs exactly once,
so the final multiplier is
$\sum_{\substack{L\subseteq G\\\mathrm{submatchings}}}C_L=R_G$.
Mixed hits use unused slots only. Derivatives of independent tests
are taken before identifying their arguments. Loops disappear, while
a single elementary ordinary pair uses identity.

For a completely mixed-assigned differentiated vertex let $Y$ now
denote the equation position and $X$ the vertex position in physical
units. A slot of order $r>0$ at lattice displacement $v$ uses the
exact site delta and $-C^{-1}$ with its spin maps. Replace the
test evaluation, retaining the actual color coefficient, by

$$
 \Phi(\ldots,X+av,\ldots)-
 \sum_{\substack{0\le l<r\\\mathrm{Taylor\ orders}}}
              \frac{a^l}{l!}(v\cdot\partial_Y)^l\Phi(\ldots,X,\ldots).
$$

For order zero just evaluate. In the integral insert the **difference**
of this completely contracted vertex and its untreated assignment
for any disjoint set of such vertices. Use the same exterior signs
and the correction for the remaining equations. At the completed
pairing the binomial expansion restores exactly the new evaluations.
There is no such replacement at a partly hit vertex. The original
rule uses the six-run path at each shifted site throughout. A second,
common return rule uses the anchor path and then a coordinate-ordered
shortest offset when all sites are in one cell, retaining the original
rule on crossings. Include this change in the same difference.

To compare overlapping prescriptions retain the list of consumed
slots, coefficients, anchors and tests as labels. Each map $U$
which appends contractions on unused slots is identity plus a
strictly slot-decreasing map. Its inverse is the finite sum of
$(1-U)^j$ through half the original slot count. A change from
$U$ to $U'$ acts by $U'U^{-1}$, so any intermediate sequence
telescopes, even on shared variables. Disjoint vertex sets factor
by the graph rule. All new field edges have range $C(\alpha^5+H)$,
and the mixed changes have range at most $H$ in fine steps apart
from prescribed exterior transports. Every jet or inverse shifts
arguments within these bounds times the fixed order. Consequently
tests separated between groups eventually see just the individual
rules. This constructs one extension, including simultaneous collisions,
without restricting an already singular distribution to another diagonal.

## Estimate of every partial assignment

Let $Q$ count all nonequation gluino slots, $k$ the equations.
For an intervertex field component with $w$ actual decorations, every
equation hit restores $a^{3/2}$ on its partner. Choose one site at
cost $C a^{-4}$ and all relative positions on the local covariance
range at polynomial cost in $\alpha$. The total power is

$$
 a^{4(t-1)-3e-2w-\sum_{\substack{i\\\mathrm{vertices}}}h_i}
       =a^{-j+2(z-w)},\qquad w\le z .
$$

This charges the whole derivative order even at partial hits.
For $j\ge0$ the remainder gains $(C a(\alpha^5+H))^{j+1}$, while
$j<0$ already gains one power of $a$. An elementary ordinary pair
also gains one. All paths on these components can now be held as
fixed paths in the [endpoint count](endpoints.md). Inserted central
smears have bounded moments, as proved there. Thus every term with
remaining slots is $O(a\alpha^D)$ or zero by parity. Temporal seams
and original normalized contractions are retained. Complete
differentiated vertices after division by $a^r$ use the derivatives

$$
            (v\cdot\partial_Y)^r/r!
$$

up to $O(a)$ by Taylor's integral remainder. Their position has
weight $a^4$. Full hits on an undifferentiated tensor rotate all
colors together to the corner, canceling by its invariance and
leaving one transported clover of weight $a^2$ if decorated.
The derivative count for field remainders is bounded by
$3Q+2n+H$ and that for mixed jets by $H$, within the indicated ball.

The limit vanishes unless $k=Q$. In equation-first order sum all
bijections $\pi$ to the gluino slots with sign
$(-1)^{k(k-1)/2}\operatorname{sgn}\pi$ and spin factor $-C^{-1}$
per hit. Identify the independent equation variables with their
partners after the displayed derivatives. Insert the color tensors
below, the curvature contractions of [endpoints.md](endpoints.md)
and the [common terminal law](paths.md). Integrate every remaining
free position in physical Lebesgue measure, applying the central
covariance to its two separate test arguments. Other word orders
carry the corresponding Koszul sign. For example two equations on
$\lambda^TC\lambda/2$ give the spin array
$-C^{-1} C(C^{-1})^T=C^{-1}$ with the equal corner metric, times
the common diagonal integral. This is nonzero in every positive
dimension. All coefficients use the same prescription.

## Two-position tests before the added subtractions

Take the individually Wick-subtracted bilinear
$O(f)=\tfrac12\sum_{\substack{x\\\mathrm{sites}}}
 a f(ax)\lambda_x^T C\,\mathrm{chir}\,\lambda_x$ for real nonnegative
smooth compact $f$. Write $B=D_m^{-1}$. The two cross pairings,
with signs minus for $13,24$ and plus for $14,23$, and skew vertex
exchange, give

$$
 -\tfrac12\operatorname{tr}(\mathrm{chir}\,B_{xy}
                    \mathrm{chir}\,B_{yx})=-\tfrac12\|B_{yx}\|_{\rm HS}^2.
$$

The residual single-vertex errors are negligible. Conjugate
$\operatorname{Re}D_m-D_m^*D_m=m(1-m)(1-D^*D)\ge0$ by $B$ to
obtain $\operatorname{Re}B\ge1$, with real part the Hermitian
part. Retain only $x=y$ where all $4d$ diagonal entries have
real part at least one. The original positive vacuum gives

$$
 \liminf_{a\downarrow0}
     -a^2\operatorname{Re}\langle O(f)O(f)\rangle_{\rm individual}
                  \ge 2d\int f^2 .
$$

Individual definitions therefore fail for the product. The full
extension gives zero here by the partial-assignment estimate.

On a nonzero invariant block of dimension $d'$ let
$M_{\mu i}=\sum_{\substack{p=(r,s)\\r<s,\ \mathrm{planes}}}
 \gamma_r\gamma_s\gamma_\mu Y_p^i$ and
$J_\mu=a^{1/2}(M\lambda)_\mu$. Coefficients of the clover are real,
so $C^{-1}M_{\nu i}^TC=-M_{\nu i}^*$. The raw ordered current pair
multiplied on the right by $C$ is exactly $a\langle M B M^*\rangle$.
For a smooth vector-spinor $f$ use the same Hermitian inequality:

$$
\begin{aligned}
 a^3\operatorname{Re}
 \sum_{\substack{x,y,\mu,\nu\\\mathrm{sites,\ axes}}}
 f_\mu(ax)^*\langle J_\mu(x)J_\nu(y)^T\rangle C f_\nu(ay)
 &\ge a^4\sum_{\substack{x\\\mathrm{sites}}}
                 \langle|M(x)^* f(ax)|^2\rangle\\
 &\longrightarrow 8d'\kappa\int f^*P f,\qquad
 P_{\mu\nu}=1\delta_{\mu\nu}-\gamma_\mu\gamma_\nu/4 .
\end{aligned}
$$

Indeed the empirical plane dot is $d'\kappa\delta_{pq}$ even on
the center. Conjugating $\gamma_\mu\gamma_\nu$ by the six blades
sums to six on the diagonal and $-2\gamma_\mu\gamma_\nu$ otherwise,
by counting the four planes meeting the two axes in one index.
The gamma trace divided by two is a coisometry, so $P$ projects
onto its kernel. This lower bound is on the actual unmodified
pair. Its extended value without spectators is zero.

For a signed mixed two-current test in a simple ideal take in order
two equations, two currents and two curvature probes, using distinct
corner colors $i,j$ for the two triples. Put the first equation,
current and curvature on a common real bump $f$ in one cell and
the other three on $k$ with disjoint support in that cell.
The swapped hit vanishes by support, the crossed curvature pairing
by color. With $\gamma^p=\gamma_r\gamma_s$ in plane $p=(r,s)$,
the spin array is

$$
 -\kappa^2 [C^{-1}(\gamma^p\gamma_\mu)^T]_{\alpha r'}
           [C^{-1}(\gamma^q\gamma_\nu)^T]_{\beta s'}
                 \int f^3\int k^3 .
$$

Both matrices are invertible. The minus is from the two interlaced
hits. The case of permuted copies gives the same coefficient in
each partner copy. In the center, including dimension one, select
two disjoint bumps for equation-current pairs and take no external
clovers. The two remaining clovers are paired by [the central
covariance](neutral.md) on $f^2,k^2$. Its same-plane multiplier
$(p_1^2+p_2^2)/|p|^2$ has kernel
$-(\partial_1^2+\partial_2^2)/(4\pi^2 |X|^2)$ away from zero.
At separation on axis three it equals $1/(\pi^2 |X|^4)>0$.
Take sufficiently small disjoint supports there. Project both
spin matrices onto plane $12$ by the Hilbert–Schmidt dual of the
six orthogonal matrices at fixed current direction. The resulting
field coefficient is the negative of that strictly positive pairing.
All color selections can be averaged on the complete word.


## Joint color moment for stencil hits

Work in the component frame of the anchor cell. For each transverse
offset pair $(v_y,v_z)$ use independent $H$-Haar matrices in the
adjoint denoted by $A_i,C_i$ for each distinct $i=v_x$ and $B_j$
for each distinct $j=v_t$. On the original paths insert

$$
                      (A_i B_j C_i)^T
$$

on the corner equation color in the actual vertex tensor, then
average the **whole** tensor. Share every repeated label in its
group. Use independent lists across groups and independently
integrated vertices. On a common return insert the colors directly.
On the center both rules are the same, including the original
component frame. The following gives convergence in mean square
of the weighted vertex sums.

In first and second moments exclude anchors within $10P$ plus
the fixed stencil width of a cell boundary and pairs of anchors
with both transverse coordinates within $100P$ of one another.
The bounded $a^4$ sums lose $O(aP)$. On the remaining set each
short return approaches identity in its tree frame in mean
square by fixed face filling and the chord estimates. At the
last junction use one such box across all offset groups. In
the common version the residual common rotation cancels by
invariance. For the original paths fix $D_0>2H+10$. Keep the
following intervals of the last three runs in one group:

$$
 [D_0,t-P-D_0],\qquad [x-P+D_0,x-D_0],\qquad
 [t-P+D_0,t-D_0].
$$

Their lines are labeled by $x+i-P,t+j-P,x+i$, respectively,
in addition to the transverse offset. The unkept ends are of
bounded length. Use tree frames around all four junctions so
these ends and the stencils cost $o(1)$ in mean square as above.
The earlier path is common for fixed first label. Cut the first
time lines in the band $[t-4P,t-3P]$ and the next two sets in
their middle thirds. Distinct lines in each band can be staggered
by splitting a band into $2l+1$ pieces for $l$ labels and using
the even pieces. No earlier run uses these bonds. The cuts have
length at least $cP$ and each is used exactly by the indicated
labels. Apply [the long interval estimate](neutral.md)
successively and absorb the remaining common prefixes and suffixes
by Haar invariance. This gives the three matrices displayed above.
In the squared moment the two sets are independent conditionally
on the component frames and the resulting invariant tensors are
the same as in the first moment. Thus the variance of the weighted
error vanishes. For more vertices telescope products of bounded
sums. For remaining curvature sums use the doubled-list bound
of endpoints.md and Schwarz. The Fourier test bound there passes
this argument to joint tests after all indicated derivatives.

For a test detecting the shared factors take one simple ideal of
dimension $d_i$ and the four words
$1,T_t-1,T_x-1,(T_x-1)(T_t-1)$. Pair the colors $12,34$ at both
the vertex and the four equations, summing over the same ideal.
For a permuted orbit sum the vertex tensor over the whole orbit
and take the equation readings in one corner copy. Use distinct
spin coordinates and rows of $C$ selecting them. Near the diagonal
take the test

$$
 f(X)(Y_{2t}-X_t)(Y_{3x}-X_x)(Y_{4x}-X_x)(Y_{4t}-X_t)
$$

with smooth cutoffs equal to one there. Only the four corner
offsets and the identity matching survive. Both exterior signs
are positive. Orthogonality gives

$$
 \mathbb E\left[
  \operatorname{tr}(A_0B_0C_0(A_0B_1C_0)^T)
  \operatorname{tr}(A_1B_0C_1(A_1B_1C_1)^T)\right]
   =\mathbb E[\operatorname{tr}(B_0B_1^T)^2]=1 .
$$

The result is $\int f$, compared with $d_i^2\int f$ on the common
return and zero with independent single-slot averages.
With a purely toral algebra independent connected adjoint averages
are identities, so no such discrepancy exists. If the component
action is nontrivial, two equal noninvariant directions paired at a
common corner retain their metric even when their single component
averages vanish. For a connected torus the trivial-transport
identity replaces the impossible nonabelian distinction.

