# What is fixed when an end is sent

The estimate (13) is pointwise in the two compatible link arrays.
Here we verify the hypotheses on the actual occupied channels,
give local extensions for separated terms, and state how the
result combines with [the guarded interpolation](guards.md).
Use A/repair 16–33,129–221, A/integrand 35–58,109–184 and
Odd/charts 69–242. The fixed choices in these sources matter.

## 1. Actual cuts and caps

Use periodic links and the shifted double-wrap representative.
Put $\alpha_m=(m/n_0-1)/2$ and
$q_m(v)_i=\lfloor(v_i+\alpha_m)/m\rfloor$ on the cover.
For strictly upper triangular $T$ with $T+T^t=b$ in the binary
field use on the edge $v,w$ the sign
$(-1)^{q_m(v)^t T(q_m(w)-q_m(v))}$. It is unchanged on reversal.
Taking the face product gives exactly the correction at the
intersection of the two cuts. Translation by $ma$ acts by the
vertex signs $(-1)^{a^t T q_m(v)}$. The composition discrepancy
is constant. It therefore drops out of each adjoint path and
relative logarithm. For any other representative use the
cochain change of F/anchors, including its spectator pullback.
An AP spin sign on a path is the character of the displacement
of the lifted copy, in the chosen site trivializations. On the
two levels identify the root frames. Equivalently use cuts
through the same shifted cell boundaries for the four spin
signs, undoing both site changes afterwards. These signs
multiply under concatenation, with no commutation of physical
holonomies required.

Fix the **actual output** $U$ and its repair tags. The repaired
$U_*$ has corrected plaquettes of chord $\le\eta$. This uses
the supplied A/repair single-cell extension on the lifted
assignment, including the ordered group lift of Odd/charts
138–192. In particular for a winding group the same framed
vertex normalization is used on both sides of each identified
edge. Uniformity of the kernel proof in $U_*$ requires only
that cap. It does not estimate the size or probability of
the assigned group. If a different implementation of a
fundamental net is used, its gluing remains a separate test.

Keep the axial slice tree of N §7.1 independent of the auxiliary
forest of A/repair §2, as required by A/integrand 206–212. Hold
both fixed for the bounds and use their own probability laws.
A genuine change to the slice by a root-fixed $h$ transforms
the fine site frames by $g\mapsto gh^{-1}$ with their conditional
Haar law. There is no pointwise invariance claim with the old
frames left fixed. In the axial comparison gauge of guards, the
links are $O(P_Lt)$ from identity on the short protected stencils.
Entering any auxiliary tree frame of depth at most $4L$ there
also costs $O(P_Lt)$ through the six variations, allowing the
fixed-$L$ polynomial to increase. Apply A/repair (3) on the
joint stencil for that auxiliary tree.

At fixed raw fine links $V$ and auxiliary tree tags, enter
the raw root-fixed gauge of this second forest. Use the compatible copy of $U_*$ on
crossings and identity inside. Since
$\alpha_{Ln}=L\alpha_n+(L-1)/2$, the centered parent satisfies
$q_{Ln}=q_n\circ\pi$. Thus crossing signs are the coarse
ones and internal signs are trivial, including on a cut.
Apply A/repair (1) to the **raw** relative links and undo the
tree gauge. The clipped link differs from its copy by at most
$2d_0$ in that frame. The copy has corrected plaquettes equal
to one or to a corrected coarse plaquette. A straight segment
between roots uses exactly one crossing. Telescoping, with no
gauge at either root, yields on every array
$$
 \max_p r_p(V_f)\le\eta+8d_0,\qquad
 \max_e\|(V_f)_{[Le]}-(U_*)_e\|\le2Ld_0 .                            \tag{14}
$$
Here $[Le]$ is the straight fine segment lifting $e$.
Even a failed selection at an **independent** input site does
not change (14). The compatible pair in (1)–(3) always uses
the prescribed clipped argument. The original action, physical
inputs, hard tests and measured words continue to use the
original links.

## 2. Stationary history, width and wave

The only stationary estimate needed is the actual degree-one
and degree-two row estimate of A/stationary 149–165 and its
recursion. More explicitly, the coefficients with their based
loops have bounded sums at either endpoint with weight
$(1+m)e^{a_*m}$ for length $m$ there and some $a_*>0$ at
fixed $L$, uniformly over accumulated widths. Use the A
construction of these coefficients, with periodic spin for the
coefficient calculation and physical spin for the paths. This
is a cited result for the **original history**. No analogous
bound on a modified odd fixed point is required. For the
microscopic input $G_J=0$.

For every stationary term use the corrected local curvature,
transported to the anchor. A fundamental winding datum has its
chosen basepoint and transition as in Odd/charts 228–242
and retains radius the entire side. Its value need only be
bounded on the compact group. All unweighted paths have length
at most $C(1+m)$ prior to inserting the projection factors.
For any fixed $L$ first choose a smaller positive exponential
rate in (8), retaining a spare fraction of $a_*$. The factors
$(1+D/L)^2$ and the cost of rooting at a path hit are then
absorbed. The tail $m>m_0$ has both sums
$\le C_L e^{-c_L m_0}$. In particular choose $m_0$ so that
it costs less than $\Delta/(4C_P^2)$, where $C_P\ge1$
bounds both projection norms $\|P\|_2,\|1-P\|_2$ on the cap.
Such a uniform bound follows from transport §2 and may be
chosen independently of $L$. Require the minimum side to
exceed the corresponding fixed path lengths. Every remaining
term contains at least one ordinary curvature. The Lie coordinate
has size $\le C_{m_0}(\eta+8d_0)$ by telescoping or its local
logarithm. Thus decreasing the cap and clip in the original
order of A/repair §2 gives
$$
         \|G_{s+1}\|_2\le\Delta/C_P^2,\qquad
         \|(1-P)G_{s+1}P\|_2\le\Delta.                              \tag{15}
$$
This argument also gives the six derivative sums at a smaller
rate with constants $C_{L,j}$, since derivatives can lose
smallness but charge only polynomial path lengths. Reserve an
extra factor of four in choosing the cap on the short terms
if the optional radial extension of §3 is used. It uses
the small stationary cap **in the twice-weighted norm** of
A/inherited 85–100. Transport §5 also allows the endpoint-only variant of this
cap for (13). A numerical choice with only a zero-moment
cap must be checked against (15).

At fixed $L$ impose $|\zeta|\le r_L$ with
$e^{r_L/2}-1\le\Delta$ and enough slack for a smaller closed
disk. This is the separate word disk in A/wave 208–224. It
contains the A fitted wave after delay. All estimates hold
also on its circle. Cauchy's integral on each label bounds
the change from zero wave by $2|\zeta|/r_L$ times that label's
circle supremum for $|\zeta|\le r_L/2$. Free direct parts can
be kept fixed at zero wave. No variation of any fitted
parameter or additive-exponent domain was used.

## 3. Which expansion remains bounded after tests are deleted

On the exact pair use (14)–(15). In the A/integrand separated
expansion one can keep this compatible pair on every array.
A hard choice must be held, or its actual tag and stencil
queries must join the corresponding component. In particular
one may **not** differentiate the ordered group selection.

There is a useful stronger version for local readings even
when the surrounding tests no longer guarantee a compatible
completion. Construct the differences in (9)–(11) on the
lift **before** imposing any optional tests.

1. In each free product error keep the two equal-displacement
   transports together, including both paths. For total fine
   length $d$ truncate their difference radially in Hilbert–
   Schmidt norm at radius $R_d=C_0\Delta(1+d)^2$, by multiplying
   by a smooth function of the squared norm divided by $R_d^2$,
   one through 1 and zero from 4 on. Choose $C_0$ for strict
   slack in the sorting bound. Keep the common spin sign.
   The replacement is identical on the cap, including all
   derivatives there, and the proof of (9) on arbitrary
   readings now uses $2R_d$. At the single-lattice sign and
   Wilson resolvent comparisons use the corresponding
   single-lattice length before the change of path. For a
   coarse versus fine segment use its own link discrepancy
   in the same way. Endpoint covariance holds by bi-unitary
   invariance. Where two arguments are already known compatible
   these cutoffs do nothing.
2. Retain the resulting geometric and binomial expansions as
   sums of functions of just their indicated arguments. For
   the short stationary curvatures in the proof of (15) one
   can use the same truncation on the based Lie coordinate at
   its short-loop bound with slack. Long stationary labels
   keep their compact bound. Thus (10)–(13) continue to hold
   for these **functions of the separated arguments**.
   No assertion is made that an inverse identity or idempotence
   holds on arbitrary arrays. This version is optional for the
   compatible pair. It allows a protected local logarithmic
   interpolation on a lift without producing a globally weak
   odd connection. On that local path all its short link
   discrepancies are $C_L(1+b)^C t$ or smaller and the cutoffs
   are inactive after delay. Equivalently for the short kernel
   alone one can evaluate the lifted data extended by identity
   in ordinary coordinates, retaining every signed endpoint
   and every read. This is a local evaluation, never a change
   of the global flux.
3. For an independently projected argument $P_1$ in (3), keep
   its A/integrand §§1–2 extension. At width greater than one
   the involution-square construction above applies to the
   single-lattice cap. At the **bare** independent argument do
   not use the stronger compatible cap. With $H_W$ the physical
   Wilson operator let $T_W=1-H_W^2/256$. On the closed
   corrected support $1/2\le H_W^2\le169$ by the adjoint
   Wilson audit and F/anchors, so
   $\|T_W\|_{\rm op}\le511/512$. For sufficiently large fixed
   $k$, group the entire site block of $T_W^k$ before taking
   its bound. There are at most $(4k+1)^4$ possible endpoints,
   and its Hilbert–Schmidt norm is at most
   $\sqrt{12}(511/512)^k$. Radially extend with twice this
   bound as in A/rotation 97–137. Even including the two
   distance moments and fixed read balls (of polynomial
   cost in $k$), take $k$ large enough for both absolute sums
   to be less than $1/4$ at zero length rate. Take a smaller
   positive rate for a bound below $1/2$. In the sign binomial
   series use these powers followed by the remainder $T_W^j$,
   $0\le j<k$. This yields both sums $O(1)$ independently of
   $L$ with the moments, even on deleted-test arguments. The
   same values occur on the full physical domain. Bare signs
   and derivative bounds use all four AP seams. The distinct
   projection can therefore be multiplied at a fine argument
   without losing (13), by concatenation. The raw argument
   uses no such multiplication. If the original $k$ was chosen
   with only the unweighted absolute sums below $1/4$, retain
   that grouping. At its positive rate both sums are below
   $1/2$. Absorb the two moments on the **whole series** at a
   smaller rate with a constant depending on $k$ alone.

Taking the fixed stages in this order bounds the supremum of
each term separately, even before summing the two endpoints.
On a common intact field the direct combinations are exact
by absolute convergence. Groupings respect cover displacements
even for terms whose displacement is a full period. When
taking a difference between two fields use **the same local
functions on both sides**, so identical terms cancel unless
they read a changed link. In particular use the grouped
$T_W^k$ expansion at both bare hybrid endpoints, including
the compatible endpoint even where (11) uses the Wilson
contour for the Wick calculation. These assembled values
coincide on intact data. A subtraction term by term between
different expansions would fail the support test. At higher
widths keep identical displacements and cutoff radii for
the two hybrid endpoints. Likewise use the common bounded
stationary rows on hybrids, with no need for smallness there.
This justifies use with the ordered hybrid evaluations in A/regions §§1–2.
It gives no permission to alter an independently prescribed
numerical unmarked array. If its particular kernel labels must
be retained, use the original Gram version of transport §4
and the compatible construction of A/integrand.

## 4. Locality, derivatives and the guards

The sum in (13) is at a fixed **fine** argument of an open
letter. Both contraction sums in (12) may be taken on full
signed coordinates in each list. Applying endpoint projections
costs a bounded factor. The ordered and antisymmetrized
contractions in A/regions use at most the sum of the two
orders, with acceptance recorded once at the target. The
three list types of A/division_sites change this by a fixed
factor. There is no count of competing matchings in (13).

On the actual link arrays every elementary read includes
its clipping, tree and sign stencils, all decisions including
negative answers and, for a hybrid, its membership and
priority queries. Fixed-radius stencils at fixed $L$ can
multiply the connecting length by $C_L$ and add $C_L$
at a single endpoint. Inserting them preserves (13) by
taking a smaller positive rate so the extra endpoint factor
is at most two. This statement uses the **endpoint** weight
$(1+l)^2$ without enlarging it to the diameter of a tree
stencil. A query of a hard group can require its whole
assigned support. In Odd/charts 174–229 this belongs to the
compulsory product and the owner of the group. Likewise a
$600b$ guard is an enlarged cover test, not an independent
long hop with exponential weight. Retain both in the support.
The estimate here counts the kernel length of A/curvature
and A/inherited. It does not pay for a hard group's diameter
with that length or assert a decay in all guard reads.

For each of the six fixed orders a left derivative of a path
costs a polynomial in its length on compact variables. The
truncations in §3 cost fixed powers of $\Delta^{-1}$ and
length, the bounded tree stencils cost $C_L$ on their smooth
branches. For a product of $m$ factors of norm at most
$1/2$ in a geometric series at most six can be differentiated,
leaving the summable tail $C_L(1+m)^6 2^{-(m-6)}$ for $m\ge6$.
Use successively smaller positive rates at the fixed number
of stages. In particular at fixed arguments the unscaled
derivative sums of (13) cost $C_L$, with both moments and
any fixed further length polynomial at reduced rate. For
directions growing quadratically from the original anchor
each hit is within the original endpoint distance plus
that term's length and the fixed stencil radii. This inserts
at most a fixed polynomial in length and anchor distance,
without a volume count.

On the short protected singleton of [guards](guards.md), let
$P_L$ denote $C_L(1+b)^C$ with no powers of $S_y$. A positive
normalized derivative on an end has a factor $t$ times $P_L$
and fixed Gaussian polynomials, by the chain rule on the
original slice. This follows from (G1)–(G3) and
$V_{\lambda,e}=\exp(\bar a_e+\lambda gZ_e)\bar U_e$ at
fixed $Z$. For the value itself use (13). When needed,
replacing a short end in that axial frame by its flat
coefficient costs $P_L t$ on the interior profile by
the integral of its first derivative on the weak logarithmic
segment, including the fixed transporters. The linear response
of (G5) is used **only** on the incoming smooth coefficient.
On remote longer reads one instead uses N (10.30) on each
local chart with the same physical direction array. There
is no global lift requirement on a winding word.

For instance a smooth one-slot adjoint covector at the
incoming root costs, relative to its normalized derivative
norm, $C/L^2$ plus the error in (G6). Multiplying by the
open row costs $C L^{-7/2}$ plus the corresponding
fixed-$L$ errors, before summing children. A raw polar
column at birth may lack these derivatives. Its open
kernel still satisfies (13) at each held argument, and its
hard data, rank-loss choice and common marginal remain
with the occurrence as in Marked/local. We make no smooth
Taylor estimate of that raw coefficient.
