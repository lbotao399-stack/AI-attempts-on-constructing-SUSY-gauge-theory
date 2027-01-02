# Uniform estimates at every fixed field degree

## Separation before summing the degrees

Use the sectors of [the cut](cut.md), and the
[multiple simple insertion](joint_columns.md).
The argument below also states the precise estimates
needed for insertions with extra smooth arguments.
Use the same faces, $M$ tiles of side $b a_0$ in all,
and reference units as in [the radius proof](radius.md).
Take $g$ groups per tile at most, each with at most $p$
labels of dimensions at most $\Delta$. Different groups
have separation $2\delta>0$, with a margin $\delta$
from every tile face. Coincidences within a group are
unrestricted. Normalize the profiles *after* transferring
descendant derivatives by
$\|f_i\|_{C^{D+1}}\le1$ with

$$
 D=\max(5,4+\lceil p(\Delta-4)_+\rceil).
$$

This notation uses the positive part. Take the actual
finite list of types, together with all its signed
reflections. Constants in this argument are allowed
to depend on this list, $g,p,b,\delta$, the group and
the specified observing level. Compare the
[fixed-list tile estimate §§2–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/jetlimits.md).
Here we keep changing holonomies in the cuts and need
uniformity on all intermediate occupancy patterns.

At level $l$ use the common radius per label

$$
 \eta=1/(40p),\qquad \kappa_*=(\Delta-4)_++4\eta,\qquad
 \sigma_l=\sigma_* H_{\max(l,l_0)}^{-\kappa_*}
                   \quad (0<\sigma_*\le1).
$$

For a prescribed root sum the absolute costs of the
evaluated connected entries times the product of their
label radii. Use the cover exponent two, then take the
supremum over roots. Write $g_l$ for the part meeting just
one group and $q_l$ for that meeting at least two.
We will use

$$
\begin{aligned}
 g_l&\le C\sigma_* H_l^{-2\eta},\\
 q_l&\le C\sigma_* e^{-c H_l^{19/20}}\quad(l\ge l_0),&
 q_l&\le C_{l_0}\sigma_* \quad(l<l_0).
\end{aligned}                                                    \tag{1}
$$

For $g_l$ use the bounds of [the collision calculation](collisions.md)
including changes of start, with $\epsilon=(2|I|-1)\eta$.
The exponent before the radii is at most
$|I|\kappa_*-(2|I|+1)\eta$. A contributing group with
cover $n$ has a point within $C(1+n)b_l a_l$ of that
root. Thus only $C(1+n)^4$ tiles can contribute.
Pay this polynomial using spare cover before summing
over $g(2^p-1)$ choices per tile. A diagonal counterterm
at the starting level is evaluated on every profile
in its own subset and cannot join disjoint groups.
At a failed site on the bare end charge all incident
stencils before taking any contractions. There are
at most a fixed number of groups in a fixed-radius
stencil neighborhood, including at the boundary,
and each contributes at most $p$ occurrences there.
This gives the fixed-list flag bound also on a
pure-gauge monomial. Counting spin coordinates alone
would miss that case.

For $q_l$ a tour of the determining cover visiting
$m\ge2$ groups has length at least $2\delta(m-1)$.
This follows by taking the first visits in order.
It has length at most $C(1+n)b_l a_l$ by including the
descendant paths. Thus $n\ge c(m-1)H_l^{19/20}$ for
large $l$. There are at most $2p(m-1)$ labels on the
term. At the initial level $q_T=0$. With $R=L_{l+1}$,
the change from the incoming to outgoing radius,
including a change directly to $\sigma_{l_0}$ on
an emitted number, costs at most
$H_{l+1}^{2\kappa_*p(m-1)}$.
Use output exponent four before this change. In
exponent two the multiplier is at most

$$
 \sup_{m\ge2} H_{l+1}^{2\kappa_*p(m-1)}
                 \exp[-2c(m-1)H_l^{19/20}].                       \tag{2}
$$

In the connected estimate on evaluated arguments
the linear input costs $C_j R q_{l+1}$ on the
interacting list, since the child count is $R^4$
and the minimum weight is three. A larger polynomial
in $R$ and the delayed constants is harmless here.
For $p_l(g_{l+1}+q_{l+1})\le1/2$ the nonlinear
term costs at most $2p_l(g_{l+1}+q_{l+1})^2$.
Indeed at an incident input the evaluated expression
factors on disjoint labels. First check the actual
repetitions, connected supports and old predicates.
The sum over all other choices at a hit is already
included in its rooted bound, with a spare cover
for converting roots to hits. Thus it uses **no**
additional factor for choosing groups after summing
the tree. A linear output during this induction uses
no higher moment cancellation on an evaluated list.

Choose $l_0$ so large that
$2\kappa_*p\log H_{l+1}+\log(8(1+C_jR+p_l))
 \le cH_l^{19/20}$ and $e^{-cH_l^{19/20}}\le H_l^{-2\eta}$
above it. The delays permit $p_l\le C_\eta H_l^\eta$.
Equations (1) at the input thus imply the geometric
condition for small $\sigma_*$. Apply (2) to the
linear and nonlinear terms to obtain (1) at the
output. Constants of the form $C_l^m$ on a term
visiting $m$ groups are allowed here if
$\log C_l=o(H_l^{19/20})$, by first leaving one
more cover exponent. For the finitely many earlier
steps one must control such a cost **before**
taking the sum over label sets. At one step a
factor $C_l^{|I|}$ is paid by making the output
radius $C_l$ times smaller. Decrease the common
final radius by the product of these finitely
many factors, and take the input $\sigma_*$
small enough for every remaining geometric
condition. This proves the stated version with
the final common radius understood at the bottom.

## Other sectors and the scalar

For a single group on another cover, keep the
reference columns and physical multipliers.
On the high levels the individual winding difference
of [the sector calculation](sectors.md) is
$C(x_l H_l)^C\exp[-c(n_l/b_l)^{2/3}]$.
Its product with any prescribed power of $H_l$ is
bounded uniformly in the period. Thus the first
line of (1) holds, with the original column zeros
used only on the reference. For the second line
work **directly** with the evaluated entries on
the actual cover. A tour between distinct groups
is still a tour in the periodic base distance.
There is no projection to restore for these entries,
since the starting counterterms have empty common
support there. For a single group any common
short chart works, with all sources transported
at once. For a group near a seam lift the tile
together, moving the seam off it. The reflected
copies use the identical procedure.

On a cross-group scalar no subtraction is made.
Use (2) at the restored radius. The sum over all
levels and roots costs at most

$$
 C\sum_{\substack{l<l_0\\\mathrm{levels}}}V_l+
 C\sum_{\substack{l\ge l_0\\\mathrm{levels}}}
                      V_l e^{-c H_l^{19/20}}\le C' V_0 .
$$

Inside each group the sum of the subtracted numbers
costs at most $C\sum_{\substack{l\ge0\\\mathrm{levels}}}H_l^{-9/10}$, by the unevaluated Taylor estimate, plus
the summable winding cost. For a profile supported
in a fixed box only $C_B a_l^{-4}(1+n)^4$ roots
of cover $n$ occur. This same count applies to
the winding part on such a group after reserving
one more cover unit. There are at most $gM$ groups.
At any fixed observation level $s$ bound also the
pending subtractions on $l<s$ in absolute value
by $C_s V_s$. Their Taylor centers belong to only
one group. This gives an exponential bound
$e^{C_s V_s}$ on the entire filled array before
cutting, by (1), the regular exponential, the
absolute packing bound and [the unmarked
estimate](normalized.md). Undoing the common
radius costs at most its inverse to power $pgM$,
already allowed in this bound.

For a given comparison, take the marked start $t$
of [the history estimate](variation.md). At
fixed period there are only finitely many slots
and groups at bounded degree per tile. At $t$
the *uncompensated* coefficients and the raw
stencils cost at most $C_{D_0}(1+H_t)^{C_{D_0}}$
on this list, using the two directions of
[the collision recursion](collisions.md) and
the pending Taylor terms at their own levels.
Coordinate monomials at a fixed level and any
joint bounded observation on that history cost
only a fixed factor. Consequently the comparison
error after [the two vacuum divisions](comparison.md)
is at most $2^{-N/4}\exp(C_{D_0} A_t)$, tending
to zero at fixed side. The same is true if the
fixed list is first integrated against finitely
many smooth numerical factors with polynomial
cost in $H_t$. The threshold may depend on the
period. The constant in the **limiting** filled
bound is independent of the period.

## Arbitrarily placed cubes

After dividing by the profile norms apply
[the random cuts](radius.md) to the comparison
law. Each cut doubles the chosen half, replacing
the normal generator and its mixed class as in
[the unitary bound](cut.md). The number of
occupied tiles is a bounded martingale. The
longest-run argument gives eventual constant
occupancy almost surely. From $q$ occupied tiles
the probability of a full array is $q/M$.
The empty array has absolute value at most one.
With zero initial value the bound is immediate.
Otherwise every child has nonzero value. At a
finite trial count use the log inequality with
upper bound $C_s V_s$ on full or unresolved
arrays and zero on empty ones. Passing to the
limit of this upper bound and then changing
back once gives the cutoff-limit estimate

$$
         \left|I_{\rm sector}(A)/\mathcal Z_{\rm ref}\right|
                  \le \exp\{C_s q(b H_s)^4\}.                      \tag{3}
$$

The $M$ in the exponent was canceled **before**
increasing the period. A joint Borel test at
an observing level is allowed within a tile,
with unit supremum. The estimate extends to
arbitrary specified translates of at most $p$
boxes of side $h$ containing purely physical
insertions. Choose $b a_0>p(h+2\delta+2a_0)$
among the allowed tile sizes. Each box forbids
at most $(h+2\delta)/a_0+2$ boundary offsets per
axis. Choose a remaining offset in each direction.
Treat all labels within one tile as one group,
and use $q\le p$ in (3). The bound is independent
of the translates, on all sufficiently large
selected periods. Only a margin in the periodic
metric is needed at this step.


## Mixed words on separated tiles

First take a fixed number $q$ of occupied tiles.
Use [the central Wick operation](shells.md) with
[the extra arguments](mixed_jets.md). Treat all
the labels in one occupied tile as a single group.
Keep all external linear sources by their smooth
shifts and pairings. A finite number of new
auxiliary central test fields can also be used
as smooth shifts, closed in the curvature
arguments. Only the required finite Taylor
coefficients of the shifts are taken.

Here is a reduction to a cut on the simple measure.
Contract all central fields **inside** a tile with
$K^{[t]}$ and leave its assigned shifts. For one
fixed pattern this gives a numerical linear
combination or integral of simple half-words.
Across tiles the remaining central pairings have
distance at least $2\delta$ between original
profile points. Derivatives and diagonal lifts
do not enlarge that support. At the shared
smoothing level their kernels and all required
derivatives are therefore bounded uniformly.
The cross contractions are recovered by taking
coefficients in smooth shifts on the individual
tiles. Indeed for a decomposable kernel $v(x)w(y)$
take one shift of each type and extract the two
labels with the corresponding order sign.
This sums over their actual positions, once for
each assignment. For $k$ edges temporarily give
them distinct names and divide the ordered
selection by $k!$. This is just the cross part
of Wick expansion. Cross differentiations never
alter any numerical coefficient or intratile
subtraction.

For clarity the smooth kernels admit this expansion
with absolutely summable products of the fixed
smooth norms. On two slightly enlarged interior
boxes choose cutoffs equal to one on the respective
supports. For two-form arguments first apply the
radial homotopy in each variable on the corresponding
interior. For a closed two-form $B$ on a box
star-shaped about $o$ this is
$\int_0^1 u\,\iota_{x-o} B(o+u(x-o))\,du$.
Its exterior derivative is $B$ by differentiating
$u^2 B(o+u(x-o))$ as a pulled-back form, with
the two tensor indices in fixed coordinates.
The primitive has bounded derivatives of each
order on the boxes. Cut off this primitive and
expand it, or the spin kernel itself, in the
eight box coordinates. Apply the exterior
derivatives **after** separation, so each test in
a curvature leg is closed. For order $k$ on the
two separate tests the growth of a term is
at most $C(1+|n|)^{2k+2}$. Use $2k+12$ integrations
by parts on a largest frequency component of
$n\in\mathbb Z^8$. The absolute sum is bounded
independently of the separation and the period
as long as the two enlarged interiors stay at
distance at least $\delta$. Only finitely many
edges occur on the original $q$ tiles. This
works with the actual joint component frame.
The zero-lattice-error comparison is taken
first at fixed period, as in the shell estimate.

It remains to bound a pattern with one numerical
insertion per tile and unit norms for the shifts.
On making reflected copies use independent
central contractions in the copies. This is
exactly the cut of the **numerical** simple
insertions. It makes no assertion about
independence of the original Maxwell field
on reflected sets. The covariance used inside
a copy is the one pulled back with the insertion.
A reflected copy is still an allowed numerical
insertion by the spin and tensor reflection
rule. Each duplicated tile has the same finite
leg bound as the initial tile, and cross-tile
central matchings are absent in this estimate.

Here are details ensuring the filled bound in
this case. In (1) use the fixed-list estimate
of the extra-argument calculation on individual
tiles, with its explicit path entries. Geometric
choices of an incoming $E_l$ link cost a polynomial
in $R,b_{l+1}$ with a spare cover. A connected
entry visiting $m$ tiles has at most $k m$ central
legs, where $k$ is a fixed bound on one tile.
Every internal central choice is within its own
tile, so there are at most
$[(2k+2)!]^{2m}$ choices of the two kinds of
matchings at a step, even after the simple
connections are established. Use a product of
test norms **per tile**, retaining all arguments
of a tile in the same test. Fixing the simple
coefficient coordinates and then taking the
supremum on all these products is sufficient.
In particular no mixed derivative over all tiles
is required in one smooth norm. Writing an
edge kernel as a function of its two deleted
arguments costs exactly the differentiated
bound for those arguments, with a product rule
cost bounded in terms of $k$ per tile. The
cost for an open restriction from scale $l+1$
to $l$ is at most a fixed constant per leg
since $\rho_{l+1}\le\rho_l$ once $R\ge4$.
We take every ratio at least nine. Alternatively
pay a fixed change of norm at an earlier step.
For a cross entry in (2) with no reading
cancellation the ordinary one-child bound
including the identity costs at most $C_j R^4$
after the child count. All these losses are
allowed $C_l^m$ in (2). In the tree estimate
for geometric hits, a parent with $u$ descendants
attached is charged its usual cover factor
$n^u e^{-n}\le u!$ for the choices of incident
places. An additional central leg choice at
that place is identified by its tile and one
of the at most $k$ letters there, using the
separated tile supports. Equivalently first
choose the actual disjoint leg matching, then
use the ordinary hit bound for each edge.
No factor $m!$ is incurred.

Remove purely bivalent closed scalars once per
independent tile by their full prescription.
They cannot join further entries. At the
bottom the finite open arguments on each
tile are tested by its shifts and remaining
smooth kernels, paying $C_s$ per tile. In a
product of connected entries select these
remaining pairings on the full set in each
tile. There are at most $(2k+2)!$ such choices
there. The product test bound on disjoint
arguments applies before this sum. Thus the
cost on a filled array remains $e^{C_s V_s}$,
and all numerical coefficients at the moving
start have polynomial cost in $H_t$ at fixed
period. The estimate on the original $q$ tiles
now follows by (3), then summation of their
cross pairings with the convergent smooth
expansions above. No exponent from a Gaussian
moment of order proportional to the volume
enters the cut.
