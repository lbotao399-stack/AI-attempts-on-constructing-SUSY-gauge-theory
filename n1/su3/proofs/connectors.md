# The joint mixed matrix on physical paths

OpenAI Codex, 2027-01-01. C14.2, C17, D02.2. Use
[the grid comparison](../../research/overlap_adjoint_20261205/overlap_division_graphs_dec25.md)
and [the contact table](../../research/overlap_adjoint_20261205/overlap_spectrum_contacts_dec25.md)
with [births](births.md). All positions, radii and profile
weights here are discrete. Put $d\gamma=d|\rho_t|/K_t'$,
an invariant subprobability by variation §1. Increase the
constant in $K_t'$ so the cost of the linear row $\Xi$
is included when applying smoothing (4) to this measure.
A singly used interval of length $\ge h_*=\lceil
y(\log y)^{3/2}\rceil$ in the adjoint then costs $C_A y^{-A}$
in the signed integral, also with arbitrary complementary
multipliers of norm one. This holds with either orientation.

## 1. Comparisons

Replace only the colour pairing in $M$, with the transport
directed from the ordinary frame to the equation frame, using
the AP sign of the actual connector. Extend the following
rules linearly to mixed rows. Keep $N$ exactly.

| Pair | Replacement in $\widehat M$ |
|---|---|
| Two descending trees | Keep the actual product after common suffix cancellation |
| Four runs with four | Straight on 1 if the other corner coordinates agree, zero otherwise |
| Six runs with six | Straight on 2 if the other corner coordinates agree, zero otherwise |
| Two rays | Identity for a common anchor, zero otherwise |
| Two local columns | $G_{ij}$ of moments §1 |
| All other pairs | Zero |

The tree identity follows from the aligned ternary digits,
including all coincident endpoints. Define $\widehat Z$ by
(1) of births with this table. Then
\[
 \|M_{ij}-\widehat M_{ij}\|_{L^2(\gamma)}\le C y^{-1/60}.            \tag{1}
\]
For just the three grid classes this sharpens to
$C(1+\log y)y^{-7}$.

First take an intersecting pair of grid cells with smaller
width $u$ in sites and $au\ge y^{-5}$. Average over the
smaller cell before restoring the weights. Remove $3P$
boundary layers, fraction $\le C P/u$, with $P$ from births
§1. In like extra paths cancel any identical last runs, in
the six-run case first canceling the final two. This leaves
orders $1234$ or $2314$, the latter ending at coordinates
1 and 4 reduced by $P$. The last differing corner coordinate
gives a straight segment in that direction. If first in
the order this is the stated exact connector. Otherwise it
has length at least $u$ by alignment and a transverse line
coordinate equal to a varying site coordinate up to a fixed
shift. There is no other remaining run in that direction.
For four against six runs the penultimate run of the six
of length $P$ along 1 is private since its time coordinate
is the endpoint time less $P$ and the other runs along 1
are at the corners' times.

Against a tree put $b=3^{\lfloor\log_3(P/10)\rfloor}$ and
omit first displacements from the tree corner divisible
by $b$, a fraction at most $1/b+1/u$. After the last
positive first digit the tree advances in time by at most
$b-1$. Thus the extra's final time run from endpoint time
minus $P$ to endpoint time minus $\lceil P/2\rceil$ is
private. Each indicated private interval has length $\ge h_*$
and a varying transverse coordinate. In a squared average
the second site contributes $O(1+\log n)$ runs, and equality
of its line with the first requires a prescribed residue
of the varying coordinate. Thus the squared error is at most
\[
 C\{(P+1+\log n)/u+1/P+y^{-30}\}\le C' y^{-14}.
\]
There are boundedly many fixed extra cells. For a tree
at width $h$ the weights restored against an extra cell
are $|w_{h,X}|a^2h^{-2}u^4$. Their sum at that width is
bounded by the counting Cauchy–Schwarz inequality on the
fixed support. There are $O(1+\log y)$ widths with
$ah\ge y^{-5}$, taking $d^4\le y$ after delay.

At smaller tree widths against any other class, a cell
contributes at most $C\sqrt y |w_{h,X}|(ah)^2$ in absolute
value. Rotate all tree roots independently except for the
bounded set of other corners or anchors. At each remaining
root only its own adjoint remains in the term, since the
local factors are equivariant. The squared sum costs at most
$Cy(ah)^4$ by the weight budget and zero cross integrals.
The excluded roots also cost this much in squared norm.
Sum the norms geometrically over these widths. Against a
fixed extra path omit $\sqrt y$ as well.

## 2. Local rows and rays

For local pairs use moments (1),(2). For a path with a
local column take the squared average over two sites of
one cell or a fixed ray box. For a tree again take physical
side $\ge y^{-5}$. Write $D_*=\lceil a^{-1/2}\rceil$.
Endpoints at distance at most $100D_*$ have relative
count $\le C(D_*/u)^4$. Else the stretch $D_*$ to $2D_*$
steps back on the longer path misses the other and both
local stencils, by the metric proof in incident §1.
There are $O(a^{-1/4}+1+\log n)$ straight runs so one
available interval is longer than $h_*$. The squared
bound is $C y[(D_*/u)^4+y^{-30}]$. Restore tree weights
as before, using a full cell for the average and zero
profile off the box. A width larger than the box may
cost $C(1+d)^2$ by this convention, allowed by $d^4\le y$.

For unequal ray anchors $A,B$ let $X$ vary with the first
site and hold the second fixed. In physical units set
$\eta=1/\lceil a^{-1/4}\rceil$, $r=\sqrt\eta$. Exclude the
$r$-tube of line $AB$, and positions where $(A+X)/2$
is within $r$ of either segment to the second site. The
excluded volume is $O(r^3)$ also in lattice counting times
$a^4$, by a ball cover with $O(1/r)$ balls on the compact
lift. The midpoint has distance from the supporting line
of $BX$ equal to
$|A-B|\,\operatorname{dist}(X,AB)/(2|B-X|)$ by triangle
area in the spanned plane, hence at least $c r$.
The tick through that midpoint of $AX$ stays within
$C\eta$ of it and has some axial run of length at least
$r\eta/(2a)-2>h_*$. The first segment is monotone and
uses the run once. This gives squared bound
$C(r^3+y^{-30})$. At equal anchors the two paths agree
exactly. Use common lifts of spans below half the period.

For a ray against a grid in a cell of physical side
$u'\ge y^{-5}$ exclude strips of width $\eta$ at the anchor
in coordinates 1 and 4, fraction $O((\eta+a)/u')$.
In the middle third of the ray's parameter steps there
are at least $1/(4\eta)$ first-axis runs of length
$\ge\eta^2/a-2$ at distinct rounded times. The same site's
grid can disqualify at most $C(1+\log n)$ of them.
For each candidate and each run to the second site,
equality of rounded times costs a first-site time interval
of length $Ca$ because the affine coefficient of that
time is at least $1/4$. The total discarded fraction is
$\le Ca\eta^{-1}(\eta^{-1}+1+\log n)/u'$ besides the strips.
Boundedly many lift translates suffice. A surviving run
gives $C y^{-30}$ in the squared integral. Summing the
restored weights as above proves (1).

## 3. The full exponential

For centered or restored readings $\mathcal Y$ of births
and incident and any fixed $C'$,
\[
 \frac{e^{C'A_t}}{\mathcal Z}\int
        \|\mathcal Y-\widehat Z T\|_r\,d\mu\le C_R y^{-1/100}.       \tag{2}
\]
For the centered three-grid experiment use instead
$C_R(a^\epsilon+y^{-6})$. Indeed apply births (6) and
incident (1) before paying any graph projection. To replace
$Z_c$ restrict first to the invariant event of bounded
local squares in moments §3. Outside it the mass costs
$Ca^{5/2}$ and both exponentials cost at most $e^{C_R\sqrt y}$
by the deterministic Gram bound for the actual form and
the common tree bound with bounded extra blocks for the
replacement. On the event factor out the common full tree
and birth part. Its orbit fourth moment in coefficient
norm is bounded by births §§2–4. Each other exponent entry
has at most one tree argument, so its orbit $q$-norm
costs $C\sqrt q$ by births (4), for every $q\ge2$.
The exponential of the sum of the two remaining absolute
exponent norms therefore has bounded orbit fourth norm by
summing $(C_R\sqrt l)^l/l!$. Interpolate between them and
use Hölder with powers $4,4,2$ for the tree, that majorant
and the differenced exponent. The latter uses (1) and the
sum of radii. This gives $C_R K_t' y^{-1/60}$ before the
outside multiplier. The fixed product of volume costs is
at most $y^{1/1000}$ after delay. For just grids there is
no restriction event and one uses the sharper (1).
