# The mixed coefficient on intersecting paths

## The discrete replacement

Use the measured families and $M,N,Z_c$ of
[the common births](births.md). Work in the local
simple sheets with fixed transitions. Transport from
the ordinary color frame to the equation frame,
including the spin sign of the actual path. In $M$
replace the color pairing as in the table, retaining
the original weights, sums over common sites and spin
contractions. Denote the result by $\widehat M$
and the exponential with this replacement by
$\widehat Z$. Keep $N$ exactly.

| Two readings | Replacement |
|---|---|
| Same digit rule | Actual connector after common suffix cancellation |
| Four straight runs with four | Straight on 1 if all other corner coordinates agree, zero otherwise |
| Six straight runs with six | Straight on 2 if all other corner coordinates agree, zero otherwise |
| Rays | Identity at a common anchor, zero otherwise |
| Local columns | The joint numerical matrix of [the local calculation](moments.md) |
| All other pairs | Zero |

A connector in the first row goes from one root to
the other through the prescribed preceding digits,
including every loop. Its inverse uses the opposite
order. After subdivision all common intervals carry
the **same** link variable. Distinct orthogonal simple
summands have zero pairing in a common parallel chart.
These rules descend with the diagram actions, including
the determinant character on the normal column.
The central block uses its actual parallel connector
on every path, as in [the free calculation](free.md).

On interacting sheets put $d\gamma=d|\rho_t|/K'_t$,
increasing $K'_t$ by the norm of $\Xi$ for the
[long-product estimate](smoothing.md). For unit rows,

$$
 \|M_{ij}-\widehat M_{ij}\|_{L^2(\gamma)}\le C y^{-1/80}.
$$

With only grid families the right side can be
$C(1+\log y)y^{-7}$. We give the details of the decay,
since the centered path is not monotone.

## Grid pairs

In each intersecting pair of cells use the uniform
average over the smaller cell of side $u$ in sites.
Begin with $au\ge y^{-5}$. For identical digit rules
the common suffix from the smaller corner cancels by
orthogonality. For like straight rules remove $3P$
boundary layers at cost $C P/u$, with $P$ of
[births](births.md). For the six runs cancel the final
two common runs. The two effective orders are $1234$
and $2314$, the latter to coordinates 1 and 4 reduced
by $P$. Cancel equal tails. The last differing corner
coordinate yields a straight interval of length at
least $u$ by alignment. If first in the order this
gives the stated connector. Otherwise it has a
transverse coordinate equal to a varying site coordinate
up to the fixed shift. There is no other remaining
run in its direction. With four against six the
penultimate first-axis run of length $P$ has time
coordinate equal to the endpoint time less $P$,
distinct from either corner time. In the squared
average a prescribed transverse value from another
run at the second site excludes at most $C/u$.
A remaining single occurrence costs $C y^{-30}$
by smoothing. The deleted layers make a bounded
contribution on the exceptional set.

For a digit rule against another rule use disjoint
triples of ternary places centered at

$$
                n^{3/10}\le v\le n^{3/5}.
$$

All three places lie strictly inside the smaller cell
eventually. Require the second coordinate digit two
at $3v$ and at $v/3$, and all four digits two at
$v$. This event has probability $3^{-6}$ on each
triple. The probability of no success is bounded
by $(1-3^{-6})^{c\log n}$ for some $c>0$.
Use the middle of the first outward run on axis 1
from the center for a centered path. Its transverse
second coordinate is $v$ modulo $3v$. On the two
direct digit paths the corresponding first-axis runs
use second coordinate $0$ and $2v$ modulo $3v$.
These also separate the two direct paths from each
other. Coarser first-axis runs of the direct rules end
at or before the beginning of the digit interval.
For the centered rule coarser lines are multiples of
$3v$ transversely. Finer paths start beyond the
chosen interior. In a comparison involving the
centered rule always use its outward run. If comparing
only the direct orders one may use the middle of the
second half of the first-axis traversal.

Against any straight rule the first-axis transverse
second coordinate there is either its corner or the
endpoint. The selected digit line differs from the
corner by the upper digit at $3v$, and from the
endpoint by at least the lower digit at $v/3$.
This covers also the two first-axis traversals of
the six runs. For fixed second site, its lines
prescribe $C(1+\log n)$ possible second coordinates.
At one candidate $v$ any single prescribed value for
the first site's line costs at most $3v/u$ in the
uniform average, by the higher digits. Take the union
over all candidate places before selecting one. Thus
the squared error in uniform units costs at most

$$
 C\big((1-3^{-6})^{c\log n}
       +(1+\log n)^2 n^{3/5}/u+(P+1+\log n)/u+y^{-30}\big)
       \le C y^{-14}.
$$

Here and below use the delay at each fixed physical
side. Each asserted single traversal contains $h_*$
consecutive bonds. The estimate uses the zero Haar
mean of the adjoint on this occurrence only. On these
charts a bounded number of lifts suffices.

For a variable descending width $h$ against a fixed
grid the restored weights on smaller cells are
$|w_{h,X}|a^2 h^{-2}u^4$. Their sum at fixed $h$ is
bounded by Schwarz using the two-norm budget on
$w_{h,X}$ and the counting two-norm on the fixed
compact support, padding the fixed cells as needed.
There are $C(1+\log y)$ such widths since $D_0^4\le y$
eventually. For $ah<y^{-5}$ against another class the
absolute price per cell is $C\sqrt y |w_{h,X}|(ah)^2$.
Rotate all roots except the fixed corners or ray
anchors. At distinct remaining roots the cross
integrals vanish, as the local columns are equivariant.
The squared sum costs at most $C y(ah)^4$ also at the
bounded number of excluded roots by Schwarz. Sum the
norms geometrically. This uses neither a small-cell
hypothesis on the profiles nor cancellation between
different widths.

## Local rows and rays

For local pairs use [the numerical and variance
bounds](moments.md). For a grid or ray against a
local column take the squared average on a full
cell or compact ray box. Take $au\ge y^{-5}$ as
above. For monotone paths use
$D_*=\lceil a^{-1/2}\rceil$ and charge
$C(D_*/u)^4$ for nearby endpoint pairs. Otherwise
the stretch between $D_*$ and $2D_*$ steps back on
the longer path misses the other path and both
stencils by [the distance argument](incident.md).
There are at most $C(a^{-1/4}+1+\log n)$ runs, so
some such interval has length greater than $h_*$.
For the centered path use instead the triple test
above and exclude the $C(1+\log n)$ lines of the
second site, also its local stencil bonds. The chosen
interval stays at distance at least $v/4$ from the
first site. In these estimates a factor $C y$ covers
both local suprema, harmless with the $y^{-30}$
smoothing error and the exponentially small discarded
fractions. When padding a cell much larger than
the compact box the extra $C(1+D_0)^2$ is harmless
by delay.

For distinct ray anchors $A,B$ in physical units put
$\eta=1/\lceil a^{-1/4}\rceil$, $r=\sqrt\eta$.
At fixed second site remove the $r$-tube of the line
$AB$ and the points $X$ whose midpoint $(A+X)/2$
is within $r$ of either second-site segment. A ball
cover of the line portions costs $C r^3$ in four-volume
and in $a^4$ times counting measure. The distance
of the midpoint from the line $BX$ equals
$|A-B|\operatorname{dist}(X,AB)/(2|B-X|)\ge c r$
by the area identity. The parameter step containing
the midpoint stays within $C\eta$ of it. Some axial
run has length at least $r\eta/(2a)-2>h_*$.
It is single by monotonicity. This gives squared
error $C(r^3+y^{-30})$. For equal anchors the
transports agree exactly.

For a ray against a grid of physical width $u'\ge y^{-5}$
remove strips of width $\eta$ at the anchor on axes
1 and 4, costing $C(\eta+a)/u'$. In the middle
third of its parameter steps there are at least
$1/(4\eta)$ first-axis runs of length at least
$\eta^2/a-2$, with distinct rounded times. The grid
path at the same site excludes at most $C(1+\log n)$.
For each candidate, a prescribed time of a run at
the second site restricts the first-site time to
an interval of length $C a$, since its parameter
coefficient is at least $1/4$. Summing the discarded
fractions costs $C a\eta^{-1}(\eta^{-1}+1+\log n)/u'$.
A surviving run gives $C y^{-30}$. Restoring all
weights proves the mixed bound.

## Summing the mixed replacement

For either [centered](births.md) or [restored](incident.md)
readings on the moving output,

$$
 e^{C'A_t}\mathcal Z_{\rm ref}^{-1}
       \int\|\mathcal Y-\widehat Z T\|_r\,d\mu
                  \le C_R y^{-1/100}.
$$

For centered grids only use $C_R(a^\epsilon+y^{-6})$.
First apply the bounds for those readings before any
graph projection. Restrict to the invariant event of
bounded counting squares of all local columns on the
fixed compact support. The complement costs $C a^{5/2}$
in $|\rho_t|$. Both exponentials cost at most
$e^{C_R\sqrt y}$ there by the deterministic skew Gram
bound on the common centered part, with bounded fixed
blocks for the replacement.

On the event factor off the common centered-path
exponential including all births. Its fourth orbit
norm is at most $A_R$ by [the orbit calculation](births.md).
Every other exponent entry has at most one variable
path argument, so its orbit $q$-norm is bounded by
$C\sqrt q$ for $q\ge2$. The sum of the two remaining
absolute exponent norms exponentiates with bounded
fourth orbit norm by the series with terms
$(C_R\sqrt{1+l})^l/l!$. Interpolate the exponents
and use Hölder with powers $4,4,2$ for the common
factor, this exponential and the differenced form.
The last uses the proved mixed bound and the sum
of radii. The price before the outside multiplier is
$C_R K'_t y^{-1/80}$. The fixed exponential costs are
at most $y^{1/1000}$ after delay. This proves the stated
comparison. For grid families use the stronger mixed
bound without the restriction event.
