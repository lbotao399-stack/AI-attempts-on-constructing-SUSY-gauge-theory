# Independent transported clovers with rays and all counting weights

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2 and E08.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3854b445723dc42df7d2602ccdbc5ff6c3feaca7**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the massless trajectory and period assumptions of WardLimits. This estimate concerns the additional independent even sources of Edge (1) in that trajectory.

* [Edge](overlap_edge_target_dec23.md)
  **73cfa5305660856a9575bb1f6826729fc9cf01fb**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Count](overlap_local_ward_count_dec28.md)
  **6fe99629fe49e47eff333bb7e856a4a6966047c8**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [RayWard](overlap_measured_rays_dec27.md)
  **d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**.
* [LocalRead](overlap_local_ward_readings_dec28.md)
  **e90368c5a4c856c79242d5b5336c6ac79f386690**.
* [Distance](overlap_local_ward_distance_dec28.md)
  **e2ebc0a658ad29f2ec5db2085a10679af877c004**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Odd](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [RayPaths](overlap_measured_equation_dec27.md)
  **4176abbab4ec5cc80c06d387ef0397be6650cba0**.
* [Remainder](overlap_equation_gauge_dec27.md)
  **232e958729f7372077482b5c6c944956b7b68348**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [DD](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Near](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Separated](overlap_local_ward_separated_dec28.md)
  **f95ac7e577aa2c0c487724bbaecdda9f9cf1dc55**.
* [WardLimits](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Support](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.

## 1. Slots and placement

Use $a=a_N$, $M=a_0/a$, $y=x_N$, the bare
$\beta=\beta_{\rm bare}=4/g^2$ of Table §1,
period $d$ and retained
level $t$ of Separated. Add to its list
any fixed number of the curvature rows of
Edge (1), in arbitrary positive planes $p$.
Use in a cell the fine sum
$$
       a^2\sum_{\substack{v\\\mathrm{fine\ sites\ in\ cell}}}
           f(av)\,R_v\,\frac{F_p(v)}g .                            \tag{1}
$$
Here $f$ is a bounded deterministic profile,
$R_v$ the adjoint transport to the lower
corner, $F_p$ the four-leaf clover of Edge
§2. The path outwards has lengths
$$
 v_2,\ v_3,\ (v_1-P)_+,\ (v_4-P)_+,\ \min(v_1,P),\ \min(v_4,P),
                    \qquad P=\lceil\beta^{14}\rceil
$$
in directions $2,3,1,4,1,4$, using offsets
from the corner in this display and positive
part. Take the original width $1/32$, or
any of the fixed positive widths of Schedule
§1 with its common origin. Keep the corner
indices for the final reading. Including
all cells in a fixed box costs a fixed
factor. Write $Y$ for this type of path
only. These are independent labels even
when the plane and test coincide. A local
column paired with a fermionic slot of
Table is a different source.

Use the same expansion into scalar forms
and unpaired labels as Near (1)–(2). Keep
(1) here as an external even multiplier
on **every** part, with no cutoff on
its distance from any other argument.
The power $a^2$ per site does not give
a uniform absolute site sum. We bound
it before using any signed comparison
for the older list.

For comparison see [the mixed curvature audit by /root/944_ward_scope](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E16-2-curvature-enlarged-Family-mixed-path-critical-pair-vertex-repair-dec27.md),
blob **a1a969089a7887484af1d2e0267113de91d3d8e4**, §§1, 3, 6–7,
on vertex counts, common terminal
stretches and counting norms. We give
the argument with Endpoint §2 and the
original microscopic insertion. All
unpaired fermionic sites have the
positive margin of Separated §1 when
a physical row is present. Thus we do
not need a count for a shifted endpoint
created by consuming that row. Its direct
incidences are retained by Near (4)–(5).

Fix the scalar positions of Count §1,
including all gauge averages. Denote
the number of unpaired **fermionic**
paths by $m$, the number of those used
for output multiplications by $j$.
Unpaired local directions remain
separate. With one linear insertion,
the part with an unpaired fermionic
path, an unpaired local direction or
a mismatched scalar ray has bound
$$
             C_{t,d} a^{1/20}                                      \tag{2}
$$
in the projected variation of Networks.
The same holds for any part where the
$Y$ positions cannot be partitioned
into pairs of mutually witnessing ends
in Endpoint §1. For the physical gauge
equation the estimate Separated (2)
continues to hold. With no microscopic
insertion and the physical reading at
$t$, the conclusions of (2) hold in
variation on the measured graph without
a separation requirement. Constants
can include all fixed data of Count
and Separated, including retained
polynomial lists at fixed $t$. These
claims are on the original integral
at each assignment of the scalar
and unpaired labels, after summing
their sites with the stated weights.
Numerical bounds using exceptional
sets below will indicate the order
of those sums.

## 2. Count before estimating the insertion

At each $Y$ the terminal tensor is
covariant on its own stencil and
$\|F_p/g\|\le C(1+y)^C$. Its root
is a fixed extra root. In the rotation
of Count §1 all terminal tensors still
cancel the rotation there, also for
a zero path. Thus a singleton root
of the variable tree list can use
the additional finite list of $Y$
roots. It cannot use all possible
$Y$ terminal sites. At fixed scalar
positions, group the variable roots,
sum their weights as in Count, and
use bounds uniform in their values.

Use the test of Endpoint §§1–2 jointly
on all $m$ paths and all $Y$'s, at
$D_*=\lceil y^6\rceil$. The extra
clovers occupy finitely many fixed-size
windows once positions have been
specified. Exclude these windows when
selecting bonds, including the window
at the terminal end of the path under
test. In the short-path case use the
just stated covariance. For a longer
path used once, the continuation
past the incidence line in Endpoint
§2 is outside that path. Keep the
windows even on this continuation.
There is still room for every reserve
of Source §2. This gives the endpoint
test without counting a path's own
terminal stencil as a witness. The
cancellation uses the whole adjoint
and all repetitions of each through
product. As in Count it holds with
the unpaired local positions expanded
only in the errors. The removed part
costs $C_K a^K$ for every fixed $K$,
also for all new site sums by starting
with a larger power. The same reasoning
allows zero microscopic letters and
windows when there is no insertion.

Choose one witness arrow per vertex,
including a possible arrow to a fixed
end. We give exponents of $a$ allowing
a common factor $C(1+y)^C$. We temporarily
omit the output gains $(3/2-\epsilon)j$
in Count §1. A $Y$ has weight at most
$C(1+y)^C h^{-2}$ with $h$ its width
in bonds, $c/a\le h\le C_d/a$.
An ordinary path has the additional
$\sqrt a$ of Count (1). A ray uses its
full counting box. In successive deletions
of vertices of indegree zero the lower
exponents are therefore
$$
       \begin{array}{c|ccc}
          &Y&\text{fermionic grid}&\text{ray}\\ \hline
    \text{arbitrary target}& 7/4 & 3/8 & 9/4\\
    \text{polynomially many ends}& 2 & 1/2 & 5/2 .
       \end{array}                                                  \tag{3}
$$
Indeed an arbitrary target has at most
$C(1+y)^C M_0$ available sites, with
$M_0=\lceil a^{-1/4}\rceil$, and on
a grid of width $h$ the site count is
also bounded by $C h^4$.

For a cycle of length $b$ containing
$k$ fermionic vertices and $r$ rays,
drop the outgoing arrow of a smallest
width. With widths listed in increasing
order, its unrestricted count obeys
$$
       h_1^4 \prod_{\substack{1\le l\le b\\\mathrm{cycle}}}h_l^{-2}
        =\frac{h_1^2}{h_2^2}
                   \prod_{\substack{3\le l\le b\\\mathrm{cycle}}}
                            h_l^{-2}.                              \tag{4}
$$
Only arrows into rays cost the extra
$1/4$. In particular all cycles have
nonnegative power. In a cycle with
a $Y$ and $b\ge3$ the largest width
is at least $c/a$. Thus the power
is at least $2+k/2-r/4\ge2$. This
argument needs no common lift around
a cycle. A $Y,Y$ two-cycle costs
power zero. A $Y$ with a fermionic
grid in a two-cycle gives at least
$1/2$. A $Y$ with a ray in a two-cycle
gives at least $1/4$ so far.

## 3. Terms with unpaired paths

A deleted $Y$, a deleted ray or a
cycle of length at least three with
a $Y$ suffices even against the
absolute linear cost $M^{1+\epsilon}$
of Count §5. Otherwise consider a
$Y$ and ray two-cycle. Fix **all**
other ray sites, including those in
the scalar entries. No deleted ray
feeds this cycle, so none of these
unpaired ray sites is in its component.
Count §3, proof of (3), applies to
the selected ray. All further grids
and clover stencils together use only
polynomially many lines, for arbitrary
choices of their sites. They cannot
occupy the distinct middle lines off
that exceptional set. In particular
the exception is independent of all
the grid choices. Sum the grid branches
feeding this cycle by (3), then its $Y$
by the arrow into the ray, then the
ray over the exceptional volume. The
power from the two-cycle is at least
$$
                 2-\tfrac14+\tfrac52-4+\tfrac94
                                  =\tfrac52 .                     \tag{5}
$$
The other components still have their
own counts. This use of (5) needs only
one such cycle, even if there are
others with the same anchor.

Now every $Y$ is in one of the two
kinds of grid pairs. To use the
remaining estimates sum over possible
choices of these disjoint pairs,
fixing their sites temporarily.
The only position restrictions defining
a given such list are their reciprocal
arrows. Use the unsigned count of
each list for bounds. A disjoint
assignment, if needed, takes the first
available list in a fixed ordering.
Equivalently use the finite union by
inclusion and exclusion. All applications
to coinciding lists below use only
deterministic restrictions on fixed
path sites, **never** on the later local
rows. The mutual-arrow conditions for
$Y,Y$ cost at most a polynomial in
$1+y$, independently of any other
positions. For $p$ disjoint mixed
$Y$ and fermionic grid pairs we have
the additional power $p/2$ from (4).
Their fermionic coordinates are still
part of the ordered word. All the
remaining $m-p$ paths can use their
ends as fixed witnesses.

Here are details on the use of this
count with (2).

* If there is still an unpaired ray,
  apply Count §§2–4 to the remaining
  $m-p$ paths. With $p>0$ a deleted
  ray suffices. Otherwise its cycle
  on this remaining list already
  supplies at least $3/4$ by Count
  (2), giving at least $5/4$ including
  the mixed pairs. With $p=0$ the
  only extra data are reciprocal $Y,Y$
  pairs. Their restrictions can be
  imposed **before** any scalar site
  is summed. At these fixed pairs the
  added products and stencils have
  polynomial run count, so Count §4
  applies verbatim. In its two-ray
  case one may still impose the two
  reciprocal ray restrictions without
  any scalar site, then use Count (4)
  on a mismatched scalar ray. For the
  common-prefix term use its two original
  centered coordinates and Networks (1)
  with the fixed additional products,
  or Distance (1) for local directions.
  This proves the same positive powers
  as in Count §5.
* With no unpaired ray and a mismatched
  scalar ray, take its exceptional set
  in Count (3) with the other scalar rays
  fixed. At any such scalar positions
  the entire path count in §2 and the
  root sum are at worst polynomial.
  Thus Count (4) gives at least $9/8$
  before the absolute linear cost. For
  $Y$'s this argument can be made before
  choosing any pairs.
* With no remaining rays, remove the
  nonaxial representatives as in
  Networks §4 with all extra runs and
  stencils fixed. Reapply the witness
  test on the remaining marginal to
  **all** paths. The new ends have
  polynomial count. Equations (3)–(4)
  now give at least $m/2$ for the
  whole list. With an unpaired local
  direction apply Distance (1), keeping
  the measured coefficients at the fixed
  positions. For $m=1,j=0$ and no
  local direction use Distance (2)
  with that one site, whether or not
  it has a reciprocal $Y$. For $m\ge2$
  or $j\ge1$ use Networks (1). The
  exponent is bounded below as at the
  end of Count §5. With $m=0$ and no
  local direction the only configurations
  requiring further treatment are sets
  of reciprocal $Y,Y$ pairs.

In particular the margins in (2)
survive all the polynomial losses.
These uses of the linear bounds include
the surface row and additional stencils
of Count §5. With no microscopic
insertion use Retained (1), dropping
the distance gains, and (7) there at
the prescribed output multiplications.
Use LocalRead (1) with no insertion
if local directions remain. Already
at (3)–(4) each unpaired path pays
at least $1/4$ and each further
unpaired local list pays at least
$4/5$ up to arbitrarily small losses.
Use Count (4) on mismatched scalar
rays as above when there is no
unpaired ray. No absolute value of
a sum of local directions has been
estimated by absolute values of its
individual sites in these main terms.

For precision concerning the pair
designation, if any $Y$ lacks an
assignment in a system of disjoint
$Y,Y$ and $Y$ with grid pairs, every
witness system has a costly component
in (3)–(5). If such an assignment exists
use the chosen reciprocal pair arrows
first. Any other vertex retains its
own witness, possibly into this list.
The count on the remaining paths
is then valid without any restriction
to the first assignment. In particular
when $p=0$ is possible take this case
first. Its defining condition uses
only the $Y$ positions. This avoids
using a scalar-site restriction in
the exceptional two-ray argument.
On the last marginal in the third
case, the position partition can
instead be dropped for the count on
the full grid list. All estimates
at fixed positions keep the indicated
local rows intact.

## 4. The gauge equation

Use the signed combination with the
surface in Separated §3, before taking
either the successful or the failed
part separately. On the part with
no direct hit, apply §2 at fixed
positions before cutting the long
intervals. Include the clover stencils
by their actual individual links and
the six runs as products in the common
subdivision in RayPaths §4. Their
number is bounded at each such tuple.
The same $C(1+y)^C M^{1/4}$ bound on
the short bonds and near roots holds.
The set still does not involve the
unpaired local positions. On far
roots there is no derivative of these
new products on the remaining marginal.
All their read bonds have been included
or integrated out. Use Separated §3
and Remainder §2 with the same
mask derivative. The absolute costs
of all original expansions have only
a further fixed power of $M$ for the
tail errors.

On near roots the power to pay is
$3/4$, up to arbitrarily small losses.
Use §2 on the original restrictions.
With an unpaired local direction,
$j\ge1$ or $m-j$ even, the three
respective arguments of Separated
§3 still suffice since no path
component has negative power. With
no such gain and $m=1$ the single
centered site is separated from the
physical coordinates. Use Retained
(1) on that coordinate as there. For
$m\ge3$ first set aside (5) and all
deleted rays by their own bounds.
In the other cases the power before
paying for the roots is at least one.
Indeed a cycle with a $Y$ and length
at least three already gives two.
Remove $Y,Y$ pairs and let $p$ be
the number of mixed grid pairs.
Their power is $p/2$. The remaining
paths give Count §2 with $m-p$
paths at fixed pairs. At $m=3$ the
four lower bounds in order of
increasing $p$ are
$$
             1,\qquad \tfrac12+\tfrac34,\qquad
                  1+\tfrac38,\qquad \tfrac32.
$$
They remain at least one for $m>3$.
The direct hits with separated
unpaired sites use only tails, as
in Separated §2.

This proves the $C_{t,d,I}a^{1/40}$
bound on the combined row. For the
subtracted surface with unpaired
labels or exceptional paths use (2).
On the remaining $Y,Y$ pairs fix
their sites with their polynomial
count. To bound that surface it
suffices to reduce the pairs to
the scalar comparison, then use
Separated §3 on the unchanged
surface, exactly as for the linear
rows. The pair reduction and the
resulting full gauge-equation
bound are given in the next proof.
No separate estimate on a derivative
of an arbitrary Borel function has
been assumed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
