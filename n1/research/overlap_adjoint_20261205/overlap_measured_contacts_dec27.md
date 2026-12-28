# The two direct equation hits on the differentiated overlap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **d183397cc627d42af73e3311c399e582060f92a0**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the same source order, real link integration and hypotheses as in Nested and Multipliers. All support distances below use the periodic maximum metric unless a path length in bonds is specified.

* [Nested](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [RayWard](overlap_measured_rays_dec27.md)
  **d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**.
* [Multipliers](overlap_measured_multipliers_dec27.md)
  **ab21819a453e1498cd014168078bfd910d1b83b1**.
* [Averages](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Hits](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Cells](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Odd](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Cover](overlap_coincident_marks_cover_dec26.md)
  **87856cdc0193ef70861945142f15425da0555f2b**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Local](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Means](overlap_folded_means_dec24.md)
  **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
* [Measured](overlap_spectrum_limits_dec25.md)
  **2f19428dc3e6a3ba6589a983ed6b1277fa321221**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Graph](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Support](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Gauge](overlap_reconstruction_gauge_dec27.md)
  **fb0e5f8981cf2e1048ae598790fa05f0cf3d3c9a**.
* [Block](overlap_reconstruction_tied_dec27.md)
  **044669d66363ac6297c56219124327b2c4d32600**.

## 1. The critical coefficient

Take the term $\nu_2$ of Nested §1, including
the fixed-anchor rays of Table. Thus exactly
two direct equation hits have been taken on
the cubic row and there is one microscopic
centered coordinate left. Keep all other
elementary slots in the actual scalar
exponentials, all gauge averages and the
common root restriction when used. Keep
$W$, the full output at $t$ and history $A$
in the projection of Networks. At fixed
period $d$ and fixed sufficiently large $t$,
$$
                    \boxed{\displaystyle
 \|\nu_2\|_{\rm inv}\le C_{t,d}e^{-c y^{1/5}\log y}.}               \tag{1}
$$
Here $a=a_N$, $M=a_0/a$, $y=x_N$,
$D_*=\lceil y^6\rceil$, $h_c=\lceil y^{4/3}\rceil$.
This is a bound for the original signed
coefficient. No contact term has been set
to zero by a choice of extension.

Use Multipliers (3), then fix the positions
in its $Y_1$. The prescribed walks are
$W$ and the additional products on the
ternary grid with side $h'$ of Multipliers.
We retain only the specified products, not
a full grid at that width. Their number
of straight runs is at most
$C(1+y)^C(1+\lceil a^{-1/4}\rceil)$ and
their total length at most $C(1+y)^C/a$.
The extra factor $a^{-1/4}$ in the count
is needed only for the polygons. The
**exposed ends** of these products are
polynomially many in $1+y$, since internal
turns of a polygon do not expose indices.

For each assignment of the two hits use
the kernel estimates of Hits §2 with the
same truncations. By Hits (7) the cost
with chain lengths above $\lceil\sqrt y\rceil$
is bounded by $C e^{-c\sqrt y}$, including
any bounded tests here. Indeed (7) uses
Odd (2) with the absolute envelopes of the
kernel coefficients before summing over
relative offsets. We can therefore take
the two hit sites and the unpaired slot
within $C\lceil\sqrt y\rceil$ of the root,
with all local gauge dependence of the
differentiated stencil in that window.
The hard root test is included there as
in Hits §3.

For an exceptional set of fine volume $v$
in the possible first hit sites, use Odd
(3) instead of (2). This costs at most
$$
   C_\epsilon a^3 M^{1/2+\epsilon}(v/a^4)
               M^{-3/2+10^{-6}}
          \le C'_\epsilon v a^{-10^{-6}-\epsilon}.                 \tag{2}
$$
This applies also to restrictions depending
on the relative offsets when the volume bound
is uniform. All charges and spin assignments
are estimated separately. Use (2) to exclude
a $1000D_*$ neighborhood of the prescribed
walks, their endpoints and fixed corners
of the additional four- and six-run tags.
Its volume is at most $C(1+y)^C a^3$ by
the length count. All discarded sets below
will have $v\le C(1+y)^C a^{1/4}$, costing
at most $C a^{1/5}$ in (2). At a free
stretch of $D_*$ bonds apply Source §2
with the microscopic window excluded as
in Endpoint §2. This costs any requested
power of $a$ even after summing roots.

## 2. Taking the remaining graph out of a local singlet

The following operation will be used after
the two hit colors have been projected.
Suppose the remaining local factor has
one original coordinate and its coefficient
is a singlet together with that slot, in a
ball of radius $C D_*$ in fine units. Read
it in the projected output. The remaining
walks are the prescribed ones in §1,
possibly with $C(1+y)^C$ additional
products on the $h'$ grid.

Apply the proof of Averages (6) with
$B=7$. Here $h'\ge y^{20}>y^{7+8}$
and $h'\le h$ with $h$ the moving side
of Graph. At the passage step use the
one microscopic coordinate and window
instead of a physical row, with its
polynomial absolute costs. On a straight
stretch of $\lceil y^{13}\rceil$ bonds
one can avoid the window and still select
$D_*$ bonds. Rotations at the free ends
of the remaining short products preserve
the whole local singlet and the projected
output test. The proof therefore gives
the actual joint Haar image of all the
remaining products times the original
local coefficient on $A$ alone, up to
$C_P a^P$ for any $P>0$. In particular
this comparison is valid separately
at each chosen position. All resulting
Haar factors, including any ordered
connectors of the two hits, can be read
by a functional of norm bounded by the
original test envelope times a fixed
color constant. Neither a translation
invariance assumption on the output nor
a change of its observing grid is used.

## 3. Ray and ordered grid geometries

All references to the two sites use the
common lifts. A change in a spin frame has
its prescribed sign on each transport.

**Rays.** If one path is a ray and the
other is a grid or a ray with a different
anchor, use RayWard (1). Its exceptional
set fits (2), and elsewhere a free single
adjoint has mean zero. For the same anchor
apply RayWard §3. The sites are within
$C\sqrt y$ bonds of one another, so either
there is again a free stretch or a common
prefix can be averaged. In the latter case
use Cells (6), the two adjoint metrics
divided by three. Orthogonality cancels
the earlier common rotations. Only a
straight residual piece of at most
$C\lceil\sqrt y\rceil$ bonds remains with
the differentiated stencil and the one
slot. Its contraction is a singlet, so
use §2 and keep this short term for §5.

**One tree and one extra grid.** Use
the time interval in Nested §4, chosen
at the site of the four or six runs.
The other site is now within $C\sqrt y$
of that site. For
$B=3^{\lfloor\log_3(M)/4\rfloor}$ the
lower places of the tree are still
confined to the last $B-1$ units of
its own time displacement. Thus they
cannot reach the interval between $4B$
and $3B$ back from the extra endpoint.
Every earlier time run still has first
coordinate divisible by $B$. The same
exceptional volumes work, even with all
the polygon runs included: each prescribed
parallel run blocks at most one of the
moving first coordinates, now at cost at
most $C(1+y)^C a^{3/4}$ in total. The
remaining single adjoint averages to zero.

**Two extra grids.** Write
$P_0=\lceil\beta_{\rm bare}^{14}\rceil$.
Discard $10P_0$ layers at the fixed
cell faces of both tags. Four against
six has the single penultimate first-axis
run of length $P_0$ at the six-run site
time minus $P_0$. It lies away from both
corner times. The same moving-coordinate
exclusion applies. For equal prescriptions,
if the spatial coordinates of the two
endpoints differ, the long time lines
are distinct. For six runs these are
the lines at first coordinate reduced
by $P_0$. A stretch from $5P_0$ to
$4P_0$ back in time on one of the two
is not read by either short terminal
time run. The prescribed parallel lines
again exclude at most the stated fraction.
For two six-run paths with equal spatial
endpoints but unequal times the penultimate
runs are on distinct lines at their
respective times minus $P_0$, again
giving a single occurrence. These counts
apply for each fixed relative offset.

It remains to compare coincident sites
for six runs and equal spatial coordinates
for four. In the four-run case stop both
paths first at the earlier site. Set aside
the additional time segment of length
at most $C\lceil\sqrt y\rceil$. There
is now a common final time stretch in
the two paths, also in the six-run case.
Use its last $D_*$ bonds in Cells (6).
It is free of prescribed walks by §1.
This leaves a metric at the stopping
site with the short segment if present,
and the connector of the two paths to
the common site. Specifically, averaging
the common transport contracts the two
matrices on its incoming side, and their
product there is unchanged by reinserting
a common orthogonal suffix. Thus this
connector can be reduced exactly as
in Nested §4. For differing corner data
past the first axis in the reduced order
the surviving segment has positive fixed
physical length and a moving transverse
coordinate. Its overlap with the short
segment and microscopic window removes
at most $C(1+\lceil\sqrt y\rceil)$ bonds.
Use the same exclusions against the
prescribed runs, then a free stretch.
Otherwise only the fixed straight
connector of Table or identity remains.
It is on the $h'$ grid. Apply §2 and
keep the short singlet for §5.

## 4. Two actual trees

First use exact site rotations in the projected
reading as in Endpoint §2. When the roots
differ, each must be among the exposed ends
of the prescribed products. If either tree
has side below $M^{1/2}$ in bonds, the first
hit site must then be within $M^{1/2}+C\sqrt y$
of one of polynomially many exposed points.
This costs volume $C(1+y)^C a^2$.
When both sides are at least $M^{1/2}$,
discard a $C\lceil\sqrt y\rceil$ layer at
the faces of the smaller cells, of total
volume at most $C(1+y)^C M^{-1/2}$ by
summing the cells. Off this layer the two
sites lie in one smaller cell. Factor out
the actual connector from its corner
to the larger corner. All its runs are
on the $h'$ grid by the lower bound on
both widths. For the next step one may
also exclude the roots for which this
connector comes within $200D_*$ of a hit
site: its runs are on grid lines at
the smaller width $b\ge M^{1/2}$, whose
$201D_*$ neighborhoods have total volume
at most $C_d(D_*/b)^3$. Indeed each
small cell has a bounded number of edges,
each of length $b$ in bonds. The initial
face exclusion can equivalently be enlarged
to $1000D_*$.

When the two roots agree, view the
two paths as paths in the larger cell.
The missing higher digits are zero.
If this common root is not exposed, the
exact Haar rotation at that site already
projects the two root colors with Cells
(6). This step works also at width one,
and permits the common part of their
paths to be erased by orthogonality. If
the common root is exposed it is far
from the hit sites by §1. For different
roots the smaller one was also exposed.
In these latter cases use the argument
below with a common path starting at
the exposed root of the cell.

Use Source §4 in the common cell. Write
$v$ for the final common vertex, and the
two lengths from $v$ as $l_1,l_2$.
Their difference in absolute value is
at most $C\lceil\sqrt y\rceil$ by
monotonicity. The two suffixes cannot
share a bond. When the maximum length
is at least $2D_*$, use the last $D_*$
bonds of that suffix. They are free by
the exclusions above and the one-adjoint
average is zero. Otherwise in every case
requiring projection at an exposed root
the common path to $v$ has length greater
than $D_*$. Its last $D_*$ bonds give
exactly Cells (6) up to the requested
power error. In all cases left, the
only local transports are the two tails
of lengths below $2D_*$ contracted at
$v$ by the color metric. All operations
at the hit endpoints are still the actual
physical contractions. The one-coordinate
singlet lies in the ball required by §2.

## 5. The intermediate and short suffixes

After §2, if $\max(l_1,l_2)\ge h_c$,
the corresponding suffix is a monotone
single-use stretch. Use Odd (7) in the
sum with divisor $V_N=(d/a)^4$. Only the
kernel window of radius $C\lceil\sqrt y\rceil$
and the other unchanged path are needed,
besides the retained arguments. In detail
fix the two terminal and one residual
offsets from the physical root, and the
offset of $v$. For the two paths of length
below $2D_*$ the residues modulo the first
power of three above $4D_*$ determine
the digits on the low places, with at
most one initial partial run on a higher
place per tail. Its direction and length
also have polynomially many choices.
The widths themselves have at most
$C(1+y)$ choices. This is the pattern
count of Hits §3 and covers a common
root inside either measured grid. It has
no dependence exponential in a path length.
For each pattern take the allowed subset
of translations, including first-step
residues, cell assignments and all previous
exclusions. The norm-one functional
on the remaining output may vary by
translation after the Haar reading in §2.
The bound (7) of Odd includes the translated
coordinate, the other unchanged tail and
the original windows, with uniform constants.
Using Hits §2 on the chains, the total is at most
$$
  C_\delta (1+y)^C a^3 M^{1/2} V_N M^{-3/2}
              \exp(C_\delta y^\delta-c y^{1/5}\log y)
                                      \le C'e^{-c' y^{1/5}\log y}
$$
for $0<\delta<1/5$. This use is on the
summed translates. It does not assert
the same estimate for a fixed translate.

For $\max(l_1,l_2)< h_c$ and all the short
cases in §3 use the one-slot estimate of
Hits §4. To spell out its applicability, the
two tails or the single residual segment
have total length at most $2h_c$ eventually,
and the differentiated kernel has its
original chain, marks and hard decisions.
Including the local gauge dependence the
connected cover at radius
$b_N=\lceil(\log y)^2\rceil$ has at most
$C(1+h_c/b_N)$ balls. All coefficients
from the upper graph are now numerical
in the readings, with their absolute
weight bounds of §1. The remaining singlet
is odd, so no scalar extraction is possible.
At one prescribed placement use Cover
(2)–(6) with the single distinguished
occurrence as in Hits §4. One may sum
the resulting **total-root** bounds over
the original placements, retaining different
output tests on each. The initial factors
then cost at most
$$
 C_\delta a^3 M^{1/2} V_N
     \exp\{C_\delta y^\delta+C y^{14/15}
                                        +C(1+\log y)^2\}.
$$
Indeed $4/3-2/5=14/15$, and the first
$\lceil\log_2(2y^{2/5})\rceil$ steps of
Cover have been included in this bound.
Gauge derivatives act on boundedly many
letters and the indicated paths, with
polynomial losses, or use the held values
on failures. The other steps have the
one-input contraction of Local §2 on a
gauge-singlet odd increment. With the
omitted step ratios paid by Step, this
costs at most $C_\epsilon M^{-7/2+\epsilon}$
for every $\epsilon>0$. Thus the resulting
measure is bounded by $C_\epsilon a^{2-\epsilon}$
after taking smaller intermediate losses,
also with the fixed $t$ restoration. The
same estimate works at zero suffix length.
Together with (2), (3) of Multipliers
and the graph errors this proves (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
