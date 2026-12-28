# Counting path ends at all nested widths on the original graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3854b445723dc42df7d2602ccdbc5ff6c3feaca7**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the inputs of the following estimates on the common real trajectory.

* [Endpoint](overlap_measured_endpoints_dec27.md)
  **95053738d7184cde5fc35e2dade4b754733fb6aa**.
* [RayWard](overlap_measured_rays_dec27.md)
  **d53fcc5eb5320dcacf0f04fe59bc8a1c1563ffb1**.
* [RayRef](overlap_measured_rays_review_dec27.md)
  **ffd4f1e7b2d9c28dca4d49f158293f1ba46359b2**.
* [Rays](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md)
  **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
* [Networks](overlap_measured_networks_dec27.md)
  **87fce4392b9473174e14d323c690590e144650d0**.
* [Source](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [LocalRead](overlap_local_ward_readings_dec28.md)
  **e90368c5a4c856c79242d5b5336c6ac79f386690**.
* [Distance](overlap_local_ward_distance_dec28.md)
  **e2ebc0a658ad29f2ec5db2085a10679af877c004**.
* [Nested](overlap_measured_nested_dec27.md)
  **907afb36d315d9771b3f07f3d11f3f81864091a0**.
* [Profiles](overlap_division_profiles_dec24.md)
  **4944a3e51a6941f607060b420a0d189d982d270e**.
* [Family](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Joint](overlap_division_joint_dec24.md)
  **a6eabf5dfdace4684494449f516d7c7c81bdc2af**.
* [Ordinary](overlap_joint_schedule_ordinary_dec26.md)
  **661f48fbbcb25b807c71b6268f17e5e6370aefa1**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Table](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Averages](overlap_reconstruction_averages_dec27.md)
  **1f1bea2ee7e6304f2bd9331ce4772bb3f89e8c82**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Retained](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.

## 1. Expansion and root rotations

Work at the fixed $t,d$ of Networks on the
graph $W$ of Averages, with its invariant
output tests. Use the fine spacing $a=a_N$,
ratio $M=a_0/a$ and running parameter $y=x_N$.
Use the elementary rows of Schedule §§1,5,
including both square budgets of Family (3),
the unblocked and shrinking rows, the four-
and six-run fields, fixed-anchor rays and
local columns. Include the common birth noise
where prescribed. Keep also the gauge averages
of Averages §1 and bounded Borel tests of the
common measured products. For the following
bounds allow arbitrary bounded deterministic
site factors in the elementary profiles, in
particular on the fine part of a given
constant-cell row, with its independent
noise term kept separately. Deterministic
means before testing by the common Borel
array on $W$. At fixed positive widths one
can expand the finite coordinate lists
before such a test.

Use the expansion of Nested §2 **with no
direct hits on the single physical row**.
This means that (2) there is retained,
with no alteration of its actual mixed or
birth entries. We consider the path positions
before any comparison, for the following two
purposes.

* On a full linear $U$ of Force §1 use
  its absolute bound (2), or Networks
  and Distance after simplifying paths.
* On the full gauge equation use the fixed
  site estimates, cuts of long products
  and weak link derivative of
  [RayPaths §4](overlap_measured_equation_dec27.md)
  **4176abbab4ec5cc80c06d387ef0397be6650cba0**.

An unpaired **path** is a remaining ordinary
centered row in the microscopic word or
a row in the output multiplications, with
one transport from its site. A local
singlet contracted at its own site is
handled separately. Let $m$ count the
unpaired paths of which $j$ are output
multiplications. The weights before
any output gains are bounded by
$$
 \sqrt a\,|w_{h,X}| h^{-2},\qquad
    \sum_{\substack{h,X\\\mathrm{widths,\ roots}}}
                             |w_{h,X}|^2\le 1                      \tag{1}
$$
for an ordinary tree row, up to the fixed
norm of its test. Here $h$ is its side in
bonds and $X$ its root. This includes the
actual site profiles of Profiles (2).
There are at most $C(1+y)$ choices of
$h$. For an equation multiply by $a^{-1}$.
Each prescribed multiplication gives
$a^{5/2-\epsilon}$ up to a constant in the
estimates cited above. Thus we add at
least $3/2-\epsilon$ to the power of $a$
per such multiplication. The extra grids
have (1) with a fixed bound as in Ordinary
§3. A ray has ordinary weight $C a^{5/2}$
and a single fixed anchor. For **counting**
use a box of side between $c/a$ and $C_d/a$
as in that section. No grid formula for
its transport is intended.

Expand every scalar entry of Nested (2)
by site. Its total absolute weight is at
most $C(1+y)^C$, with an additional $a$
for the ordinary fine half form. Indeed
for one tree width $h$ the site envelope
$|w_{h,X}|h^{-2}$ has counting square norm
at most one by disjoint cells. Sum widths
by Cauchy–Schwarz. The path and local
envelopes $C a^2(1+y)^C$ have at most
polynomial counting norm as well. Two
such lists at the same site use counting
Cauchy–Schwarz. For the common birth entry
the extra $a(\min(h,h')-1)/2$ is bounded
at fixed $d$. The gauge average weights
have bounded absolute sum. Throughout
the proof a factor $C(1+y)^C$ is allowed
on the counts, including fixed degrees,
spins, and the four-dimensional sites in
each ball of radius $C D_*$ with
$D_*=\lceil y^6\rceil$.

With scalar positions fixed, rotate first
at all fine sites which are roots of the
$m$ remaining paths. A root occurring
only once must be an exposed end of
one of the fixed products or slots.
Indeed all local columns, including
output hits, are singlets, and a through
rotation cancels. The output test is
invariant. This is the root argument of
Endpoint §4 and Ordinary §3, with the
full product on an uncut ray. Thus there
are only polynomially many possible
singleton roots even in the presence of
nonaxial polygons. The turns of one
read product are not exposed indices.
For each class of equal roots of size
at least two, sum the product of weights
over that root by counting Cauchy–Schwarz
on two factors and the unit supremum
on the rest. Sum singletons on the
polynomial list. This pays the root
weights at this stage, provided the
subsequent counts are uniform over
the roots. Keep the actual roots fixed
for all position counts. All constants
below have the same uniformity.

The endpoint test of Endpoint §1 applies
with the unpaired **local** directions
left off the witnessing list. For a path
shorter than $D_*$ its root rotation is
unchanged since each such local contraction
is invariant even at the same site.
For a longer path use Endpoint §2 with
the other products split at collinear
ends. The extra fixed-size stencils and
first-column windows are avoided when
selecting bonds as in Distance §4.
They need not avoid the last $D_*$
bonds themselves. The argument for a
free path expands the local positions
only in the error. One can therefore
choose the surviving position set
independently of these positions.
Include any extra fixed gauge products
or fixed scalar sites as witnesses.
All discarded errors here and below
can be taken $C_P a^P$ for every fixed
$P$ after summing sites. These applications
use Source §2 with the original finite
list of windows and polynomial costs
in $M$ exactly as in Networks §4.

## 2. Bounds before the linear or gauge row

Choose one witness per path, an arrow to
a different path or to a fixed list.
There are at most $(1+m)^m$ systems. As
in Endpoint §3, sum first over vertices
with no incoming arrow until just cycles
remain. There are at most $C(1+y)^C M_0$
ends in a fixed target, or in the fixed
list, with $M_0=\lceil a^{-1/4}\rceil$.
The count of a deleted vertex, including
$h^{-2}$, is therefore at most
$$
 C(1+y)^C h^{-2}\min(h^4,M_0)
         \le C'(1+y)^{C'} M_0^{1/2}.
$$
It supplies at least $a^{3/8}$ with (1).
If that vertex is a ray the power is
at least $5/2-1/4=9/4$. In a cycle of
length $b\ge2$ drop the arrow from a
vertex of smallest width. Its free site
count $C h_{\min}^4$ is paid by its
$h_{\min}^{-2}$ and one other inverse
square on the cycle. Hence with (1) the
power is at least
$$
                         b/2-(b-1)/4=(b+1)/4.                     \tag{2}
$$
If an arrow into a grid vertex is
retained the power improves by $1/4$,
because that target has polynomially
many ends.

The lower powers for $m=1,2,3$ are
$3/8,3/4,1$ respectively. For $m\ge4$
the power is at least $5/4$. Indeed
at $m=4$ a four-cycle gives $5/4$,
a three-cycle and a deletion $11/8$,
and two pairs or the remaining cases
at least $3/2$. For $m\ge5$ just
use $m/4$. The $j$ output gains
of §1 are still to be added.

With **no** ray among the $m$ paths
and no scalar entry still reading a
ray, first remove the nonaxial
representatives of $W$ as in Networks §4.
Reapply the witness argument to the
original remaining marginal, with no
removed tick ends. The same root argument
is valid on this marginal. All counts of
target ends are now polynomial, so the
power is at least $m/2$, uniformly in the
number of widths up to a polynomial in
$1+y$. This is Endpoint (3).

## 3. Removing a scalar pair containing a ray

Suppose a scalar factor contains a ray
which is not paired with its identical
transport. For equal anchor and common
endpoint the adjoint products cancel
exactly, with the original spin signs.
Otherwise, with all **other** ray
positions and $W$ fixed, there is an
exceptional set of the site of this
pair of fine volume at most
$$
                      C(1+y)^C a^{9/4}.                            \tag{3}
$$
Off this set the term can be removed
by the single free adjoint argument.
One can use (3) independently of the
positions of every grid path, even if
those positions depend on the first site.
Here and below fine volume means the
number of sites times $a^4$.

Here is the needed uniformity detail in
RayWard (1) and RayRef. Take two coordinate
displacements larger than $100a M_0D_*$
on the first ray. Failure costs
$C(a M_0D_*)^3$. Use a large axis for
the run, the other for distinguishing
all middle lines. Discard the coincidences
of RayWard (3) with all other **fixed**
rays and polygons, at cost at most
$C(1+y)^C a^{5/2}$. Polynomially many
straight runs on other grids and gauge
stencils, even chosen after this site,
cannot occupy a positive fraction of
the distinct middle lines. A local
column at the same site uses a fixed
stencil and makes no difference to
this count.

If the other path in the pair is a ray
from a different anchor at the same site,
a same-step meeting in the middle is
impossible by RayWard §1. For each
middle step $k$, summing the three
transverse conditions over $k'\ne k$
costs at most
$$
       C (a M_0(1+D_*))^3
        \sum_{\substack{1\le k'\le M_0,\ k'\ne k\\
                         \mathrm{other\ steps}}}|k'-k|^{-3}
                 \le 3C (a M_0(1+D_*))^3 .
$$
To prevent a free run there must be
such a meeting on at least half the
middle steps. Average the last estimate
over the middle steps and multiply by
two. This proves (3) without a union
loss over $k$ and without using the
other grids. The same reasoning for
a ray and a grid even permits an
arbitrary site of that grid path.

The weighted cost of (3) for a tree
against a ray is at most
$$
 C(1+y)^C a^2\left(a^{-4}a^{9/4}\right)^{1/2}
                             = C(1+y)^C a^{9/8}                    \tag{4}
$$
by the counting square bound of §1,
after adjusting the polynomial. All
other such scalar pairs have at least
this power directly. If the unpaired
paths are all grids, at fixed scalar
positions use §2 and then (4).
This order allows the exposed roots
available to singletons to depend on
the scalar positions. If there are
also unpaired rays, the use of (4)
below specifies which sites are
counted first.


## 4. The remaining short lists with at least one unpaired ray

We record the cases in which the power
of §2 need not exceed one, prior to the
linear estimate of Force. The following
refinements are for $j=0$. With $j>0$
the gains of §1 already suffice.

For $m=1$ a ray gives $9/4$ from §2.
For $m=2$ with an unpaired ray, a system
other than a two-cycle has a deleted ray
and the same power. The following estimates
on cycles are needed.

* With just one ray in the two-cycle,
  fix the scalar positions and all
  the roots. The ray site must belong
  to the exceptional set (3), since
  the second path is a grid. This use
  of (3) concerns the unpaired ray,
  with all scalar rays among the
  fixed list. At a given ray site
  the grid path has an arrow into
  that ray. Summing the grid site
  with its $h^{-2}$ costs at most
  $C(1+y)^C M_0^{1/2}$ by §2.
  Thus the two weights together cost
  at most a polynomial times
  $$
         a^{5/2} a^{-4} a^{9/4}
                     a^{1/2} a^{-1/8}=a^{9/8}.                     \tag{5}
  $$
  This holds also when the grid
  has bounded microscopic width.
* With two rays in the two-cycle,
  the reciprocal restriction can be
  imposed **without** any other
  positional test, assigning the
  remaining configurations to the
  preceding deleted-ray estimate.
  Hence a mismatched scalar ray can
  first be removed at cost (4) with
  these two rays fixed. The weight of
  the two-cycle alone is at most
  $C(1+y)^C a^{3/4}$. Now assume only
  exactly cancelling rays in the scalar
  factors. With distinct anchors use
  RayWard (5), paying its exceptional
  volume $C(1+y)^C a^{3/4}$ on the
  first site, and summing the other
  site by its arrow. This adds $3/4$
  to the preceding exponent. With
  the same anchor use RayWard (6)
  instead, adding $1/2$. Its surviving
  common prefix transmits the color
  metric with coefficient $1/3$ by
  the shared Haar projection in
  RayWard §3. On this term we keep
  the two original coordinates and
  the single short remaining piece.
  The other nonaxial polygons still
  have their original marginal.
  This leaves the graph of Networks
  with polynomially many added runs.
  Apply its even estimate (1), or
  Distance (1) if local directions
  remain. The full weight on this
  term is at most the original
  two-cycle weight. The projection
  is an operation on the original
  marginal at fixed positions, not
  a projection of either ray alone.

For $m=3$ the only bound in §2 not
strictly above one is a three-cycle.
If it contains a grid, at least one
arrow into a grid can be retained in
(2). With just one grid it has the
smallest width, using the full-period
counting box for each ray, and the
arrow **from** that grid is removed.
With at least two grids the conclusion
is immediate. This gives $5/4$.
For three rays use the following
arguments, with scalar positions fixed.

1. With a common anchor the elapsed
   length to any point equals its
   one-distance to the anchor in bonds.
   Along each arrow the length of the
   source is at most the length of the
   target plus $40D_*$. Going around
   the cycle shows that the two lengths
   on any arrow differ by at most
   $80D_*$. Its witnessing vertex is
   within $120D_*$ of the target site.
   Thus all sites are within $C D_*$
   of one another. A free choice of
   one and the polynomial counts of
   the other two cost at most a
   polynomial times $a^{15/2-4}$.
2. Otherwise some anchor $Y$ occurs
   just once. Use its ray to $X$.
   Outside fine volume $C(1+y)^C a^{3/4}$
   this ray has a free stretch **for
   all choices of the two other sites**.
   In detail, put $\eta=1/M_0$.
   Discard $|X-Y|\le\eta$ and RayWard
   (3) for the fixed list. On an axis
   of maximum displacement take three
   middle steps with parameters tending
   to $1/3,1/2,2/3$ from inside the
   middle third. Each run has at least
   $\eta/(2aM_0)-2$ bonds. If none
   of them is free, two of them meet
   one and the same other ray in bonds.
   The affine extrapolation of RayWard
   §2 applies with parameters apart by
   at least $1/10$, and gives a tube
   of radius $C\eta$ about the line
   from $Y$ to the corresponding other
   anchor. There are just two such
   tubes. Their volume is bounded by
   $C(\eta+a)^3$. This proves the
   assertion with the same lift margins.
   Drop the arrow from the selected
   ray in the cycle. Its full-period
   box has the same width as both
   others. The volume estimate adds
   $3/4$ to the power one of (2).

These computations bound the actual
unpaired ray configurations. All free
runs use the single-use assertion of
§1. If a system satisfies more than one
witness choice, count the union for
the numerical bounds, and use the
test on positions only once on the
signed coefficient.

## 5. Consequence at a linear insertion

Suppose every unpaired path site lies
at fixed positive physical distance
from the root support of $U$, and the
same holds for all unpaired local
directions. Use deterministic profiles
on these separated supports. For the
sum of terms with at least one unpaired
path or local direction, or with any
mismatched scalar ray as in §3, we have
$$
                 \boxed{\ \|\nu\|_{\rm inv}
                                  \le C_{t,d} a^{1/20}.\ }          \tag{6}
$$
The same applies to the surface term
of Distance §1 and to the additional
linear stencils of
[Limits §3](overlap_measured_limits_dec28.md)
**d032ce9b9835b93611b90a7210eb0ed6f75eec35**
with the scale and profile bounds there.
As always, no direct hits are included.

Indeed with a prescribed list of $m$ path
sites the absolute linear estimate is
$C_{\epsilon,t,d}M^{1+\epsilon}$
by Force (2), apart from the individual
column gains. With additional unpaired
local directions LocalRead §1 gives at most
$$
                  C_{\epsilon,t,d} M^{6/5} a^{4/5-\epsilon}
                              \le C'_{\epsilon,t,d}M^{1+\epsilon}.
$$
The estimates permit all scalar and path
coefficients at those fixed positions.
The additional stencils have the same
first-step costs, interval propagation,
windows and truncations as verified in
Limits §3. In particular the LocalRead
argument only uses the site and two-copy
bounds on this linear list.

All terms with unpaired rays have now
been estimated in §§2–4, either with
power at least $9/8$ before the absolute
linear estimate or by the even projection
on the common prefix. When there are no
unpaired rays, all mismatched scalar rays
are removed by (4) as stated there.
There are only a fixed number of scalar
pairs. On the remaining graph apply the
last paragraph of §2, retaining each
remaining scalar position in the
prescribed list. With unpaired local
directions use Distance (1). Otherwise,
for $m=1,j=0$ use Distance (2).
For $m\ge2$ or $j\ge1$ use Networks (1).
The net exponent is then at least
$$
                 m/2+(3/2-\epsilon)j
                         -\tfrac12((m-j)\bmod 2).
$$
For $m\ge2$ this is at least one when
$\epsilon\le1/4$, and for $m=j=1$
it is at least $7/4$. After absorbing
the finitely many small power losses,
all the estimates imply (6).
This proof is uniform on the stated
counting balls. It does not give
convergence on a moving sequence of
unit vectors.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
