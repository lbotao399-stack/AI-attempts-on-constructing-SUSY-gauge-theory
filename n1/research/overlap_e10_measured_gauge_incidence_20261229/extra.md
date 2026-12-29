# Local color columns and the other two grid paths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

The following extension of [Trees](trees.md)
and [Small](small.md) allows the **entire**
measured list of Old contacts §1. Use its
no-ray convention. Keep the full output.
Here there are extra incidences for the
other two grid paths and the local columns.

## 1. Instructions on the measured polynomial

Use [Columns (1)](columns.md), the path
choices of [Means §1](../overlap_adjoint_20261205/overlap_folded_means_dec24.md)
and the contraction table of
[Table §1](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md).
An extra path means a four-run or six-run
path. Count its two ends and every turn,
omitting repetitions on zero runs.
The turns use the actual six-run lengths,
including their dependence on the bare
coupling. For a set of points $D$ write
$$
                  G(D)=\prod_{v\in D}G(v),                        \tag{1}
$$
where $G$ is the factor of Small (2).
All masks are on positions, not on link
values. Use the same order of differences
as in Setting.

* Gauge averages follow Small. Unpaired
  columns keep the usual $G$ at their
  fine site, including local ones. For an
  unpaired extra path also use $G$ at its
  turns and other end, counting its fine
  site just once.
* Keep all births as given. In a scalar
  mixed entry or an ordinary fine half
  pair write $c$ for its actual color
  and spin entry **at the summation site**.
  Use the same position, profile and
  scale factors on all terms below.
  Two nested rows keep $c$.
* Two local columns use their actual
  contracted mean $\bar c$ on this
  site, plus $G(v)(c-\bar c)$ at their
  common site $v$. This has precisely
  the form of Small (2). The spin
  pairing and any factors of $a$ are
  unchanged.
* On any remaining pair put
  $$
                   \widehat c+G(D)(c-\widehat c).                  \tag{2}
  $$
  Use the Table connector with all the
  original signs for $\widehat c$,
  including its zero cases. For the
  fine half pair use this same
  color prescription before multiplying
  by its own spin tensor and extra $a$.
  Take as $D$ the ends and turns of all
  extra paths in this pair and the
  site of any local column in it.
  Thus a local column paired with a
  nested one uses just its own site.
  A nested path paired with an extra
  has its common site already in $D$.

Apply this prescription coefficientwise
at the original positions, with the
original unpaired-slot shuffles and
the scalar pairs from their exponential.
A measured position belongs to just
one pair or to the unpaired set. In (2)
the change is supported where a turn,
an end or a local read of **that pair**
is near a microscopic position. It is
not a change on every bond of the
paths. All masks on one elementary
assignment together have a bounded
number of factors independent of depth.
Their dependence on the physical
variables is smooth with uniform bounds
at fixed resolutions. Apply the same
rules on all sublists. In the absence
of microscopic positions they give the
original measured polynomial exactly.

**Proposition.** With these rules, for
the separated list in Release §1, the
conclusion of
[Old contacts (4)](../overlap_adjoint_20261205/overlap_breaking_multiple_contacts_dec28.md)
holds, including its $C a^{1/4}$
unpaired estimate. The full output
in this proposition includes arbitrary
joint Borel dependence on its history
from $t$ through zero and on $W$.
In particular there is no gauge
projection of the test on that history.

## 2. Geometry at fixed extra-path sites

Expand the scalar choices. At fixed
placements call an extra path **active**
if it is actually read, rather than its
comparison connector. Its ends and
turns have the gap by §1. The comparison
connectors of extra paths are fixed
positive-grid products or the identity,
when nonzero. They lie on the $u$ grid
for large $N$. A local read in a
nonconstant scalar branch has the same
gap. Local unpaired sums are dealt
with separately in §3.

We check that the argument of Trees §3
leaves windows **only** near these
gap-separated data or the old unpaired
sites. The distinction between off-grid
endpoints and actual turns matters here.

1. Remove the nonaxial polygon products
   as in Trees. There are still only a
   polynomial in $y$ number of prescribed
   straight runs. On a line off the
   $u$ grid, split the axial polygon
   intervals and the active extra runs
   at all their collinear ends. Identify
   inverses and repetitions. An interval
   of length at least $D_*$ between
   consecutive ends can be averaged as
   soon as its selected stretch avoids
   any other short data. In particular
   on a line with polygon readings we
   must allow for the lower portions
   of the nested paths before using the
   rotations. These portions have total
   length at most a fixed polynomial
   times $u$ and a polynomial number
   of runs. For an interval of length
   greater than a sufficiently large
   power of $y$ one can always use an
   unused stretch by Trees §2. Shorter
   intervals on this off-grid line are
   within a polynomial distance of an
   **active** turn or end, since distinct
   fixed polygon vertices have a
   macroscopic separation. Keep these
   intervals for now. This first step
   uses the length of original paths,
   with no expansion of a matrix product
   into internal colors.
2. In Trees §3 treat as exceptional also
   all cells meeting the remaining short
   intervals of item 1, the neighborhoods
   of active turns and ends, and the
   windows of the local scalar branches
   and Small. A polynomial enlargement
   in fine units is harmless. For an
   active path on a grid line, its
   complete unsplit products are
   invariant under intermediate vertex
   rotations, so its interior vertices
   need no protection. The rotation in
   every other cell now works as before.
   In particular all the extra off-grid
   endpoints still present in those
   other cells are the fixed polygon
   ends of Trees. A remaining lower
   product in an exceptional cell
   is near its gap-separated data.
3. On grid lines use the $u$ subdivisions.
   Keep as windows any grid edge that
   meets the exceptional short data,
   including an edge cut internally by
   an active turn or end. These are at
   most polynomially many edges in $y$.
   The other common intervals use
   Trees §3, with only the fixed
   polygon interior splits to consider.
   A remaining short interval away from
   the windows has the same free vertex
   as there. On an off-grid line every
   remaining interval was included in
   item 2. Thus all remaining short
   dependencies have the stated gap.

Here a polygon interval on a grid line
can be split there **after** the lower
rotations. On an off-grid line the
preliminary splitting in item 1 was
only on actual runs. It must not turn
the sites of through passages into
extra protected points away from the
active data. These distinctions also
allow a run of bounded microscopic
length and a turn at a retained vertex.

All ignored errors are smaller than every
power after all assignment sums. This
uses the polynomial bound in Trees §2,
also for the number of possible pieces,
and the original measured dependence on
each shared piece. For fixed scalar
assignments the window estimate
[Release (1)](release.md) therefore
applies after the rotations of
[Frames §2](../overlap_adjoint_20261205/overlap_breaking_multiple_sites_dec28.md).
For a term with only comparison
connectors and no extra or local
unpaired path one may use the more
precise Trees and Small statements
directly.

## 3. Unpaired sums

The unpaired endpoint and root
restrictions of Trees §4 permit the
extra paths by Old contacts §2.
Include all scalar placements in the
fixed list as there. The new masks
are bounded by fixed constants and
independent of link values. They do
not affect an unused-stretch test or
a zero under a root rotation. The
fixed number of turns of each active
path is already allowed among the
witnesses. The deterministic local
**unpaired** sites do not have to be
included as witnesses. Their local
color contraction with its slot is
invariant, and each such fine stencil
can be excluded on choosing the bonds
in a long stretch separately for that
assignment. This is the order used
in Old contacts §2. A direct hit on
a physical letter uses the same
truncation there.

For clarity the geometry of §2 does
not require expanding a local unpaired
site in the main estimate. Make every
long removal with the sum over those
sites in place. Only in the error
bound expand them and avoid their
bounded number of microscopic
stencils. The remaining windows,
restrictions and projections can be
chosen independently of the sites.
In particular the local equivariant
coefficients are attached to their
own slots during the rotations of §2.

The bound of
[Local sums (1)](../overlap_adjoint_20261205/overlap_breaking_multiple_columns_dec28.md)
now holds for the rows here. In fact
its proof in §§2–3 has the common
choices of eligible ancestors from
Release §3, independent of those
local sites by the gap. The signed
comparison at fixed sites is exactly
Release §3 with these additional
bounded windows. Restore the local
sums before the absolute estimate.
The positive readings and inverse
radii there do not require a charge
gain on any local direction. Use
**no** selected blocks in Cuts.
Every long displacement still pays
the polynomial costs by its exponential
as in Local sums §2. For the remaining
projected actions sum the row costs
by Release (4)–(5) in place of the
last use of Integration (4) in Local
sums. The factor $e^{C y^\eta}$ is
absorbed in any positive power loss
in $a$ by choosing $\eta<1$. Hence the
local gains $a^{2l/5}$ for $l\ge2$,
$a^{9/5}$ for $l=1$ and $a^{4/5}$ for
a local multiplication alone, with
arbitrarily small losses as there,
are unchanged. A degree-zero piece
in Release (3) uses no slots or
deletions and the same proof with
that action omitted in the readings.

The other unpaired paths now use
Trees (3) and the counting of Old
contacts §2. All scalar placements
cost at most polynomially in $y$ by
[Count §1](../overlap_adjoint_20261205/overlap_local_ward_count_dec28.md).
Together these give $C a^{1/4}$ as
claimed, including the case of just
one unpaired local or extra position.

## 4. Only scalar entries left

Use §2 for the fixed-site variation
bounds with no assigned columns. In
particular every ordinary half pair
can be discarded with its extra $a$,
at cost at most $C a^{1/2}$. We show
that any term still containing the
second summand of (2) after expanding
all the choices costs at most $C a^{1/10}$.
Distinguish one such pair, keeping the
other choices and positions fixed.

* A local column against a path has
  one exposed path and zero comparison.
  With that path use the two endpoint
  tests of Old contacts §3. The
  weight of its local partner after
  removing the opposite half powers
  is bounded by $C(1+y)^C a^2$. Only
  polynomially many roots and sites
  remain at each width. The local
  partner itself is not a new witness.
* For two paths use
  [Nested §4](../overlap_adjoint_20261205/overlap_measured_nested_dec27.md)
  and [Separated §2](../overlap_adjoint_20261205/overlap_local_ward_separated_dec28.md).
  Their extra-against-extra and
  extra-against-nested analyses compare
  with exactly $\widehat c$ **at the
  same site**. Off the exceptional
  set there is equality or a zero
  comparison with an unused adjoint
  stretch, at arbitrary power cost.
  The masks in the difference are
  identical on the two summands.
  No cancellation from summing the
  positions of the distinguished
  pair is required on this good set.
  The other scalar placements contribute
  only their polynomial lists of runs
  or windows in this test. The exceptional
  volume is at most $C(1+y)^C a^{1/4}$
  uniformly in a nested width. Hence
  the two extra weights give that power
  and the mixed case gives $a^{1/8}$
  by Separated (3).

Use §2 on the exceptional sets only
after making these restrictions. When
using a comparison term of a difference,
its old mask remains. The bound is
uniform over the admissible positions.
It costs $C e^{C y^\eta}$, with $\eta<1$,
times a polynomial, proving the
$a^{1/10}$ bound.

There remain exactly the nested and
fixed straight comparison terms and
births, small readings of §1 and
local-local contractions. The latter
are small singlet readings at unit
width with their polynomial envelopes,
so Small §§2–3 applies verbatim. The
straight comparison terms use the
coarse common grid and do not affect
its lower forest. This proves the
proposition, using also the last
empty-list argument of Small to
identify the measured factor. No
limits for separate growing removed
terms were used.
