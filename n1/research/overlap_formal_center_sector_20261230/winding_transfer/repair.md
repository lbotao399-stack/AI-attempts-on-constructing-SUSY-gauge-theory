# The fixed ordered repair net on an unmarked projective chart

Here A denotes `n1/research/overlap_adjoint_20261205` at
`2132234d97c878a75827fbc268fe8642d228f42d`. Short names below mean
`overlap_occupied_…_dec24.md` in A, except for
`overlap_division_periods_dec24.md`. The cited page numbers are those of
the November manuscript at `6ca21d98b4022263fd7f2a3de5b5913b8495ee02`.
The chart convention is the cover in positive_words/transfer §1.
The argument requires the full seed estimates before summing
into a single exceptional coefficient.

## What needs a choice

For a class in the stated 28 write the ordered deck products as
$Q_a$, $a\in\mathbb Z^4$, so $Q_{a+c}=\pm Q_c Q_a$.
On links and local gauges the transition is conjugation by $Q_a$.
A Haar site frame used on the **left** of a link would instead have
transition $g\mapsto gQ_a^{-1}$. The sign need not disappear before
the ordered fundamental net test of A/repair 66–74, 107–141.

Indeed take a sufficiently large four-cell with original boundary
identity, and a single interior bond producing a plaquette chord
$>4/C_0$. It fails the original test by telescoping four fit errors.
A vertex sign at a strictly interior site leaves every boundary datum
and the selected full frame unchanged, although equivariance of the
assigned fundamental bonds would require a sign change. Even an
adjoint discrepancy can occur for some allowed orders. Prepend the
all-identity frame to a net, followed by a frame equal to a nonconstant
vertex sign $\epsilon$ on the boundary and identity in the interior
except at one interior vertex with a noncentral value. Flip the framed
input by $\epsilon$ on the boundary, extending by identity inside.
All proper faces pass in either case. The first candidate now fails
on an edge of chord 2, the second passes, and an interior bond has a
different adjoint after undoing the frames. This refutes a pointwise
equivariance argument. A simultaneous sign change in Haar variables
preserves their joint distribution, so this example alone says nothing
about a mismatch of integrated laws.

Keep the A construction exactly, including its net order, tags, masks,
groupings, waves and fitted numbers. The following is a choice only on
the twisted auxiliary side. The raw fine tree is the one fixed in
A/integrand 35–44. Use fixed $\rho=t_{\rm rep}$ from A/repair 129–141,
independent of the running tests, to retain the threshold independence
of the substitutions in A/division_periods 29–49. Delay until $t_s<\rho$
at all scales, including any smaller default plateau needed in a step.
On each lattice take $H$ to consist of the sites on plaquettes of
cover chord $>\rho$. Then $H\subset D$, the usual sites flagged at
$t_s$. A failed cell has a witness in $H$ by the axial-path bound.
The test uses the corrected plaquette on the cover throughout.

## One chart per connected set of possible failures

Choose a fixed integer $R$ larger than all cell diameters, recursive
cell reads and instruction buffers involved in one repair, with a
fixed margin. Around each $H$ site draw a closed radius-$R$ box.
Join sites at periodic maximum distance at most $4R$. All interacting
failed cells, including common boundary and frame reads, lie in one
such union of boxes, increasing $R$ beforehand if needed. Different
unions for different groups have disjoint active frame sites. A
passing cell always retains its original links, independently of
all frames. We never use a different frame for two readers of the
same active site.

Call a group small if its boxes fit in a single lifted box of
coordinate spans $<n/4$, for side $n$ on this lattice. One can
use a deterministic root in the fixed period and nearest copies
relative to that root, testing the resulting spans. On success the
lift is unique up to a common translate. In particular any connected
record with a common lift of spans $<n/4$ containing these boxes
uses such a group. Use one ordinary Haar variable $g_v$ per site
in the fixed period, and the original joint instruction field of
A/repair 35–64 (November pp. 943–945 and Lemma 118.2). On the group's
chosen lift $\widehat v=v+na_v$ use
$$
        \widehat g_{\widehat v}=g_vQ_{a_v}^{-1}.
$$
Run the very same A rule on this lift, undo the frames and extend
its assigned bonds by deck conjugation. The original passage test
and the induction on already assigned proper faces are those in
A/repair 107–127. Failed lower faces share the chart and passing
faces keep their original values. On a simultaneous gauge $h$,
$g_v\mapsto g_v h_v^{-1}$ gives precisely the corresponding change
on the lift since $\widehat h=Q_{a_v}h_vQ_{a_v}^{-1}$.
Thus the construction is gauge covariant.

On a group that is not small one may use the vertex-sign-equivariant
version of positive_words/transfer §3 for all failed cells of that
group. In each cell fix an oriented tree as part of the instructions
and choose signs $z_v$ with root sign one to make the first nonzero
quaternion component of each signed original framed tree edge
positive, transporting the basis with the conjugation mark. A change
of framed representatives by signs $\epsilon_v$ changes $z_v$ to
$\epsilon_{\rm root}\epsilon_v z_v$. Apply the ordered net on the
already processed boundary in this sign frame and undo the signs
on assigned bonds. Induction on faces gives the same result after
undoing all frames in any representatives. The uniform fit constants
are unchanged by vertex signs. Together the two rules give the
original plaquette cap on every array, keeping original links outside
the old possible-change stencils. The new decision has finite reads
**per flag** and need not have bounded radius per edge. The auxiliary
tag probability law itself is unchanged. In the trivial sector always
use A unchanged.

## Comparing a recorded term

On a short connected record choose its common lift. If it translates
a small group's lift by $nc$, the corresponding A site frame there
is
$$
              g_v Q_{a_v}^{-1}Q_c^{-1}.
$$
It is essential to use the two factors in this order. Replacing them
by $Q_{a_v+c}^{-1}$ can introduce different signs at different sites.
In this convention the entire framed array on the group is identical
before the ordered net is run, and the assigned output on the record
is its conjugate by $Q_c$. All readers of the group use the same
convention, including an incoming exceptional entry. In composing pullbacks, if the first
change from the group lift is $c$ and the second $d$, then
$Q_{c+d}^{-1}=\pm Q_c^{-1}Q_d^{-1}$. That sign is **constant**
across this group. It cancels on each framed link, both before the
net test and when undoing the frames. Child and parent pullbacks
therefore agree on the repaired data. For raw Haar arguments in a
stored child, always evaluate using the direct displacement from
the group lift to the final chart. Equivalently one may quotient
out simultaneous frame signs on the group since the actual entries
read the frames only through this repair. On inactive
sites the repair has no frame dependence. Conditional on the links,
the displayed substitution is a single product-Haar isometry, once
per site, since group geometry uses only gauge-invariant plaquette
tests. It also preserves the supremum over the exterior frame tags.
It commutes with the fine gauge-slice change in A/integrand 206–212.
Different choices of the connected lift only make a common gauge
rotation with the associated change of all frames. The instruction
law is literally on the same torus with the same restrictions on both
sides. No infinite-volume coloring is needed.

For the comparison of coefficients define the pullback on each
short $K(X,J)$ with this frame convention for the groups determined
inside its own assigned set $J$. The following support invariant
ensures it is the same pullback in the presence of all other entries.
On a long entry one needs its absolute bound only. The frame choice
depends on fixed hard arguments only, not on complex coefficients.
At a regular output the external repair is inactive. There is no
derivative estimate here for an externally flagged output.

## Why already recorded supports suffice

Use $R\ll b_s$ by delay at fixed $L$ and take the period large enough
for the original margins. Retain all the original supports, including
their negative tests. In the actual construction each assigned flag
has a halo much larger than $4R$ inside its original exceptional
support. This extra property is preserved as follows.

* At startup A/startup 216–233, 267–288, 308–342 already takes
  complete $Cb$ halos about all assigned flags, merges every
  intersection and forbids splitting the original groups. Each
  possible hard group and a buffer to check one further neighbor
  are inside those halos. Every $H$ test uses only incident
  plaquettes at assigned flags. All these hard operands are held in
  the $5b$ neighborhoods of A/startup 79–86.
* In a step the output flags themselves are seeds. November
  pp. 137–138, 145–148 give the complete $500b$ halos of each
  compulsory product and their inclusion in its integrated
  component. Restoring exclusions and changing masks only merge
  supports, keeping original assignments, by November p. 160 and
  A/components 534–560 (also A/reset 265–279). Thus any two
  $D$ sites connected at distance at most $4R$ cannot belong to
  disjoint packed entries. A missing nearby flag violates an
  explicit negative test or disjointness. No enlargement of the
  original incompatibility supports or of the A masks is needed.
  Work on this subclass of the array domain, stable under taking
  linear combinations with the original labels retained.
* On the incoming side of a separated term, use just the union of
  assigned $J$ of the selected $K$ labels to construct the potential
  $D$ list. Test $>\rho$ only on plaquettes with all four sites in
  the same $J$. On the intact sector this is exact by coverage and
  the halo property. Keep this convention even when defaults have
  been deleted. Do not recreate flags at unselected sites. Each
  $J$ site must still meet a nondefault fine plaquette, including
  after deletion, by November pp. 134–135, A/integrand 214–226.
  Consequently an entire $H$ group and its fixed buffers project
  inside **one** required seed product's halos. A $K$ may meet
  several products. It is never split or given a per-flag norm.
  This prescription also agrees with A
  on all the A-side possible change stencils at **any** seed,
  including noise-only seeds, whenever the resulting product can
  be nonzero. Within $300b$ the compulsory factors on November
  pp. 137–138 still contain each fine partition test and each
  eligible no-flag factor, with its suppression query. Inside a
  selected support all negatives are retained by its own predicate.
  Hence near the stencil there is no further physical fine flag.
  On a zero branch use any bounded extension there. The output
  list uses the actual recorded output seeds on its
  branch, also when there is no input $K$.
* At each seed product store the chosen charts and selection data
  once on its already retained halos, computed by the preceding
  rules. Retain the projected positions of all queries to $J$ as
  for the eligibility tests of November pp. 137–138. The projected
  $K$ support meets the product wherever it changes a decision.
  A path or kernel uses the fixed possible stencil for each read
  and queries its local chart choice there. A dependence on a
  remote part of the group is then through the same compulsory
  product. Equivalently, first join the product whenever there
  is such a query, and then evaluate all the readers on this one
  common set of data. No reader is assigned a separate copy of
  the full group in the cover bound. A new neighboring flag that
  would change a choice already has overlapping halos with this
  product. Thus no disjoint component can change it. This is the
  selection and assembly argument of A/integrand 146–184, 186–202,
  244–276 and November pp. 145–148. On an omitted-test extension
  use the selected fine assignments only near their stencils and
  the unchanged raw input elsewhere. Use the same selected values
  in all hybrids. They agree at their required endpoints on intact
  sectors and still differ only on assigned changes off sector.
  The raw fine tree for the compatible column prevents an extra
  dependence on incoming frame choices.
* The fine plaquette operands used to find $H$ are among the
  original incident-flag reads. Hard repair reads stay within
  the fixed buffers of these flags. In fact the non-tree fine
  operands for this decision are frozen by the $10b$ rule on
  November p. 119, since every such flag touches a required seed
  and the buffer has fixed radius. Tree operands are in the slice.
  The other hard operands are held with their
  compact protectors as in November pp. 153–154 and A/components
  373–377, 470–500. All discontinuous choices are then fixed.
  If a numerical external read uses a nontrivial repair group,
  the component contains an output seed, hence uses a value bound
  only. A short remote success has no active repair, as in
  A/components 254–281, 337–365. No predicate is differentiated.
  All tag integrations on separated enlarged supports use the
  original independence and one shared law on overlaps.

These are statements at full seed and assignment resolution, before
any count of attachments or summation of disjoint products. In
particular the change to the per-edge locality assertion in A/repair
28–33 cannot be justified by appealing just to a bound on the sum
of already-merged $K$'s.

## Price of failure of a common chart

A group with $k$ hard sites has a spanning tree of steps at most
$4R$. Lifting along it gives coordinate spans at most
$4R(k-1)+2R$ including the boxes. If this is below $n/4$ the
nearest-copy rule succeeds. Thus a nonsmall group contains at least
$c_R n$ distinct hard sites. At startup this costs at least as
many flagged sites. In one step it costs at least as many coarse
seeds or at least a quarter as many fine seeds (one fine plaquette
has four vertices). In both cases these are in the very same
required product. For a step with output side $n_s$, fine side
$Ln_s$, a nonsmall choice forces $m\ge c_L n_s$ in that product.

All changes and active reads still cost a fixed number per flag
before the standard halo and path charges. The new choices are
deterministic with no entropy of orderings. With $m$ at one required
product use A/components (3), lines 417–444, November pp. 156–158,
and A/regions (6). With $m$ at startup use A/startup 290–306.
Before summing, reserve part of the rate by multiplying each such
weight by $\exp(a_L S_y^2m)$ with $a_L>0$ sufficiently small.
The same estimates apply with reduced rate, including the usual
fixed support exponents and derivative costs. Undoing this tilt for
a component containing any nonsmall selection gives the extra
factor $\exp(-c_L S_y^2 n_s)$ at a hit. Here $y=x_{s+1}$ for a
step and $y=x_s$ at startup. Both the A and twisted sides can be
restricted by this test in the positive bounds. There is no
assertion that changing the net on one ordinary failed cell would
have such a cost.

Uniformly for $n_s\ge C_L b_s$ after delay, this factor absorbs
fixed powers of $x_s,n_s$ and retains $w_s e^{-2cT_s}$ with
$T_s=n_s/b_s$. Indeed $\log x_s\le\sqrt{b_s}$,
$\log n_s\le n_s$, $-\log w_s=O(\log x_s)$ and $S_y^2\to\infty$.
The same bound summed over finer levels with $K_L^{t-s}$ for any
fixed $K_L$ is $O(w_s e^{-cT_s})$ since $T_{s+1}\ge(L/2)T_s$ and
$w_t\le2w_s$ for $t\ge s$. The sole exceptional hit factor
$e^{-c_L S_y^2}$ would fail this test even at fixed $s$ with
unbounded box size. It also fails to offset $K_L^s$ for $K_L>1$
as $s\to\infty$ at fixed base coupling, since
$S_{x_s}^2=\exp(2(\log\log x_s)^2)=o(s)$.

This handles the projective ambiguity of the auxiliary ordered
net under the original local estimates and the stated support
invariant. It does not establish the other projective gauge and
occupied estimates, or the spare exponent after all cancellations,
nor any equality of physical integrals between different periods.
