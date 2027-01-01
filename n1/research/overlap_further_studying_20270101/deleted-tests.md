# Local continuation of the corrected rectangular calculation when tests are omitted

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the original four-sign massless
adjoint history and the correction of
[C16 §§1–2,6](../actual_C16_analytic_revalidation_20261231/C16-corrected-unmarked-analytic-clauses.md).
This note specifies a bounded extension on the separated
terms of [Integrand §§2–3](../overlap_adjoint_20261205/overlap_occupied_integrand_dec24.md).
We keep the physical raw column, the integral over the original
gauge variables, and the single joint instruction law. The
calculation below also works when a measured word is on the
left. The issue concerns the values of terms after deleting a
default test. A global repair applied anew to an arbitrary
completion of all the missing tests could use a hard decision
outside the selected region.

## 1. A prescription for every term of the expansion

Use $V$ for fine links and $U$ for the fixed coarse links.
Let $V_*,U_*$ denote the two ordinary independent repairs,
each with the single random field of instructions and
independent site frames used in [Repair §1](../overlap_adjoint_20261205/overlap_occupied_repair_dec24.md).
The field $U_*$ is the actual external one. Dependence on
$V$ includes the common active coordinates, frozen Haar
links and tree tags of the selected sector. Use the auxiliary
column forest for every tree gauge in this section. It need
not be the gauge slice forest.

For any fine field $A$ let $h_A(x)$ be transport from its
own cell root to $x$ in that auxiliary tree, and put
$g\cdot A(e)=g(x)A(e)g(y)^{-1}$ for $e=(x,y)$.
Let $D(A)$ be the linkwise clip of $h_A\cdot A$ relative
to the replica of $U_*$ in [Repair (1)](../overlap_adjoint_20261205/overlap_occupied_repair_dec24.md).
It is still in tree gauge. The *actual* column is always
computed on
\[
                  V_{\rm col}=h_V^{-1}\cdot D(V) .                  \tag{1}
\]
This formula applies before and after omission of tests.

Around the typed seeds record the set $B$ of fine links
in the fixed stencils that can change under independent
repair. Use the full possible determining windows and
all dependencies, including a negative decision. Enlarge
to a set $B^+$ containing also the stencils for possible
clipping changes of the repaired field and every
tree and copy read entering that decision. All these
radii are fixed after the ratios and auxiliary thresholds,
before the delay. Concretely one can include all links
within a fixed radius of the seeds, then use a larger
radius in $B^+$, by the finite determination in §4
below. Include the corresponding coarse flag stencils.
Choose the delay so every fixed enlargement lies
inside the original seed halos. On a genuine sector
the repair is inactive off $B$, and $V_f$ of Repair
equals $V_*$ off $B^+$. Indeed away from those
stencils all fine and coarse plaquettes and the
actual bond discrepancies obey their default bounds.
Apply Repair (3) with the actual common predictor.
Choose $C_L(t+t'')<d_0$, where $t''$ is the
small bond threshold and $d_0$ is the clipping radius.
The axial proof uses only these same stencils.

The following defines the separated terms **even if
the defaults fail on the supplied fields**. Make one
stored fine field
\[
     A_e=\begin{cases}(V_*)_e&e\in B,\\ V_e&e\notin B.\end{cases}
\]
Use the oriented inverse for a reversed edge. Compute
each repaired value on $B$ from the original $V$ on
its entire determining set with the same instructions.
There is no repair of a successively modified field.
Define
\[
 \begin{split}
 V_f^e&=h_A^{-1}\cdot D(A),\qquad r=h_V^{-1}h_A,\\
 F&=r\cdot V_f^e=h_V^{-1}\cdot D(A),\\
 P_0&=P(F),\qquad H=P(U_*).
 \end{split}                                                        \tag{2}
\]
Superscript $e$ denotes the extension. In the incoming
letters use the single-lattice extended function
$P_1=P^{\rm ext}(A)$ of Integrand §2. In the comparison
list start the hybrid at $V_f^e$. Change to $A$ only on
the links of $B^+$, ordered by their seed components
with the common priorities. Every unassigned link stays
at $V_f^e$ throughout the hybrid calculation. For the
hybrid functions use the same single-lattice extensions.
Use the actual gauge operator $\Gamma(r^{-1})$ on the
**right** of the ordered comparison list, adjacent to
the compatible fine ket. It is a product of local
operators on the sites whose auxiliary tree paths
can meet $B$. This set is determined before evaluating
any actual change. The operator is the identity at
the other sites. Keep reads at potential changes,
also when the computed matrix there equals one.

These choices are made for a specified seed list,
before expanding the remaining optional defaults.
Thus all subterms of a default expansion use the
same value for each other factor. In particular
the extension cannot depend on whether an optional
test of the very same sector was retained. A guard
or a zero value can suppress the *use* of a factor
without changing this rule.

On the intact sector $A=V_*$, $V_f^e=V_f$, and
the last hybrid is $V_*$. By the paired phase
identity of [C16, gauge covariance](../actual_C16_analytic_revalidation_20261231/actual-old-reference-gauge-covariance-and-Fock-phase.md)
the last operator on the right brings the
dressed state at $F$ to that at $V_f$. The
ordered changes then give the dressed state at
$V_*$ by [Regions (1)](../overlap_adjoint_20261205/overlap_occupied_regions_dec24.md).
All scalars are included. Incoming letters use
$1-P_1,P_1$, while the comparison contractions
and the two rectangular ends use the compatible
inverse at $P_0$. A new raw word is on the left
of both lists. This proves equality of the full
incoming polynomial at the physical links,
including every saturation, before the first
compression. It does not require a nonzero
coefficient at the filled bra.

On an incomplete selection, $A$ need not obey a
curvature cap and the last hybrid need not even
equal $A$. There is no use of an exterior-state
identity there. The single-lattice extension,
including the sign grouping at bare width, is
used only for local functions in these two
places. In contrast $F$ and the column must
still give an actual uniform rectangular
inverse on every such array.

## 2. Estimate uniform in every missing default

Both clip calculations use the same $U_*$. After
applying $h_V$ to (1) and (2), each link differs
from the replica by at most $2d_0$. For the
fundamental norm this follows on the chart from
the angle formula, and outside the chart the
replica is used. In particular on arbitrary arrays
\[
 \begin{split}
  r(F_p),\,r((V_{\rm col})_p)&\le\eta+8d_0,\\
  \|F_{[Ly,Ly+Le_\mu]}-(U_*)_{y,\mu}\|&\le2L d_0,\\
  \|V_{\rm col}(e)-F(e)\|&\le4d_0 .
 \end{split}                                                        \tag{3}
\]
Here $r$ on a plaquette denotes its chord and
$\eta$ the external repair cap. A straight
segment has exactly one replica crossing and
$h_V$ is one at the roots. The same argument
applies to the second row with the column.
The third bound compares actual matrices
in the same frame, including both endpoints.
It cannot be deduced from the first two.

For a fixed pair of neighboring types and a
finite list of endpoint moments and derivatives
choose the caps as follows. Begin with the
stationary displacement radius in
[Stationary history §§1–2](../overlap_adjoint_20261205/overlap_schedule_stationary_dec26.md)
and the two free Gram intervals of
[Spin history §§3–4](../overlap_adjoint_20261205/overlap_schedule_bands_dec26.md).
On the simultaneous cap for $(F,U_*)$ and
column formed on $F$, take the available
two-ended summable bounds including endpoint
moments on the resolvents of both Grams at
zero and on their contours. Call a common
bound $D_L$ and a bound for the other
ordinary factors $B_L\ge1$. They hold on
a full small cap before further shrinking.
The displacement hypothesis there follows
by first making the exponential tail of
the stationary paths small, and then
choosing the curvature cap for the remaining
finite lengths as in Repair §2. Choose $\eta$
and a preliminary upper bound on $d_0$ to
stay strictly inside this cap by (3).
Use a fixed small common wave disk as for
[Rectangular §2](../overlap_adjoint_20261205/overlap_occupied_determinant_dec24.md),
with the holomorphic continuation of both
column multipliers. Shrink the disk to leave
the strict free-end margin.

Here is the additional cost for the actual
column on $V_{\rm col}$. For one adjoint
transporter of length $l$, telescope the
difference from the path on $F$. Each
rotation changes by at most $8d_0$ by
(3) and the product rule for $g h g^{-1}$.
The other factors are isometries. The
physical spin sign is identical. Summing the
finitely supported column with both endpoint
weights gives $C_L d_0$. This counts the
absolute difference at a single path before
summing. A nonzero change requires a stored
input difference on the path itself or in
one of its tree reads. A non-tree edge can
suffice.

Use the two fixed-space products of
[Rooted germs §5](rooted-germs.md) keeping
$P_0,H$ and the incoming compatible graph
fixed, and varying only the column. Each
Gram difference costs $D'_L d_0$ by the
finite product telescope with $B_L$.
For $R=(Z_{\rm ref}-z)^{-1}$ use
\[
      (Z_{\rm act}-z)^{-1}
            =R\sum_{l\ge0}[-(Z_{\rm act}-Z_{\rm ref})R]^l.          \tag{4}
\]
Choose $d_0$ so $D_L D'_L d_0<1/4$ for
both products. In these estimates keep the
termwise connected lengths from the reference
series, so the resulting difference costs
at most $2D_L^2 D'_L d_0$ in the complete
weighted sums. For the positive real
matrices choose also the perturbation
smaller than half the lesser spectral floor.
This proves injectivity and surjectivity and
gives the log on the same branch by the
contour. The two open ends, marked column
coefficients, graph and ordered internal
contractions are finite products of these
factors. The trace log has the same estimates
per diagonal site. Consequently the change
in any of the finitely many end bounds is
at most $C'_L d_0$. Reduce $d_0$ again so
this is below $L^{-20-D}$ for the requested
order $D$. This uses the preexisting free
sums with their moments, not a new constant
of order $C_L$ times their leading power.

The read radii of the frames and the repair
can be large. To see that these choices are
noncircular, first perform the preceding
estimates with the numerical paths and
their true endpoints. Each local substitution
adds at most a fixed length per inspected
link or site, including the potential tree
queries and the determining window of §4.
Thus for each original term of length $l$,
including the factors counted in a series,
one needs at most $C_{\rm fixed}(1+l)$
for its enlarged reads. For a chain record
an additional constant per factor if an
occurrence has zero spatial length. The
strict geometric margins and the factorial
series of changes survive these constants at
a sufficiently small positive rate. The
coarse endpoint moment itself is unchanged.
In particular the fixed-element gains above
can be proved with room by starting with
half the available rate, then using a much
smaller rate on enlarged lengths. This
does not ask that $d_0$ be smaller than
a constant computed using the new repair
diameter. Choose the scale delay last.

In smooth variations on any such chart,
a strike on a clip costs a fixed constant
depending on $d_0$ and the order. At most
$R_0$ factors in a product of length $l$
in (4) can lose their undifferentiated
comparison bounds at total order $R_0$.
The resulting sum is dominated by a
constant times
$\sum_l(1+l)^{R_0}4^{-(l-R_0)_+}$.
Fixed powers from moving the direction
origin are paid at smaller length rate.
If a variation is taken with a hard link
held in Haar coordinates, include the log
velocity in the Gaussian density as in
[Adaptive reads §4](adaptive-read.md).
The repair of an assigned link uses only
held fine arguments or frozen data. No
differentiation of a fit decision or
a sector boundary occurs. On the common
protected short branch $V=A$ and
$V_{\rm col}=F$ identically on the
tested paths, hence the difference in
(4) and all its derivatives vanish there.
More generally if the deciding paths
cannot meet $B$, their two smooth clip
formulas coincide even when the clip
is active.


## 3. Whole comparison word at a failed patch

Any change of $r(x)$ requires $B$ to
meet the auxiliary tree path at $x$.
Consequently its entire possible site set
has size at most $C_{\rm fixed}m$ for
$m$ typed seeds. The relative rotation
acts on twelve one-particle modes at a
site. Expand its exterior power using
matrix elements on the occupation basis.
For a matrix unit use the prescribed
creation word, the vacuum projector
$\prod_i(1-a_i^\dagger a_i)$ and the
reverse removal word. There are at most
$4^{12}$ matrix units and $2^{12}$ terms
per projector, each of length at most
48. Their numerical coefficients have
magnitude at most one by unitarity of
the exterior power. Only equal particle
numbers on the two sides occur. The
expansion is even with zero number change,
even before multiplying other sites.

At each visited site the sum with a fixed
letter price $H_0\ge1$ is at most
$8^{12}H_0^{48}$. Use this price *before*
the single canonical reduction of the
whole comparison list, including all
the ordered changes of the other
regions. There are then only two
possible signed types per actual
canonical coordinate on this list.
The antisymmetric expansion and the
choice of retained representative
cost at most $4^q$ for $q$ occurrences
before reduction, as in Regions §2.
Keep every original support under a
deletion. The extra exponential is thus
bounded by $\exp(C_{L,h}m)$ with
fixed letter weight $h$. Applying
the same reasoning after a fixed
number of strikes costs at most an
additional polynomial in the total
length and number of sites, absorbed
by the available reserves.

For the other list $P_1$ in the incoming
arguments has bounded single-lattice
matrix sums, including the extension.
Indeed at bare width the grouped powers
of [Rotation §2](../overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md)
have geometric sums on every array.
At greater width use the single-lattice
smooth truncation of transport differences
in Integrand §2, with unperturbed free
strip at the given index. The denominator
of its geometric sum can be kept above
$1/2$ at a smaller rate. Neither bound
requires an inverse involving $P_1$.
When $P_1$ on a deleted selection is
merely an extended matrix, use the
specified coefficient formula after
reduction. No canonical anticommutator
of its projected operators is assumed
on those arrays.

In particular the open sums from each
signed slot are at most $C L^{-3/2}$
and the two contracted sums are bounded
by some $b_L$ with full labels and all
reads included. This follows by composing
the uniform single-lattice bound with
§2, also for the signed complement. The
extra raw list, if present, gives only
a fixed increase in the sums by its
list index. Distinctness is tested on
each whole list before choosing sends.
With $u=\sqrt{b_L}/h$, the total price
per slot relative to $h$ is at most
\[
       C L^{-3/2}+b_L/(u h^2)+u .
\]
Indeed a send names the target list and
full signed coordinate, with one kernel
summed over all such targets. An acceptance
costs $u$. In every valid matching these
factors of $u$ cancel. The directed
matching is unique in a fixed total order.
Take $h$ large after all finite $b_L$
to obtain any required small gain for
a contracted pair. The cost of all extra
gauge words and of all changes in the
comparison list is at most
$\exp(C_{L,h}(1+b)^C m)$ by the
ordered simplex estimate of Rotation §3
and the actual region sizes. This is
absorbed by the **one** compulsory seed
factor of [Sector energy](sector-energy.md)
and [Spin Gaussian §3](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md).
It needs no lower bound on the probability
of a repair nor any Poisson assumption
about the number of regions.

## 4. Determination of actual reads

Here is a finite prescription for closing the
reads used above. Its fixed constants can be
large. They do not depend on the period or the
finer history. Use [Signed instructions §§1–2](../overlap_adjoint_20261205/overlap_spin_repair_dec25.md)
with the direct instruction field on each lattice.
For the normalized cyclic law see also
[the deletion and separation proofs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5a34ec957aedec786dd606b9d5740a40c58296fe/n1/research/native_referee_source_packet115_20261230/portable-actual-repair-cyclic-normalized432)
and for the geometric decoding see
[the current record calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5a34ec957aedec786dd606b9d5740a40c58296fe/n1/research/dot_actual_registered_original_rhs_and_first_owner_sources_20270101/B7/B7-actual-old-RHS-xi-direct-local-geometry-and-repair-read-source-dec31.md).
One must not substitute independent site colors.
In particular this proof does not condition the
cycle law on the results of any passing test
and then factor the conditioned law.

Let $H_c$ be the separation parameter of
the repair centers and $K$ one plus the
largest possible normalized color number.
This is finite because the letter and mark
windows and their alphabets are finite.
A sweep through the whole ordered alphabet
gives the original sweep, including when
some colors are absent in the period.
For a requested set of output edges perform
the following closures before numerical
evaluation.

1. Include every possible cell meeting an
   edge midpoint. Include the closures of
   the lower-dimensional cells that can be
   used in fitting its boundary, recursively
   down to points. For each such cell keep
   the raw links on its entire closure, the
   two site frames of every read edge,
   all candidate net frames and the ordered
   tests, including the ones that fail.
   Geometry is fixed before fitting. Cell
   diameters are at most $4H_c$ and there
   are at most four strict dimension descents.
   This rule covers the entire lower-dimensional
   boundary even for subdivided faces.
2. To determine the cells retain all possible
   cube parents and competitors in each of
   the five passes down to dimension zero.
   One pass needs at most an $8H_c$ enlargement
   since a candidate belongs to its parent
   and cuts come from intersecting parents.
   Include the complete color sets used for
   ranking, the mark and the endpoint tests.
   The ranks do not depend on a global count
   of the boxes. For the half-width sweep
   add $1000H_c$ per earlier color and all
   candidate values of the half-width. For
   center acceptance add $H_c$ per earlier
   color. Thus a radius
   $10^4(K+1)H_c$ in native units suffices
   before adding the letter windows. One
   can take all candidates inside these
   neighborhoods without summing over
   imagined choices of their outcomes.
3. At a site $x$ keep all cycle letters at
   $x+z$ for every displacement of the
   construction and all offsets within
   $h_0 r_0$ of $x$, and all auxiliary
   marks within $h_0^2 r_0$ of $h_0 x$.
   Here $h_0=384$, $r_0=1000H_c$ as in
   Signed instructions. Retain the actual
   letter at each periodic location of each
   displacement cycle, with repetitions
   identified. Take the quotient of the
   full record, including its retained mark.
   A cut in a cycle used to prove independence
   is not itself a random input. An additional
   buffer of $3h_0 r_0+1$ about requested
   record sites suffices for independence
   between disjoint enlarged sets by the
   separated-set identity in that source.
   This works for any one set against a
   union of others and hence for a finite
   family by induction.

An exact fit-existence test on a fixed closure
is Borel by projection from a compact space.
The boundary net uses only a finite ordered
list. In particular, equality of the above
data gives identical cells by the two color
sweeps and the five geometry passes, then
identical assigned edge values by induction
on the boundary dimension. This argument
does not require a unique minimizing gauge
for a failed cell.

For uses of (2), take the corresponding
determination set also on every potential
tree edge and both orientations of each
clip read. To specify $B$, include every
fine edge whose determining neighborhood
can see a potential nondefault fine
plaquette of the given seed list. Indeed if
all plaquettes in this neighborhood are
at most $t_{\rm rep}$ then each required
original test has the successful axial
fit of Repair §1. A failure on the intact
sector thus requires a fine nondefault.
For $B^+$ include all edges whose tree,
replica, or Repair §3 comparison stencils
can see $B$, a fine or noise seed or
a coarse flag in their determining sets.
Enlarge by incident plaquettes. This
gives the two finite-radius choices in
§1. The default bounds can be multiplied
by any of the fixed threshold constants
of those stencils by delaying the scale.
These neighborhood rules use only the
centers and types of potential seeds,
not a fresh test of whether unexamined
coordinates realize them.

The site-frame Haar variables used in
repair transform by right multiplication
under the fine slice gauge, at fixed
physical links. This preserves their
conditional product law. In contrast the
repair instructions at overlapping reads
are kept as **one** data set through all
letters, even when a comparison has
already been reduced to a scalar. No
probability for a fresh instruction at
a newly inspected occurrence enters
the bound.


## 5. Which data can change a separated coefficient

For clarity we give the full closure rule
at one step. Use $b$ in output units for
the localization size, and the distances
and incident endpoints of
[the prescription, pp. 137–145](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).
Keep the original labels of a term, hence
its stencil, lifted displacements, winding
characters and order. The following
queries are taken in union. A query
at a crossing or reversed edge includes
its original positive coordinate.

* Use one roster of typed fine, noise
  and output seeds, joining intersecting
  $500b$ halos. Include each mandatory
  energy and local determinant entry
  through $200b$, moving likelihood
  through $b$, partition and coverage
  queries through $300b$, and chart
  and Haar terms through $304b$.
  A factor is registered by physical
  location, type and channel, not by
  each seed that requested it. Include
  every frozen link and its normalization
  once. For the finite-range rows and
  source, the cut paths have fine length
  at most $b/10^5$ per kernel and only
  a fixed number occur before a window
  inverse. The predictor and orientation
  shifts are fixed. A principal solve
  reads the rows acting on all window
  columns, including rows crossing the
  boundary. Its radius is $b/20$ in
  output units with $O(1)$ changes for
  projected initial endpoints. The Gram
  and source add ranges at most $b/100$
  each after delay by the preceding
  cutoff. Reading a covariance entry
  uses one such window at either end,
  reading the mean a transposed column
  and its affine source. Thus the
  $8b$ allowance on the numerical
  stencils also covers a full covariance
  row from an inspected position.
  The additional $30b$ covers the
  freezing test at $10b$, the active
  tests for every potential input and
  the geometry of the energy and
  assignment tests at those positions.
  Include both endpoints of all tree,
  likelihood, eligibility and fallback
  frame tests. All fixed repair additions
  of §4 can be taken below $b$.
  Since $304+8+30+1<500$, every
  compulsory entry belongs to a unique
  joined seed component, even if two
  seeds requested it through different
  endpoints.
* For a selected incoming exceptional
  coefficient keep its original support
  for exclusion, exact assigned flags
  and all tests including absence. An
  assigned flag requires an incident
  fine nondefault. Include the old
  support enlarged for the indicator
  reads in the integration graph.
  A coverage test at a given site
  retains that location even when
  suppressed by a selected coefficient.
  Any selected coefficient changing
  suppression therefore meets it.
  A regular incoming term keeps its
  full argument list, old good predicate,
  projection, interior or complementary
  profile and the complete eligibility
  and remoteness tests. Use the $600b$
  buffer about these lists including
  kernel attachments, and the common
  lifted rectangle for short principal
  terms. This is exactly the support
  on which the chart estimates of
  [Root gauge](root-gauge.md) were made.
* For a short analytic term retain the
  hull for all argument paths, shifts,
  axial rotations, indicators and
  classification. Keep the $620b$
  query enlargement where prescribed.
  A failure allocating it to a seed
  is determined on this same list.
  For a long row or a tail retain the
  whole path and all its selector
  stencils. A relaxed selector has no
  nonautomatic reads outside
  $r_{\rm sel}\log(2/t)$ by the chord
  bound. For each ordered determinant
  or ratio chain retain **all**
  intermediate positions, including
  repeats and both endpoints, with the
  $20b$ neighborhoods there. These
  cover the same compressed Gram and
  $11b$ geometry tests just described.
  An ordered label and a label in
  reverse order need not agree.
* Every occupied path includes the
  sites of $B,B^+$ tested in its
  evaluation, with all possible seed
  queries deciding membership. At each
  positive test the owning component
  meets this read and is therefore
  already joined. Keep every hybrid
  priority comparison at such an
  intersection. To assign a continuous
  priority to a region from its site
  priorities include its whole seed
  component. Competing intersecting
  $500b$ halos already join before
  assigning priorities. Absence
  tests need only the fixed membership
  queries. Record every relevant slot
  coordinate, even after a deletion,
  and the target list and index of
  every send. For a new physical mark
  keep the actual insertion stencil,
  source label, signed orientation and
  profile argument. A new birth uses
  the complete raw word at its specified
  level. For a carried coefficient
  use the whole support it brought
  with it. No earlier physical branch
  is resampled when resolving this step.
* For every fine link so read, distinguish
  a tree identity, a frozen group
  variable and an active coordinate.
  On active links record all three
  colors before any numerical reduction.
  Give each hard read its own chart
  protector, equal to one on the broad
  chart support, or keep the designated
  smooth profile and its tail difference.
  In particular all input links of a
  Borel repair, raw predicate or carrier
  that could fail to be smooth are
  held when taking output derivatives.
  Include all mean and covariance data
  for the inspected coordinates by the
  preceding window rule. The entries
  of these matrices use the coarse
  field, sector and frozen or fixed
  data. They do not invoke new active
  fluctuations. Consequently closing
  this list terminates. Only a final
  flag test used exclusively at fixed
  external links may keep its incident
  link read outside the present integration
  graph. When transported to a subsequent
  integral it enters that graph there.

## 6. The local integral and its reconstruction

Let $\Lambda$ denote one connected group of
the completed selections and $I$ its set of
actually read active coordinates, with color
completion as in §5. The following is an
equality at fixed external field. Given the
restrictions just listed, any two extensions
of the remaining outer data give exactly
the same conditional coefficient
\[
  f_\Lambda=\int_{\mathbb R^I}
       L_\Lambda(Z_I)\,
       \frac{(\beta/(2\pi y))^{|I|/2}}
                 {\sqrt{\det C[I,I]}}
       e^{-\beta Z_I^t C[I,I]^{-1} Z_I/(2y)}\,dZ_I .                \tag{5}
\]
Here $C$ is the actual symmetrized window
covariance, the scalar power uses the branch
positive for real positive $\beta$, and
$L_\Lambda$ includes the mandatory products,
likelihoods, selected optional and inherited
terms, comparison operators after reduction
and matching, and all the original signs and
Mayer or exponential divisors at their assigned
locations. In (5) the dimension is the number
of real coordinates. If a coordinate appears
several times it is integrated once. A column
of $C[I,I]^{-1}$ must be computed using the
whole restriction, even when only one of its
entries appears in a score.

To verify the equality, first compare the
outer variables before reading any actual
$Z$. All role decisions on links, mandatory
ownership, suppressed coverage and window
labels agree by §5. At each potential
matrix entry the full numerical operands
in its principal solve agree, hence so do
$\bar a_I$ and $C[I,I]$. At fixed $Z_I$
the selected raw links now agree. The
sweeps and cell inductions of §4 give the
same repaired values wherever requested.
It follows in turn that (1), (2), every
term of (4), every hybrid choice and
every word reduction agree. This includes
alternative candidates returning zero.
The contraction test may read the other
end of a send. That endpoint was included
before the group was formed. All products
of occurrence profiles have the same
arguments and all old signed slots the
same physical labels. This proves equality
of the integrands. It is not a statement
about arbitrary arrays having the same
plaquettes but different link frames.

For each finite term (5) is the normalized
marginal of the one real-coordinate Gaussian
of the step. This follows from ordinary
Gaussian integration at real positive
$\beta$ and continuation into the right
half-plane for the density marginal alone.
The integrability of the selected terms on
the trial strip uses the simultaneous
bounds in [Adaptive reads §§1–4](adaptive-read.md).
In detail the product of ratio differences
has fourth norm bounded by the product of
its small endpoint prices after one
diagonal tilt, also for fixed derivatives.
Use the other fourth norm for the tail
representatives after identifying repetitions,
and the second norm for the single polynomial
from the density and the marked positions.
All other undifferentiated factors have their
actual branch bounds. The entire cost in
absolute Gaussian mass is at most
$\exp(9|I|/(1+\log y)^{60})$. Fixed
directions and held coordinates are handled
by changing each held link to Haar once,
including its compact chart protector, then
returning for the real majorant. These
bounds are uniform over the unused data.
A whole bounded list of selected terms may
therefore be integrated in either order.
For unbounded lists the positive estimates
must be summed with the connected weights,
as described below.

For disjoint completed groups the principal
covariance on their union is block diagonal,
because the cut windows have disjoint
cross reads. Frozen variables, tree and
bond samples, site frames and priorities
all have disjoint original indices, and
the direct cycle and mark restrictions are
independent by §4. Thus (5) factors after
integrating the outer restrictions with
their original joint law. This reasoning
also shows why conditioning that law on
a common successful repair before separating
the groups would be inappropriate. Source
parameters of the same parity as their
insertions can be made square-zero, with
the chosen order. The extended source
monomials are then even. Disjoint
reorderings give ordinary products in
that algebra and the permutation signs
return on taking the coefficient in the
specified source order.

Conversely, put together a disjoint list
of groups passing the local tests and
exhausting the actual external flags.
Any newly joining seed would already
intersect a retained halo. Any newly
suppressed test meets the support
effecting that suppression. A change
of a hybrid, a comparison order, a
slot multiplicity or an acceptance
would require a common recorded position.
Each would contradict disjointness.
Thus this list realizes the same term
of the expanded expression before grouping.
For repeated regular labels the multinomial
number of assignments cancels their
exponential divisor to the product of
the group divisors. Optional labels with
a single selection keep that restriction.
On summing the omissions of the original
tests one recovers the intact expression
of §1. This establishes the local coefficient
identity rather than mere equality of
vacuum integrals. The common output ket
and the extracted scalar are used once
after multiplication of the formal
coefficients.

The support additions used here cost
a fixed enlargement per potential repair
read and the original halo of any actually
joined seed component. The former are
charged along the connecting paths as in
§2. The latter are charged once to their
seeds, even for a large common priority
region. Before imposing compatibility
in a positive bound, a path reaching
another region need only retain the
tested position and its fixed stencil.
At a positive decision it intersects
the full seed vertex there, whose own
weight already includes its entire
region. There is no charge per possible
choice of the other region or per order
of priorities. Before the decision,
the piece uses the uniform bound for
either of its two stored fields in
that same path function. For a hybrid
difference at its own region the two
summands agree unless the read reaches
a changed position of that region.
This is precisely the attachment used
in the ordered simplex estimate. It
avoids any exponential in the number
of possible binary field choices along
a path.

Consequently in the connected sum for
these changes one may use Regions (5)
with the enlarged bases, the $\exp(C_{L,h}
(1+b)^C m)$ price of §3 and the actual
seed decrease $e^{-c_L S^2m}$. At a
fixed set of seeds their connected
placements grow at most as
$\exp(C_Lm\log(2+b))$ by a doubled
tree walk. The relative correction
does not cost any independent factor
in the number of inherited coefficients
or alter the leading short kernels.
This supplies the changed-region part
of the positive estimates, including
the mixed inverse on incomplete terms.
The unseeded factors and the second
connected expansion retain their own
estimates. Values of individual
separated coefficients are defined by
the extension here. An alternate
off-sector convention would require
running its own local fits. No equality
of the fitted numbers from two
conventions follows from the intact
identity.
