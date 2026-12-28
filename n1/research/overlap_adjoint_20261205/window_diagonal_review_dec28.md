# Independent review of the common diagonal and physical window readings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC.

**ACCEPT within the conditional technical scope below.**
I reviewed two successive additions on
**55726b18aa7d5b5eabc584cac0a10229edb1524d**.

* [Diagonal](overlap_window_diagonal_dec28.md)
  **d8adad42298f4da48c52a905b464f65924775871**
  at **082b2b0098cef70eec82418b8eacf1cb24d4f04f**,
  tree **e3eb5b19f2ba56bf064925beef82c811b23e57c5**.
* [Physical](overlap_window_physical_dec28.md)
  **3dabc0bb7b975fbe47e36ae078568bd1b378174c**
  at **2947ddc284c968fcac25f5bdc8f4622e4ec9a10c**,
  tree **03b578bcedae9d7588076eb585fc06d71b789666**.
  Diagonal is unchanged at this commit.

I used git show, git diff and git rev-parse on these objects.
All 31 distinct local Markdown blob citations checked.
I also read the relevant passages of the
[catalog](../../milestones/catalog.md)
**b007dc5e95d9b7c18fc324723ae16345f685c1ff** and
[physical source split](../../milestones/spectral_sources_1_11.md)
**e7aeffcd442c46a1c6d2d60c6b2eff36f89cb5f0**.
This decision concerns the technical statements in the two notes.

I assume the cited analytic hierarchy including November
**6ca21d98b4022263fd7f2a3de5b5913b8495ee02**,
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
the earlier comparison and contact inputs, the four-seam
transfer and the admitted-field index statement in Trajectory §2.
The setting is the massless adjoint SU(2) Majorana half-overlap,
periodic links, four antiperiodic fermion seams, the smooth
gauge collar and Wilson weight, zero angle, trivial imposed
center and the fixed positive-exponent orientation.
There is one original matrix, one vacuum denominator and one
shared history at each cutoff.

## Two successive choices

I checked the order against Selection §§1–2, Common §1,
Step §1, Interval §1, Fixed limit §§1–2 and Sewing (2).
The energy and full-measure target choices precede the
new depth selection. Physical (1) uses the original reference
and the original increments. The auxiliary reference need
only satisfy Common (2). At index $J$ the original level
increments are $k(J)$. The selected original depth must
be in the recurring class of the current boundary modulo
$k(J)$. Divisibility then permits ending the plateau in an
infinitely recurring subclass modulo $k(J+1)$, arbitrarily
far beyond the candidate. The unused step for the continued
parameter, weight ramp, recoveries and cube growth fit in
this extension. Fixing the prefix through $s$ fixes the
schedule data. The actual running fit is evaluated from
the selected bare end.

For a fixed plateau the unit tests at $0\le l<t\le J$
are controlled through the coordinates at $t$, with
all masks, pair choices, marked labels and the finite
exterior basis included. Additional labeled occurrences
are needed even if the resulting unmarked word has
repetitions. The cost of transfer through $s$ is fixed.
By [Cuts (4)](overlap_window_contacts_dec28.md)
**4bf5a09c6d9dd1be0739f04e8f591e97778f6e3a**
one can sum the bounds over the finite choices, including
the expansion of every complementary low part. The worst
threshold factor per high pair is bounded by $J^2$.
The all-comparison term tends to zero since $\delta_J>0$
on this plateau and its coefficient has no residual
polynomial growth in candidate depth. The rapid terms
absorb the allowed polynomial losses. Thus the aggregate
can be made at most $1/J$ before fixing the next boundary.
The argument allows unbounded growth of these finite
costs and $\delta_J$ tending to zero.

Only after selection does one need the fixed-$t$ physical
operators. At fixed $d,t$ their stencil lengths, degree
costs, references and sums in Products (12) are bounded
on the required tails. The scalar correction of Translations
(5) is computed on the full uncut list and applied on
subsets with bounded costs on the enlarged profile boxes.
This gives the fixed-$t$ convergence for every sublist.
One can now take $t_j$ above the observed and reference
levels and large enough for the terms with
$M_{l,t_j-1}^{-1/20}$, including the required reflected
comparisons. The constants of these terms are independent
of $t_j$. Then take the onset for all remaining fixed-$t_j$
errors, with $J\ge t_j$ thereafter. This order works
also for the extra two-row requirement of Physical §4.
The same $t(N)$ must be used when the last measured
argument is forgotten.

## Test spaces and limits

Geometry thresholds control estimates on the specified
classes. Individual fixed incidences need only stabilize
for the uncut limit. Strict order of distinct real vertices
eventually holds, and the grid rounding choices are countable.
The shrinking sequences are fixed as one countable family
before their ratio and weak stencil selections. In the
mixed contact for $u\le v$ the unequal-corner squared cost
is at most $C d^4u^4$ and common corners give the factor
$(u/v)^4$ when both widths shrink. A shared birth has
multiplier $(\min(u,v)-a)/2$. The actual discrete entries
precede the use of these limiting rules. No independence
of the masks from the microscopic links is needed.

For deterministic sums the $u^4$ and applicable $u^5$
square budgets are on the whole row. The absolute
coordinate cost $u^2\max(1,\sqrt u)$ applies with the
sum of the Borel suprema. Thus the tail bounds telescope
on the stated completions. Independent masks inside a
counting sum would require the additional absolute control.
In $4q$ Fourier variables the exponent after the product
cost is $mq-r=-4q-2$, giving a shell bound of order
$(1+|n|)^{-3}$. Moving $k$ derivatives to the profiles
retains the total bound $w_I-w'$. These estimates apply
with the same masks in the linear extension. Uniform bounds
on the test balls do not imply convergence for arbitrary
moving data.

Grid halves and Offsets use their own support margins,
reversals, spin signs and equation subtractions. The
real-plane comparison with shifted origins uses disjoint
systems without auxiliary observations. I use positivity
on the uncut limiting tests only. Products (11) controls
the support of the local insertion at $t$. No locality of
a sharply filtered kernel follows.

## Physical identification

The mass, signs and wave units agree with Trajectory,
Products (1) and Fixed limit §4. In particular the reference
divisor on the designated current is $2/\sqrt{x_*}$.
There are six alternating bilinears and twenty-four
independent plane and spin labels. The conversion
$(C^2)^{-1}C^1$ acts once in reference coordinates.
Matching (5)–(6) controls both directions on the tail of
selected periods and subsequently large depths at each
period. The reflected test uses both orientations. In
the contact change the only extra nonscalar output is
the bilinear on two odd inputs. The minus in left sources
cancels its internal reversal in field order. The scalar
logarithm retains partitions containing such collapsed
pairs. Its positive tangential derivatives lose the zero
Fourier mode. Arbitrary integration orders on a fixed
smooth test pay the polynomial cost after reserving the
derivatives for the complementary filtered sublist.
No filter is placed inside that scalar sampling.
The substitutions for $T^\circ$ and the null and derivative
contacts are finite operations on the limiting products in
their stated domains. I infer no new symmetry for auxiliary
observations from those substitutions.

Physical (2) uses the same Gaussian array in both columns.
Equality in Cauchy–Schwarz would force its squared norm
to be constant, contradicting variance $36\kappa_{\rm cl}^2$.
For (3) the empty remainder in
[Edges (2)](overlap_window_edges_dec28.md)
**075f21161c9518960b90aede9aac5b3ad52c527c**
gives $W(f,hE_c)=p_0 A_c(f,h)$ at every positive height.
Here $p_0\ge0$. Orthogonality bounds the absolute sum
by $\|h\|$ times the Euclidean norm of the full word column
with one last coordinate. The $\sqrt a$ factor pays for
this column in Measured (1), including any fixed polynomial
loss. No positive lower threshold occurs. The raw contact
uses $[p_0]=1$. Each chiral nullity is even, so a nonzero
kernel of dimension below four would have index $2$ or
$-2$, excluded by hypothesis. Two rows cannot saturate it.
These checks give arbitrary sharp partitions for the stated
measured pair and the same-chirality retained restriction.
Opposite-chirality retained pairs can carry a surviving low
reading. Higher words retain all compulsory determinants.

## Independent diagnostics

I ran in-memory scripts with
`OPENBLAS_NUM_THREADS=1 python3 -I -B -W error -` and NumPy.

* Seed 281294 used explicit creation and removal matrices
  in eight complex coordinates, with 64 paired subspaces
  and every even rank and nullity from zero through eight.
  All 388 positive-height identities, 194 same-chirality
  zeros, 544 open and closed endpoint tests, 544 phase
  bounds and 512 absolute sum bounds passed. On the 40
  configurations satisfying the index congruence, all
  160 whole-pair checks passed. Outside that congruence
  I found 20 two-slot kernel contributions at nullity two.
* I checked 1,116 partial pair groupings through eight odd
  labels against direct deletion signs, 364 nested ternary
  width triples in exact rational arithmetic and 2,579
  profile order choices. Seed 281295 checked the polar
  trace identity on 16,384 real Gaussian arrays of shape
  $3\times6$, with maximum absolute error below $10^{-14}$.
* I tested the selection arithmetic on sparse old depths
  $7+h+3^h$ with moduli $3^J$, toy losses $3^{J^4}$
  and exponent $J^{-2}$. There were 5,995 plateau
  transitions and 22,060 subsequent tail checks on
  the even-index subsequence. These finite examples
  check arithmetic and signs only.

**Limits of the decision.** I accept Diagonal (1)–(3)
and the application in Physical §§1–4 for the common delayed
prescription. The comparison is in variation at the same
cutoff with complementary low or uncut factors grouped. At each fixed
positive threshold the high limit is zero and the low
limit is the uncut functional. Thresholds can then decrease
independently. The selected volume limit uses the local
data and margins of Volume. There is no interchange of
limits, general variation bound on assignments within the
bottom band, identification of that band with the kernel,
or equivalence to filtering a composite started at the
microscopic cutoff. No grading, external refereeing,
formal verification or mass gap conclusion.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
