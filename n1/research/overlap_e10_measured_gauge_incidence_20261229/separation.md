# Estimate after assigning the actual path contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

## 1. A bound on separated coefficients and their transposes

Fix the earlier resolutions, $t,d$ and the position
gaps of [Setting §3](setting.md). All assertions of
this note are at those choices. The constants are
allowed to depend on those data. The power $b$ in
a polynomial bound can increase between uses. The
term "distant" below means a distance at least
$c_0\delta/a$ in the periodic fine lattice metric
for some fixed $c_0>0$.

We use the following elementary estimate. Take
one of the terms of [Columns](columns.md) with
[Contacts (1), (6)](contacts.md). It may have a
fixed number of letter deletions, additional
kernel entries, or coefficient derivatives on
the selected separated links of that note. A
coefficient derivative here is applied to the
smooth physical and density factors including
the original ordered integral, **never** to the
rough test $B$. If one constituent entry of $D$
or of a fixed ordered derivative of $D$ has a
distant pair among its ends and its differentiated
bonds, the normalized integral against $B$ has
absolute bound
$$
                       C M^b e^{-c\delta/a}.                       \tag{1}
$$
The same bound holds with a sum over placements
and indices as in Columns, on the prescribed
test balls. Without the distance the corresponding
bound is $CM^b$. One may also use a chain of
boundedly many such entries and fixed-range
factors joining distant points.

Here is a proof including the effect of every
transpose.

* Use [Locality §2](../overlap_adjoint_20261205/marked_locality.md).
  If the maximal distance among the indicated
  points on one entry is $D_0$, a polynomial
  truncation of range below $D_0/3$, for $D_0$
  sufficiently large, vanishes in that marked
  entry. Indeed the range ball centered at the
  first end cannot contain all the points.
  Take truncation order $\lfloor D_0/10\rfloor$
  and decrease it for a fixed enlargement if
  needed. The tail costs at most $C_j e^{-c D_0}$
  at every required order $j$. This uses the
  full-operator tail including repeated bond
  derivatives. The same estimate applies to
  $1-D$ at distant ends. For a chain use the
  triangle inequality. One factor must have
  a distant pair, decreasing $c_0$ by a constant.
  Adding differentiated bonds to an already
  marked entry preserves its distant pair.
  Resolve transported directions into fixed
  directions. A short transport multiplier
  can acquire derivatives, but this does not
  remove an original derivative on a kernel.
* After integrating the conditional kernels the
  remaining retained product is independent of
  the selected motions by Columns §2. For
  differentiation of the occupied coefficient
  use [Words (2)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
  before taking a coefficient. The centering
  exponential is independent of the links.
  A derivative inserts $\lambda_{\rm f}^T C
  (\mathcal X D)\lambda_{\rm f}/2$ under the
  raw integral, where $\lambda_{\rm f}$ denotes
  the original gluino. Further derivatives
  add pairs or differentiate existing entries.
  Recenter by the fixed half form. At any
  one fixed order this gives a sum of centered
  words of bounded lengths with polynomial
  counting cost. In bounding a word use
  [Distance (3)](../overlap_adjoint_20261205/overlap_physical_current_deletions_dec26.md)
  on the full gauge measure. This bounds its
  integrated absolute value with the common
  division, by a power of $1+y$ for a fixed
  list of coordinates. There is no inverse
  propagator or quotient of two individual
  coefficient values. The recentering is
  used here to bound absolute values, after
  deriving the signed identities.
* A derivative on the gauge weight inserts
  a weighted face derivative. Surviving
  force positions have separated fixed
  stencils and avoid the faces at the other
  selected roots. Even with the force's
  shifted placement this holds for large $N$.
  On each affected face use
  [Collar (1)–(4)](../overlap_adjoint_20261205/overlap_variation_collar_dec27.md)
  to write the derivative as a bounded
  multiplier of cost $C_j a^{-17j}$ times
  the original weight and a residual of
  size $C_j e^{-a^{-8}/2}$. One uses this
  after transposing, so no derivative lands
  on a cutoff in this replacement. With no
  residual the preceding centered-word bound
  applies. With at least one residual, bound
  the remaining centered matrix elements by
  one from Words and the remaining face
  factors with the common division by
  $\exp(C_d a^{-4}\log(1/a))$ in total by
  Collar (3). All boundedly many extras
  cost at most polynomial factors. The
  resulting bound is smaller than (1).
  For the action of a new motion on its
  own summand use the already weighted
  equation of Contacts §1. An integration
  by parts with another microscopic force
  present is legitimate by disjointness.
* The spin and path contractions, sums over
  free site indices, previous resolutions and
  column bounds of Columns cost only $CM^b$.
  The same holds for each coefficient in
  [Every weight (1)](../overlap_adjoint_20261205/overlap_equations_every_weight_dec29.md)
  by [Equations §§2–3](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md),
  and for the lower calibrated rows by
  [Several §1](../overlap_adjoint_20261205/overlap_several_equations_dec29.md).
  Use the fixed-order stencil representations
  in those notes. Scalar functionals applied
  to profiles can be left to the end, taking
  the required additional finite test orders.
  The zero values of a local frame, the
  values on its ill-conditioned points and
  the Borel graph factors occur only in $B$.
  In (6) of Contacts they are never
  differentiated in the estimate.

These checks prove (1) on the original support.
The affected weights are smooth and flat at
the exterior boundaries of that support.
The overlap kernel is smooth in an admitted
neighborhood there. For fixed unaffected links
with a zero unvaried weight and no force on
that weight the integrand is zero. On all
other slices use the smooth extension by
zero in the varied links, as in
[Weak graph §1](../overlap_adjoint_20261205/overlap_variation_graph_dec27.md).
This also supplies the finite integrability
used in Contacts §3.

## 2. Removing a surviving gauge component

**Lemma.** For each term of Setting with at
least one new surviving literal gauge component,
the corrected value (4) of Contacts obeys
$$
               \|\mathcal I_H\|_{\rm TV}
                            \le C_m M^{-m}\qquad(m>0) .            \tag{2}
$$
Take variation in the joint measured graph,
with the auxiliary history integrated. Include
the actual physical and elementary coefficients
on the stated smooth test balls. In the
unmeasured value the same bound holds for the
literal term, with no added contacts.

Fix $i\in H$. Pair the subsets as $S,S\cup\{i\}$
for $S\subseteq H\setminus\{i\}$. Initially
use smooth $B$ in every matched term. **Only**
the labels having no direct elementary contraction
with $R_i$ need pairing. For an assignment
with such a contraction the long entry of
Columns §3 remains after transposing $\mathcal X_S$,
by §1. Its term has (1). No corresponding
contraction is possible on $T_i$. In the
remaining assignments the masks, test and
entire complementary expansion agree, including
the signs on moving the $i$th factor to the
front. In particular a measured letter from
$r$ in the occupied coefficient is now an
ordinary letter in the remaining word.

Denote that word including the other coefficient
tensors by $E_S$. It includes the actual
$T_j$ on $j\in S$ and all unremoved
microscopic slots. Apply Contacts (2) with
$B$ there replaced by $\mathcal X_S B$.
Because the separated motions commute, the
two terms on the left are exactly the paired
terms here with this common assignment. The
right side is the sum of terms
$$
                \pm\omega((\delta_i E_S)\mathcal X_S B).           \tag{3}
$$
No differentiation of $R_i$ remains on this
side, and no extra derivative of $B$ in its
direction.

We check the four parts of $\delta_i$.

1. $\mathcal X_i$ cannot hit the integrated
   physical pullback. It misses every fixed
   stencil, force and transport of the other
   microscopic rows by their gaps. A derivative
   on a kernel in another row marks a bond near
   $i$ on an entry joined by a bounded chain to
   that other root. Thus (1) applies. This
   includes the trace term with its summed site
   and a second derivative of $D$ on distinct
   links. The same statement holds on exposed
   kernel coefficients remaining after a direct
   hit on that other row.
2. In $P_i(D_i X)_l\partial_l E_S$ the index
   $l$ is a site of a deleted letter. It is
   either in a distant fixed stencil or retained
   buffer, an unpaired site at a gap by the mask,
   or joined by a bounded chain to another
   microscopic root. The entry of $D_i$ joins
   the varied link to that site, even if the
   other end of the entry is summed over the
   entire lattice. One has (1).
3. In $(H_i)_{lm}\partial_lP_i\,\partial_m E_S$
   use the deletion at $m$. The charge matrix
   does not move its site. The assertion of
   item 2 applies with the other end at a slot
   of $P_i$.
4. In $P_i(H_i)_{lm}\partial_l\partial_m E_S$
   either deleted end gives the same chain
   argument. It is immaterial whether the two
   deletions are in a common factor.

For the chain statements, the microscopic
representations of Equations (2)–(4), the
stencils in Several and
[All Lemma 1](../overlap_adjoint_20261205/overlap_all_equations_dec29.md)
have only fixed ranges or entries of overlap
kernels or their indicated derivatives joining
to the root. Identity entries have zero
range. The additional $T_j$ are fixed
stencils. A deletion can remove a letter
but retains the tensor that placed its
index. In the two cases of a trace or a
freely summed cubic, it is the **old
differentiated bond** near the other root
that anchors the chain. There need not be
a nearby end of the kernel by assumption.

Transpose the remaining $\mathcal X_S$ in
(3) onto its full smooth density as in Contacts
(6). By §1 none of the resulting terms loses
its long entry. Thus (1) holds with a constant
times $\|B\|_\infty$, without any derivative
norm of $B$. Pass to the bounded Borel
coefficient by Contacts §3. The identity
and estimate refer to matched terms prior
to taking absolute values. Sum over the fixed
subsets and the polynomial number and costs
of placements. Since $a=a_0/M$, (1) gives
(2) for each prescribed $m$. Taking variation
is legitimate by (6) of Contacts since the
estimate is independent of the unit graph
test. In the absence of measurements only the
empty subset survives. The same computation
then gives the unmeasured assertion.

This proof uses an exponential from a long
operator kernel **after** assigning the
incidences on the elementary factors. It
does not multiply the measured factorization
error by a high power of $M$.
