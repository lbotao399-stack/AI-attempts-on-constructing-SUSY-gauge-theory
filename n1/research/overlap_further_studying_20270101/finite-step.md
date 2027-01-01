# The number of active arguments in a marked return

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the corrected massless return
of [Physical step](physical-step.md) and the deep interior
sequence of [Long window](long-window.md). We work at the
level of a **single** return. This gives a local estimate
needed for [Invariant order §6](invariant-order.md). Further
operations intervene before the product there.

## 1. The comparison

Put $g=(\log M)^{-1/2}$ at the middle level $j$ and
use $O_*(g^a)$ as in [Slot transfer](slot-transfer.md).
Enlarge the interval on either side to any fixed multiple
of $\log(1/g)$ in log ratio. Throughout, $x_s\asymp g^{-2}$
and the ratio $L$ and index $J$ are constant along the interval.
Use axial polynomials in scaled link variables and spin
arguments with **flat full-covariance Wick coordinates**.
That is, both at the incoming and at the receiving level
a polynomial denotes the Wick-ordered polynomial with
those coefficients. The scalar needed for this convention
is included, restoring the constant if it was originally
kept separately. Use the common $\beta_j$ of Short §2.
We use the means, projected spin contraction and link
noise of [Short §§4–5](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md)
on the regular slots. Let $A_s$ be the flat linear map
on one open letter. On Wick coordinates its ordinary
symmetric and exterior extension $\mathcal A_s$ is
the leading moment map on the whole word.

Consider the output insertion linear in a marked
polynomial, including its numerical part, with the
unmarked scalar divided out in the formal source
identity. We mean the moment map (or the coefficient
of a *single* insertion in the logarithm), not a
pointwise inverse of the signed density. In particular
all contractions inside that insertion are included.
Then on fixed-degree input forms we have
\[
      \mathcal A_s+U_s+V_s+\mathcal E_s .                            \tag{1}
\]
The maps $U_s,V_s$ have respectively $O_*(g)$ and
$O_*(g^2)$ bounds on coefficients, with spectator
action $A_s$. A kernel on $k$ selected letters with
$l$ output letters has
\[
                 k+l\le3\quad\text{in }U_s,\qquad
                 k+l\le6\quad\text{in }V_s.                        \tag{2}
\]
The bounds are in the exponential polynomial norms
of Long window §2, with one reduction of rate allowed.
The remainder has **actual marked norm**
$O_*(g^3)$ on a unit polynomial, including extracted
numbers. One uses the covariantized representatives
on the two sides. All comparisons are on regular
forms plus the corresponding error arrays and old
tests. Exceptional terms only need their value bounds.
A fixed allowed cover exponent can be prescribed first.
Constants may depend on the fixed list and degree.
In (2) the kernels can have arbitrary spatial indices,
including on open outputs. No assertion about the sign
or value of one such kernel is made.

For several polynomial factors evaluated together the
same rule means to pass to Wick coordinates on the
**whole** first. In particular free cross contractions
of two factors are not charged against (2).
Bounds on a fixed set of marked factors use a
spanning tree of contractions or read changes on
each connected group, as in Physical step (2).
Products separated into more than one group use
the tensor product of these estimates.

## 2. The old unmarked term at second size

We first give the additional estimate that allows
arbitrary-degree marked forms in (1). The incoming
unmarked regular correction $E_s$ in Physical step
can be used, to error $O_*(g^3)$, as a polynomial
of degree at most four with exponential coefficient
bounds $O_*(g^2)$, besides numerical terms. The
error here is for one specified insertion of $E_s$
in the connected return. The comparison includes
the terms generated at all earlier steps of the
integration. Merely estimating its norm by $16 w_s$
would not prove this assertion.

Keep all fitted parameters fixed at their actual
values at every step. We describe the proof with a
site as norm anchor. Pass to the regular arrays of
the step with constants removed as follows. A constant
on a good indicator may be separated by the exact
identity of Physical step §5. The opposite term is
retained at a hit of that indicator. For a conditional
response that hit has a compulsory seed or joins
an old exceptional component, with the cost in
Physical step §§2–4. A hard test on the receiving
side is kept, so this argument never differentiates
a good indicator. One may equivalently compare
regular arrays modulo terms constant on their
specified good domains, restoring the constants and
the exceptional copies before the next return.
For two different expressions of a regular polynomial
with the same arguments, take common guarded paths on
their shared good neighborhood. Expand each original
mask as in [Moving a support (1)](moved-support.md)
before this identification. Unmarked instances of
such a change in the comparison are polarized on
one old occurrence at a time. They are summed at
a hit, with the full old exponential retained for
all other occurrences. Thus the polynomial
identification is never a deletion of a mask in
the unmarked measure.

Here is the recursion used in this comparison, before
normalizing the polynomial coordinates.

* Terms involving two old corrections or one old
  correction and another weak vertex have cost
  $O_*(g^3)$ by the old-occurrence rescaling of
  Physical step §4. A prescribed old term returns
  linearly with the same map as a single mark.
  In taking this derivative the wave and both
  resetting coefficients are **held fixed**.
  Equivalently use the actual derivative at the
  actual background on $E_{s+1}$ in the first-order
  Taylor formula for the change from zero old
  correction. The error with two old occurrences
  costs $O_*(g^4)$ by the distinguished-hit estimate.
  Old exceptional hits and differences of supports
  cost less than every fixed power of $g$ in this
  regular comparison, by the seed estimate. A
  numerical output of a linear step is removed by
  the above rule, preserving its value in the scalar.
* With no old correction, the new regular term up
  to $O_*(g^3)$ is a polynomial of degree at most
  four, of size $O_*(g^2)$, with the same assertion
  for the added resetting terms. For the pure gauge
  part this uses **both** stationary subtractions.
  The two-cumulant comparison and the curvature
  elimination in Physical step §4 leave the
  zero-argument coefficient at power $\beta^{-1}$
  and the errors of size
  $p_s |\beta|^r t_s^{3+2r}$ for $r=-1,0,1,2$.
  In the last estimate the exponent $3+2r$
  is used on the discarded terms only. This is
  $O_*(g^3)$, including derivatives. In particular
  one cannot keep an unsubtracted stationary
  six-argument product from the square of the
  cubic. In the occupied part the two retained
  expectations there use at most two one-pair
  factors. A full contraction of the link argument
  of each of two one-pair factors leaves up to
  four open spin arguments at size $g^2$.
  The degree-two stationary terms with link
  arguments have already been matched, including
  the mixed covariance with the gauge cubic.
  Adding a link to a remaining four-slot tensor
  costs a further weak factor. These are the
  **regular** comparisons of Physical step §4
  on the original columns, before discarding
  the number in the zero-slot term.
* In Physical step §5 the wave costs $O_*(g^2)$
  and its linear representative is a two-slot
  kernel. Changing the underlying band or attaching
  a link beyond the flat value in this representative
  costs $O_*(g^3)$. The spin moment corrections
  are copies of two-slot stencils. A change of
  kinetic coefficient of size $C_J/(L S_s)$ on a
  curvature square gives a quadratic polynomial
  of size $O_*(g^2)$, with further terms
  $O_*(g^3)$, since the physical link arguments
  are in units $t_s$. This statement concerns
  the correction exponent. The change of the
  comparison action itself is accounted for by
  the actual prescribed stationary recursion.
  For a difference of constant terms retain the
  two copies above. The regular coefficient
  estimates hold at the new short threshold
  with its actual compensating stencil. No bound
  is needed on a retuned flow with a deleted
  old occurrence.

The polynomial parts here may be taken with the
exponential length bound of [Rooted germs (1)](rooted-germs.md)
using [Same vacuum §3](same-vacuum.md) for the two-
and four-slot ends. The resets are local stencils or
the wave stencil on the projected band, with the same
type of bound by the band convolution estimate. For a
fixed compact stencil one can decrease the rate so that
its diameter times the rate is bounded. With the
cutoff changes, use the coefficient bound before
clipping and sum the omitted lengths, as for
[Tangent §3](../overlap_adjoint_20261205/overlap_schedule_tangent_dec26.md).
Only a fixed number of degrees and rates is needed.
To iterate these facts start at a later level $t'$ with
$M_{s,t'}\ge g^{-10}$, increasing that interval if
necessary to include all levels under consideration.
Use the least such distance from the fine end of the
desired interval. On the full history the estimates above
are uniform beyond $t'$. At $t'$ put all of the
$O_*(g^2)$ input in the remainder except for a compact
lift of its numerical readings through weight four.
Use the right inverse of [Columns §1](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
on the constant-profile readings. It has bounded
pre-ratio norm, as does the reading itself on this
order. The actual compact stencil is a covariantized
polynomial of degree at most four in the flat variables,
up to an error $\mathfrak p g$ per unit coefficient.
Indeed all types through four have at most two
letter arguments. Linearize the clovers, links
in spin transports and covariant differences in the
units of Short §4. Each omitted nonlinear term costs
an additional $t_s$ times scale polynomials. For
exact readings of this polynomial use the finite
Neumann correction of the
[Short supplement §4](../overlap_adjoint_20261205/overlap_schedule_short_distance_review_supplement_dec26.md).
Thus one may use an **exact** right inverse in that
polynomial class. The bound on the correction in
the actual norm is $o(1)$ relative to a unit
stencil, so the pre-ratio estimate is retained.
Removal of scalar constants pertains only to the
separate zero-weight coefficient.

At an intermediate level write the regular part as
$\mathcal C P_s+R_s$, with $P_s$ of degree at most
four and $\mathcal P_{\le4}R_s=0$. For this calculation
use ordinary polynomials, undoing Wick order if
necessary. At each step carry $P_{s+1}$ by the flat
conditional expectation including noise, modulo
numbers. The difference from the actual linear step
costs $\mathfrak p g\|P_{s+1}\|_\kappa$ by the
one-step comparison of Long window §2. The new
polynomial from the reset and the zero-old rule is
added to this one. Apply the full one-mark step
to $R_{s+1}$, add all remaining errors, and move
the compact lift of their readings through four to
the polynomial part. In this decomposition set
$a_s=\|R_s\|$ and $b_s'=\|P_s\|_\kappa$. The
actual estimates give
\[
 \begin{split}
 a_s&\le L^{-9/10} a_{s+1}
                  +\mathfrak p(g^3+g b_{s+1}'),\\
 \|P_s\|_0 &\le\mathfrak p(g^2+a_s)
                             +\mathfrak p g b_s',\\
 b_s'&\le \mathfrak p(g^2+a_{s+1}+g b_{s+1}')
                 +\mathfrak p\sqrt{b_{s+1}'\|P_{s+1}\|_0}.          \tag{3}
 \end{split}
\]
For the first line, sum the $L^4$ children of the
unmarked density at a coarse site. Each costs at
most $C_J L^{-5}$ by the zero-reading bound of
Physical step §6, including the compact subtraction
at pre-ratio cost. Use the spare output exponents
for the input of this argument. Constants left on
long supports under the original convention can be
kept with their masks and removed as in the scalar
extraction before applying the bound. In particular
a zero-slot constant on a short support is not
treated as a weight-five field. The second line
uses the actual $16w_s$ bound for $E_s$ and
common-box recovery, as in (3) of Long window. For
the third use the spare exponent interpolation of
that note. The compact projection is paid once
on each forcing, not on the preceding polynomial
in each iteration.

The same maximum argument gives
$\max b_s'+\max a_s\le\mathfrak p g^2$.
Substituting into the first line then yields
\[
                 a_s\le\mathfrak p
                    \big(g^3+g^2M_{s,t'}^{-9/10}\big).
\]
The desired approximation follows. All arguments
used the returns on the original background. The
bookkeeping difference $P_s$ need not be a fitted
unmarked action by itself.

## 3. Keeping the two sizes on a marked return

Use (1) of Rooted germs and the actual $C[I,I]$
marginal of [Window floor](window-floor.md) on the
marked read, including any unmarked attachments.
On a support with no compulsory seed pass to the
regular germ **after** comparing this marginal to
the full one. Use the cutoff and flag decomposition
of Physical step §3. Each omitted length costs
$e^{-c_J b_s}$ on one kernel. Each newly removed
constraint has the conditional tail with cost
$\exp(-c_J S_s^2/(1+b_s)^C)$ on the union of the
actual reads. A union of cover greater than
$(1+b_s)^2$ can first use a spare exponential.
For the fixed-degree polynomial one can increase
the norm requirements by any fixed power of the
number of arguments before using these gains.
They suffice for $O_*(g^3)$ including all fixed
derivatives. This is the marginal comparison
of Same vacuum §3 on a general marked polynomial:
a product of $m$ specified slots has at most
a fixed number depending on $m$ of choices of
open ends and ordered contracted pairs. The extra
chains of kernels are summed from the mark,
retaining the paths joining their arguments.

In the regular calculation retain the following
terms. The size index $a$ means that the coefficient
costs $O_*(g^a)$. In counting polynomial degree
count together the Gaussian fluctuation, scaled
external link, uncontracted spin slot and any
spin source slot. Use a source variable for a
marked letter only when that letter is selected.
The other sources will remain in the free exponential.

|Change| Size index | Maximum degree including its affected sources |
|---|---:|---:|
|Correction to one linear link or curl in a mark|1, 2|3, 4|
|Change in a spin end or a spin pairing|1, 2|3, 4|
|Change of the Gaussian marginal or conditional mean|1, 2|3, 4 for one connected change|
|Classical residual, after its quadratic subtraction|1, 2|3, 4|
|Order-zero action coefficients with positive link degree|1, 2|1, 2|
|Occupied exponent with one pair of slots|1, 2|3, 4|
|Incoming regular correction of §2, wave and width changes|2|4|

We expand the degree count to specify which contributions
are included.

* A scaled fine curvature or axial argument is linear
  in the scaled coarse argument and Gaussian variables
  at size zero. Its degrees two and three have respectively
  one and two extra small link factors after dividing
  by the link unit. This follows from the expansion of
  the actual constrained affine chart and its inverse
  in [Remote response §§3–4](remote-response.md).
  Include the transports of each slot to the prescribed
  root. A single extra link has the same cost. To
  reexpress the receiving polynomial as a covariantized
  form use the inverse substitution through the two
  sizes. On a fixed retained axial box the strip
  conversion has linear part the identity on the
  independent directions. Its quadratic change is
  canceled by the negative quadratic term and its cubic
  by the negative cubic plus the derivative of the
  quadratic on that quadratic. Each of these operations
  replaces one variable by two or three of the same
  degree count. The extra paths have the fixed-order
  length bounds of Rooted germs §7. Changes of frame
  of a previously changed argument must be retained.
* The spin transfer at fixed links has only open ends
  and pairings acting on the marked slots, with an
  exponential quadratic in the remaining spin variables
  and the rectangular scalar. This is the exterior
  identity used in [Filtered charge §1](filtered-charge.md).
  Use its **projected** contraction for a regular end.
  A coefficient of link degree $i$ on an open end
  carries one marked source, one spin output and
  $i$ links. A pairing carries two marked sources
  and $i$ links. A quadratic exponential term carries
  two spin arguments and $i$ links. After the flat
  subtraction $i=1,2$ have the stated costs by
  Rooted germs §5, also for the actual stationary
  displacement. The change of an occupied scalar
  carries no spin arguments. The reset of size
  $O_*(g^2)$ need only be retained at its flat
  value.
* For the Gaussian marginal one can either differentiate
  its density or differentiate its moment formula.
  In the latter a differentiated covariance selects
  two Gaussian factors and supplies its link arguments.
  Equivalently its logarithmic density, evaluated on
  the held coordinates, is a trace and a quadratic
  in the Gaussian variables with coefficients analytic
  in the small background. Homogeneous change $i$
  thus has degree at most $i+2$. The inverse and
  determinant derivatives follow by insertion on
  the selected chains as in Window floor §§3–4.
  A constant change of normalized Gaussian width
  from changing the common coupling costs
  $O_*(g^2)$ by the adjacent coupling comparison
  of Short §4 summed on this interval. The classical
  coefficient carries one inverse squared link unit,
  and the residual starts at cubic degree. This
  explains its row and the different row for terms
  without this inverse unit. A difference of tags
  in a first derivative acts on exactly the same
  number of arguments.
* The regular estimates through the indicated degrees
  hold in the differentiated norm. For a homogeneous
  piece with $i$ small arguments each differentiation
  of an argument replaces it by a normalized variation
  of that same size. Higher derivatives of a kernel
  use the same number of occurrences of weak
  directions. The first omitted pieces are bounded
  by $p_s|\beta_s| t_s^5$ in a classical row,
  $p_s\sqrt{|\beta_s|}t_s^4$ in a scaled link
  and $p_s t_s^3$ in a regular unscaled kernel,
  with fixed polynomials in the struck Gaussian
  coordinates. In the density comparison one can
  differentiate the integrated Gaussian polynomial
  along the covariance segment: the segment is
  positive on the real calculation by the two
  endpoint bounds, and a third derivative inserts
  at most six additional Gaussian coordinates
  and three differentiated coefficients. This
  gives the same estimate without requiring
  ordinary moments of a formal inverse density.
  Finite real Taylor remainders use the retained
  chart. For Gaussian arguments outside it use
  the tail estimate before Taylor expansion.
  No derivative of a hard assignment is taken.
  More than two weak occurrences are summed by
  the graded radius of Physical step §4 with the
  polynomial mark fixed. Each occurrence at a
  specified hit obeys the same bound with its
  prescribed input and output cover. The finite
  extra slot choices multiply the rooted estimate
  by a polynomial in the number of hits, absorbed
  by decreasing the expansion radius. One old
  correction with any additional weak occurrence
  costs $O_*(g^3)$. This accounts for the discarded
  terms together with the error of §2.

## 4. Unselected arguments

For a direct count use a finite list of linear input
variables $x$ and source variables $z$ of matching
parities. In the proof denote their regular flat
covariance by $C_f$ and the coarse covariance by
$C_c$. The notation $\tfrac12(z,Cz)$ means the
contraction of two terms of the even polynomial
$z\cdot x$ in their original order. In the flat
calculation the conditional image of
\[
         \exp\big(z\cdot x-\tfrac12(z,C_fz)\big)
\]
is the corresponding coarse Wick exponential with
linear exponent $z\cdot A_s x_c$, by Short Lemma 3.
The covariance identity is on the curls and spin
slots. For an independent axial coordinate use
the linear strip representation in Short (16).
One can take a coefficient in even formal variables
and exterior coefficients in odd ones. There is
no convergence claim for an exponential of an
interacting insertion.

At fixed forest any retained correction of §3
acts on this exponential by a polynomial times
the same exponential. Indeed a Gaussian leg can
be paired with another leg of that polynomial,
left as a coarse linear argument via the mean,
or contracted once into the exponential, in which
case it becomes a linear source. There is no
increase in the total degree of polynomial arguments
plus selected sources. To pass to output Wick
coordinates one can contract within the resulting
polynomial or contract an argument of it with the
free coarse exponential, replacing the argument
by one linear source. Undifferentiated exponential
factors are unchanged. Likewise a nonlinear correction
to a letter of the input exponential selects its
own source. Acting on a previously produced polynomial
instead of on the exponential only decreases the
bound on the total degree. These statements hold
for exterior factors by moving each contracted
entry to its partner first, which gives the signed
graded product on the unselected slots.

At zero size the free conditional image just used
is independent of the tree choices: in the gauge
sector use the full-slice identity of
[Same vacuum §3](same-vacuum.md), and for the
spin slots use the flat projected transfer.
In taking averages over trees one can therefore
factor out the same free exponential. The order-two
coefficient includes the covariance of the order-one
terms after this factorization. The resulting
products have degree at most six. For each coefficient
inserting the vacuum normalization subtracts
products with the same bound. Contributions with no
selected source cancel, since the image of the unit
is exactly one. Reading the remaining coefficients
proves the selected-slot form of (1) and (2).
This argument explains why changing the covariance
of every unselected contraction by a separate
uncontrolled error could give a wrong order count.

For the spatial bounds at a fixed tag use the
coefficient estimates of Rooted germs (1) and the
contraction path estimate in its §7. A vacuum
component without a connection to the insertion
cancels in the normalized expectation. For paths
to the active arguments take a spanning tree of
the short kernels, leaving half the exponential
on its lengths and summing the remaining kernels
with their ordinary anchored bounds. A connection
through tag covariance alone uses the one-site
change estimate of Rooted germs §6, including the
changed site in both trees. Thus the bound remains
anchored to the insertion. Terms in the Wick
conversion that use a full covariance within an
existing form use the polynomial bound on that
covariance from Long window §2. When acting on
distinct forms with no bound on their relative
positions, leave the full free contractions between
them in the initial Wick conversion. The conditional
join estimates are for the exponentially local
step kernels. They do not give an exponential
bound on the complete massless covariance.
For the output weight sum, an unselected letter
uses just the principal linear map on its endpoint,
so the exponent estimate of Short (20) applies
with the degree budget enlarged by six. The
comparison on finite boxes retains the same
omitted-length errors by Short supplement §3.
This proves (1) for the single return.

The remaining issue for Invariant order §6 is
to carry (2) through an entire **ordered inverse**
and the physical quotient. A lower-weight
subtraction selected by inspecting the entire
word could in general involve every spectator.
Nor may one simply multiply the error in (1)
by a power of the full ratio across the window.
