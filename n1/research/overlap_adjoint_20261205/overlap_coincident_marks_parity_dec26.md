# The first correction to a single lowest-weight column

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Theorem 8.1, (10.18)–(10.21), (10.28)–(10.30),
(11.6)–(11.8), the degree table on pp. 149–151,
(12.6)–(12.9), (13.6)–(13.9), (14.1)–(14.5)
and the common chart on pp. 168–169. The proof uses
only the real fit with the actual adjoint rows and the
additional finite choices allowed by Common §1.

* [Common §1](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(7)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(5)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Integration §§2–5](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Kernels §§2–4](overlap_order_kernels_dec26.md)
  **2defd13a61842e148cf526e84dd05a93ce149c19**.
* [Spin history §§2–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–2](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Phase §§1–3](overlap_current_phase_dec25.md)
  **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
* [Window §2](overlap_current_comparison_window_dec26.md)
  **30e69f27b1122fcdf20d753172373db4d7d575d8**.
* [Short distances §§1, 4](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Mixed (1)–(4)](overlap_occupied_mixed_dec24.md)
  **0acf56e684731b3bb5b6cabfb00e02c4c1bd8326**.
* [Normalization §§1–2](overlap_order_normalization_dec26.md)
  **6b5b14e9c0e6589d5c0e25181db3a5b9460f3299**.
* [Components §§3–5](overlap_occupied_components_dec24.md)
  **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
* [Linear §§2–4](overlap_division_linear_dec24.md)
  **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
* [Insertions §2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Powers (1)](overlap_charged_powers_dec25.md)
  **0becea78f48aaa7516c8513f9be4e1d338b00cfa**.

## 1. A one-step assertion

Use the massless adjoint Majorana overlap of Step, all axes
antiperiodic, periodic SU(2) links, no center background.
Use every original word with its original vacuum, and the
actual common schedule with all hypotheses of Columns.
Here we study the numerical array of **one column on
the constant lifted test**. There is no profile evaluation
at a discontinuous periodic spin test. The constant is
the one used in taking the local reading in Columns (4),
with the recorded seam transitions on each lift.

Take weight $w=3$ or $7/2$, respectively the six bilinears
or the full 24 curvature–gluino components of Insertions.
Write $P_w$ for the reading at the indicated level. Use
the numerical step of Columns (2) with its scalar extracted,
and the average in Columns (4), multiplied by $L^w$,
$$
         \mathcal A_s=L^w L^{-4}
                  \sum_{\substack{u\ \mathrm{at}\ o\\
                                   \mathrm{children}}}T_s^u ,
         \qquad L=L_{s+1},\quad j=J_{s+1}.
$$
The output anchor is $o$. This scaling is solely in the
estimate of the matrix in Columns (5). The reading multiplier
$H_w$ of Columns (2) is
$$
 H_3=(h_s/h_{s+1})^2,\qquad
 H_{7/2}=(t_s/t_{s+1})(h_s/h_{s+1}) .
$$
Keep these factors exact. Write $g=x_{s+1}^{-1/2}$ for the
scale parameter of Step and $p_s$ for a scale polynomial
there, allowing fixed products on the current and adjacent
steps. In particular $p_s\le C_\delta x_s^\delta$ for
every $\delta>0$ by Step (3)–(4). All the fixed-ratio
constants and reciprocal rates below are included in that
delay. Use the numerical norms of Columns with the slot
weights, exponent two, second moment and six regular
derivatives, and the value norm on exceptional entries.
For these two readings these orders suffice also for the
gain on a zero reading by Linear §§3–4 and Columns §2.
In particular
$$
       \|\mathcal A_s\|\le C_j,\qquad
       \|\mathcal A_s G\|\le C_j L^{-1}\|G\|
                                         \quad(P_wG=0) .            \tag{1}
$$
Here $C_j$ is chosen before the ratio. Norms are uniform
over roots, and a zero reading is imposed at each input root.
Use the original short cutoff, masks, positions and all
signed slot lists. The orders suppressed in this estimate
are still used for the background construction.

Two spaces of arrays will be used for approximation in
these norms. On a short regular record with the tested
rectangular patch of §2 take the axial logarithms divided by
$t_s$ and the **formal** exterior slots in that axial frame,
as in Phase §3. Use the level of the record in these units.
Count one degree per logarithm and one per slot. Keep
the original slot weights in the norm. Transport back after
forming an invariant polynomial at the root and retain the
actual good indicator.

* In $\mathscr L_s$ use two slots and no logarithm for
  $w=3$, and one logarithm and one slot for $w=7/2$.
* In $\mathscr O_s$ use odd **total** degrees at most
  five, with the actual slot parity. In particular at two
  slots in even parity this requires an odd logarithm
  degree. At one slot in odd parity it requires an even
  logarithm degree. A degree-one invariant vanishes.

The spaces contain sums on the indicated records, including
all positions, spins and allowed constant color tensors.
They are zero on the other records. A constant color tensor
means invariant under a simultaneous rotation. In the
second space it follows that $P_w=0$, since the one-slot
constant vanishes and no one-slot linear term is present.
A differentiated endpoint rotation on that constant gives
zero too.

We prove the following estimates on the numerical lists.
For $G$ in $\mathscr L_{s+1}$,
$$
 \begin{aligned}
  \mathcal A_s G &= G_0+G_1+B_s+R_s,\qquad
                  G_0\in\mathscr L_s,\quad G_1\in\mathscr O_s,\\
  P_wG_0&=H_w P_wG,\\
  \|G_0\|&\le p_s\|G\|,\qquad
  \|G_1\|+\|B_s\|\le p_s g\|G\|,\\
  \|R_s\|+\|P_w B_s\|&\le p_s g^2\|G\|,\\
  \operatorname{dist}(\mathcal A_{s-1}B_s,\mathscr O_{s-1})
                     &\le p_s g^2\|G\| .                           \tag{2}
 \end{aligned}
$$
Use the last line only when the next step is in the
large-$x$ range of these assertions. Distance is in the
same array norm. The term $B_s$ allows an actual union
of two short records, without requiring it already to
have a common rectangular mask. For $G$ in
$\mathscr O_{s+1}$ we prove
$$
          \operatorname{dist}(\mathcal A_s G,\mathscr O_s)
                            \le p_s g\|G\| .                        \tag{3}
$$
For (2) at the bare start use the prescribed raw columns
with their stencil cost and their actual reading in place
of $G,P_wG$. All estimates hold as operator bounds on
the finite lists of input basis vectors. The first-order
terms in (2) are needed in the array norm even though they
do not change its reading to first order.

## 2. Rectangles and the size of the two parts

Here are the precise support conventions in the comparison.
Use the common short rectangles of Columns §2, Marks §4
and Phase §3. The distinguished rectangular patch may
also be a smaller box inside the tested short rectangle
containing the variables of the polynomial, its anchor,
slots and axial paths. Keep the full tested set in the
record. Fix a deterministic choice of axial tree per
rectangle, taking transformed copies in the symmetry
average. Use separate records when these choices differ.
One may use zero on an unused record. The support and tag
choices are made for the whole tensor before estimating
its entries. At a singleton with short old support and
short attached lengths, (11.6)–(11.7) and Components §3
include the comparison rectangle with its guards. In the
common short sum use the common ball of Marks §4, with
the signed correction there. The following details of
this use are relevant.

1. With input cover below $\lceil L^{1/3}\rceil$, old
   displacements in projected units are bounded by
   $C(1+b_{s+1}\lceil L^{1/3}\rceil/L)$. Shorten the
   attached length cut to $c'_j b_s$ with $c'_j>0$
   small at the fixed ratios. The discarded terms with
   their original weights, slots, derivatives, assignments
   and indicators cost $p_s e^{-c''_j b_s}$ times the
   input bound by the length reserve. All short slot
   positions, required path and frame arguments, windows
   of (10.18) with their crossing rows and local halos
   fit the common lifted patch as in Columns §2. For
   stationary comparison rows one can restrict also
   their summed displacement to this patch, losing the
   same exponential by Stationary history §2 and Lemma
   10.8. This is a restriction on attached lengths.
   It does not delete any part of the old support or
   shorten a physical stencil.
2. The radius used is at most $C_j b_s$ with constants
   fixed before the ratios. Use the bounded cover of
   these boxes strictly below the **outgoing**
   $\lceil L(J_s)^{1/3}\rceil$ as in Columns §2.
   A connected pair of the short lists used below
   fits a box with a further fixed enlargement, since
   the two supports intersect. Use the same pre-ratio
   reserve for that enlargement for either neighbor,
   also for the bounded number of slots through five.
   No lower bound on an earlier ratio in terms of a
   later ratio is involved. The short side condition
   in Step §1 permits all these lifts. A change of
   test uses exactly
   $$
       \chi_X f=\chi_B f+(\chi_X-\chi_B)f,\qquad
       \chi_B f=f(1)+\chi_B(f-f(1))-(1-\chi_B)f(1)
   $$
   for $X\subset B$, with the second equality only on a
   scalar. The corrections use the old value where
   it is defined and meet the actual assigned flags.
   The preliminary bound is a scale polynomial by
   Marks §3 with the one label scaled down before
   applying the tree bounds. Hence the flag remainder
   costs at most $p_s e^{-c'_j S_s^2}$ at a reduced
   rate. These are the fixed single-occurrence
   alignments of Phase §3. We do not move arbitrary
   two-vertex terms to another mask in order to
   obtain (2).
3. On a regular rectangular record, the polynomial is
   in the actual off-tree axial coordinates. Their
   absolute values in units $t_s$ and all their
   normalized derivatives through order six cost
   $C'_j(1+b_s)^{C'_j}$ by the axial strip estimate and
   differentiation of the frame paths. Only a bounded
   number of slots occur. Conversely each polynomial
   coefficient can be read by taking independent
   off-tree bond variations at identity, divided by
   the Taylor factorials, with the tree fixed there.
   In these variations the axial frame is the identity.
   For ordered repeated variations use the exponential
   coordinates of the bonds. Conversion between their
   derivatives at zero and ordered left derivatives
   uses bounded constants through order five since every
   extra argument has its $t_s$ and $t_s\le1$.
   There are at most a fixed power of $1+C_j b_s$
   such choices per slot tensor. The slot moments and
   any fixed adjustment to its cover cost are bounded
   by a scale polynomial. This calculation is on the
   formal arrays, before any evaluation in the occupied
   subspace. In particular it never inverts that projection.

Consequently for any sum on the same records,
$$
        \|G_0\|+\|G_1\|\le p_s\|G_0+G_1\|,\qquad
          G_0\in\mathscr L_s,\quad G_1\in\mathscr O_s .              \tag{4}
$$
Take these jets on each record, separating degrees two
and odd, evaluate their polynomials on that record and
sum with the original weights. This explains why a
cancellation on distinct lifts of a winding term is
not inverted. Also $\mathscr L_s$ has a right inverse
for $P_w$ with norm bounded **before** the ratios.
One can use the two slots at the anchor or the linear
plaquette curl in axial logarithms divided by $t_s$
with the slot at the anchor, with the factors of
$h_s^{-1}$ per slot as in Insertions §2. For the
latter use a fixed small patch about the anchor,
with its local axial paths. The lifted curl of
the affine potential is its prescribed constant,
and the gradient of an axial change drops out.
The patch can keep its own tested stencil. These
are numerical comparison inputs, not changes of
the original right inverses. Include these fixed
patches in both spaces as separate records. They
have the same bounded cover and the same projection
to a short rectangle on the next step.

## 3. The principal occurrence including its first variation

We give the expansion in actual small parameters, without
varying a cutoff, mask, or fit in the calculation. Work
first on the short part in §2 with its regular principal
occurrence at zero wave. Fix the tree choices throughout
each Gaussian marginal. The comparison in Window §2,
items 4–5, is needed one degree further for the first
line of (2). We specify the required Taylor bounds.

Write $t=t_{s+1}$ and use the axial slow logarithms in
units of $t_s$. On the actual no-hole list the fine
arguments are functions of the copied field, the window
mean and the centered Gaussian displacement. In (13.6)
that displacement is $g Z$ in the notation of Integration,
where the covariance of $Z$ is $x_{s+1}C/\beta_{s+1}$
on that list. Here $C$ is the window covariance of (10.19).
It includes the crossing rows. Equivalently the physical
displacement covariance is $C/\beta_{s+1}$. Use this
number itself. In particular a replacement of the noise
by a uniform $S_{s+1}^{-1}$ error in the scaled fine
logarithms would be too large for (2).

On the inner lists Taylor expansion gives the following
rules. Polynomial degrees in the middle two columns
refer jointly to the slow logarithms and the centered
Gaussian coordinates, before taking moments.
$$
\begin{array}{c|c|c|c}
  &\text{leading degree}&\text{next degree}&
                      \text{bound on the rest}\\\hline
 \text{fine axial logarithm divided by }t&1&2&p_s g^2\\
 \text{frame rotation or slot transport}&0&1&p_s g^2\\
 \text{open end or contraction}&0&1&p_s g^2\\
 \text{covariance of }Z&0&1&p_s g^2
\end{array}                                                        \tag{5}
$$
The leading entries cost at most $p_s$, the next
entries at most $p_s g$. For random entries allow also
a fixed polynomial in $1+|Z|$ in all bounds, with
all required fixed Gaussian moments absorbed in $p_s$.
The covariance row is in the slow variables alone.
All estimates include six normalized derivatives
in the output arguments. For a monomial this means
differentiate the very polynomial indicated, with
the subsequent derivatives of its chart and frame.
The degree assertion concerns the polynomial before
these derivatives.

Here is a verification of the remainders.

* Before the factors $t_s$, $t$, $g$ are inserted,
  the derivatives of the short local mean and covariance
  in logarithmic arguments have bounds
  $C'_j(1+b_{s+1})^{C'_j}$ through the orders used here.
  Indeed in the no-hole region the stencils are the
  analytic ones on the common chart of November
  (11.8) and pp. 168–169. The mean is $-\widetilde
  R_0^*\,j_{\rm aff}$ with $j_{\rm aff}$ the affine
  source of (10.19), and $C$ the symmetric part of
  $\widetilde R_0$. On every compression in (10.18)
  differentiation inserts derivatives of the precision
  between bounded inverses by (10.21). The fixed-order
  derivatives of the rows have polynomial bounds by
  the local path estimates there. Even counting all
  the entries in the finite windows adds only powers
  of $1+b_{s+1}$ at fixed ratio. Equivalently these
  are the inverse-polynomial local chart bounds on
  p. 169. Decorations involving the order of the
  frame paths obey them by the product rule.
  The identity value of the mean is zero.
* Each slow argument or positive normalized variation
  contributes at most $p_s t_s$. Each noise factor
  costs $g|Z|$. The fine logarithm, including the
  tree change and axial transformations, has zero
  constant term. Taylor through degree two leaves
  $p_s(t_s+g)^3/t$ after division by $t$, at most
  $p'_s g^2$ since $t_s/t\le2$ and $g\le t$.
  Apply this first on the inner range of (13.7)
  where all charts and profiles have strict margins.
  The linear and quadratic terms have exactly the
  indicated degrees. In particular the quadratic
  mean here can be that of the affine square.
  Identifying it with the nonlinear stationary
  displacement is unnecessary and in general would
  require a further covariance as in Mixed (3)–(4).
* For the other rows retain the constant and first
  derivative. Their unscaled second and higher derivatives
  have the same polynomial bounds. For the occupied
  rows use Kernels §§3–4 and Spin history §§3–4,
  where the length-weighted sums include the
  differentiated ends, comparison projections, and
  the inverse paths from the slot transport.
  On the short good charts repairs and clipping are
  inactive. The auxiliary extension used for these
  bounds differentiates smooth functions on their
  own charts. The first-order estimate does not
  differentiate a repair or a selector. The common
  ratio $x_{s+1}/\beta_{s+1}$ in the last row is
  bounded by Step and is held fixed.
* For the normalized derivatives of the remainders,
  if $i$ argument differentials hit a remainder of
  order $l$ with $i<l$, Taylor that differential to
  retain $l-i$ argument factors. Each of the $i$
  differentiated positions has a normalized variation
  costing a weak factor. For $i\ge l$ one already
  has $l$ such factors, using the ordinary bounded
  derivative. Here $l\le3$ and the outer order is
  at most six, so this uses at most six derivatives
  of the chart functions before composition. The
  same rule applies to changes of axial trivialization.
  One can take the inner cutoff in $Z$ as a sufficiently
  large power of $1+b_{s+1}$ on each coordinate
  as in Linear §4. The covariance bound, (12.7) and
  the polynomial count of the list give a tail below
  $p_s g^K$ for any indicated fixed $K$, enlarging
  the power if needed. On that tail use the actual
  protected estimates. For the polynomials themselves
  extend Gaussian integration to the whole marginal.
  Profile removal for their moments with derivatives
  uses the tail of p. 168, also for a marked polynomial
  by the same finite moment bound. The exponentially
  small cut and tail costs times any fixed inverse
  powers used here are absorbed by Step (3)–(4).
  Hard variables in a term needing them use (12.6)
  before taking the derivative bound. None is needed
  on the isolated interior principal occurrence.

At the bare end a two-letter stencil has no link
power. For the clover divided by $t$ the expansion
in its own axial frame has a linear term with its
exact reading and a quadratic correction bounded by
$p_s g$, with the same $p_s g^2$ remainder by the
first row argument. Retain the full compact input
on failure, whose extra inverse $t$ is absorbed by
the assigned gain in Marks §2. This proves the
same rules for the actual raw start, using its own
matching list. In particular the argument at no
stage uses the raw contraction on a projected letter.

**Degree after integration.** At leading order each
Gaussian or exterior contraction removes two arguments.
For the Gaussian moments expand the covariance products
on the actual marginal, since the polynomial moments
are sums of pairings at each fixed slow field. Thus
there is no separate determinant term from differentiating
a probability law in these moments. A perturbation of
one covariance inserts one slow letter in place of
a constant. A perturbation of an end, contraction or
rotation inserts one logarithm or one centered coordinate.
Replacing a linear fine logarithm by the quadratic term
increases degree by one. Consequently starting in degree
two, the first correction has odd total degree at most
three. Starting in $\mathscr O_{s+1}$, the leading
terms have odd degree at most five. All calculations
respect the original exterior order including the
$M-P$ contraction and its different raw counterpart
in Phase (1)–(2). A group average or a change between
the common axial bases at leading order preserves degree.
The first change of frame has the degree-one contribution
already counted in (5). Expectation over the common
tree tags preserves the stated parity at fixed degrees.

For a leading bilinear there is a constant on contracting
its two letters, removed by the prescribed scalar
extraction. Otherwise the leading term has two slots
with constant coefficient. For a leading curvature–gluino
input the mean of its one noise variable is zero and
the output is linear in the slow logarithms with one
open slot. These give $G_0$. Complete the flat open sums
and the stationary linear response on the lift in the
reading, as in Powers (1) and Columns §2. In detail
every constant spin test at an output end gives exactly
$L^{-3/2}$ at every fine position in the matching
band by Spin history (1)–(2) and the alias zeros.
An affine test for the curvature gives, up to a
gradient, the factor $L^{-2}t_s/t_{s+1}$ by
Kernels §2, (10.28) and the first-order alias zeros
of Theorem 8.1. The affine derivative tests a gauge
invariant linear expression, since the axial
transformation at linear order subtracts a gradient
and there is no constant one-slot coefficient. Hence
the gradient drops out. The $h$ and $t$ factors
are precisely $H_w$ after multiplying by $L^w$.
The uncompleted reading has the additional error
$p_s e^{-c'_j b_s}\|G\|$ from the guard, cuts and
period tails, by Phase §2 and Columns §2. One can
correct just this finite reading inside $G_0$ by
the right inverse of §2 and put its negative in
$R_s$. Thus $P_wG_0=H_wP_wG$ exactly in (2).

Take the first variations on the rectangular records
in their own output axial frames for $G_1$. Counting
a first variation twice or using any remainder of (5)
costs at most $p_s g^2\|G\|$, by the coefficient bounds
of §2, the bounded number of arguments, and Step
(3)–(4). This proves the asserted estimates for the
single principal contribution in (2), and (3) on
that contribution with just its leading polynomial.
All statements refer to the actual indicators on the
regular records and the corresponding scalar removal.
In particular the odd-degree polynomials have zero
scalar value at the identity.

## 4. The other terms and the next principal step

Consider now the occurrence with further activities
in either of the two connected sums and the restoration
in Integration §4. The only additional contributions
of size above $p_s g^2\|G\|$ needed for (2) are one
first-grade term, on a pair of short records. We
verify both the cost and the parity on this pair.

**Counting.** Use the distinguished estimate of Marks
§3 on the one label, with its given norm. The ordinary
vertices admit the rescaling of Integration §4 and
November (14.1), with one inverse scale polynomial
in the radius there. In particular two or more
grades cost at most $p_s g^2$ after restoring the
weights, including two uses inside one exponential.
This can also be seen by multiplying each grade-$l$
majorant by $(p'_s g)^{-l}$ with $p'_s$ large enough
for the two geometric ratios. A seed, tail, length-cut
error or mask correction has the stronger estimate
from §§2–3, with a shared tail charged once.
The true inputs $E_{s+1},K_{s+1}$ and fitted wave
satisfy Step (5) and therefore cost at most $p_s g^2$,
also for the changes to open and contracting kernels
by the wave disk of Normalization §2. For an inherited
factor use the explicit hit bound $p_s\|E_{s+1}\|$
or $p_s\|K_{s+1}\|$ before summing its attachments.
At the physical start the initial regular correction
has the stronger Step §2 estimate. Flags and changes
of their masks retain the compulsory gain. The
subtractions depending only on the unmarked input
cancel in a single marked increment. In particular no
derivative of a running coupling occurs.

At grade one, the degree table of November pp. 150–151
leaves just a classical cubic multiplied by the actual
inverse coupling in the gauge action, with its actual
sign. All unscaled gauge terms start in degree two.
The occupied contribution is the linear link term
$W_1$ of Mixed (1) and Normalization (2), with two
formal slots. The scalar part has no linear invariant
and the flat occupied graph vanishes on the common
displacement sums. Use the actual clipped short
representatives of Components §3 before expansion.
Terms suppressed by the length cut include the
opposite tails in completing those flat sums. Thus
both first-grade terms have **odd** total degree
three before pairings. Their full local weights after
Taylor include $\beta_{s+1}t^3$ or $t$ and are at
most $p_s g$. Leading substitutions and pairings with
a degree-two input leave odd total degree at most
five. The same count applies to the product of
separate expectations subtracted in the logarithm.
They use one joint marginal for a joint expectation
and the product of those marginals for the separate
term, with the same tag restrictions as in (14.3).
No conditional independence of overlapping supports
is used.

**The union.** Keep for $B_s$ the actual short terms
of this first grade, with the subtractions, through
the two connected sums. In particular their full
regular norm is at most $p_s g\|G\|$. All other
nonprincipal contributions fit $R_s$. The two
short supports in each surviving term intersect,
since disjoint enlarged supports give zero connected
term. Thus they have bounded union cover as in §2.
On a common weak lift of this union, their regular
germs equal polynomials of the indicated odd degrees
up to error $p_s g^2\|G\|$. Precisely, use this
comparison at identity through the reading orders
and on the inner argument lists of a subsequent
principal occurrence through the six normalized
derivatives. All slow logs needed on these lists
are bounded by a fixed polynomial in $1+b_s$ times
$t_s$ by (13.7)–(13.9), including paths between
the two frames, with powers of $1+|Z|$ allowed on
the inner input. The link and Gaussian calculations
of (5) then need only their leading terms, since
the extra grade supplies $p_s g$. A fixed extra
power of $1+b_s$ also permits the change to the
common axial frame as on p. 169. This is a statement
on the unmasked formulas evaluated inside their
own domains. In particular it gives
$\|P_w B_s\|\le p_s g^2\|G\|$ even where the original
test was on the union alone.

**The next step.** Apply $\mathcal A_{s-1}$ to
$B_s$. Its terms other than the short principal
one cost at most $p_s g^2\|G\|$ by the one extra
factor of $x_s^{-1/2}$ or a tail gain, since the
input already has the full first-grade bound.
Here $x_s/x_{s+1}\ge1/2$ eventually. The old union
is short for this step, so the principal argument
on the inner Gaussian range is exactly the weak
argument just used. For clarity, it is the fine
field at level $s$ in the gauge of (13.6) for the
step out of $s$, with the same gauge used over
the union. The strict small-plaquette bounds hold
at each of its test faces. The common lift for
comparison of the two germs needs only the paths
through that inner patch, not a new predicate at
level $s$. The inner cutoff can require the same
Gaussian bounds throughout the enclosing rectangle:
include the remaining coordinates as a marginal
extension for this estimate only. Indeed the whole
short hull with its $600 b_{s-1}$ guard is remote
in the principal case of (11.6). Integrating the
extra coordinates returns the original marginal.
Their complement has the same tail bound with a
polynomial number of choices. Equivalently one
can perform the two Taylor expansions on the
individual weak logarithms of the union, in the
same trivialization, without introducing paths
between the two lists. The center and covariance
arguments of each moment only read its specified
windows. Positive derivatives of the marginal and
all frame changes have the estimates of §§2–3.
On the complementary range use the full bound
on $B_s$ and the original tail and hard rules.

Now carry its odd polynomial by the leading step
of (5). Its bounds on coefficients are at most
$p_s g\|G\|$ by the actual first-grade weights
and the finite-position count. All changes cost
another $p_s g$ and every pairing removes an
even number of arguments. On the new common
short rectangle this gives a member of
$\mathscr O_{s-1}$ with error at most
$p_s g^2\|G\|$. This proves the last line of
(2). For (3) every additional ordinary occurrence
has the full allowed cost $p_s g\|G\|$ already.
This proves (2)–(3) for the complete step.

Only one or two adjacent integrations entered
the expansion. There is no interior-plateau
hypothesis. At a transition the linear columns
are those of Spin history including both filter
orders, the covariance uses the actual level
coupling and the ratios of the units in $H_w$
were retained. Fixed order requirements on the
two neighbors use the same delays of Step.
No bound here multiplies the polynomials $p_s$
over a long interval. Such a multiplication
would not be justified by this calculation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
