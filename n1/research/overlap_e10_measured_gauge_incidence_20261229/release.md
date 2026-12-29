# A common first eligible level removes the weight restriction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

We prove a second result. It uses **no** measured
link contacts and can retain the entire exterior
output, even for a gauge row and a test reading
the history near it. The class of measured
fields changes. In this part the essential
condition is that every small window left
after the graph calculation is a fixed
physical distance from all microscopic
positions. [Trees](trees.md) proves this
for actual nested elementary rows, with the
same unpaired-site rule as before.

## 1. Estimate with distant windows

Use the hypotheses and variables of
[Integration §§1–4](../overlap_adjoint_20261205/overlap_breaking_multiple_release_dec28.md),
[Frames §§1–3](../overlap_adjoint_20261205/overlap_breaking_multiple_sites_dec28.md)
and [Cuts (1), (4)](../overlap_adjoint_20261205/overlap_breaking_multiple_cuts_dec28.md).
Keep $d,t$ fixed. Use a fixed list $U$ of
microscopic insertions with smooth profiles
on boxes at mutual positive physical distances.
Allow

* the rows and currents of
  [Old contacts §1](../overlap_adjoint_20261205/overlap_breaking_multiple_contacts_dec28.md),
  the calibrated generator of
  [Several (1)](../overlap_adjoint_20261205/overlap_several_equations_dec29.md)
  and the two charges separately,
* any bounded-coordinate literal $R^{V_N}$
  at a fixed top weight of either parity as in
  [Every weight (1)](../overlap_adjoint_20261205/overlap_equations_every_weight_dec29.md),
  with or without its one-point number,
* individual physical fields as in
  [Products (3)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
  with their singleton subtractions.

A prescribed difference on a test counts
against its smooth norms. Keep centered
output at $t$, the full history from
$t$ through zero, and the windows, fine
coordinates and $j$ assigned output-column
multiplications as in Integration. Allow
also the restricted windows of Frames,
including its pinned vertices and joint
outcomes. All these windows and coordinates
must have a fixed positive physical gap
from **every** support in $U$. Allow the
polynomial window counts and radii of
Integration. There is no distance condition
on the retained output or history tests.
For $M=a_0/a_N$, $y=x_N$, and any fixed
$\eta,\epsilon>0$ one has
$$
 \boxed{\displaystyle
    \|\nu\|_{\rm TV}
       \le C_{\eta,\epsilon}\exp(C_{\eta,\epsilon}y^\eta)
                           M^{(-5/2+\epsilon)j}.}                  \tag{1}
$$
The bound uses the Hilbert norm of the
whole exterior vector as in Integration.
It has no positive power loss in $M$
depending on the weights. It imposes
no charge or parity assumption on a
selected action because we select **none**
for the charge estimate in Cuts.

Two details are important here. An even
label can have very large scalar pieces
on partial descendant sums. Also a
factor $m_s^A$, even at a successful
level, need not fit in a parity gain.

## 2. Singleton scalars before selection of a clean ball

Use the **one-source** linear step and all
its extracted numerical scalars as in
[Equations §3](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
Decompose a row as a sum over its original
roots $x$, denoting a term with its
profile by $R_x$. For the moment center
each by replacing it by
$$
                        R_x-\mathsf s^0(R_x).                      \tag{2}
$$
The number uses the same unmarked integration
over the entire period, with no other mark.
It is deterministic. Linearity holds also
for a scalar from an intermediate step,
since with only one source there is no
nonlinear partition of the source. In the
whole row the number put back is bounded
on fixed smooth profile norms. Indeed for
a literal equation use Equations (13)–(14b),
$\mathsf s^0(R^V)=\mathsf s(R^V)+\mathsf d_V$,
and the one-label bounds for the mean and
translation correction. For a physical
field this is the singleton subtraction
of Products, with the bounded correction of
[Translations (5)–(7)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
Every other row in §1 is odd or a numerical
multiple of such a row. Keep the prescribed rooted
summations by parts in every combined
one-label array. Their full sums on the
actual masked profiles are zero. Their
sums on the descendants of one ancestor
need not vanish. For a product expand the bounded numbers first,
retaining (2) for all rows still present.
All estimates are for the **combined** literal
row in a slot, with its coefficients. No
bound on the sum of the absolute values of
$\mathsf s^0(R_x)$ by the bound on its
sum has been assumed.

Write $m_s=a_0/a_s$. Group the roots with
one ancestor $o$ at $s$. After the steps
from $N$ down to $s$ the pure linear
increment of their uncentered terms is
$G_s(o)$. Apart from this increment the
centered group has a numerical part
$$
                  -\,\mathsf s^0_{\le s}\big(G_s(o)\big),         \tag{3}
$$
where the functional extracts the remaining
numbers starting with that array at $s$.
In fact the numbers already extracted above
this cut cancel the corresponding part
of the sum of (2) on just these descendants.
One can equally define the cut by whether
the step has already been made, so the step
out of $s$ belongs to (3). This identity
concerns the pure part. Mixed terms are
controlled separately in §3.

There is a fixed $A$ such that at every
sufficiently high $s$ the regular and packed
costs of $G_s(o)$ with the cover reserve of
Integration and the absolute value of (3)
are together at most $C m_s^A$. Here is
the verification.

1. For a literal equation use Equations
   (7), (13), (14) on the one-label array
   and the column bound. The nonscalar
   costs are at most
   $C_\epsilon m_s^{\bar w-4+2\epsilon}$
   for the indicated equations. The
   label at $s$ uses exactly the sum
   over the descendants of this ancestor
   by *Units for one label* there. The
   profile and its derivatives are the
   original ones evaluated at their
   positions. No step differentiates a
   sharp ancestor indicator. Use Products
   (6) for physical columns, and
   [Release (2)](../overlap_adjoint_20261205/overlap_reconstruction_release_dec27.md)
   for the remaining breaking and current
   rows. For those rows allow the harmless
   extra $C_\delta e^{C_\delta y^\delta}$
   in this bound, for any fixed $\delta>0$.
   For the calibrated row write it
   before grouping as
   $a_r^4(\alpha_1\mathcal E_1+\alpha_2\mathcal E_2)-\lambda_N R_N$
   by Several (1). For the first term
   use the first difference of
   [Expansion (1)–(2)](../overlap_adjoint_20261205/overlap_breaking_multiple_rows_dec28.md)
   plus its field column, **including**
   the two rooted summations by parts
   there. The second term has bounded
   $\lambda_N$ and uses the ordinary
   current-channel estimate. Likewise,
   in the general null basis use all
   three rooted types of Equations (2),
   (4), (5) when applying (13)–(14).
   One restores zero full sums before
   grouping, without changing the value
   even in the presence of other slots.
   This argument uses no bound on a
   separate uncompleted partial sum
   of a discrete divergence.
2. On a **single** input at $s$ use
   [Columns (2)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
   on each coarser step. Only the crude
   bound with no excluded lower reading
   is needed. Use the lowest order in
   that parity, or order zero for the
   absolute bound before cancellations.
   The cost of the new array plus the
   extracted number per prescribed child
   is bounded by $C_j L^C$ times the input
   cost. This includes the packing part
   and uses the ordinary cover reserve
   on subsequent inputs. Even charging
   all $L^4$ children at every step
   gives at most $C m_s^{A'}$ for the
   full iteration through zero, including
   the sum of extracted numbers. Indeed
   $C_j\le L^{C'}$ by
   [Breaking (1)](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md),
   $L(j)\ge (4C_j)^{1000j}$, as used
   in Equations after (9), with constants
   taken before the ratios, and the
   product of the ratios is $m_s$.
   The fixed lower levels cost a constant.
   For a raw start at $s=N$ use also
   the raw first step, with its polynomial
   cost by Every weight, Lemma 1 and
   [Startup §§2–4](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
   This proves the asserted bound with
   a larger $A$, including for a single
   microscopic root. At a regular release
   the numerical part (3) is a degree-zero
   action at that anchor. It has no
   derivative or cover cost.

## 3. The comparisons

Choose $0<\delta<\tau<\min(\eta,1)$ and
$T=\exp(y^\tau)$. Let $r$ be the first
level with $m_r\ge T$. The distances in
§1 have the following consequence. For
**all** the row roots, the first eligible
level of Integration §2 is $r$. Indeed
at and above it the distance in that
level's units to every window ancestor
is at least $c m_l$ at level $l$, with
the immaterial bounded rounding and
polynomial window diameters absorbed.
This dominates any prescribed fixed
power of $y$ used there. The number
of first sites for each row is at most
$C_d m_r^4$.

Apply the first-clean decomposition
Integration (3) to the centered groups.
The proof of Integration §3 applies
with the following details.

* Before the comparisons the absolute
  microscopic costs are polynomial in
  $M$. Every weight, Lemma 1 covers the
  stencils on failed faces. Use the two
  truncations of Integration §2 only
  for the corresponding absolute errors
  and last leaves. For a larger weight
  use the same fixed-order chain estimates,
  the polynomial bound on the coefficients
  in Equations (13), and the held-face
  estimates in Integration §2. A deleted
  scalar has no chain or face. In particular
  the initial radii $e^{-y^P}$ fit after
  increasing the fixed $P>2$. The
  unrestricted pure increments in §2
  are computed without these truncations.
* The geometric deletions of Integration
  §3 depend on the covers connecting
  groups, windows and inspections. The
  added numbers in (2) factor out and
  create no such cover. Every mixed
  increment and every mixed extracted
  scalar that uses the group still has
  the designated anchor, or the support
  of its extraction. Use exactly the
  same large $D,R$, ordered from large
  $P$ as there, for the scaled deletion
  estimates. The window with a fixed
  frame uses Frames (2) up to the end
  of the signed comparison. It is
  absent in the pure increment. The
  errors remain $O(e^{-y^2})$ per tuple
  after undoing radii, since the change
  in the unscaled costs is polynomial
  in $M$.
* At a success the clean test still
  removes the short exceptional terms
  of the group. In addition to the
  regular increment use (3). This is
  the one-source coefficient of the
  scalar exponential left after deleting
  the mixed entries. It commutes with
  the remaining product. Keep it with
  this success even when bounding its
  inspection history. The cut comparison
  for a later group uses the usual
  small radius on **both** pieces by
  §2. The signed identity at fixed cut
  variables uses evenness in the joint
  source grading and linearity, as in
  Release §3. It does not require the
  coefficient of the source to be odd.

The reassembly now gives the genuine
window functions and the same absolute
integrals of projected monomials as
Integration §4. At a last failed leaf
include the centered scalar cost from
§2. No bare resolution of a high row
has been used in a regular action bound.

## 4. Paying for an arbitrary fixed power

Let $p$ be the number of rows, $s_i$
their success levels or $N$ at last
leaves. Use Cuts (4) with the empty
selection. The $2^{-k}$ and cover
weights there give the regular bounds
after summing actions exactly as in
Integration §4. No separation for a
charge is used. Include the assigned
output columns. Apart from the stated
column gain, $C y^C\exp(C y^\delta)$
and the first sites, the sum costs
$$
 \sum_{\text{levels and descendants}}
     e^{-2\mathcal S}\prod_{i=1}^p m_{s_i}^{A}.                   \tag{4}
$$
At each level with a required failure
use just one failure in $\mathcal S$,
except at levels of inserted blocks,
which are omitted as in Cuts. Before
the descendant sums write
$$
 \prod_i m_{s_i}^{A}
       = m_r^{Ap}\prod_{l\ge r}
                 L_{l+1}^{A\,\#\{i:s_i>l\}}.                      \tag{5}
$$
Whenever the exponent in this product is
positive, some row failed at $l$. There
are at most $L_{l+1}^{4p}$ descendant
choices on that level. Hence **all**
growth at that level including the counts
is at most $L_{l+1}^{(A+4)p}$. By
[Step (3)](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md)
and $x_l\ge c y^\tau$,
$$
        L_{l+1}^{(A+4)p}e^{-S_l^{3/2}}\le1
$$
eventually. The at most $p$ omitted levels
cost at most a polynomial in $y$. The
same holds for the choices of $s_i$.
Including the first sites leaves
$C y^C m_r^{(A+4)p}\exp(C y^\delta)$.
Since $m_r<T L_r$, this proves (1).

A **variable** first eligible level with
$m_l$ arbitrarily large would leave a
factor $m_l^A$ with no preceding failures.
In particular (5) cannot be used for a
small plaquette sampled freely through
the support. This is where the condition
on the windows enters the estimate.
