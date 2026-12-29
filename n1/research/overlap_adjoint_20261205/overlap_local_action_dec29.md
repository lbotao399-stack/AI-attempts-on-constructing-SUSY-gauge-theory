# Site sums after the marked local subtraction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
Input [6358d958ed7fe00b5da360548487d2c9ba5e6bc5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6358d958ed7fe00b5da360548487d2c9ba5e6bc5).

Use [Tangents §§1–2](overlap_local_tangents_dec29.md) and its
hypotheses. We prove the reduction in §2 there with the actual
vacuum numbers, at fixed $t,d$ in full coefficient variation.
Throughout, a loss means $C_\delta M^\delta$ for every $\delta>0$
on the fixed finite list. This includes fixed powers of $1+y$.
Powers of $a$ use $a=a_0/M$.

## 1. The complementary coefficient

Use [Shift (1)–(6)](overlap_marked_shift_dec29.md), first at
distinct external polarizations. For the unmarked or singly
marked coefficient multiply by $e^{-B}$ of
[Pairs §1](overlap_local_pairs_dec28.md) on **unmarked local**
ordinary and equation positions only. Here unmarked excludes
the single varied position. A scalar deletion of a marked
ordinary in Tangents (2) uses exactly this same set of labels.
Use the original order in all sublists.

In the retained action after translation an equation can supply
one ordinary position or an output multiplication, once. This
includes the $-\dot r$ term from the left Grassmann derivative
in Shift (6), with $r$ the marked part of the equation shift $s$.
A shifted ordinary under the gluino variation is already used.
For a gauge variation keep the velocity $v(\lambda)$ first.
It cannot be translated again. Integrate the shared births
on the actual prefixes of [Tree §2](overlap_tree_compensation_dec29.md).
For the remaining original letters, including any velocity,
expand [Contacts (1)](overlap_joint_schedule_contacts_dec26.md)
into the centered list, fine half pairs and output multiplications.

Record each use of a transported row. Record also every contact
of a marked local position and its velocity with an external
ordinary, equation or output, keeping the internal half pair as
a separate choice. At a recorded use take out the labels that
it consumed. Fix the associated sites. The remaining local
list has **all** of its sums. Its expansion with $e^{-B}$ is
precisely [Singleton §2](overlap_local_singleton_dec29.md),
as follows.

* Each prescribed unpaired letter is a centered coordinate,
  including a velocity when still present. An output column
  from a prescribed position is counted in $J$ of Singleton
  (2). Their weights are outside that estimate. Whenever
  a local occurrence is summed as the additional even or odd
  mark of Singleton it keeps its own letters and left adjoints.
* Use the adjoints $X^\dagger$ on the extreme left and the
  centered letters $X$ in their own list, in the order of
  Pairs §2. The original phases there implement both output
  incidences. The additional even mark includes its internal
  fine half pair when present. A contact consumed elsewhere
  leaves no letter or adjoint in this mark. One never forms a
  second contact from a prescribed centered letter. For a
  prescribed output column use exterior multiplication with
  the sign for its actual place. Its bound in Singleton uses
  [Variation (7)](overlap_joint_schedule_variation_dec26.md).
* Each matching in the scalar exponential is allowed precisely
  on the complement of the recorded source labels. This follows
  by square zero and restoration of the source word. The
  subtraction of Tangents (2) occurs with the choices having
  **no external contacts** of the marked occurrence. On these
  choices moving its even group leaves just the sign of deletion
  of the old odd label. Thus each term of its internal expansion
  has the subtraction of its own number. A term with an assigned
  output multiplication has number zero. All these operations
  precede the restricted descendant sums of Singleton §3.

An output-only fine form, if included, can be expanded first.
Each pair costs two prescribed columns at one summed site,
hence $a^{5-4}=a$ up to losses. Its sites join the fixed
windows. The total degree is bounded at fixed $t,d$. This also
explains why an external output factor depending on the draws
is kept with the coefficient in the signed estimates.

## 2. Uniform path count

We spell out the count used on the terms with a positive spacing
gain. Use [Estimates §1](overlap_tree_estimates_dec29.md),
[Frames §2](overlap_frame_contacts_dec29.md) and
[Transported §§2–3](overlap_local_transported_dec28.md).
At fixed widths partition the roots into equal classes.
Only exposed graph endpoints or embedded sites of $t$ are
needed for a singleton root. Indeed all local occurrences
are singlets or contract covariantly into the recorded tensor.
The derivative on a local slot and the color velocity transform
together, also after a velocity contraction. This follows by
conjugating the left generator and using the invariant color
metric in the velocity sum, with the incoming link at a second
endpoint. The covariant derivative array in
[Differential §1](overlap_local_differential_dec29.md) obeys
this identity off the null set, with an invariant truncation.
Internal transport rotations cancel and a free singleton
has zero adjoint average. Use the actual contractions before
taking absolute values. There are polynomially many allowed
singleton roots in $1+y$. At a repeated root sum two weights
by counting Cauchy–Schwarz and use the supremum on the others.
This and the width count cost at most a polynomial in $1+y$.

At fixed widths and roots first hold all transported pairs.
For two sides $h,k$ the sum of their absolute spatial weights
apart from powers of $a$ listed below is at most
$$
                 p(h,k)=\frac{\min(h,k)^4}{h^2 k^2}\le1 .
$$
For a noise pair use additionally $a(\min(h,k)-1)/2\le d/64$,
including a marked prefix with its bond still to be counted.
Keep both walks of each pair. Expand invariant averages at
their sites with bounded total weights. They expose no root.

For each remaining transported terminal keep $h^{-2}$ in the
site sum. Up to a loss, the other prices per terminal or pair,
before the possible single velocity or gluino coefficient, are
$$
 \begin{array}{c|c}
 \text{use}&\text{price}\\\hline
 E,Y\ \text{both transported, mixed pair} &1\\
 Y,Y\ \text{both transported, fine half pair} &a\\
 E,Y\ \text{just one transported, mixed pair} &a^2\\
 Y,Y\ \text{just one transported, fine half pair} &a^3\\
 E\ \text{transported to output} &a^2\\
 Y\ \text{transported, other use} &a^{1/2}\\
 H\ \text{transported clover} &1 .
 \end{array}                                                       \tag{1}
$$
The fifth entry includes $a^{-1/2}a^{5/2}$ from its prescribed
column. The third and fourth entries are **single terminals**
with the local tensor at their actual end. In particular their
site sum does not count a second free local site. One normalized
variation can cost $a^{-1/2}$ by Tangents (2) and Shift §2.
For explicit marked-local cases below the prices are recomputed
from the site weights.

Use the two position tests of Estimates §1 with
$D_*=\lceil y^6\rceil$. At a fixed assignment the only extra
windows come from finitely many stencils and assigned letters.
The loss from a singular factor can be truncated to $M^D$
in the errors by Singleton §4, choosing $D$ large first.
For these errors only, expand even the complementary sums
and the numerical subtractions at fine sites. All costs
before the tests are at most polynomial in $M$. The
through-interval and free generator estimates allow every
fixed inverse power of $M$. In particular the remaining
test on positions can be made independently of all the
unrecorded local sites.

Here are details of this last point. A fixed number of additional
windows of bounded size and first windows of the prescribed
columns can be skipped when choosing the stretches, by
[Endpoint §2](overlap_measured_endpoints_dec27.md) and Frames
§2. For a cut test inside a long interval, exclude neighborhoods
of its original split ends, keeping room for the bounded number
of skipped windows on each side. An additional stencil arbitrarily
near the cut can be kept with its velocity link between the two
stretches. Conditional on the additional data and total product
the conjugated generator still has mean zero, even if a fine
velocity contraction fixes a local site to the cut. Thus at
fixed path sites only polynomially many bonds in $1+y$ are
needed. For a terminal use the last $D_*$ bonds with a free
stretch on one side of its own possible cut, or the short-root
rotation. In the latter case the other local contractions
remain invariant even at coincident sites. The terminal's own
stencil and bounded shifts around it do not supply witnesses.
Other free local singlets do not supply witnesses either.
Choose the surviving conditions by the path ends and fixed
items alone. On the surviving set use Singleton with the
full remaining sums. At fixed recorded sites the extra straight
intervals, products and velocity stencils are among its allowed
readings. A prescribed singular multiplier is treated inside
that estimate.

With these tests the site cost with weights $h^{-2}$ is
polynomial in $1+y$. In detail an arrow from a terminal to
a witness costs at most $C(1+y)^C h^{-2}$ in reverse at a
fixed end. At the first use of a variable cut it costs at
most $C(1+y)^C h^{-2}(h+D_*+1)$ by projection on the runs.
Count an unused cut last at fixed sites. A reciprocal pair
costs at most a polynomial times $p(h,k)$ by monotonicity on
the lift. On a cycle of length $b\ge3$ with sides ordered
$h_1\le\cdots\le h_b$ the remaining factor is bounded by
$h_1^4 h_b\prod_{i=1}^b h_i^{-2}\le1$ as in Estimates (2).
Two paths fixed within bounded displacements of the same
local site may instead be held first as a pair, with cost
at most a constant times $p(h,k)$ by counting the smaller
cell and the bounded offsets. All these arguments permit
zero length paths.

## 3. Marks away from the local rows

For the unvaried coefficient and a mark on the original
Frames list, terms with a remaining nonempty local list
cost at most $a^{1-1/2}$ up to losses by Singleton (2)
and (1). When a local label has been used directly against
a path, the third or fourth entry of (1) already suffices.
A velocity paired to a local ordinary by a fine half form
costs an additional $a^{5/2}$ at its determined site. This
includes a cut on a passive pair. The term translating the
velocity by an equation has already been removed by Shift.
These exhaust appearances of a local label apart from the
remaining list. All terms with no such labels are exactly
the old coefficient, with no expansion or comparison of its
passive pairs needed. This proves the reduction after
multiplication by $e^{-B}$ for these marks.

## 4. Mark on a local ordinary

The gluino term after the subtraction of Tangents (2) is
the additional centered even occurrence of Singleton (2)
with price $a^{5/2-1/2}=a^2$. Its contribution costs at
most $a$ up to losses, including with an otherwise empty
local list.

The gauge derivative on $Y_j$ gives the ordered velocity
and one differentiated column with its fine $\lambda-s$.
Both possible sites of the velocity are within bounded
distance of the column. Before expanding the two letters
the price is again $a^2$. For the $\lambda$ choice with
no external fine pair, use the same centered even estimate
with zero, one or two assigned output adjoints, including
the internal half pair as in §1. The last component in
Tangents (2) is exactly the sum of these numbers.

For every other choice keep the following additional prices
at sites determined to bounded offsets from the column.
The $-s$ choice uses up the slot on the differentiated
column. It cannot take another pairing.
$$
 \begin{array}{c|c|c}
 \text{contact}&\text{local partner}&
                    \text{transported partner at side } h\\\hline
 -s\ \text{on the column}&a^{3/2}&a^{-1/2}h^{-2}\\
 \text{external ordinary half pair on either free letter}
                         &a^{5/2}&a^{1/2}h^{-2}.
 \end{array}                                                       \tag{2}
$$
An unused letter is centered or sent to the output. With at
least one transported partner the total price is at worst
$a^{3/2}$ after the path count. Indeed for one such path
apply the single terminal test of §2. With two use the
bounded-offset pair there. Neither case has another free
site. The singular multiplier is at a prescribed site in
the resulting estimate.

With just the local equation hit and no external fine pair,
one velocity remains. It gives the summed odd singlet of
Singleton (2) at price $a^{7/2}$, also when assigned to
the output. This gains $a$ up to losses. If an external
local ordinary half pair occurs with no path partner, take
the column site as a fixed item for all other paths. Even
one such hit gives $a^{2+5/2-4}=a^{1/2}$ up to losses after
summing the column site. The elementary labels consumed
here were removed from the complementary list. Thus this
last estimate needs only the empty-list bound if no local
label remains.

## 5. Mark on a local equation

The direct gluino term belongs to Shift's removal. For the
remaining gauge term $-I[v(\lambda)\dot r^\ell\partial_\ell W]$
of Shift (6), $W$ here denotes the translated polynomial of
that identity. Before specifying the derivative destination,
the price for the velocity and the marked equation at site
$u$ is $a^{3/2-1/2}=a$. There are boundedly many link choices.
The velocity site $z$ is at a bounded displacement from $u$.

* On an ordinary position the derivative takes $a^{5/2}$
  locally or $a^{1/2}h^{-2}$ on a path at the same site $u$.
  The velocity can still make one ordinary fine half pair,
  go to the output or remain centered. These are exactly
  the prices of §4 with a compulsory equation hit, including
  the odd local occurrence when appropriate. In particular
  the price with a single path partner is at worst
  $a^{3/2}h^{-2}$. There is no independent birth at this
  derivative.
* On the output the derivative takes a column at $u$.
  With the assigned gain $a^{5/2}$ this gives $a^{7/2}$
  before counting $u$. If the velocity goes to the output
  or hits a local ordinary the bound becomes $a^{6-4}=a^2$
  up to losses. On a transported ordinary it gives a
  terminal within bounded displacement, of price $a^4 h^{-2}$.
  If the velocity is centered and a nonempty complementary
  local list remains, use Singleton (2) with $J$ including
  the column at $u$. For fixed $u$ take it among the
  witnesses in §2. The bound is $a^{7/2+1-4}=a^{1/2}$
  up to losses.

It remains to sum the centered velocity with the output
column and empty complementary list. At a fixed assignment
if every other prescribed centered coordinate is farther
than $M^{1/2}$ from $z$, use Singleton §1 with the derivative
majorant, paying for the assigned column as before. Bounded
readings are allowed in this absolute estimate. The loss
apart, the result after all $u$ is
$$
                         a^{7/2+7/10-4}=a^{1/5}.                   \tag{3}
$$
The alternative requires some other prescribed centered
coordinate within $M^{1/2}$ of $z$. All such coordinates
apart from $z$ are fixed by the other assignments. The
weighted count including $u$ is at most $C(1+y)^C M^2$.
Indeed use the same witnesses as in §2 with $u$ and its
bounded offsets included.

1. If no arrow uses this extra item, count all other paths
   first with their original witnesses. For each assignment
   the union of the bounded number of balls about its other
   coordinates allows at most $C M^2$ sites $u$.
2. Otherwise fix one arrow ending on the new item. Its
   tail at width $h$ has at most $h^4$ possible sites
   before imposing this arrow, and the item must be within
   $12D_*+O(1)$ of that site. Count these two together
   at cost at most $C(1+y)^C h^2\le C_d(1+y)^C M^2$
   with the tail weight. Count the other arrows in reverse
   with this item and tail fixed, and use §2 on disjoint
   cycles. No nearness restriction is needed for this bound.

The root count used here is independent of $u$. The local
equation with its actual velocity and output is covariant
with all colors contracted, so does not open a root there.
In the second case the selected arrow belongs to a tree
ending on the item and never to a cycle. These two counts
avoid using a bound at fixed $u$ after summing paths whose
allowed positions might depend on $u$. They give $a^{3/2}$
up to losses for this alternative.

Every term in §§3–5 requiring disposal therefore has a
positive spacing power at least $1/5$ before losses. Choose
their total smaller than $1/10$. Undo the multiplication of
§1 by the finite exponential $e^B$ on the same unmarked
list. Its coefficients are bounded by Table §4 as used
in Tangents §2. This proves the reduction, with error
$C_{t,d}a^{1/10}$, on every sublist and at the original
ordered signs.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
