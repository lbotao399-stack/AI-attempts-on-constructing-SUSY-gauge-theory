# A swap-invariant restriction on which every remaining filling is regular

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the actual law](overlap_neutral_decay_target_dec24.md),
[columns (3)–(5)](overlap_neutral_decay_columns_dec24.md)
and [inverse (1)–(4)](overlap_neutral_decay_inverse_dec24.md)
through **0dcb597bda7660b0babda0d0f15d2a0fbf49d5a2**.
Use $d=d_b$ throughout. Assume (1) of the target.

## 1. Hard links at the actual width

Use the descending paths for the fine site frames in each cell.
They form a tree. At one level this is the increasing-axis
tree. At the next level contract the child trees. A straight
segment of the parent tree starts on the straight ray of
a child tree and adds just the last edge into the next child.
Those last edges form the parent tree on contraction.
Induction gives the assertion, including the straight rays.
The last link on each of the four straight outgoing paths
is fixed by the prescribed coarse link, denoted $C(X,\mu)$
with arguments to distinguish it from the spin charge.
Successive Haar translations leave independent reference Haar
on the nonroot frames and $3b^4-3$ hard links per cell.
The frame variables remain independent in the body probability
by gauge invariance. In this gauge $Q_b$ is constant in color.

On a fine link $e$ in direction $\mu$ based in $X$, take
$R_e=1$ internally and $R_e=C(X,\mu)$ on crossing that face
of the cell. Use $U_e=\exp(X_e)R_e$ with principal logarithm
in the real unit sphere metric, zero on fixed links.
The antipode is a null set under reference Haar. It can
be assigned any measurable length-$\pi$ logarithm in marking.
Use Haar itself on frozen links.

For each hard edge compare its descending path followed by
this edge with the descending path to the next site, using
the outgoing coarse ray first in the crossing case.
They are words of length at most $4b$ with the same counts.
Reorder by at most $16b^2$ adjacent interchanges. For an
outgoing edge in direction $\mu$, deleting all $\mu$ letters
leaves the same transverse digit word in both paths. Move
just the $\mu$ letters stably to the front, so every
interchange on this path uses $\mu$. In each
plaquette of this comparison at most one direction can cross
the coarse cell, since only one count can reach $b$.
All its reference plaquettes are identity even on a curved
coarse array. The other three straight coordinate bounds
keep the base of each interchange face in $X$. Thus
$U_e R_e^{-1}$ is a product of at most $16b^2$ conjugates
of fine faces or inverses. A coarse face has the same
description with $b^2$ factors by interchanging two runs.
This uses actual links, with no coarse collar imposed.

Set $\delta=\beta^{-\kappa/2}$. Mark $X$ when some hard
link based there has $|X_e|>\delta$ or some coarse face
based there has fundamental chord greater than $\delta$.
If all the comparison faces have deficit below $\tau$
in [lift (1)](overlap_growing_pins_lift_dec24.md),
each chord is at most $\sqrt2\,\beta^{-\kappa}$.
Use length at most $\pi/2$ times chord and
$b^2\beta^{-\kappa}=o(\delta)$.
A mark requires one of at most $C b^4$ witnesses based
in a bounded cell neighborhood. Therefore
[site tests (1)](overlap_growing_pins_integral_dec24.md)
give for any set $A$ of distinct prescribed cells
$$
             \Pr(\text{every cell of }A\text{ marked})
                   \le e^{-c\beta^{3/4}|A|}.                         \tag{1}
$$
Keep a fixed positive fraction with disjoint witness
neighborhoods and sum the witness choices. The polynomial
cost per cell is absorbed by the exponent. This holds also
for the union of marks in two conditionally independent
histories with common coarse array, followed by the original
coarse average. Sum over assignments and use Cauchy–Schwarz.

## 2. The data to freeze

For this pair of histories let $S$ be the closed 32-cell
neighborhood of the union of marks. Put
$R_0=\lceil\beta^{1/32}\rceil$. At each $X\in S$ take the
**first** radius $R_X$ in $R_0,2R_0,4R_0,\ldots$ at which
both histories pass columns (3) on $X$. These tests terminate
almost surely. Use the integer $M$ of inverse §2 and freeze
both histories on
$$
       \mathcal F=\bigcup_{X\in S} B(X,M R_X).
$$
Join frozen cells at distance at most four into components
$I_1,\ldots,I_n$. Condition on the coarse links, the marks
in union, all these radii and the unordered pair of whole
restrictions on each component. One sign per component
selects the first history there. Use a fixed measurable
ordering of alternatives, giving identical choices a
redundant fair sign.

These data admit every assignment and a product of the
remaining balls $|X_e|\le\delta$ for each history:

1. All tests up to the recorded first simultaneous success use
   only data within the same component by their $6R_X$ support.
   Their outcomes for the pair are unchanged by swapping
   the entire component. The union of marks stays fixed,
   with no mark outside the frozen set. Conversely the
   unfrozen restrictions imposed by those data are exactly
   the indicated balls.
2. A fine face touching a remaining link has chord at most
   $9\delta$ even on doubled balls. Its reference is identity
   or a prescribed small coarse face, and every hard factor
   around it was unmarked. A face made solely of fixed and
   frozen links uses at most one component and stays admitted.
   Every failed top chord test is within sixteen cell steps
   of a mark, since otherwise every inspected adjoint chord
   is at most $18\delta\le2^{-12}/b^2$. Thus $S$ has the
   covering property required by inverse §1 also on the
   doubled balls.
3. Inverse (2) holds on every such completion, with the same
   height $h$ for both histories. In particular $p>0$ there
   by invertibility and the original orientation. This
   conclusion for the possible swaps uses the local tests,
   and would not follow from positivity of the two given
   bodies.

Disintegrate by the countable choices first and then the
frozen Haar products. Their joint reference is unchanged
by swapping. Each density on the remaining balls is the
original one, with the logarithm chart and its Haar Jacobian
only there. This also covers an empty frozen set or no
remaining links. All probabilities outside this conditional
calculation retain the original weights.

## 3. Many large components

Let $y_1,\ldots,y_l$ be specified cells and $D_1,\ldots,D_l$
integers at least $R_0$. With $\operatorname{diam}$ in $d$,
$$
 \boxed{\displaystyle
 \Pr\!\left(\begin{array}{c}
 y_i\in I_{j_i},\quad I_{j_i}\text{ distinct},\\
 \operatorname{diam}(I_{j_i})\ge D_i\quad(1\le i\le l)
 \end{array}\right)
       \le e^{-c\sum_{i\ \mathrm{tests}}D_i}.}                       \tag{2}
$$
Every nonempty component has diameter at least $R_0$
for large $\beta$ since $N/b>4R_0$.

First take specified **disjoint** balls $B(X,M R_X)$ at
their specified radii. For base radii the centers require
marks within 32, using (1) and summing the bounded choices.
For each larger radius there was at least one failure at
$R_X/2$. Disjointness gives the separation in columns (5),
since $M\ge20$. Apply that inequality for the union of
two histories, and use Cauchy–Schwarz between the two
classes. This costs at most
$\exp(-c\sum_{X\ \mathrm{specified}} R_X)$.
There is no independence assertion.

In each component select disjoint balls greedily in order
of nonincreasing radius. Tripling their radii covers the
component. The graph on the selected balls joining centers
at distance at most $3M(R_X+R_Y)+4$ is connected by the
definition of the component. Choose a simple path from a
tripled ball containing $y_i$ to one containing a component
cell at distance at least $D_i/2$ from $y_i$. The sum of
radii on this path is at least $c_M D_i$. The chosen paths
from different components have disjoint original balls.
For each path the first center has at most $C_M(1+R_X)^4$
choices. At a transition there are at most
$C_M(1+R_X)^4(1+R_Y)^4$ choices for the next center.
Charge half the disjoint-ball exponent to the distances.
For the other half sum over all positive path lengths,
using per vertex the sum
$$
         \sum_{\substack{R\ge R_0\\\mathrm{integer\ radii}}}
                      C'_M(1+R)^8 e^{-cR/2}.
$$
It tends to zero, so the geometric sum per path is below
one eventually. Disjointness is dropped in this counting
only after applying the probability bound. This proves (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
