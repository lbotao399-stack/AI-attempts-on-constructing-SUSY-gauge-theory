# A pair of spin partners costs one local source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2, XuGap U08–U09.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/05db131ed28ed136e584dfea0909fba9e9954572).

Use [Setting](setting.md). This estimate is
pointwise on a single draw, at every rank.
All old coordinates can be chosen after seeing
the entire history.

## 1. Separated cells with two possible occupancies

Take a finite family of disjoint sets $C$ of
microscopic sites separated from each other by
at least $\rho$, $0<\rho\le1$. In each set
choose a chiral quaternion-orthonormal frame
supported there, allowing any subspace and even
an empty frame. One line in the frame can be
designated, in one sign. We use ordinary complex
arguments of either sign as follows.

* A cell visited once supplies any one complex
  coordinate of the frame, including either
  coordinate of the designated line.
* A cell visited twice supplies precisely the two
  complex members of the designated line, in
  either order. No other double visit is allowed.
* There are no higher visits.

We also allow a specified number of additional
ordinary complex coordinates at actual sites,
each separated by at least $\rho$ from the
other additional sites and all visited cells.
For these coordinates use the physical chiral
site basis. Site means the position alone.
Thus neither a second color nor a second
chirality counts as a new site for separation.

Let $H$ be the Hilbert norm on any such lists of
a fixed size $m\le M$, using every assignment of
the given ordered positions at most once, of
the **original** $W(I;\cdot)$, including the
$\sqrt q$ factors. Cell positions and additional
positions can be specified in advance. At fixed
$M$, ordering the cells for counting instead can
only cost a bounded multiplicity. Let
$$
   B_I=\sum_{j=0}^M \mathcal P_j^0(I),\qquad
   A_\varnothing=B_\varnothing,\qquad
   A_f=(B_f B_\varnothing)^{1/2} ,                                  \tag{1}
$$
with [Endpoint (1)](../mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md),
**unrestricted chiralities** on the ordinary lines
and the same marked row. Use the $s$ output there.
Then
$$
     H\le C_M\rho^{-M} A_I,\qquad
     [A_\varnothing]\le C_M,\qquad
     [A_f]\le P_N L^{-u/8}.                                         \tag{2}
$$
The last two statements use Endpoint, summation
at fixed order and Cauchy–Schwarz on the original
positive integration before the vacuum. There is
no second independent gauge sample.

## 2. Proof of the first inequality

Use the paired polynomial of
[Variation (1)](../overlap_adjoint_20261205/overlap_division_variation_dec24.md)
and [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md).
Write $P$ for its nonnegative complete-pair
coefficient with no output,
including all row multipliers. Each argument
occurring as a single complex row has a label of
degree one. Each double visit is **one** label
of degree two, carrying its designated paired
row. The optional mark is a single label. Fix
the choices of lines and locations for now.
Let $D$ be the double labels, $S$ the single
ones including the possible mark. Summing the
squared word over all complex choices at single
labels gives
$$
       \sum_{A\subseteq S}
           P(D,A)\,P(D,S\setminus A).                              \tag{3}
$$
In fact compare the coefficient with power two
on $D$ and one on $S$ in Variation. The double
labels have to occur on **both** sides of its
square. Signs from placing the arguments back
into the original order disappear in the norm.
Any restriction on the choices of the single
members gives an upper bound by the same sum.
This includes a restriction to just $f$ in
place of its spin partner. Assignments of labels
to the two signs and of positions to double or
single labels require only a fixed finite number
of cases. In particular the second member of a
double visit is never given an independent
choice of the line in the same cell.

For each summand in (3), sum the labels on
its two sides independently, allowing distinct
choices even for the shared cell labels $D$.
This increases the bound by nonnegativity.
There is no repetition factor from unused cell
choices. In the joint sum every chosen cell or
additional position occurs on at least one side.
Its value is recovered from that side, so before
enlargement each joint assignment maps injectively
to its two ordered lists at fixed combinatorial
type. Each side now has at most **one complete
line** per visited cell, and its own separation
conditions. The mark stays on exactly one side
if present.

For each fixed list of cells replace the sum over
its frame lines by the sum over a full physical
basis on the associated cells, sign by sign.
To justify this operation, first complete the
paired frame to a full one using positivity
with all other rows fixed. The sum over a full
frame is invariant under a paired unitary change.
Indeed it inserts the sum of the first row
wedged with its partner on that chiral subspace,
the basis-independent symplectic form, with the
same chirality sign. The same argument applies
when only the designated line was allowed.
Do this on each side separately. The physical
site of any substituted label determines its cell.
Thus the resulting sum on each side is bounded
by the separated physical complete-line sum,
with no factor for the number or dimension of
the cells. Unused output lines can be included
by positivity.

If the side has $j$ ordinary labels, its weight
in $B_I$ or $B_\varnothing$ from nearest earlier
distances is at least $\rho^{2j}$. The first
weight is one. Each line already carries $q$.
The numbers of ordinary labels on the two sides
add to $m$ since a double visit uses two ordinary
arguments. This proves $H^2\le C_M\rho^{-2m} A_I^2$.
It also proves (2) for empty lists, empty frames
and singular configurations.

## 3. Why the distinction is necessary

Giving the two members the cost for two arbitrary
single visits would insert a factor on a possibly
zero physical distance. The source estimate would
then lose a power of $a^{-1}$. Conversely a whole
two-dimensional quaternion **plane** in a tiny
cell can require two different complete labels on
each side of (3). The single-line rule cannot
capture its full exterior top. [Tests](examples.md)
gives both cases. The calculation is local in the
test arguments only. The mark and the microscopic
word have not been decomposed into Wick summands.
