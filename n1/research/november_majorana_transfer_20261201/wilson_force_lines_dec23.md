# Counting Wilson action derivatives on a physical grid

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
C18 at D02 and E10. Human operator Li Botao. OpenAI Codex
GPT-6 /root, 23 December 2026 UTC.
Use [the family and lift (1)](wilson_force_target_dec23.md).
Let $H_r$ denote the corresponding density with $r$
factors $L_{e_i}(v_i)S$ in addition to the tested
$k,l,n$ fields. Here $i$ labels force positions.
The directions have norm at most one in
$(v,w)=-2\operatorname{tr}_{\mathbf2}(vw)$.
In this note each factor can also be replaced separately
by either summand of the action derivative. Repetitions
of edges, directions, sites and planes are allowed.
For fixed orders and support there is a finite $D$ with
$$
 \boxed{\displaystyle
      \mathcal A_s(H_r)
         \le C\beta^D b^{-\lceil r/2\rceil}\|\Phi\|_\infty .}        \tag{1}
$$
The power in (1) comes from the one-dimensional
position sums on the **original** links.

## 1. Equation contacts with the differentiated hopping terms

At fixed force positions keep the fine-bond index
$j_i\in\{1,\ldots,b\}$ of each factor, including weight
$1/b$. Each is the contraction of $v_i$ with an
adjoint at the origin of $h_{j_i}$ transported along
the first $j_i-1$ bonds to the corner. The local
factor is linear in the direction. Its gauge part
has six bounded plaquette polynomials with coefficients
of size $O(\beta)$. Its fermion part is a bounded
sum of ordered pairs of site rows at the two ends
of the bond with bounded link coefficients. These
descriptions follow from the two oriented hops in
$D_W$ and the two replacements in the action derivative
of [the Ward calculation (6)](../stage30_20261124/wilson/ward/current_and_ward.md).
No kernel inverse is taken.

Expand the force monomials before the Berezin integral
and use [critical products (3)](wilson_critical_products_dec21.md),
blob **a71f928510b93ca042d71b72a31e3ead6c82b118**.
Its first group of rows now consists of all the
bilinear force rows in order. Its length is even,
so moving the equations past this group carries
positive sign. Keep the partner permutation sign of
(3) there. Every equation has one of two fates.

* A contact with an ordinary row fixes the two sites
  equal. Both transports and spin signs cancel in the
  contact. The joint factor $a^4$ pays for the site
  sum, also at a repeated position.
* A contact with a force row fixes the equation site
  to a specified bond endpoint. It retains its
  actual transport and spin factor but costs just
  $C a^{3/2}$ with no site sum.

Let $q$ be the number of contacts of the second kind
and $t$ the number of force factors they touch.
Then $t\le q$. If the contacts exist there are
$p=l-k+q\ge0$ unmatched ordinary rows. There may
also be unused rows of the differentiated hoppings.
Keep all remaining rows together in the undivided
ordered minor. The identity includes the zero
polynomial if no partner assignment is possible.

## 2. Discarding isolated endpoints before summation

Use $B=\lceil\beta^5\rceil$. We may discard any
contribution bounded in $\mathcal A_s$ by
$C\beta^D e^{-c\beta^2}$ at each fixed position,
since the position counts are polynomial in $N$.
Constants in the discard tests can be enlarged by
a fixed amount depending on the orders.

Apply [density §§2–3](wilson_magnetic_density_dec23.md)
to the $p+n$ remaining free carrier positions. The
force paths lie on grid lines. To check the extra
equation paths from §1, write the origin of the
terminal edge as $bX$ and its direction as $\mu$.
Either endpoint of its fine bond has the form
$bX+i e_\mu$, $0\le i\le b$, where $e_\mu$ is the
positive coordinate unit step. For $i<b$ the
offset from its own lower corner is $i e_\mu$.
Every ternary digit in the other three directions
is zero. At each place of the [time-first rule
§2](wilson_forest_graph_dec19.md) only the $\mu$
move can be nonempty. Thus even the interleaved
path consists of precisely the first $i$ bonds
of this edge. For $i=b$ the endpoint is the next
cell's lower corner and the path is empty. This
argument uses the two endpoints of a differentiated
hop, never a transverse vertex of a gauge plaquette.
The additional local factors are within bounded
distance of grid lines. Thus the same test works:
each free carrier endpoint must be within $2B$
of another free path or within $2B$ of a grid line
or corner. Otherwise a straight piece of length
at least $c\beta^4$ on its final $B$ bonds occurs
just once as an adjoint. Remove the finitely many
clover leaf bonds before choosing this piece.
[Strips (1)](wilson_cell_strips_dec22.md) makes the
error negligible.

The directed-cycle count of density (2) now gives,
including the free site weights but **before**
the force position sums and fixed-equation gains,
$$
       C\beta^D b^{-p/2-(p+n-v)-2(v-2c)}\|\Phi\|_\infty .           \tag{2}
$$
Here $v$ counts the free endpoints on cycles and
$c$ the cycles of length at least two. Indeed there
are $O(b^4)$ choices for the first site in each
cycle, polynomially many in $B$ for the others
by monotonicity, and $O(b(1+B)^4)$ per remaining
endpoint once the target of its arrow is known.
The support touches a bounded number of whole cells.
If only the distance to the grid is relevant one
can count all their lines even when unobserved.
These conditions and this count are independent
of every fine force position.

All fixed-position costs here and below include
the Fourier sums. For clarity, near the support
and the finite set of force edges use the single
bond estimate [strips (4)](wilson_cell_strips_dec22.md)
on each observed edge if necessary. Its multiplicity
bound is fixed by the orders. Use bonds outside
any selected short segments, which use $O(B)$
positions on each such line. The fixed matrices
produced on that bond are shared by all carriers
in the Fourier replacement. Outer observed edges
have a free middle segment of length at least $b/4$
after enlarging the nearby set by one layer of
cells. Hence their cost is at most
$(1+C_s e^{-c b/\beta})^{N^{B_0}}$.
A nonzero list among just those outer labels gains
the difference of this expression from one.
Other paths in strips can always be split at
the bounded number of local polynomials or fixed
matrix replacements. Finite representation indices
on the remaining paths and the extra rows cost
at most $C\beta^D$ altogether. In particular the
stated exponential discards hold after every
Fourier sum, with a possible decrease of $c$.

## 3. A single force in an otherwise unmarked part of an edge

Fix the free positions admitted above and the $t$
touched force positions. On each force edge mark
the two ends and the following bounded list of
additional positions.

* Mark the touched force positions, the ends of
  the grid prefixes used by the free paths and
  any additional equation paths, and the locations
  of all the fixed local factors using a bond on
  that edge. A path inside a cell can use a grid
  edge only as an initial prefix, by positivity
  of the moves and the cell bounds.
* Unfixed force factors on other edges can use
  local bonds here only within bounded distance of
  an edge end. The lines of different positive
  edges share no bond and meet only at grid vertices.
  The same-edge local factors use bonds at distance
  at most two from their own positions.

Suppose one of the remaining $r-t$ force positions
has distance greater than $10B$ along its edge
from this list and from every other such position
on the edge. Select two stretches of $B$ bonds,
one on either side, at distance between $2B$ and
$4B$ from it. In the inserted products only,
replace the two whole stretches by independent
Haar variables using [strips (2)–(3)](wilson_cell_strips_dec22.md).
The error is negligible by §2. All uses of either
stretch are whole. Every carrier reaching the
second stretch from this root also uses the first,
including the observed edge if present. The only
path stopping between the two stretches is the
prefix of the selected force.

For the Haar term, fix all the other matrices and
write $A$ for the product up to the origin of
the selected bond and $D$ for the continued product
through the second stretch. Then $A,D$ are independent
Haar matrices, since the second fresh factor is
independent Haar conditional on the first. All
continuing carriers depend only on $D$. The selected
force is linear in $\operatorname{Ad}_{A^{-1}}v_i$,
whose Haar mean is zero. This cancellation uses
no translation of a variable in the Wilson action.
It also holds with the one-bond Fourier replacement
of §2 outside the stretches, because every continuing
product uses the same matrix on that bond. Thus an
isolated unassigned force costs a negligible error
also in a nonconstant Fourier coefficient.

## 4. Powers and the exceptional configurations

On each edge join remaining force positions at
distance at most $10B$. An entire component within
$10B$ of a listed mark has only polynomially many
choices in $B$ with the orders fixed. Every other
component has at least two members, unless §3
discards it. It has at most $b$ choices for one
member and polynomially many in $B$ for the rest.
The $t$ fixed positions had at most $b^t$ choices.
Consequently the exponent from the force weights
and equation contacts, in addition to (2), is
at most
$$
       -r+t+\lfloor(r-t)/2\rfloor-3q/2
             =-\lceil(r-t)/2\rceil-3q/2 .                          \tag{3}
$$
Since $q\ge t$ this gives (1). For even $r$ it
is at most $-r/2-q$ when $q>0$.

In particular for $r=2m'$ only the following can
survive at order $(bg^2)^{-m'}$.

1. $q=p=0$, hence $k=l$, and all free carriers
   are clovers on two-cycles in (2).
2. Every force component consists of just two
   labels on a common edge, away from the marks.
   The number of force components is $m'$.
3. For the purposes of the leading term, fix
   a sufficiently large constant $C_*$ depending
   only on the orders. We may further exclude
   pairs within $C_* B$ of each other on the
   same line or of either end, and clover sites
   within $C_* B$ of **any** face of their cell.
   For the former restriction one loses a free
   force choice, and for the latter one loses
   a free coordinate in (2), hence at least
   $b^{-1}$ times polynomial factors in either
   case. One may also exclude a force pair center
   within $C_*B$ of a listed mark by the same count.

After these exclusions, every nearby observed edge
has an empty final stretch of length at least $B$
after omitting bounded local leaves. A carrier
reaching that stretch would have an endpoint near
its cell's upper face or a force near an edge end.
All nonconstant Fourier coefficients are therefore
negligible together at this order by strips §3.
These claims concern the leading term only. Bound
(1) retained all near-edge and near-face choices.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
