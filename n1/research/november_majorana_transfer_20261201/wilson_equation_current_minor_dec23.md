# A physical Wilson breaking beside a physical current with two gluinos left

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
E07, E10, E12 and E13 at C14 and D02. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [signed domains, sequence and source laws](wilson_equation_current_target_dec23.md).
All paths in one word use one common tree, either the original
interleaved tree or the spatial-then-time tree. This choice
applies to clovers, ordinary gluinos and equations together.

## 1. The first coefficient below saturation

Keep [the ordered fields and weights (1)](wilson_equation_current_tensor_dec23.md).
Take one full $B$, $c=0$ or $1$ full $S_\nu$, $l\ge0$ ordinary
gluinos, $n\ge0$ explicit clovers, and
$$
                             k=l+c+1 .
$$
Keep all terminal observations in the stated $\mathcal A_s$.
There is no unscaled replacement for the additional current.
For a linear term in $B$ all ordinary slots are used. For a
cubic term exactly **two** slots remain in the original
Berezin integral. They can include the gluino in the current.

We specify two operations at collisions. Let $A=\lceil\beta^5\rceil$.
Use $H$ a fixed order-dependent multiple of $A$ exceeding by
at least four the maximum diameter of the short components
in §2. It suffices to take $H=(20(k+l+c+n+4)+100)A$:
a component short compared with $b$ meets at most one
root and its incident cell trees, and in each tree one
simple path uses at most two arms per occurrence plus the
splits for the four terminal edges.

1. Use disjoint-pair inclusion and exclusion as in
   [the first Taylor prescription (2)–(3)](wilson_spacetime_pairs_dec22.md)
   with the following pairs only. Move the **current test
   argument** or an explicit clover test argument to the
   breaking argument, or an explicit clover test argument
   to an ordinary gluino argument. Require maximum distance
   at most $H$ in fine units. For a move from $u$ to $v$
   use the test at equality plus its first derivative in
   the moved argument applied to $a(u-v)$. The allowed pairs
   use actual positions before any equation assignment. Write
   $\Phi^{\rm sub}$ for the result. No field is displaced.
2. Keep the original equation–equation subtraction. Use the
   polynomial equation matching of [readings (2)](wilson_spacetime_readings_dec22.md),
   blob **1ebfc45c795f3c1142ad07182b254974df895fef**,
   in **equation-first** order. Thus the common sign is
   $(-1)^{k(k-1)/2}$, followed by the partner subset and
   determinant signs there. For a pair of different equations
   $i,j$ matched to two slots of the cubic in $B$, in the
   same cell at tree distance at most $H$, let $P_{ij}$
   now denote the orthogonal projection of just these two
   external adjoint colors onto their scalar. This symbol
   in this note refers only to color. In the given
   orthonormal frame it replaces a color matrix by its
   trace times the identity divided by three. For each
   assignment use
   $$
                    1-\sum_{\{i,j\}\ {\rm such\ pairs}}P_{ij} .    \tag{1}
   $$
   Retain every other slot and the complete signs. This is
   one subtraction per unordered pair, also if a third
   equation hits the same cubic. At three hits (1) is a
   sum of pairwise subtractions of norm at most four.
   The pair projections need not be mutually orthogonal
   and (1) need not be a projection. No linear term changes.

For clarity, the removed scalar is a specified local
equation contact. In the cubic the three positions are
$v,v,w$ where $v$ is the breaking site and $w$ a neighbor.
The two colors at $v$ contract to zero under the scalar
trace by antisymmetry. For one at $v$ and one at $w$
contract their equation indices with the inverse metric
as in ordered tensors §1. Their trace uses the relative
transport $R_w^T R_v$ or its transpose, since the two
equation paths have a common root. Its common prefix
cancels. It uses at most $H$ path bonds and the joining
link, besides the fixed local coefficients. In particular
one equation position is **exactly** $v$. The physical
radius of the remaining coefficients is at most $a(H+2)$.
A third assignment acts on the remaining slot with the
same ordered sign. Equivalently select the two columns of
the cubic first, take their projected two-row minor and
contract the remaining rows by Laplace expansion. The
multiplicity is exactly that in (1). Neither operation
uses the values of the other probes or the gauge average.

Let $H_{\rm sub}(\Phi;W)$ mean the density using both
operations, where $W$ denotes the terminal products.
For $M=8(k+l+c+1+n)+2$ and some fixed $C,D$ depending
on orders, observation bound and support, we obtain
$$
 \boxed{\displaystyle
 \mathcal A_s(H_{\rm sub})+
    \mathcal A_s(H_{\rm sub}/H_\emptyset)
             \le C a^{1/2}\beta^D\|\Phi\|_{C^M}.}                   \tag{2}
$$
For $c=0$ the exponent $1/2$ can be increased to one.
For $c=n=0$ this latter bound holds **without either
additional operation**. On the time-last tree (1) can
be omitted if the breaking test stays a fixed positive
physical distance from the lower time faces. In particular
for $c=1,n=0$ on this interior the only additional
subtraction needed is the explicit first Taylor contact
of the current at the breaking. With their supports
separated as well, the original coefficient itself obeys (2).

## 2. Short components with a free current

Expand the matched determinants with their actual partners.
Let $q$ count hits on $B$, $u$ count unhit currents, and
$p$ count unhit ordinary gluinos. Counting equations gives
$$
    k=l-p+c-u+q,\qquad p+u=q-1,\qquad 1\le q\le3 .
$$
The alternative $q=1$ includes all the linear terms of
[Ward (19)](../stage30_20261124/wilson/ward/current_and_ward.md)
with their original offsets. In the cubic keep the remaining
ordered two-row integral, including at any Pfaffian zero.
Every equation paired to an ordinary partner cancels its
transport and costs a bounded $a^4$ quadrature. A hit on
the current makes a transported clover with weight $a^2/g$.
Every hit on the breaking gives a transported triplet at
distance at most one from its anchor. A free current is a
singlet with **no** transported occurrence. The relevant
occurrences are therefore the $q$ hits on $B$, the $p$
unhit ordinary gluinos and the $n+c-u$ clovers.

Use [time-last §2](wilson_equation_current_limit_dec23.md)
on the common tree. The same cuts work with the local
gluino rows and the bounded local link coefficients
by strips (1) there. For a free current at this stage
expand it at a fixed site as one original row and the
four leaves, keeping a fixed number of extra local bonds.
Their removal from the candidate straight pieces costs
only a fixed number of splits. All high terminal labels
and the nontrivial terms on any arm longer than $A$
are negligible after the complete sums, since the counts
and explicit weights are polynomial in $N$. The arm
selection uses only the transported occurrences and the
terminal edges. It is independent of the free current
position. In particular it is the projection on the
**entire** long arm in the insertion that is retained.
The free segment used to bound a discarded component may
depend on the current position. Color operations on
external indices are bounded finite combinations and
can be applied to the integrated projected tensors.

Keep components of the remaining arms, counting also
isolated occurrence sites. Each has diameter at most
$H-4$ by the arm count. A nontrivial surviving terminal
label forces a component at a terminal root, since the
very last bond to that root has no carrier on it. The
root projection and arm intertwiners of
[forest §4](wilson_spacetime_forest_dec22.md) imply that
this component has occurrences. Indeed it is a tree
and a free nontrivial leaf cannot give an invariant.
Every occupied component needs at least two occurrences.
These statements can first be applied after decomposing
all the shorter arms into irreducibles.

If $u=1$, at fixed other positions the complete sum over
the current costs at most $C a^{-2}\beta^D$ **including**
its physical weight. Use [occupied slices (1)–(3)](wilson_spacetime_occupied_dec22.md),
blob **e8a4847d52c0735453444ea64af67a16075b2278**.
Here the number and dimensions of short paths are bounded
at fixed order and their total spatial length is at most
$C H$. The argument there only uses these facts, time
monotonicity and the two spin comparison. Specifically
each static trace with bounded slots costs at most the
dimension times $Z_2\le2Z_1$ by cylinder transport (2),
also on the indicated cubes. The same one-bond
compression in [isolated current §1](wilson_spacetime_current_dec22.md)
sums the electric factors with the neutral $Z_1^{1/N}$.
In the central half the differentiated spatial maps cost
$C(1+H)/\sqrt\beta$ times the profile supremum. The
remaining term costs $C\sqrt\beta$ times the spatial
counting two-norm, at most $C a^{-3/2}$ for a bounded
profile on the support. This includes the anticommutator
and product-rule terms with the other gluino present.
Multiplying by $a^{1/2}$ and summing $C/a$ times gives
the asserted bound. Any scalar profile bounded by the
stated test norm, including a position mask fixed by
the other labels, is allowed. If the free current is
restricted to a union of boundedly many boxes of radius
$C H$ in fine units one can instead expand at its sites
separately for cost $C a^{1/2}\beta^D$. This gains
$5/2$ powers.

## 3. Counting and the two-equation scalar

For $q\ge2$ choose the breaking anchor first and count
its $q$ occurrences as fixed. For $q=1$ the occurrence
moves and determines the anchor up to the bounded offset.
Call the number of mobile occurrences $m_0$ and the
number of components with mobile and no fixed occurrences
$u_0$. Then
$$
 \begin{aligned}
 m_0&=p+n+c-u+\mathbf1_{\{q=1\}},\qquad e=m_0-2u_0\ge0,\\
 \#\text{placements}
     &\le C\beta^D a^{-4u_0-4\mathbf1_{\{q\ge2\}}}.
 \end{aligned}                                                       \tag{3}
$$
Use one free site per mobile component without fixed
occurrences. All other sites are within distance $H$ of a
reference site. The weights before (3) have exponent
$-1/2+3q/2+5p/2+2(n+c-u)-2u$, including the free current.
All powers of $g$ here and below are absorbed in fixed
powers of $\beta$. The resulting exponents are
$$
\begin{array}{c|c|c|c}
 q & p & u & \text{power of } a\\ \hline
 1&0&0&-1+2e\\
 2&1&0&-1+2e\\
 2&0&1&-7/2+2e\\
 3&2&0& 1+2e\\
 3&1&1&-3/2+2e
\end{array}                                                         \tag{4}
$$
If any reference is within $C H$ of a terminal root,
the cost improves by four powers up to $\beta^D$,
since there are only boundedly many roots near the
box. This includes a reference anchored through a fixed
occurrence. The worst exponent then becomes $1/2$.
This disposes of every nonconstant terminal label.

For the zero terminal list make the independent Haar
cuts on all arms longer than $A$ before decomposing the
remaining short arms. The same placement count (3) holds
using components after these cuts, even with the short
arms left whole. A nonroot component has its own
independent accumulated rotation, by the triangular
change of Haar variables [rotation §2](wilson_cell_rotation_dec22.md).
The root component has the common root projection of
the signed integral. One occurrence is killed, and two
have precisely the scalar projection on their two
**external** colors. These statements apply before
expanding any of the original local coefficients.

In particular if the two occurrences for $q=2$ have
no other occurrence in their components, they are
either killed separately or form one such pair.
In the latter case their tree distance is at most $H$
and (1) removes their entire contribution. If a component
also contains a mobile occurrence then $e\ge1$.
On the time-last tree a spatial neighbor in the same cell
at distance at most $H$ requires the anchor within $H$
of the lower time face, by the distinct vertical lines.
At a temporal neighbor in that cell the relative transport
is the joining bond itself, so the color trace is zero
by antisymmetry, also with a third hit. This proves the
interior simplification of (1).

## 4. All remaining nonpositive exponents

Only the following cases of (4) require additional gains.

* For $q=1,e=0$ every mobile component has two occurrences.
  The breaking occurrence must be paired with the current
  clover or an explicit clover. This gives an allowed
  Taylor pair even with the one-step offset.
* For $q=2,u=1,e=1$ with a surviving two-hit tensor, a mobile
  occurrence meets a fixed one by §3. There is exactly
  one such mobile occurrence and it is an explicit clover.
  Its pair with the breaking is allowed. All other mobile
  occurrences form pairs in separate components.
* For $q=3,u=1,e=0$ the unhit ordinary gluino must be
  paired with an explicit clover. The bounded anchor has
  no mobile occurrence in its components.

For each indicated pair with no other allowed edge incident
to it, the disjoint sum has a factor one minus its Taylor
operation. The test change costs $C a^2 H^2\|\Phi\|_{C^M}$
by Taylor's theorem including all evaluations in the remaining
disjoint factors. If there is another incident edge, a
different independent component, the separate breaking
anchor or an already paired ordinary contact comes within
$C H$ of this pair. This replaces a free four-volume count
by a fixed power of $\beta$, gaining four powers of $a$.
Indeed the indicated components have exactly the listed
members, and a second hit at the same breaking anchor is
not a second breaking argument. An extra incident edge
to the free current instead gains $5/2$ by §2. The masks
for all of these tests are deterministic. In particular the
bounded profile in the current sum can be taken after the
other positions are fixed. These gains give (2) in every
row. The inverse vacuum estimate of
[density §4](wilson_magnetic_density_dec23.md) gives the
same result for the ratio.

When $c=n=0$ the first row has a single transported
occurrence and the second has just one moving ordinary
occurrence, so $e\ge1$ in that row. The fourth already
has a positive exponent. The same counting proof applies
without (1). This gives the claimed unsubtracted bound.

The scalar projected out of a two-hit cubic is a contact
with the equation sources. Its raw contribution with a
free current has not been bounded by (2). No compatibility
of this choice with the full supersymmetry transformation
or with the stress tensor contact is being inferred.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
