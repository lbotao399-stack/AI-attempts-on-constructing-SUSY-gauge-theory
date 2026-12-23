# Joining local gauges on a cubical boundary and on a torus

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. [Input and target](overlap_collar_energy_target_dec23.md).
Use [the box estimates (2)–(4)](overlap_box_gauges_dec23.md).

## 1. Charts, including corners

Work on either the three-dimensional boundary of the grid cube
$[-r,r]^4$ ($n=3$), or the four-dimensional grid torus ($n=4$).
Use ambient maximum distance with periodic images on the torus and
write $B(x,l)$ for a ball in the indicated set of vertices. For a
vertex set $P$ write $E(P)$ for the sum of the deficits of elementary
faces with all vertices in $P$, confined to the set under study.
On the cube boundary these are the tangential faces. Use positive
links and faces in all counts. Constants in this proof are absolute.

For sufficiently large fixed $K_0$ and a sufficiently small fixed
$c_0>0$, on scales $l\ge1$ at most $c_0 r$ or $c_0 N$, respectively,
the following holds. If
$$
                    l^{4-n} E(B(x,K_0 l))\le\epsilon^2,             \tag{1}
$$
there is a site gauge $g_x(\cdot)$ on $B(x,100l)$ in which the link
angles have counting norm
$$
      \|A\|_{2n/(n-2)}
               \le C E(B(x,K_0 l))^{1/2}.                          \tag{2}
$$
Here and below a link angle is the angular distance to identity,
also when a particular logarithm is not needed. On the torus take
a box around $x$ in the cover. Choose $c_0$ small after $K_0$.
Use sufficiently small $\epsilon$.

Here are details for the boundary. Translate coordinates and reflect
their signs to put each nearby bounding plane at coordinate zero
with the interior on the positive side. Use as active coordinates
those at distance at most $1000l$ from such a plane. There is at
least one and at most one plane per direction. For the active
coordinates subtract a distinguished active coordinate from all
the others and drop it. Leave inactive coordinates unchanged.
The inverse appends zero in the distinguished slot and subtracts
the minimum of the active entries from each active entry.
This parametrizes the union of the active facets locally by
integer triples. Both maps have Lipschitz constant at most two
in maximum distance. The triple box of radius $\lceil 250l\rceil$
around the image of $x$ contains the needed chart with room to
spare. Its inverse lies on the boundary, since the active coordinates
are at most $1504l$ and the inactive ones stay strictly inside.
All edges of the indicated chart have endpoints in this patch.

For each positive edge in the triple box join its inverse endpoints
by a boundary path of bounded length and use the reversed path for
its inverse. Indeed two nearby points on the same facet can be joined
inside it by coordinate steps. On different facets first go to
their common ridge by zeroing the second active entry, move along
the ridge and then out along the second facet. Every loop obtained
from one parameter square has bounded length and lies in a bounded
neighborhood of a point of the chart. It is filled by a bounded
number of actual boundary squares there. To see this, choose for
each coordinate one common value in its range on the loop, choosing
zero whenever a point of the loop has that entry zero. Move all
vertices to these values one coordinate at a time, using unit
clamping steps. A zero witnessing boundary membership persists.
An edge perpendicular to a moving coordinate sweeps a square in
the boundary, as the endpoints have the same moving coordinate
and a common zero (possibly the moving coordinate, then stationary).
Parallel edges give only cancellations. All paths, fillings and
their multiplicities are bounded by numerical constants by the
two Lipschitz estimates. The same proof applies to comparing a
physical edge with the lift of a bounded path between its two
parameter images.

Consequently the squared curvature sum of the ordered path products
on the triple box is at most $C E(B(x,K_0l))$. Indeed products,
inverses and conjugations preserve the angular triangle estimate,
and chord and angle are comparable on the entire group.
Apply the box estimate there. Transport its site gauges to the
patch. The last edge comparison costs an additional
$C E(B(x,K_0l))^{1/2}$ in $\ell^6$ by bounded multiplicity.
This proves (2). The same parametrization and the oscillation
estimate on triple boxes apply to quaternion-valued functions on
patches, by telescoping on the short paths. In particular two
gauges satisfying (2) at comparable scales have relative gauge
$g_x(z)g_y(z)^{-1}$ of oscillation at most $C\epsilon$ on any
common ball of radius $4l$ well inside the two charts for $n=3$.
The edge increments of the relative gauge have size at most the sum
of the two gauged angles. Use (2) and the factor $C l^{1/2}$ in
the oscillation estimate. The same reasoning works on balls of
radius $10l$ about either center when the centers are within $6l$.

## 2. Choice of scales

Fix $K>4K_0$ large, and $L$ at most $c_0 r$ or $c_0 N$.
Use
$$
 l(x)=\max\left(1,\ \sup\{0<s\le L:
                  s^{4-n}E(B(x,Ks))\le\epsilon^2\}\right).
$$
At very small $s$ the ball is a singleton. Ball inclusion shows
$|l(x)-l(y)|\le d(x,y)/K$, since decreasing a feasible scale by
$d(x,y)/K$ keeps it feasible when positive. For $l(x)>1$, scales
arbitrarily close from below suffice in (1). Choose a maximal
disjoint family of vertex balls $B(x_j,l_j/10)$ with $l_j=l(x_j)$.
They exist by finiteness. Intersecting balls of these radii have
comparable scales, within a factor two, so that the balls of radii
$l_j/2$ cover. The number of centers within $20l_j$ of $x_j$ is
bounded independently of the scales by packing. Balls in the
working range have vertex counts between $c l^n$ and $C l^n$,
including at corners by §1. The same packing bound holds at
a fixed scale on enlarging by any fixed factor.

Use scalar weights $\rho_j(z)$ obtained by dividing
$(1-d(z,x_j)/l_j)_+$ by the sum of these functions. The denominator
is between $1/2$ and a constant. On edges starting in $B(x_j,l_j)$
all weights which occur at either end have scales comparable to
$l_j$ and their differences cost $C/l_j$. For $l_j>1$ take gauges
$g_j$ from §1. Use arbitrary unit frames at scale one in dimension
four, with the trivial angle bound $\pi$. The three-dimensional
application below always has minimum scale large.

We use the following finite probability fact twice. If each bad event
depends on independent variables disjoint from the variables of all
but at most $D$ other events, probabilities $\le p$ with
$p\le u(1-u)^D$, $0<u<1$, suffice to avoid every bad event at once.
Indeed condition an event on avoidance of any list of others. Drop
its neighbors from the numerator and keep their avoidance probability
in the denominator conditioned on all its nonneighbors. Independence
gives $p$ as an upper bound in the numerator after this conditioning.
By induction on list length the product in the denominator is at
least $(1-u)^D$. The conditional probability is therefore at most
$u$, and multiplication proves positive probability of total avoidance.

## 3. Three-dimensional boundary

Assume $E_\partial$ is the sum of all boundary deficits and take
$L=c_0 r$ (decrease $c_0$ to a reciprocal power of two).
Use the following estimates for arbitrarily large minimum scale.
There is a **single** gauge on the boundary such that in every
$B(x_j,l_j)$ the angles satisfy
$$
          \sum_{\substack{e\ {\rm edges}\\
                     \mathrm{start}(e)\in B(x_j,l_j)}} |A_e|^6
                    \le C l_j^{-3},\qquad
          \#\{j\}\le C(1+r E_\partial).                            \tag{3}
$$
For the count, each $l_j<L/2$ has
$2l_j E(B(x_j,2K l_j))>\epsilon^2$. Sum at comparable dyadic scales
using bounded overlap there, then use the geometric sum of the scales.
There are only a bounded number at $l_j\ge L/2$.

For existence, identify the group with unit quaternions. Take
independent quaternions $v_j$ uniform in the real four-dimensional
unit ball and put
$$
                G(z)=\sum_{j\ {\rm charts}}\rho_j(z)v_j g_j(z).
$$
In the frame of chart $j$ compare $G(z)g_j(z)^{-1}$ on
$B(x_j,2l_j)$ to the function replacing all relative gauges by
their values at $x_j$. The error is at most $C\epsilon$ by §1.
The replacement has Lipschitz constant $C/l_j$ from the scalar
weights alone. At each vertex the replacement has four-dimensional
density bounded by a constant. Condition on all but a variable of
weight at least $1/C$ and use right multiplication by a unit
quaternion. A net at spacing $c t l_j$ in the ball needs at most
$C t^{-3}$ points for $0<t<1$ by packing, using all vertices if
the spacing is less than one. Choose $c$ small. The probability
that the replacement is ever smaller than $2t$ is at most
$C t^{-3}(3t)^4$. Neighbor counts of dependencies are bounded by
§2. Fix $t$ sufficiently small for the finite probability fact, then
$\epsilon$ small enough that $C\epsilon<t$. Thus all $|G(z)|\ge t$
for one choice.

Use $G/|G|$ as gauge. Normalization costs at most $2/t$ in chord
differences. The increment $G(x)U_{xy}-G(y)$ costs at most
$C/l_j$ plus the sum of the link angles in the overlapping charts.
Consequently the sixth power sum is at most
$C(l_j^3/l_j^6+\epsilon^6 l_j^{-3})$, proving (3).

For small **total** boundary energy we need the stronger result
$$
    rE_\partial\le c_1\quad\Longrightarrow\quad
          \left(\sum_{e\ {\rm boundary\ edges}}|A_e|^6\right)^{1/6}
                            \le C\sqrt{E_\partial}.                \tag{4}
$$
Take dyadic $r$ large, as will suffice. Use instead a fixed regular
mesh on all facets of side $l=c_0 r$, with charts centered at
all mesh vertices. Use weights of radius $2l$ and charts as in §1.
The mesh and the number of vertices are fixed after rescaling.
All relevant relative oscillations are at most
$C\sqrt{r E_\partial}$. For adjacent mesh centers take the transition
$g_j(z)g_k(z)^{-1}$ at one of the two centers, using its inverse
in the reverse order. Around a mesh square their product differs
from one by at most $C\sqrt{rE_\partial}$, since evaluating all
four at one corner makes the product one. Make all transitions on
a mesh spanning tree identity by constant left multipliers.
Every remaining edge closes a loop that is a product of finitely
many conjugated mesh squares and inverses. Indeed the cube boundary
is a three-sphere and attaching three-cells does not change the
fundamental group of its two-skeleton. There are only finitely many
fixed loops, independent of $r$. Thus adjusted neighboring gauges
differ by at most $C\sqrt{rE_\partial}$ on the common working patch.
For two centers contributing at a site or edge, join by a bounded
number of mesh edges through the incident facets as in §1, staying
within the larger charts. The same comparison holds there.
Average these adjusted gauges with the weights and normalize.
For $c_1$ sufficiently small the average norm is at least $1/2$.
In its edge increment the weight differences sum to zero, so the
cost of those terms is $C\sqrt{rE_\partial}/r$ per edge. Their
$\ell^6$ norm is at most $C\sqrt{E_\partial}$, as is the contribution
of (2) on this fixed cover. This proves (4), even at zero energy.

## 4. Four-dimensional torus

Partition the torus into tiles of side lengths between $R$ and $2R$
by consecutive integer intervals in each axis, $1\ll R\ll N$.
A tile receives edges and faces by their positive starting sites.
Write $E_Q$ for its assigned deficit sum. There exists one gauge on
the entire torus satisfying on **all** tiles $Q$
$$
 \boxed{\displaystyle
   \sum_{\substack{e\ {\rm edges}\\\mathrm{start}(e)\in Q}} |A_e|^4
       \le C (1+\log R)^2
          \left(1+\sum_{Q'\ {\rm near}\ Q} E_{Q'}\right).}          \tag{5}
$$
Here "near" means distance at most a fixed $D_0$ in the maximum
metric of tile indices, using cyclic distance. Constants are independent
of the torus, $R$ and the links. There is no small-field hypothesis.

Use §2 with $L=R$. The number of charts contributing to $Q$,
including one-edge neighbors, is at most
$C[1+(1+\log R)\sum_{Q'\ {\rm near}\ Q}E_{Q'}]$.
The count in §3 now uses
$E(B(x_j,2K l_j))>\epsilon^2$ for each $l_j<R/2$, also when
$l_j=1$. There are at most $C(1+\log R)$ dyadic scales.
Choose $D_0$ to cover the enlarged balls, since each tile side
is at least $R$.

Use the independent four-ball variables and $G$ of §3 without
a lower cutoff. At each site its density is bounded as before
and it is nonzero almost surely. Assign every starting vertex
to one of its covering charts $j$. On a corresponding edge
$e=(x,y)$ write
$$
        h_e=l_j^{-1}
          +\sum_{k\ {\rm contributing\ at}\ x\ {\rm or}\ y}
                     |A_e^{(k)}|
$$
using the angles of the individual gauges. Then
$|G(x)U_{xy}-G(y)|\le C h_e$ for every realization.
The angle after normalizing the two endpoints is bounded by
$C\min(1,h_e/|G(x)|)$. Integrating its fourth power by the
bounded four-dimensional density gives
$$
    \mathbb E |A_e|^4
       \le C h_e^4(1+\log^+(1/h_e))
       \le C (1+\log R)h_e^4 .
$$
Here $\log^+v=\max(0,\log v)$. The integral at radii above
$h_e$ uses $dt/t$ since $|G|\le1$. In the edges assigned to
one chart the sum of $h_e^4$ is bounded by a constant by (2),
bounded overlap and the scale-one bound. This proves (5) in
expectation. For a tile the event of exceeding a fixed multiple
of that bound depends only on variables at distance at most
$C R$ from the tile. It has bounded dependency degree since the
tile sides are at least $R$. Markov and the finite probability
fact of §2 prove (5) at once on every tile. Normalization at
a zero is excluded by the almost sure assertion above.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
