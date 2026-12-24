# The SU(2) reference field and a compatible auxiliary pair on every array

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16–C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [stationary history](overlap_occupied_stationary_dec24.md)
through **61a583e6b5e66908df41ef002b4f591ddc0fad85**.
We use the geometry of [November §118.1, pp. 943–947,
and §118.3, p. 952](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The original $w$ permits plaquettes larger than the cap for
the compressed inverse. Thus even at the bare level one
must compare two different states.

## 1. A local law on each lattice

For any sufficiently small fixed $\eta>0$, on every sufficiently
large side, augment the link array $U$ by gauge-site frames and
an instruction field. There is a measurable array $U_*$ with
the following properties.

* Every plaquette has $\|1-(U_*)_p\|<\eta$ in the fundamental
  operator norm. If the plaquettes in a fixed neighborhood of
  an edge have $\|1-U_p\|\le t_{\rm rep}$, then $(U_*)_e=U_e$.
  The constants are independent of the period.
* The map is covariant for simultaneous gauge transformations
  of links and site frames. Its law is covariant under translations,
  signed coordinate permutations and charge conjugation.
* Each edge uses an input window of fixed radius. The law
  of the additional variables in two regions at distance
  greater than a fixed constant factors, also between one
  region and an arbitrary union of others at that distance.
  In one window or in overlapping windows the **same**
  additional variables are used.

Here are the group and locality details. Take directly the
single random instruction field $\xi$ on the right of (118.4),
independently on each lattice, and independent Haar site frames
$g$. We use the lattice-only construction of §118.1, from
the choice of the minimum cell width $C_0$ on p. 943 through
the rectangular subdivisions on p. 944, and the instruction
law from (118.3) through Lemma 118.2. These portions use
only the integer four-torus, the signed coordinate group
and the extra two-valued conjugation mark. In particular:

1. The proper colors separate sites up to distance $1000H$
   with $H$ a fixed integer multiple of $C_0$. The color-order
   packing and bounded-radius cuts give cells of widths between
   $C_0$ and $4H$. Each elementary square lies in the closure
   of one cell and each bond is assigned on the pass of the cell
   containing its midpoint in relative interior. Faces are
   subdivided with the same boundary assignment. Only a bounded
   number of colors and passes is used, so the construction is
   determined in a fixed window. Take the minimum side larger
   than all the required color displacements in §118.1.
2. For the instruction law the cyclic deletion identity (118.3)
   cuts a cycle at an unobserved position. Its open-word
   identity splits restrictions with at least one missing
   position between them. Independent such cyclic colorings
   for all the specified displacements and independent auxiliary
   marks have the resulting finite independence range after
   the bounded record enlargements. This is a statement of
   joint independence on separated **sets**, not just of
   pairwise independence of individual colors. We do not
   assume a uniform proper coloring has this law.

Use the cell rule of pp. 944–945 with $SU(2)$ and the
fundamental operator distance. For unit quaternions this
distance is the Euclidean chord distance on $S^3$, since
$(u-v)^\dagger(u-v)$ is a scalar matrix of value
$2-\operatorname{Tr}(u^\dagger v)$. A fit of accuracy
$K/C_0$ means $\|g(x)U_{xy}-g(y)\|\le K/C_0$ on every
bond being fitted. The ratio of two fits varies by at most
$(K+K')/C_0$ per edge by bi-invariance. We verify the
extension used in the boundary step, including the
dimension restriction.

On a $j$-face, $1\le j\le3$, rescale to the unit cube.
A boundary ratio at the mesh vertices has a bounded Lipschitz
constant depending only on the fit constants and aspect bound.
For $j\ge2$ two boundary vertices can be joined along faces
with path length at most a fixed multiple of their distance
by routing through a common incident edge of their faces
or using the diameter bound on opposite faces. The two-point
case $j=1$ uses the diameter of the target. Extend the four
real coordinates to the continuous boundary with the same
individual Lipschitz bounds by the infimum of the cones
based at the given values. The resulting map lies within
$C/C_0$ of $S^3$ since each point is within that order of
a mesh vertex. Normalize radially, with bounded Lipschitz
cost for large $C_0$.

The image of this boundary map misses a ball of radius
$\epsilon>0$ depending only on the Lipschitz bound and
aspect data. In fact its $\epsilon$-neighborhood is covered
by at most $C\epsilon^{-(j-1)}$ balls of radius $2\epsilon$
in $S^3$, of total volume at most $C'\epsilon^{4-j}$.
Choose $\epsilon$ small. Stereographic projection from the
center of a missed ball then has bounded derivative and
bounded image on this set. Extend its three coordinates
to the cube by the same cone formula and invert the projection.
This constructs the required Lipschitz extension with the
original boundary values. Returning to the mesh gives a
bound $C'/C_0$ per edge. No extension of a map from a
three-dimensional boundary into a four-cell with this
control is needed.

Visit cells in increasing dimension. Keep all assigned
original bonds if the original links on the closure admit
a fit of accuracy $1/C_0$. The test is closed by compactness.
Otherwise fit the already processed boundary, correcting the
face fits by the ratios just constructed, in order from
vertices to faces of dimension at most three. On each such
face the correction is prescribed by the previous corrections
on its boundary, so the frames agree on intersections.
The finitely many steps give a boundary fit of accuracy
$K/C_0$ with a constant independent of $C_0$.
Use the first frame from a fixed finite $1/C_0$-net in the
supremum metric passing the boundary test at $(K+2)/C_0$.
The frame may be chosen freely on interior sites when
looking for a boundary fit. Set the assigned bonds to its
pure-gauge differences. The cell then has a fit on all its
bonds with the enlarged constant. A passing cell retains
its original bonds throughout, since its original fit
restricts to the lower cells on its boundary. This proves
the induction on dimension. The orientation and conjugation
instructions carry the net and the order of its tests.
Every selection is Borel.

Four bonds in a single fitted cell give plaquette error
at most $4R/C_0$, with $R$ the final fit constant. Choose
$C_0$ so this is strictly below $\eta$, then choose
$t_{\rm rep}>0$ so that the axial path test succeeds
on any cell in the indicated small-plaquette window.
At most $C H^2$ plaquette exchanges suffice per tested
bond, so $C H^2 t_{\rm rep}\le 1/C_0$ suffices.
Finally run this construction on $g\cdot U$ and undo
$g$ on the output. Under a gauge $h$ the frames change
to $g h^{-1}$ with the same Haar law. This proves all
three assertions. The choice of $\eta$ can ensure that
the whole smaller cap lies in the positive support of $w$
by [gauge weight §1](gauge_weight.md).

In a product integration, enlarge every actual instruction
read by the dependence range when making overlap decisions.
Disjoint enlarged supports then have independent restrictions:
apply the union statement of item 2 successively. This
does not make the link arguments independent after weighting
by the action. Unused tags are integrated once with their
probability law. The expansion may instead be read at fixed
tags before their joint integration.

## 2. Clipping only the auxiliary column and reference

Fix $L$. Let $\delta_L=c_1 L^{-200}$ as in
[curved transfer (1)](overlap_occupied_curvature_dec24.md).
Take $\eta$ smaller than $\delta_L/8$ and the index cap
of bands (6). Decrease it further if required for the
following uniform graph estimates. A bounded stationary
row has at least one curvature. In the connected norm
at a smaller rate, terms of recorded length greater
than $d$ sum to at most $C_L e^{-c_L d}$. Choose $d$
large, then the minimum side larger than the corresponding
path lengths so the remaining terms have no winding label.
A curvature slot there costs at most $C_d\eta$. The two
projection factors have bounded single-lattice sums by
curved transfer §2. Thus the graph bound $\delta_L$ holds
for the reference fields by choosing the cap small and
the minimum side large. If necessary decrease the rate
$c_0 L^{-3}$ in that result at this fixed $L$ to fit the
stationary rates. Its conclusions continue to hold by
the same proof. The first six derivative bounds are
for the link kernels at their capped arguments.

Use centered odd cells, one rooted tree per cell of depth
at most $4L$, with independent uniform choices from the
finite admissible records in §118.3. Work in the tree
gauge of $V_*$ fixing the roots. Replicate $U_*$ on
the fine array by identity on internal links and the
corresponding coarse link on crossings, as in (119.7).
For a fine link $v$ in tree gauge and its replica $u$,
replace it by
$$
       \exp\!\left(\chi(\|vu^{-1}-1\|^2/d_0^2)
                               \log(vu^{-1})\right) u.               \tag{1}
$$
Here $\chi$ is smooth, takes values in $[0,1]$, equals
one through 1 and zero from 4 on. Use the constant zero
Lie coordinate outside the chart. Take $2d_0$ inside
that chart. Undo the fine tree gauge and denote the result
by $V_f$. Each link before undoing differs from the replica
by at most $2d_0$ by the group chord formula. Thus
$$
  \|1-(V_f)_p\|\le\eta+8d_0,\qquad
  \|(V_f)_{[Ly,Ly+L e_\mu]}-(U_*)_{y,\mu}\|\le2Ld_0 .                \tag{2}
$$
The subscript with brackets is the product along the
straight segment. A replicated plaquette is identity or
a coarse plaquette, and the straight path crosses the
appropriate face exactly once. Tree gauge is identity
at the roots. Choose $d_0$ so that both estimates fit
$\delta_L$ and the smaller graph cap, having allowed
a factor of two in the choice of $\eta$. This yields
the compatible pair on **every** array. It is exactly
the pair used in the transfer determinant and the
auxiliary column. The action, flag tests and physical
measure still use the original links.

## 3. Where a comparison is required

Use the actual site and bond choices of §7.1. Suppose all
fine plaquette chords in the fixed stencil of a block and
its neighbors are at most $t$, all coarse plaquette chords
in the relevant stencil at most $t'$, and all block
discrepancies $\|1-U_e Q_e(V)^{-1}\|$ there at most $t''$.
Here $Q_e$ is the gauge predictor, and the stencils include
both repair windows. For $t,t'\le t_{\rm rep}$ there are
no repairs on the links used, and
$$
              \|1-vu^{-1}\|\le C_L(t+t'')                           \tag{3}
$$
for the tested fine link.

Indeed close each internal edge by tree paths. Sorting
the resulting bounded walk costs $C_L t$. For a crossing
edge the two tree paths lead to distinct roots. Every
axial sample joining them differs from this path by
at most $C_L t$ by the same sorting on the fixed lift.
For the minimizing prescription, the axial frames have
objective bounded by $C_L t^2$ in the site tests. The
smallness test selects the minimizing branch for sufficiently
small $t$. Each positively weighted comparison in the
minimum is therefore at distance at most $C_L t$ from
the prescribed transport, by positivity and finiteness
of the fixed stencil. In particular the rooted frames
agree with the axial transports to that accuracy by the
connected frame comparisons of §7.1. The same argument
with one of the bond samples as trial in the bond objective
gives $\|Q_e(V)-v\|\le C_L t$. This proves (3) including
the discrepancy to the actual coarse link. All the
bounds use a common tree gauge.

For $t,t',t''$ sufficiently small at fixed $L$, (1) is
therefore identity on the tested link. Consequently every
change from $V_f$ to $V_*$ lies within a fixed distance
of a failed fine, coarse or discrepancy test. The same
is true for the reads selecting a change. One may include
the entire fixed stencil of each failed test, regardless
of whether a change actually occurred. A group of $s$
such tests has at most $C_L s$ changed sites and reads,
and a connected cover bound $C_L s$ when the tests are
connected at distances $O_L(b)$ in the radius-$b$ geometry.
Coarse test positions here are embedded at their fine roots.
For the last claim connect the centers along a spanning
tree as in [regions §4](overlap_occupied_regions_dec24.md).

This proves the required location property without any
assumption on the probability of the tests. All hard
choices in a failed neighborhood must either be held
fixed in differentiation or paid by the joint integral.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
