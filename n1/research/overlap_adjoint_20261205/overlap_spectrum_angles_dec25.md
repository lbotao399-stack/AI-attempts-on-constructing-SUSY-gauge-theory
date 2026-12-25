# A polygon and the full measured forest in one experiment

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2, D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [contacts (1)–(2)](overlap_spectrum_contacts_dec25.md)
through **c820d11b13b30fa23fef42fa28b338c760d3b824**,
[forest (1)–(4)](overlap_division_forest_dec25.md),
blob **9417225582a158e7f1eb2ebd5f8e1df18fb2499b**,
[widths (1)–(6)](overlap_division_widths_dec25.md),
blob **9bf16fb3d6a8b0ed05467a775553da470bc5698c**,
and [Fourier (3),(6)](overlap_division_fourier_dec25.md),
blob **09baae0e88e4283b77593fab9511b444aa374ec3**.
Keep the fixed-geometry margins and the simultaneous
onsets of moments §1. In particular the common
product of the fixed volume factors there can
be bounded by $y^{1/1000}$ with $y=x_N$.
The input gauge averages are those of widths (1)
at all measured resolutions. We include also the
fixed graph of [the inclined observations §1](overlap_radial_limits_dec23.md),
with its specified subdivision and rounding.
Products refer to the original fundamental links.

## 1. A comparison on the original fine graph

Denote product probability Haar on the **fine**
links by $dH$. This will be used to evaluate
the comparison, with all the original paths,
endpoints and repeated links. Choose $k$ so that
$h=3^k$ is the first ternary width with
$ah\ge y^{-3}$. Thus $ah<3y^{-3}$ and $h>2h_*$
eventually. The fixed positive physical grids
of contacts are coarser. Include the empty
levels up to $k$ if necessary. Let $W$ denote
the polygon products and any observed subgraph
of the width-$h$ grid, including all the fixed
straight grid observations. One may use the
entire width-$h$ grid. Use the radius sums
and source order of [graphs §1](overlap_division_graphs_dec25.md)
including the renormalized currents and pairs
of the shrinking prescription at $t$. Let
$\nu_W$ be the image of these normalized joint
coefficients on $W$.

For each gauge label of widths (1) at width
less than $h$, replace its average by **its
own vacuum mean**. Let $\bar E$ denote the
exponential on these labels, and $E$ the
unchanged gauge exponential at widths at
least $h$. We claim
$$
 \boxed{\displaystyle
    \|\nu_W-\bar E\,W_*(\widehat Z\, E\,dH)\,F_N\|
           \le C\left(y^{-1/100}+L^{-(t-1)/40}\right).}             \tag{1}
$$
Use the sum of total variations with the
products of all source radii. The physical
functional $F_N$ is the original renormalized
microscopic current and pair experiment of
[matching (12)](overlap_division_matching_dec25.md),
blob **061511da4e56bdaf8803377ff2c4d9539ff4e5ce**.
In particular the formula uses the discrete
$\widehat Z$ of contacts §1 and its **actual**
birth matrix. Haar variables are not
introduced into the measured evolution.
The short-scale means in $\bar E$ need
not be Haar means.

Apply contacts (2) with the bounded gauge
exponential and [birth (2)](overlap_division_birth_dec25.md).
For the gauge averages below $h_*$ use
widths (2). For the other averages below $h$,
of individual width $u$, compare their first
and absolute second moments to their fine
Haar moments, first against the empty coordinate
and then against $|\rho_t|$. In each term of
the moments use only the fixed stencils on
the width-$u$ grid, hence boundedly many
distinct edges of length $u\ge h_*$. Fourier
(6) gives the Haar moment times the mass of
the respective measure up to $C y^{-20}$,
using the complete-line evaluation for the
second measure and the bounded total profile
weights. Use also the conjugate first moment.
In Haar the variance is at most $C_B(au)^4$:
each stencil has only boundedly many other
positions with a common edge. All other
centered products integrate to zero.
Consequently the integral of the absolute
deviation from the original vacuum mean
against $|\rho_t|$ costs at most
$C_B K_t'[(au)^2+y^{-9}]$ by Cauchy–Schwarz.
Use this with the uniform absolute bound
on both gauge exponentials and sum with
their total radii. The errors are invariant
under all site rotations. The rotation
mean of the absolute series of $\widehat Z$
is bounded at **each** background by $C_R$,
by forest (2) and boundedness of the other
blocks in contacts. Thus these replacements
cost at most $C_{B,R,R_g} y^{-5}$ also after the
operator bound of birth. In the resulting
integral we must compute
$$
           \bar E\, W_*(\widehat Z\,E\,d\sigma),                    \tag{2}
$$
where $d\sigma$ is the image on the fine
links of the retained observation applied
to $d\rho_t$. It is an invariant complex
measure at each source coefficient, with
mass $F_t$ in the sense of signed integral.
Its variation sum is bounded by $K_t'e^{C V_t}$.

## 2. The extra fixed vertices

Subdivide the polygon on each supporting line
at all collinear endpoints, identify repetitions
up to reversal and delete empty intervals.
Use the line ticks and terminal connectors of
[geometry §1](../november_majorana_transfer_20261201/wilson_radial_geometry_dec23.md),
blob **6dc049b49cee78b5b1e9a71b4d10fd00046204ea**.
Call the resulting finite set of rounded endpoints
$S$. A crossing of different supporting lines
does not require a new point. Fixed distinct
vertices have positive separation on the
chosen lift. Eventually each width-$h$ cell
contains at most one member of $S$.
For $v\in S$ retain the product $T_v$ along
the measured ternary descent between the
corner of this cell and $v$, identity at
the corner. Use the fundamental products,
taking signed adjoints when required in
the elementary coefficients.

Average the fine links by independent site
rotations off $\Lambda_k\cup S$, with
$\Lambda_k$ the grid vertices. These
rotations do not change $E,W$, the
additional four- and six-run comparison
connectors or any upper tree edges.
In each tree below $k$ there is the fixed
root and at most one additional fixed
vertex. The transformed lower tree-edge
variables have the following exact law.

* With no additional fixed vertex all are
  independent Haar, as in forest §1.
* With a fixed $v$ keep the product on
  its chain equal to $T_v$. Draw all edges
  but one of this chain independently from
  Haar, and determine that last edge by the
  product. All edges outside the chain are
  independent Haar and independent of these
  draws.

Indeed integrate the branches off the chain
in leaf order. On the chain eliminate each
of the internal rotations successively
starting at one end by invariance of Haar.
The last product telescopes with both ends
fixed. There is no required independence
of microscopic paths sharing actual bonds.
Hence the averaged $\widehat Z$, denoted here
by $H_{k,S}$, is a function of the full
grid and these $T_v$. This replacement is
exact in (2), also for arbitrary bounded
test functions of $W$. It is exact for $dH$
by the same argument. For an invariant
measure on the resulting products, multiplying
by $H_{k,S}$ in the image costs at most
$C_R$ in summed coefficient variation.
Indeed at any feasible array of products,
average independently at the remaining
vertices. Together with the previous
rotations this is the full rotation
average on the tree, and Jensen and
forest (2) apply. The extra comparison
factors have bounded norms independently
of the rotations. Use invariance of the
variation of each coefficient measure.
This argument will be applied to the
**difference** of two image measures.

## 3. The law of the grid, the polygon and the extra products

Let $D$ in this section denote the map
to all these products, including the $T_v$.
We prove
$$
                   \|D_*\sigma-F_t D_*H\|\le C y^{-10}.            \tag{3}
$$
The comparison concerns a polynomial number
of grid products, since $4(d/(ah))^4\le C y^{13}$
by the onsets. Care is needed with rounding.
A polygon endpoint and a grid vertex can be
one fine bond apart.

First replace by independent Haar every
polygon representative **except** the axial
ones lying on a grid line after rounding.
Here a grid line parallel to one axis has
its three transverse coordinates in the
width-$h$ grid. A representative on an
off-grid axial line has its exact straight
product by telescoping, and has a fixed
interior part avoiding all the other
representatives and polygon vertices.
Every $T_v$ lies within $C ah$ of a vertex.
Thus on this part the product has a straight
single-use segment of length at least $h_*$
with no common bond with the grid.
For a nonaxial representative choose
an interior interval as in geometry §1,
also avoiding the finitely many vertices.
On the parameter axis of the tick rule
there are at least $c/\eta$ whole tick
runs there, $\eta=1/\lceil a^{-1/4}\rceil$,
each of length at least $\eta/(2a)$.
Some transverse direction has a fixed
nonzero slope. Its rounded transverse
coordinates at those runs are all
distinct, since consecutive displacements
exceed two fine units. At most
$C(1+d/(ah))$ of those coordinates
are grid coordinates. This leaves a run
off a grid line, since $1/\eta$ dominates
every fixed power of $y$. It has no other
usage by the tick rule, even by connectors
at the ends. The choice can be made for all
these representatives at once. This reasoning
also works for a fixed geometry translated
on the torus with the common lift margins.

Use Fourier (3) on the chosen run retaining
all the other arguments and both sides of
its product. Multiplying Haar on either side
by the fixed remaining products still gives
Haar, so the **whole** representative can
be replaced. Under $H$ this step is exact.
After the replacements the remaining
measure uses just the marginal on the
other products. This marginal of $\sigma$
is invariant under all vertex rotations.

Next, any $v\in S$ off all grid lines occurs
as endpoint only of its own $T_v$ in the
remaining array. Other path interiors have
no transformation at $v$. Its independent
site rotation makes $T_v$ independent Haar
exactly, also for the comparison measure.
For $v$ on a grid line and away from a grid
vertex, only one coordinate in its cell is
nonzero. The descent is exactly the straight
subinterval on this line, by the digit sum
in that coordinate. Thus the remaining
products in (3) are all composed of
width-$h$ grid edges and their subdivisions.
Axial polygon products on these lines use
their rounded endpoints exactly. Split grid
edges at every such $v$ and retain the distinct
nonempty subintervals. The number of additional
splits is bounded by the size of $S$.

Replace each interval of length at least $h_*$
using Fourier (6), retaining all the short
ones. To justify the latter operation,
each cut edge has at most one interior
vertex from $S$ for sufficiently small
$a$, by the fixed separations, and
$h>2h_*$. Every remaining short interval
therefore joins that interior vertex to
one grid vertex. No interior vertex occurs
on two different grid edges. The short
edges form a forest even if some grid
vertices are shared. Their joint marginal
of the invariant measure is **exactly**
their independent Haar law times its total
mass, by averaging leaves. This is applied
after the long replacements, so at this
point all other random products are
independent Haar factors or fixed compositions.
A short interval is never individually
subjected to the long-interval estimate.

The changes by Fourier (3),(6) are in
variation before resolving the remaining
products. With exponent $30$ their sum is
at most $C(1+y^{13}) K_t'e^{C V_t} y^{-30}$.
Projection, products in fixed order and
reinsertion of the duplicate or reversed
variables are contractions for variation.
This proves (3). In particular accidental
alignments on a varying grid have been
treated using the actual bond geometry,
not an independence assumption for two
nearly collinear products.

## 4. Returning to the coefficients

Both measures in (3) have endpoint invariance
and are supported on feasible arrays. Apply
the last bound in §2 to the difference,
multiply by $E$ of pointwise norm at most
$e^{C_B R_g}$ and project to $W$. Use (2)
and undo the §2 average under $H$. This gives
the comparison in (1) with $F_t$. Its Haar
multiplier has variation at most a fixed
constant by the full rotation average.
Use matching (12) with the delay there,
as in graphs §3, to replace $F_t$ by $F_N$.
Including the two first errors proves (1).

The estimates concern the physical fine
coefficients and the specified shrinking
joint product. They do not replace a sharp
projection **inside** the measured current
by one inside the microscopic current.
Subdivide collinear products at their actual
rounded endpoints. Coincident physical
coordinates imply a shared edge only with a
common embedding and rounding there. At the
time link plane a horizontal polygon can
round to a different layer from the grid.
Even with fixed physical widths one must
then keep the two products distinct.
With cutoff-dependent widths (1) uses the
fine Haar comparison, without claiming that
changing input data have a limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
