# From local comparisons to a single integer

We prove the stability, bound and initial value in
[the theorem](statement.md). All constants below are
fixed before the mesh and discarded error tend to zero.

Choose a margin $\Delta>0$ such that
$(10/9)A<2\pi^2-2\Delta$. Use $c,\eta,\lambda,\delta$
as in [Shells](shells.md), increasing $c$ before the
other choices to cover the extra cells in the projection
estimates. A sufficiently small fixed $m>0$ will serve
as the light-energy threshold. Take it small enough for
all the gap estimates with action or mass up to $4m$,
and for the shell estimate with $\delta$ after allowing
a factor of two. All balls below are Euclidean. A
unit-sized patch has bounded measure mass by hypothesis.
The same holds with twice that bound for two systems in
units comparable within a factor of two.

## 1. A disjoint cover with room for a low-action shell

Here is an elementary covering fact for a measure
$\mu$ of bounded mass $M$ on each ball of radius one.
Call a point heavy at scale $u$ if
$\mu(B(x,10cu))>m$. There is a constant $C_0$ depending
only on the fixed parameters such that for sufficiently
small $u$ one can put the heavy set in disjoint balls
$B(z_i,R_i)$ with

$$
 \begin{gathered}
 u/\eta\le R_i\le C_0 u,\qquad
 B(z_i,10R_i)\text{ disjoint},\\
 \mu\big(B(z_i,6R_i)\setminus
           B(z_i,R_i/(2\lambda))\big)\le m .
 \end{gathered}\tag{10}
$$

The entire heavy set is in the inner balls of radii
$R_i/(4\lambda)$. We may include all points at distance
up to $u$ from that set there.

Choose a maximal $20cu$-separated subset of heavy
centers. A finite maximal subset exists by packing on
the compact torus, without requiring that the heavy
set be closed. Every group of centers in a ball of
radius $1/2$ has size at most $N=\lceil M/m\rceil+1$
since the balls of radius $10cu$ are disjoint.
Start with core balls of radius $C_1 u$ about these
centers, for $C_1>20c+2+1/\eta$. Each core of
radius $b$ will be given a reserve of radius $\Lambda b$.
Choose $\Lambda$ large enough that the reserve contains
more than $M/m$ disjoint closed annuli
$[R/(2\lambda),6R]$ with $R\ge 8\lambda b$ and
$10R<\Lambda b$. For instance use a geometric list
with ratio $20\lambda$.

Merge any two intersecting closed reserves by taking
a new core containing both entire reserves, centered
at one of the old centers, of radius at most
$3\Lambda(b_1+b_2)$. Associate all the original
centers with the new core. A core with $k$ centers
has radius at most $k C_1 u(3\Lambda)^k$ by induction.
For $u$ small enough even the reserves for $k\le2N$
fit in a ball of radius $1/4$. Thus no first merger
with more than $N$ centers is possible. Each merger
reduces their number of groups, and all final reserves
are disjoint. In each one choose a listed annulus
of mass at most $m$. This proves (10) including the
core inclusion. The constants may be large. They
are independent of the number of centers and the
side of the torus.

## 2. The first radius function

Apply §1 to $\mu_h$ and a fixed small scale $u$
to be finalized below. Use the constant radius $u$
outside the balls. In each ball interpolate smoothly
from $\eta R_i$ on $B(z_i,R_i/2)$ to $u$ outside
$B(z_i,3R_i/4)$ using one radial cutoff. The resulting
radius $s(x)$ has a uniform Lipschitz bound and fixed
positive minimum.

Outside the balls every point is light. On the
transition all the relevant paths and cells stay in
the light annulus of (10). For centers in the inner
half use [(2) of Projection](projection.md) at radius
$\eta R_i$. Of the square part, the inner core
$B(z_i,R_i/(2\lambda))$ costs at most
$C\sqrt A/(\eta\lambda)^2+o(1)$ by counting its cells.
The remaining part costs at most $C\sqrt m$, with
an immaterial enlargement at the inner boundary
to include whole cells. The discarded part throughout
costs $O(e/u^2)$. Increase $\lambda$ initially if
needed. These bounds give the uniform gap for all
sufficiently small $h,e$. Define

$$
 I=\left\langle c_2\big(P(T,x,s(x))\big),[\mathbb T^4]\right\rangle .
$$

This is an ordinary second Chern number. The projection
derivative estimate gives $|I|\le C_A D^4$. For the
initial-value claim the original cubical connection
of the admitted links has action at most $(10/9)A$
on every patch used, and at most $(10/9)m$ on buffered
light sets, up to enlarging them by the incident cells.
The margins $6R_i, R_i/(2\lambda)$ and $10cu$ allow
these enlargements. Its transports and the lattice
transports are uniformly close in local $L^1$ in the
lower-vertex frames by [Compactness §4](compactness.md).
By the fixed lower radius their projections are
isomorphic.

For this smooth connection, outside the balls one
can shrink every radius to recover the original bundle.
Inside each ball use [Shells §2](shells.md) with
the same boundary identification. These isomorphisms
glue, so the integer agrees with the cubical one.
The imported [index identification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/cubical_index_action.md)
uses subdivision and the smooth index theorem on the
original admitted field. For clarity, that note states its claim
on the older sides $32\cdot3^j$ with one spin sign.
Here is why the same proof works for the sides and
spin structure used here. The four extensions use only
the plaquette cap in each unit cell. Their adjoint
curvature bound $<1/50$ is independent of the number of
cells. Starting from **any** such side, trisect each
axis in turn. Parallel identification within a parent
edge puts its original signed shift on the wrapping
child. The other spins commute with this identification.
A copied transverse shift differs from the exact one by
the same rectangle of width at most two thirds of a
parent edge, because a contractible rectangle has spin
holonomy one. The perturbation $4/50$ is below the
copied-stencil gap $\sqrt{1-30/50}$. The rotation of
the three child slots to one old copy and two negative
trivial longitudinal shifts commutes with all copied
transverse shifts including their signs. Thus the
two discarded blocks still have zero sign trace and
the integer is unchanged. The isotropic subsequence
has sides $3^k$ times the starting side. Apply the
[smooth comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/smooth_index_bridge.md)
to this **one** smooth connection with the product
flat spin line. That line has Chern character one.
This gives the same factor four for the adjoint
index. See also [Bands §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_occupied_bands_dec24.md)
and [the four-spin rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md#L108-L111)
for divisibility at the physical ranks.

## 3. A common outer cover

Now take two systems as in the stability claim, with
possibly different data, gauges, units and first covers.
Use one common unit. Denote the two baseline radii
by $u_1,u_2$ in that unit and put $u_-=\min(u_1,u_2)$,
$u_+=\max(u_1,u_2)$. Their ratio is at most two.
Use §1 again with measure $\mu_1+\mu_2$, the enlarged
local bound and scale
$v=10(1+C_0)u_+$, where $C_0$ covers the first radii.
Each first ball has an original heavy center at its
center. That center is heavy for the sum at scale $v$.
Every first ball is therefore contained, with a margin,
in the inner core of a single outer ball. This time
take the baseline radius outside the outer balls to
be $u_-$ and use the same interpolation inside the
outer balls. Denote this common radius function by $s_*$.
Choose the original $u$ small enough for both applications
of §1, so that the tenfold outer balls and all patches
needed around them fit inside unit cubes. All radii
have a common positive lower bound in either system
of units.

The projection gap holds for both systems at $s_*$,
by the very same estimates. Indeed the annulus is light
for the sum, and each square part has its own local
bound $A$. **We never need $2A$ below the topological
threshold.** Condition (3) now identifies the two
projections at $s_*$ on the entire torus by polar
projection in one common measurable frame.

## 4. Returning from the outer cover

It remains to compare the first and outer radii for
each system separately. Fix one. Off the outer balls
both radii are constant. Here both projectors are
identified by varying the radius linearly between
$u_i$ and $u_-$. All intermediate balls are light.
This is the boundary identification to be extended.

Inside one outer ball, including its complete path
buffer, use the local smooth comparison of
[Compactness](compactness.md). We give the uniformity
argument since there may be arbitrarily many balls.
If an extension failed, choose one failing ball per
member of a sequence with vanishing errors and translate
its center to the origin. Pass to a subsequence of patches.
The outer radius and all radii of the enclosed first
balls are bounded below by positive constants and
above by fixed constants. Their number in one patch
is bounded by disjointness. Pass to limiting centers
and radii. The comparison connections have action
strictly below $2\pi^2-\Delta$ on the whole relevant
patch, with the small-action bounds needed on

* the outer annulus and each inner annulus of (9),
  by the extra space in (10), and
* all balls $B(x,cs)$ with center outside the first
  balls and $s\le u_i$ in the outer patch, using
  $\mu_i(B(x,10cu_i))\le m$ there.

For the second assertion, a failure again supplies
one converging sequence of centers. The smaller closed
balls are contained in a fixed open neighborhood whose
closure stays strictly inside the moving light test.
Weak convergence and the compact-set bound of the
comparison lemma give the estimate with slack.
The same argument applies to annuli. No uniform
test on an unbuffered boundary is required.

Thus in the smooth model the first projection is
identified with the smooth bundle by shrinking on
the light complement and using [Shells](shells.md)
on the first balls. The outer projection is identified
with that **same** bundle by Shells on the outer ball.
On the outer boundary the two shrinking identifications
agree, up to homotopy, with the linear radius change.
One may shrink first to the smaller baseline and then
follow a common shrinking path. This exhibits the
required extension for the two smooth-model projections.

The polar maps from the original projectors to the
smooth-model ones are uniformly defined on the outer
ball and along the boundary homotopy because all radii
are bounded away from zero. They pull back the extension.
Along the boundary they intertwine radius change up to
homotopy, by continuity on the whole cylinder. To match
a prescribed representative of the identification
exactly, use this homotopy in a boundary collar.
This contradicts the chosen failure. It also explains
why independent measurable gauges on different patches
cause no ambiguity.

Extend on all disjoint outer balls. There are finitely
many for any one torus. This identifies the first
bundle with the bundle at $s_*$ and proves stability.
No probability union bound on the patches and no
estimate of a sum of small nonintegral charge errors
is used.
