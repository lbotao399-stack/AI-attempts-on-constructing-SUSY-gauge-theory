# A relative gauge for the simple factors

## Work in the same twisted array

Use the [reduction to pinned actions](index.md) at physical background
one. At a fixed component connection and fixed allowed correction,
the independent links upstairs have product Haar. The spin matrix
is the direct sum of the permuted simple and toral arrays. The
orientation gives the product of the nonnegative Pfaffians, by
continuation from $m=1$. Work first with the product $K$ of the
simply connected simple groups. Use a bi-invariant metric invariant
under the finite pinned action, taking the block weights in a fixed
positive compact interval. The energy $E_p$ below is the sum of
squared corrected chords with these weights, so the Wilson loss is
$\alpha E_p$. Its square root is comparable to the product distance
from one. These constants are fixed before the estimates.

We need a reference array $V$ with the **same** pinned transports
$A$ and central face correction $C$, with corrected curvature distance
$\le C_K/N^2$ on side $N$. The construction is as follows. Use the
flat finite local system of the pinned automorphisms. On a fixed
good cover of the unit torus, represent the class of the actual
central cocycle by locally constant triple products. Concretely,
construct the associated $K/Z(K)$ bundle twisted by this local
system on the cell complex. Start with its prescribed automorphisms
on the one-skeleton. Relative to the split bundle, attach a clutching
loop on each two-cell representing the specified element of
$\pi_1(K/Z(K))=Z(K)$. Choose its sign so the lift discrepancy is
canceled by $C$. On a three-cell the obstruction is the signed sum
of transported loop classes, zero by $d_A C=1$. On a four-cell the
obstruction lies in $\pi_2(K/Z(K))=0$. These are the usual clutching
extensions, since a trivialization on a ball compares on its equator
by a map into the identity component. The second homotopy group
vanishes also for $K$ itself, for example by the homotopy sequence of
the maximal-torus fibration where the simple root two-spheres map
to the coroot basis. This uses simply connected factors **upstairs**.

Smooth the resulting bundle on the fixed torus and choose a smooth
connection by a partition of unity. In local frames its small-square
holonomies have distance $O(N^{-2})$ by the curvature bound.
Lift all fine edge transports arbitrarily to $K$. The discrepancy
between their products and the small-square lifts represents exactly
the clutching class by multiplying over the subdivided two-cells.
Changing edge lifts by a central cochain matches the particular
representative $C$. Frames align the flat $A$ as well. The constants
are uniform since the commuting components and finite-center classes
on the one-cell complex have only finitely many choices. This argument
works also when no flat lift exists. For any contractible patch use
the same parallel frame and central primitive for the actual and
reference links. There all ordinary face products are the prescribed
corrected ones.

For a site gauge $b$ compare $b(x)U_e A_e(b(y))^{-1}$ with $V_e$
on $e=(x,y)$. Its angle is the distance between $b(x)$ and

$$
 {\cal T}_e b(y)=V_e A_e(b(y))U_e^{-1}.
$$

This transport is an isometry, made of left and right translations
and a pinned automorphism. Simultaneous central changes cancel. The
following gluing uses only these isometries. On a cube boundary
trivialize first and use reference one. There is no global tree gauge
of the physical torus in the argument.

## Uniform small charts

We use the rectangular construction of
[box gauges](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_box_gauges_dec23.md)
and the geometry of
[cover gauges, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_cover_gauges_dec23.md).
Here are the estimates and the group checks. On an $n$ dimensional
rectangle, $n=3,4$, with lengths comparable to $l$, write
$q=2n/(n-2)$, $h=l^{(4-n)/2}$ and $F_0^2$ for internal energy.
For $hF_0\le\epsilon$ a gauge exists with angles $X$ satisfying

$$
 d^*X=0,\qquad \|X\|_q\le C F_0.
$$

In fact free-end path Laplacians as in [planes.md](planes.md)
give the squared difference bound by $\|dX\|_2^2+\|d^*X\|_2^2$
and a Poincaré bound with factor $Cl$ from the zero exterior end
in the edge direction. Reflection, a cutoff of slope $C/l$ and
multilinear interpolation on unit cubes give the discrete Sobolev
bound of the $q$ norm by the two difference norms. For mean-zero
sites the bound is $C\|d\phi\|_2$ by successive coordinate averages.
In three dimensions oscillation is at most $Cl^{1/2}\|d\phi\|_6$
by integration to the cube average with kernel $C|x-y|^{-2}$.
These inequalities act componentwise in a fixed real Lie basis.

In the small chart the four exponentials give
$\|dX\|_2\le C(F_0+h\|X\|_q^2)$. Infinitesimal site changes give
$-d\phi$ plus a pointwise error $C|X_e|(|\phi_x|+|\phi_y|)$.
Its divergence paired with $\phi$ costs
$Ch\|X\|_q\|d\phi\|_2^2$ by Hölder. Invert on mean-zero generators
and solve $d^*X(t)=(1-t)d^*X(0)$. From $\|X(0)\|_q\le B F_0$ the
co-closed bound on $X(t)-(1-t)X(0)$ gives

$$
 \|X(t)\|_q\le B F_0+C(2F_0+h\|X(t)\|_q^2+h B^2 F_0^2).
$$

For fixed $B$ small $hF_0$ excludes the first crossing of
$2(B+2C)F_0$ and permits continuation on the compact gauge orbit.
At the end absorb the quadratic error, obtaining $2C F_0$.
Initialize by adding the last layer in a longest direction, making
normal links identity. The new tangential links differ from the
preceding ones by single faces. This supplies fixed $B$ from the
smaller rectangle, uniformly in the number of layers. Take $l$
the minimum length, preserve aspect bound two and start on unit
cubes by finite tree filling. At zero use flat transport. No
special matrix parametrization is required.

Use maximum balls $B(x,l)$ and the scale

$$
 l(x)=\max\big(1,\sup\{0<s\le L:
                s^{4-n} E(B(x,K_0s))\le\epsilon^2\}\big).
$$

Here $K_0$ is a sufficiently large fixed constant, $L=c_0 r$ on
a radius $r$ cube boundary and $L=R\ll N$ on the torus, and
$E$ uses tangential or full faces respectively. Subtracting one
active facet coordinate from the others and deleting it flattens
a corner. Append zero and subtract the minimum in the active
coordinates to invert. The two integer maps have distance constants
two. Join adjacent images by bounded ridge paths. A bounded loop
fills at bounded cost by clamping each coordinate to a common
value, choosing zero if it ever vanishes. A boundary zero persists
through the sweep. These comparisons have bounded multiplicity.
Thus enlarged parameter boxes give the same estimates on a ball
of radius $100l$ within the larger energy ball. The three-dimensional
relative gauges on overlaps have oscillation $C\epsilon$ by the
site estimate on their increments. With energy $E_\partial$ on
a boundary at fixed fraction of $r$ this improves to
$C\sqrt{rE_\partial}$.

Ball inclusion makes $l$ $1/K_0$ Lipschitz. Take maximal disjoint
balls of radii $l_j/10$ at centers $x_j$ with $l_j=l(x_j)$.
The half-radius balls cover, nearby scales are comparable and
each enlarged ball of radius $20l_j$ has bounded overlap by packing.
Take local gauges on the larger balls, using the slack in $K_0$
at a supremum. At unit torus scales allow the full diameter.
For $l_j<L/2$ the energy on $B(x_j,2K_0 l_j)$ exceeds
$\epsilon^2(2l_j)^{n-4}$. Dyadic packing gives at most
$C(1+r E_\partial)$ boundary charts. On torus tiles of sides
$R$ to $2R$ at most
$C(1+(1+\log R)\sum_{\substack{Q'\\\mathrm{near}\ Q}}E_{Q'})$
charts meet a tile or its incident edges. Here energy is assigned by
face start and the neighborhood is a fixed number of tile layers.
For the reference on the torus the same chart bound applies since
$l_j^4/N^4$ is small. Use a relative gauge from the two local gauges.


## Interpolate with a random threshold

For $u\in K$ use the logarithm in the invariant open set
$|\varrho(X)|<2\pi$ for all real root angles $\varrho$ on a Cartan.
Conjugate to the closed fundamental alcove. The cut consists of the
top walls and their conjugates. Indeed the affine Weyl group with
translation lattice $2\pi$ times the coroot lattice has one
representative in the alcove. Away from the top walls stabilizers
come from ordinary zero-root reflections, and the centralizer fixes
the logarithm. This proves uniqueness including on ordinary walls.
Put $q(u)=\min(1,\min_\varrho(2\pi-|\varrho(X)|))$, zero on the
cut, taking the minimum over factors. Uniformly,

$$
 \|\mathrm d\log(u)\|\le C/q(u),\qquad
 \operatorname{Lip}(q)\le C,\qquad
 \operatorname{Haar}\{q<t\}\le C t^3\quad(0<t<1).
$$

The root-plane differential of the exponential has singular value
$2|\sin(\varrho/2)|/|\varrho|$, with Cartan differential one.
The conjugacy quotient distance is the flat alcove distance by
lifting a shortest normal geodesic to the torus and folding by
the affine group. The Weyl density has a factor
$4\sin^2(\varrho/2)$ for the near-top root. All other factors
are bounded, and the strip has width $O(t)$. This gives the third
power also for rank one.

For $b,c\in K$ interpolate with $s\in[0,1]$ and an independent
$\theta$ uniform on $[1/3,2/3]$. For $u=b^{-1}c$ use

$$
 b\exp\left(\chi((s-\theta)/q(u))\log u\right)
$$

with $\chi$ smooth, zero up to $-1/4$, one from $1/4$ on.
Return the exact endpoint outside the transition including on the
cut, choosing either one at the tie $q=0,s=\theta$. This commutes
with every isometry $\mathcal T_e$ above. With
$D=\max(q(u),|s-\theta|)$, variation between two triples at distance
$\delta$ is bounded by $C\min(1,\delta/D)$ when $D>0$. For
$\delta\ge cD$ use the diameter. Otherwise if the transition is
entered then $q\ge c'D$ on the relevant part, and differentiation
gives the bound. For conditionally Haar $c$ and deterministic
conditional distance bound $\delta$, dyadic summation gives

$$
 {\mathbb P}(D<t\mid b)\le Ct^4,\qquad
 \mathbb E\min(1,\delta/D)^4\le C\delta^4(1+\log^+(1/\delta)).
$$

The independent threshold supplies the fourth power.

On chart $j$ let $g_j,h_j$ be the local actual and reference gauges
in parallel frames with a common central primitive. Use
$c_j(x)=h_j(x)^{-1}Z_j g_j(x)$ with $Z_j$ independent Haar and
independent thresholds $\theta_j$. This is Haar at each site. The
relative increment across an edge is bounded, for every $Z_j$, by
the sum of the two local angles, by conjugating both links to their
local frames. Undo the local parallel frames on the site variable.
Choose $s_j$ equal to one inside the half ball, zero outside the
ball and with slope $C/l_j$. Process the charts in fixed order,
interpolating from the previous result to $c_j$. Every point has
a full reset. Neighboring sites at sufficiently large scales have
a common reset since $s>11/12$ already returns the new endpoint.
At bounded scales the diameter suffices. Only a bounded number $M$
of subsequent steps affect this pair.

Let $h_e=l_j^{-1}$ plus all contributing local angles at the
edge, with a comparable assigned scale $l_j$. Condition on earlier
choices. The input distance is bounded by the previous output
distance plus $C h_e$. Enlarging this bound by $h_e\ge1/R$ in
dimension four makes the logarithm uniform. Iteration gives

$$
 \mathbb E\,\operatorname{dist}(b(x),\mathcal T_e b(y))^4
 \le C h_e^4(1+\log R)^M.
$$

The fourth powers of $h_e$ sum to a constant per chart. Markov
on each tile and finite dependence give a simultaneous gauge with

$$
 \sum_{\substack{e\\\mathrm{start\ in}\ Q}}
     \operatorname{dist}(b(x),\mathcal T_e b(y))^4
 \le C(1+\log R)^{M+1}
        (1+\sum_{\substack{Q'\\\mathrm{near}\ Q}}E_{Q'}).
$$

For the finite avoidance step, let each event share variables with
at most $D_0$ others. Probabilities at most $u(1-u)^{D_0}$ suffice.
Induct on the length of a list of avoided events. Drop neighbors
from the numerator by independence from nonneighbors. The cost
of restoring the at most $D_0$ neighbors in the denominator is
bounded by $(1-u)^{-D_0}$ by induction. The conditional bound
$u<1$ permits simultaneous avoidance. Here each tile uses only
choices within $O(R)$.

## Boundary control

In dimension three we need a uniform lower bound on the relevant
$D$ to control sixth norms. In a common chart, by right translation,
each candidate is a Haar constant times a transition function of
oscillation at most $C\epsilon$ on the ball. Freeze the transitions
at its center. The enlarged domains of every contributing chart
contain the ball by comparability and the slack in the local bounds.

Follow the output only after a reset. To avoid dependence on the
reset position, test every suffix of the overlapping list, starting
with its first candidate independently of cutoff. There are boundedly
many suffixes, allowing charts with zero cutoff. For the $j$th
transition within a suffix choose a threshold $t_j>0$. On previous
success over the ball, the frozen output varies by at most
$C(t_1,\ldots,t_{j-1})/l$ per unit distance, using the two-triple
bound with fixed random inputs. At a net of mesh
$c(t_1,\ldots,t_{j-1})t_j l$ use the fourth-power estimate on $D$
conditionally on earlier inputs. There are at most
$C(t_1,\ldots,t_{j-1})t_j^{-3}$ points, so any value below $2t_j$
costs probability at most $C(t_1,\ldots,t_{j-1})t_j$. For mesh
below one use all sites. This controls the infimum by $t_j$.
Choose the $t_j$ successively small for finite avoidance on all
chart balls, then $\epsilon$ small so the actual transition errors
preserve half of each bound by finite iteration. Packing bounds
the number of variables and neighbors independently of the scales.

Consequently actual output increments are bounded by $C h_e$
on the boundary. For sufficiently large minimum scale the sixth
powers on each chart sum to at most $C l_j^{-3}$ by the local
estimate and the cutoff slopes. When $r E_\partial$ is sufficiently
small use instead a mesh of fixed combinatorics and size $c_0r$ on
the facets. Take transitions at vertices, reversing by inversion.
Their product on a mesh square is within $C\sqrt{r E_\partial}$
of one by comparison at a common point. Kill a spanning tree of
transitions by constant gauge changes. Every remaining loop fills
by a bounded number of squares on the fixed mesh of the three-sphere.
Thus active gauges differ by $C\sqrt{rE_\partial}$. Interpolate by
the same cutoffs with no random multipliers. The logarithm is smooth
there, and the weight derivative costs $C\sqrt{rE_\partial}/r$ per
edge because it multiplies the logarithm of a relative gauge.
Summation over $O(r^3)$ edges gives the improved global sixth norm
$C\sqrt{E_\partial}$.


## A list at each marked face

For fixed $\tau>0$ and small $s_0$ with uniformly positive collars
on $E_p\le 2s_0$, there is a list of masks $M'$ of positive bonds
touching a given face $f$, at most $e^{C_\tau k}$ of size $k$.
On $E_f\ge\tau$ one of them admits a replacement $Y$ equal off
$M'$ with

$$
 E_{M'}(U)\ge c_\tau k,\qquad
 E_{M'}(Y)\le E_{M'}(U)/2,\qquad E_p(Y)\le s_0
       \quad(p\in I(M')) .
$$

Here $I(M')$ consists of all incident faces and the subscript on energy
sums over this set. We detail the changes to
[shell filling](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_shell_filling_dec23.md)
and [energy replacement](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_energy_replacement_dec23.md).

First, in a contractible cube with small boundary energy, work in
the prescribed untwisted chart. For depth $d_x=r-|x|_\infty\le r/2$
project by nearest rounding of $r x/|x|_\infty$ to $\pi(x)$ on
the boundary. At each depth there are boundedly many preimages
per site by dilation. Adjacent images admit bounded boundary paths
with square fillings of bounded size by the clamping argument,
also with bounded multiplicity at each depth. Use the boundary
edge itself at depth zero. For their products $P_{xy}$ use
$\exp((t_x+t_y)\log P_{xy}/2)$, with
$t_x=(1-d_x/l(\pi(x)))_+$, identity farther inside.
Undo any extension of the boundary gauge. Minimum scale is at
least $\min(c_0r,\epsilon^2/E_\partial)$, so the links entering
the logs are small. In the improved boundary case use constant
scale $c_0r$.

At scale $l$ the weights oscillate by $C/l$ around a face.
Subtract one common weight times the unscaled product deviation
in the exponential expansion. The new face energy is bounded by

$$
 C\left(\sum_{\substack{p\\\mathrm{filling}}}E_p+
        \sum_{\substack{e\\\mathrm{paths}}}
             (l^{-2}|X_e|^2+|X_e|^4)\right).
$$

The minimum scale and boundary smallness enforce the cap. For the
improved bound the squared and fourth sums are at most
$Cr^2 E_\partial$ and $Cr E_\partial^2$ by Hölder. Otherwise each
chart supplies sums $C l_j$ and $C/l_j$ repeated on at most
$Cl_j$ layers. There are $C(1+r E_\partial)$ charts and in this
case $r E_\partial$ is bounded below. The total cost in both cases
is at most $C_* r E_\partial$.

Fix a large dyadic $R$ and
$0<\eta<\min(1/2,\tfrac12\log_2(1+1/(4C_*)))$. For centered cube
energy $E(R)\le9^4R^\eta$ choose on each dyadic band
$\sqrt R\le u\le R/2$ an integer $u<r\le2u$ with
$E_\partial(r)\le(E(2u)-E(u))/u$ by disjointness. These energies
are small. Failure of a half-cost replacement at every band
would give growth factor at least $1+1/(4C_*)$ per doubling
from $E(u)\ge\tau$, impossible for sufficiently large $R$.
List all sets of nonboundary links in these cubes, each of
size at most $C R^4$. The faces of the inner cube touch the mask.

For the remaining case call a tile of energy at least $R^\eta$
a seed. If none lies within four layers, the cube argument applies.
Put $T_0=1+\log R$, $p=M+1$ from the fourth-moment estimate and
$P=\lceil T_0^{p+3}\rceil$. Join seeds at tile distance at most
$4P$, starting with a seed within four layers. If there are $H$
seeds in its component, write $W_s$ for the energy of its $s$-layer
enlargement $\mathcal B_s$. Then

$$
 H R^\eta\le W_s\le C H(2s+1)^4R^4 .
$$

Fix $J$ larger than ten times the gauge neighborhood plus 300.
For each fixed $\nu>0$ some $10\le s\le P-J$ has
$W_{s+J}-W_s\le\nu T_0^{-p}W_s$. Otherwise steps of size $J$
give log growth at least $c_{\nu,J}T_0^3$, contradicting the
displayed upper bound. No seeds from another component are
in $\mathcal B_P$.

In the relative gauge flag angles larger than fixed $\zeta$
so small that four such upper bounds plus the reference curvature
enforce the cap on unflagged faces. Near the middle of the band
there are at most $C_\zeta T_0^p(1+R^\eta)$ flags per tile by
the fourth-moment estimate. Use initial bond multiplier the distance
from its start to $\mathcal B_{s+\lfloor J/2\rfloor}$ in fine units
divided by $R$, capped at one. Join flags at start distance at most
four. A component meeting the transition or two neighboring tile
layers has diameter below $R/10$. A simple path exiting a ball of
radius $R/30$ would use at least $R/120$ flags in boundedly many
tiles, impossible by the count. On each flag component and every
edge sharing a face with one of its flags, reset all multipliers to
zero if the minimum flag multiplier is below $1/2$, and one
otherwise. Shared assignments join the corresponding components.
The remaining nonconstant region stays within ten layers of the
middle of the band.

Let $M'$ be the bonds with final $t_e<1$. In the chosen gauge
use $V_e$ at zero, $U_e$ at one and
$\exp(t_e\log(U_e V_e^{-1}))V_e$ between. Undo the gauge.
A changed flagged face now has just the reference curvature.
For other faces move all $V$ factors to the end of the word by
isometries. The four-exponential estimate above applies with the
additional $C/N^4$ per face from the reference. Before resets the
oscillation is at most $2/R$, hence the squared-angle term costs
$C(|X_e|^4+R^{-4})$. Charge each altered reset in the transition
to the incident flag by $\zeta^{-4}|X_e|^4$, at bounded multiplicity.
Summing in the band gives

$$
 E_{M'}(Y)\le C_\zeta T_0^p
   (W_{s+J}-W_s+H(2P+1)^4)+C H(2P+1)^4 R^4/N^4
 \le W_s/2 .
$$

Choose $\nu$ small, then $R$ sufficiently large and $N$ sufficiently
large for it. All faces assigned inside $\mathcal B_s$ touch the
mask, including $f$. This works if the band is empty on a filled
torus. The mask size lies between $H$ and $C H(2P+1)^4R^4$.
Enumerate connected seed sets by depth-first walks of length at most
$2H$ with at most $(8P+1)^4$ choices per step. List the subsets of
bonds based within $\mathcal B_P$ of size at least $H$. At fixed
$R$ the count after summing $H\le k$ is at most $e^{C_\tau k}$.
The list, unlike the auxiliary gauges, is field independent.


## Returning to the same sea

For each block put $b(v)=1-\|1-L(v)\|_{\rm HS}^2/r^2$ here for
the **argument** of the exponential bump and
$D(u)=\max_v\min(b(v),b(u^{-1}v))$. For positive weight,

$$
 c D(u)^{\dim\mathrm{block}}e^{-4/D(u)}
       \le w(u)\le e^{-1/D(u)},\qquad
 |\partial_1\cdots\partial_j\log w|\le C_j(1+D^{-2j}).
$$

The lower estimate integrates over a ball of radius $cD$ at a
maximizer, since both arguments are Lipschitz. In a derivative split
at $b(u^{-1}v)=D/16$. Above it use the chain-rule cost $C_j D^{-2j}$,
below it bound $b^{-2j}e^{-1/b}$ by $C_j e^{-1/(2b)}$ and divide
by the lower bound. Flat extension handles the boundary. The same
log bound follows by the product formula for ordered derivatives.
Use the minimum over blocks for a combined margin.

For the replacement above, fixed small product balls about the new
bonds cost at most $C_\tau k$ in negative log Haar and retain
$E_{M'}(Z)\le5E_{M'}(U)/8$, $E_p(Z)\le2s_0$ there. This follows
from $|I(M')|\le6k$, the linear energy lower bound and Lipschitz
chords. For two admitted endpoints the sign resolvent bound in
[paths.md](paths.md) gives trace norm difference $Ck$ and the
affine determinant comparison costs $Ck/m$ in the log. For
$m\ge\alpha^{-1/8}$ this is $o(\alpha k)$. With $J_{M'}$ the
integral over these bonds of the true Pfaffian times incident
peak-divided face factors, the original integrand of $J_{M'}$ at
$U$, multiplied by $\exp(c/D)$ on any chosen incident faces, is
at most

$$
 J_{M'}\exp(-3\alpha E_{M'}(U)/8+C_\tau k+C k/m)
       \le J_{M'}e^{-\gamma_0\alpha k}
$$

for sufficiently small fixed $c>0$. Bound the marked collar by the
upper bump estimate and the comparison collars by positivity.
All exterior factors remain unchanged. Sum over the predetermined
masks for a chosen marked face. Integrating the old bonds costs at
most one, and $J_{M'}$ restores the original law with the remaining
exterior marks. Induction on any finite set $F'$ of distinct faces
therefore gives

$$
 \mathbb E_m\prod_{p\in F'}
 \left(\mathbf1_{\{E_p\ge\tau\}}e^{c/D_p}\right)
 \le e^{-\gamma\alpha |F'|}.
$$

Indeed $\sum_{\substack{k\ge1\\\mathrm{sizes}}}
 e^{C_\tau k-\gamma_0\alpha k+6\gamma\alpha k}<1$ for
$6\gamma<\gamma_0/2$ eventually. There is no choice of a measurable
gauge inside the integral. The comparison was within each fixed
twisted simple product. It also applies to the pure law with the
Pfaffian cost deleted. All finite products of fixed-order log collar
derivatives have bounded moments of every fixed finite order, by
splitting at a sufficiently small fixed chord and paying any finite
inverse power with the exponential margin. No denominator for an
empty sector was used.

