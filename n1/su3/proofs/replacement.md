# Large plaquette sets and derivatives of the SU(3) collar

OpenAI Codex, 2027-01-01. A supplier for the physical curvature
and force tests. The baseline sequence is
[box gauges](../../research/overlap_adjoint_20261205/overlap_box_gauges_dec23.md),
[cover gauges](../../research/overlap_adjoint_20261205/overlap_cover_gauges_dec23.md),
[shell filling](../../research/overlap_adjoint_20261205/overlap_shell_filling_dec23.md),
[energy replacement](../../research/overlap_adjoint_20261205/overlap_energy_replacement_dec23.md)
and [exponential margin](../../research/overlap_adjoint_20261205/overlap_exponential_collar_dec23.md).
The gluing argument below uses random complex two-frames. The
collar estimate uses the maximin of two bump arguments and requires
no radial reduction of the convolution.

## 1. Result and parameters

Take the physical probability in [finite](finite.md) on equal
even sides, all sufficiently large, with $g^2=6/\beta$ and
$\beta^{-1/8}\le m\le1$. In fact $m^{-1}=o(\beta)$ suffices in
§§1–5. Write $E_p=s(U_p)=\|1-U_p\|_{\rm HS}^2$ and
\[
 b(v)=1-240^2s(v),\qquad
 D(U)=\max_{v\in SU(3)}\min(b(v),b(U^{-1}v)).
\]
Here $D$ denotes a margin only in this note. For every fixed
$\tau>0$ there are $c,\gamma>0$ such that for *every* set $F$
of distinct positive faces, at large enough $\beta$,
\[
 \mathbb E_m\prod_{p\in F}
     \left[\mathbf1_{E_p\ge\tau}\exp(c/D(U_p))\right]
                   \le e^{-\gamma\beta |F|}.                       \tag{1}
\]
Use the expression on positive density only. All fixed-order
ordered link derivatives of the negative log collar have bounded
moments of every finite order, and their moments on any specified
rough-face event are exponentially small. This includes several
different Lie directions at a repeated link.

## 2. Local gauges

Use the bi-invariant metric from the HS norm. Its distance is
uniformly comparable to the fundamental chord by the inverse
function theorem at identity and compactness away from there.
All Lie algebra estimates below use eight real components. For an
$n$-box, $n=3,4$, of sides comparable to $l$, put
$q=2n/(n-2)$, $h=l^{(4-n)/2}$ and $F_0^2=\sum E_p$ internal.
There are uniform constants such that
\[
 hF_0\le\epsilon\quad\Longrightarrow\quad
 \exists\,g_x,\quad A_{xy}=\log(g_x U_{xy}g_y^{-1}),\
 d^*A=0,\quad \|A\|_q\le C F_0 .                                  \tag{2}
\]
All logarithms in (2) lie in a fixed small chart. We give the
details of the transfer from the baseline box lemma.

With free boundaries the interval edge Laplacian has zero exterior
end values. Tensor multiplication as in tiles §4 makes the one-form
Laplacian diagonal in directions, bounding squared coordinate
differences by $\|dA\|_2^2+\|d^*A\|_2^2$. The interval bound from
a zero end gives $\|A\|_2$ at most $Cl$ times the square root of
this sum. For mean-zero site functions use successive coordinate
averages. Reflecting each array across the ends, cutting it off
at distance $l$ with slope $C/l$, and interpolating multilinearly
on unit cubes gives
$\|A\|_q\le C(\|dA\|_2+\|d^*A\|_2)$ and
$\|\phi\|_q\le C\|d\phi\|_2$ at mean zero by the Euclidean Sobolev
inequality. Indeed nodal and interpolated norms are equivalent on
a unit cube and the gradient integral is bounded by edge squares.
For three-dimensional site arrays one also has oscillation at
most $C l^{1/2}\|d\phi\|_6$ by integrating gradients on segments
to the cube average, with kernel $C|x-y|^{-2}$ of $L^{6/5}$
norm $C l^{1/2}$.

In a small chart the four exponentials give
$\|dA\|_2\le C(F_0+\|A\|_4^2)\le C(F_0+h\|A\|_q^2)$.
Vary the gauge by left multiplication by $e^{t\phi_x}$.
The derivative of $A$ is $-d\phi$ plus an error at most
$C|A_{xy}|(|\phi_x|+|\phi_y|)$. Its divergence paired with
$\phi$ has error bounded by
$C\|A\|_n\|d\phi\|_2\|\phi\|_q\le C h\|A\|_q\|d\phi\|_2^2$.
Thus the differential on mean-zero generators is invertible to
mean-zero values of dimension $8(\#\text{vertices}-1)$ when
$h\|A\|_q$ is small. Starting with $\|A(0)\|_q\le K F_0$, solve
$d^*A(t)=(1-t)d^*A(0)$ by this inverse differential. Applying the
co-closed bound to $A(t)-(1-t)A(0)$ gives
\[
 \|A(t)\|_q\le K F_0+C_0(2F_0+h\|A(t)\|_q^2+h K^2 F_0^2).
\]
For small $hF_0$ this excludes a first crossing of
$2(K+2C_0)F_0$ for $F_0>0$. Compactness and the differential
bound continue the solution to one, where direct absorption
gives $\|A(1)\|_q\le2C_0 F_0$ independently of $K$. At zero
curvature use flat transport. Initialize by deleting the last
layer in a longest direction, applying (2) inductively to the
smaller box, then making the new normal links one. Each new
tangential link differs from its counterpart below by one face
chord. The triangle inequality gives a fixed $K=4C_0+C$,
enlarged to cover the unit cube by tree filling. The minimum side
and energy did not increase under deletion and an aspect bound
of at least two is preserved. This proves (2).

## 3. Gluing by two orthonormal complex rows

On a cube boundary of radius $r$ in four dimensions take $n=3$,
and on a four-torus take $n=4$. Write $B(x,l)$ for the ambient
maximum-distance vertex ball in the space being covered, with
cyclic coordinates for the torus. Use tangential faces on the
boundary and all faces on the torus to define $E(B)$ by inclusion.
We spell out the common covering argument to identify exactly
where the group enters.

For $1\le l\le c_0r$ or $c_0 N$ respectively, a bound
$l^{4-n}E(B(x,K_0l))\le\epsilon^2$ gives a frame on $B(x,100l)$
with angles in $\ell^q$ bounded by $C\sqrt{E(B(x,K_0l))}$,
for fixed large $K_0$ followed by small $c_0,\epsilon$.
On the torus apply (2) on a lifted box. On the boundary take
the nearby facets within $1000l$, written as coordinate zero
with interior positive. Choose one active coordinate, subtract
it from the other active coordinates and drop it. To invert,
append zero and subtract the minimum among active coordinates
from them all. Inactive coordinates are unchanged. These two
integer maps have Lipschitz constant at most two. Use a parameter
box of radius $\lceil250l\rceil$ and join images of adjacent
vertices by bounded paths on the incident facets through their
common ridge. A bounded loop so obtained fills with a bounded
number of boundary faces. Clamp one coordinate at a time to a
common value in its range, choosing zero whenever the coordinate
ever vanishes on the loop. A witnessing zero persists, and
transverse edges sweep boundary faces. This reasoning applies
also to a physical edge compared with a bounded parameter path
between its images. The multiplicities are bounded by the two
Lipschitz constants and the fixed path lengths. Apply (2) to
the ordered products in the parameter box and use the latter
edge comparison. This proves the stated local bound. At comparable
scales in dimension three the matrix-valued transition functions
on common interior balls have oscillation $C\epsilon$ by the
site estimate of §2 applied on the same parameter boxes,
since their edge increments are bounded by the two gauged angles.

Take $K>4K_0$ sufficiently large for the following packing and
\[
 l(x)=\max\left(1,\sup\{0<s\le L:
                    s^{4-n}E(B(x,Ks))\le\epsilon^2\}\right),
\]
with $L=c_0r$ on the boundary and $L=R\ll N$ on the torus.
This scale is $1/K$-Lipschitz by ball inclusion. Choose maximal
disjoint $B(x_j,l_j/10)$, $l_j=l(x_j)$. The half-radius balls
cover, since intersecting candidate balls have comparable scales.
All centres within $20l_j$ have comparable scales and bounded
number by packing using $|B(x,l)|\asymp l^n$. Normalize the
weights $(1-d(x,x_j)/l_j)_+$ by their sum. The resulting
$\rho_j$ have differences $O(1/l_j)$ on incident links.
Take the local frames $g_j$ above when $l_j>1$, using feasible
scales approaching $l_j$ with the slack in $K$. On torus
unit charts arbitrary frames have bounded angle. At scales
$l_j<L/2$ the energy of $B(x_j,2K l_j)$ exceeds
$\epsilon^2(2l_j)^{n-4}$. Summation in dyadic scale bands of
bounded overlap gives at most $C(1+r E_\partial)$ charts on
the boundary, $E_\partial$ its total face energy. On torus tiles
of sides $[R,2R]$ at most
$C(1+(1+\log R)\sum_{Q'\sim Q} E_{Q'})$ charts meet a tile
or its one-edge neighbours. Here faces are assigned by positive
start and $\sim$ means within a fixed number $D_0$ of tile
steps. The top scale count is bounded by packing.

Choose independent $2\times3$ complex matrices $V_j$ uniform in
the real twelve-dimensional HS unit ball. Use
\[
 Z(x)=\sum_j\rho_j(x)V_j g_j(x).
\]
For a full-row-rank matrix $Z$ set $P=(ZZ^*)^{-1/2}Z$ and append
the **conjugate** vector cross product of its two rows. Call the
result $J(Z)$. It is unitary with determinant one by the minor
identity for orthonormal rows. The last row is the unique unit
completion of determinant one, so $J(ZU)=J(Z)U$ for $U\in SU(3)$.
For full rank $Z,Z'$ one has
\[
 \|J(Z)-J(Z')\|\le C\min(1,\|Z-Z'\|/\sigma_{\min}(Z)).              \tag{3}
\]
For perturbation below half the least singular value differentiate
the polar map as in tiles §5 using adjoints and transpose the
rectangular setup. Differentiate the quadratic completion as well.
Otherwise use the diameter. At every vertex $Z$ has bounded density
in the fixed ball by conditioning on all but one coefficient of
weight bounded below. In that ball the set of least singular value
below $t$ has volume at most $C t^4$. A row must be within
$\sqrt2 t$ of the complex span of the other, leaving at least two
complex transverse dimensions. Slice by the other row and use
the union bound. This codimension, rather than the real dimension
eight of the group, controls gluing.

On the boundary assume the minimum scale large, as ensured in §4.
On $B(x_j,2l_j)$ compare $Z(x)g_j(x)^{-1}$ with the expression
replacing all relative frames by their values at $x_j$. The error
is at most $C\epsilon$ by the transition oscillation. The replacement
has Lipschitz constant $C/l_j$ and the same density bound. A net
of mesh $c t l_j$ needs at most $C t^{-3}$ points, using all
vertices when the mesh is below one. The least singular value
is 1-Lipschitz. Thus the event that its infimum for the replacement
is below $2t$ has probability at most $Ct$. Its independent variables
overlap those of at most a fixed number $D_0'$ of other such events.
A finite family with this dependence has positive probability of
simultaneous avoidance when each probability is at most
$u(1-u)^{D_0'}$ for some $0<u<1$. Indeed induct on the length
of an avoidance conditioning list. Drop neighbours in the numerator
by independence from nonneighbours, and their conditional avoidance
in the denominator costs at least $(1-u)^{D_0'}$ by induction.
Choose $t$ small, then $\epsilon$ sufficiently small. One choice
therefore has $\sigma_{\min}(Z)\ge t$ everywhere. In the gauge
$J(Z)$, estimate $Z(x)U_{xy}-Z(y)$ by $C/l_j$ plus the sum
of the overlapping angle bounds. Equation (3) yields
\[
 \sum_{e:\operatorname{start}(e)\in B(x_j,l_j)}
                          |A_e|^6\le C l_j^{-3}.                   \tag{4}
\]
Hereafter $|A_e|$ denotes the gauged distance to identity.

If $rE_\partial$ is less than a small constant we also need
$\|A\|_6\le C\sqrt{E_\partial}$ globally. Use a regular boundary
mesh of scale $c_0 r$, $c_0$ a small reciprocal power of two,
rounding the equally spaced vertices consistently on every facet.
It has fixed combinatorics. Take transitions at one endpoint of
each directed edge, with the reverse inverse. Around each mesh
square their product is $O(\sqrt{rE_\partial})$ from identity
by comparing at a single point. Make the mesh tree transitions
identity by left constants. Every remaining edge loop fills by
a fixed number of mesh squares since the cube boundary is a
three-sphere with simply connected two-skeleton. Neighbouring
adjusted gauges therefore differ by $O(\sqrt{rE_\partial})$ on
all active overlaps, using the oscillation bound to move between
vertices. Use weights of radius $2c_0r$ and average the **first
two rows** of these adjusted gauges. The mean has least singular
value at least $1/2$. Its weight differences sum to zero and cost
$C\sqrt{rE_\partial}/r$ per edge. Apply (3) and sum in $\ell^6$
over $O(r^3)$ edges, adding the local frame estimates. This proves
the stronger bound, including zero energy.

On the torus use $J(Z)$ directly. The rank is full almost surely
at every vertex. Assign a starting site to a covering chart $j$,
and put $h_e=l_j^{-1}+\sum_k |A_e^{(k)}|$ over contributing charts
at either endpoint. The matrix increment costs $C h_e$.
By (3) and the $Ct^4$ small-singular-volume bound,
$\mathbb E|A_e|^4\le C h_e^4(1+\log^+(1/h_e))$ by dyadic summation.
The sum of $h_e^4$ per chart is bounded by (2), local overlap
and the angle bound on unit charts. Apply Markov and the same
finite avoidance argument to tiles, since each tile sees
independent matrices only within $C R$. This gives one gauge
on the entire torus satisfying simultaneously
\[
 \sum_{e:\operatorname{start}(e)\in Q}|A_e|^4
 \le C(1+\log R)^2(1+\sum_{Q'\sim Q} E_{Q'}).                      \tag{5}
\]

## 4. A field-independent list of replacements

Choose a fixed small $s_0>0$ so $s\le2s_0$ implies a strictly
positive uniform collar and $D\ge1/2$. For every fixed face
of $E_f\ge\tau$ we construct a list, independent of the field,
of at most $e^{C_\tau k}$ sets of $k$ positive links at each
size $k$. On every such field some set $M$ touches $f$ and admits
a replacement $Y$ equal off $M$ with
\[
 E_M(U)\ge c_\tau |M|,\qquad E_M(Y)\le E_M(U)/2,\qquad
 E_p(Y)\le s_0\quad(p\in I(M)).                                    \tag{6}
\]
Here $I(M)$ comprises all incident faces and $E_M$ their energy.
No sector is fixed in choosing a comparison field.

First consider a cube of large integer radius $r$ with small
$E_\partial$. The minimum boundary scale of §3 is at least
$\min(c_0r,\epsilon^2/E_\partial)$, so we may use (4), or its
stronger fixed-mesh version if $rE_\partial$ is small. In these
boundary gauges project a point $x$ of depth $d_x=r-|x|_\infty$
at most $r/2$ to the nearest lattice point to $r x/|x|_\infty$
on the boundary. Use consistent rounding and write $\pi(x)$ for
the result. Consecutive images are at bounded distance, and each
boundary point has bounded preimages at a fixed depth since
the dilation there is at least one. Join images by bounded
boundary paths as in §3, taking a boundary edge itself on the
boundary and reversal on inverse edges. Projected unit squares
fill by a bounded number of nearby boundary faces, with bounded
multiplicity at each depth by the same clamping and preimage
estimates. Write $P_{xy}$ for a path product,
$t_x=(1-d_x/l(\pi(x)))_+$. Use constant scale $c_0r$ in the
stronger version. Set the extension link to
$\exp((t_x+t_y)\log P_{xy}/2)$ and use identity farther inside.
The transition lies in the zero region of $t$. Every log is
small by (4) or the stronger estimate. Undo the gauge using any
extension of the site values. Every boundary link is unchanged.

At any face with a nonzero multiplier, the relevant scales are
comparable to $l$, its depth at most $Cl$ and the oscillation
of its multipliers at most $C/l$ by the Lipschitz scale. Expanding
the ordered exponentials and subtracting one common multiplier
times the unscaled product deviation gives the new energy bound
\[
 C\left(\sum_{\rm filling} E_p+
        \sum_{\rm paths}(l^{-2}|A_e|^2+|A_e|^4)\right).             \tag{7}
\]
The linear mismatch uses the oscillation, the remaining errors
are quadratic before squaring. This is below $s_0$ by choosing
the minimum scale large and $E_\partial$ small. In the stronger
version the boundary squared and fourth sums are at most
$Cr^2 E_\partial$ and $Cr E_\partial^2$ by Hölder. The cost
over at most $Cr$ layers is $O(rE_\partial+r^2 E_\partial^2)$.
Otherwise each chart contributes squared and fourth sums at most
$C l_j$ and $C/l_j$ by (4), repeated on $O(l_j)$ layers. The
path terms cost $C$ per chart. The first term costs at most
$Cr E_\partial$. Thus the full interior cost is at most
$C_* r E_\partial$ in either case. Nonboundary edges have at
least one interior endpoint, so no incident face leaves the cube.

Choose a dyadic $R$ large and fixed and
$0<\eta<\min(1/2,\tfrac12\log_2(1+1/(4C_*)))$. Write $E(u)$
for energy inside the cube of radius $u$ about the start of $f$.
If $E(R)\le 9^4 R^\eta$, for each dyadic $\sqrt R\le u\le R/2$
some radius $u<r\le2u$ has
$E_\partial(r)\le[E(2u)-E(u)]/u$ by disjointness. This is small
enough. If no such extension cost at most $E(u)/2$, each doubling
would increase the energy by a factor at least $1+1/(4C_*)$,
contradicting the bound for large $R$ since $E(u)\ge\tau$.
List all nonboundary edge sets of these cubes. They have size
at most $C R^4$ and include the needed choice.

For larger energy, or whenever a seed as defined next is nearby,
use the following construction, including components wrapping
the torus. Tile as in (5) and call $E_Q\ge R^\eta$ a seed.
If there is none within four tile layers the preceding cube
case applies. Otherwise take a component of seeds joined at tile
distance at most $4P$, $P=\lceil(1+\log R)^5\rceil$, starting
within four layers. Let $H$ count its seeds and $\mathcal B_s$
be its $s$-layer enlargement, $W_s$ its assigned energy. Then
\[
 H R^\eta\le W_s\le C H(2s+1)^4 R^4 .
\]
Choose fixed $J>10(D_0+30)$ and $T=1+\log R$. For any fixed
$\nu>0$ there is $10\le s\le P-J$ with
$W_{s+J}-W_s\le\nu W_s/T^2$. Otherwise steps of size $J$
give logarithmic growth at least $c_{\nu,J}T^3$ instead of
the available $O(T)$. No seed of another component lies in
$\mathcal B_P$.

In the gauge of (5) flag every edge of angle above $\zeta$,
where $4\zeta$ ensures energy below $s_0$. The tiles near
the middle of the selected band have at most
$C_\zeta T^2(1+R^\eta)$ flags each by (5), since no nearby
tile is a seed. Define $t_e^0$ by the distance of its start to
the vertex set of $\mathcal B_{s+\lfloor J/2\rfloor}$, divided
by $R$ and capped at one. Join flags with starts at fine maximum
distance at most four. A component entering the transition
or its two-tile neighbourhood has diameter below $R/10$ for
large $R$. A simple path from there leaving a ball of radius
$R/30$ would require at least $R/120$ flags in a bounded number
of these tiles. Reset all flags of each component and the edges
of all their incident faces to zero if the minimum original
flag multiplier is below $1/2$, and to one otherwise. An edge
shared by two assignments joins their flags. Components away
from the transition have constant zero or constant one on flags,
and any neighbouring reset occurs only by the transition.

Let $M=\{e:t_e<1\}$ with the resulting multipliers. Use identity
at zero, the old link at one, and $\exp(t_e\log U_e)$ at intermediate
values in the chosen gauge. Return to the original frames.
A face in $I(M)$ containing a flag is flat. Other changed faces
obey the cap by the four-angle bound. All nonflat charged faces
lie within ten layers of the middle. For an unflagged one use
(7) with the original face itself and multiplier oscillation
in place of $1/l$. Before resets the oscillation is at most
$2/R$, so the squared term costs at most $C(|A_e|^4+R^{-4})$.
For reset faces charge an extra constant per incident reset,
of bounded multiplicity per flag, paid by $\zeta^{-4}|A_e|^4$
on that flag. Applying (5) with all enlarged lists still inside
the band gives
\[
 E_M(Y)\le C_\zeta T^2[W_{s+J}-W_s+H(2P+1)^4]
 \le C_\zeta[\nu+T^2(2P+1)^4/R^\eta]W_s\le W_s/2 .
\]
Choose $\nu$ small and then $R$ sufficiently large once for all
steps. All faces assigned in $\mathcal B_s$ touch $M$, so
$E_M(U)\ge W_s$. This also covers a filled torus with empty
transition. The size lies between $H$ and $C H(2P+1)^4 R^4$.
List every connected seed set as above and every link subset
of size at least $H$ based in $\mathcal B_P$. Depth-first walks
cost at most $9^4(8P+1)^{8H}$ and the subset count at most
$2^{C H(2P+1)^4R^4}$. Summing over $H\le k$ proves the list
bound and (6). The constants may be large but are fixed before
taking the side to infinity.

## 5. Restoring the full probability and the actual bump

The maximum defining $D(U)$ is attained and continuous. The bump
convolution is positive exactly for $D>0$. On that domain
\[
 c_1 D^8 e^{-4/D}\le w(U)\le e^{-1/D}.
\]
The upper bound uses the smaller argument. For the lower,
both arguments exceed $D/2$ on a ball of radius $cD$ at an
optimizer, by the global Lipschitz bound, and its Haar volume
is at least $c_1 D^8$. A derivative through fixed order $j$ of
the integrand at positive arguments is bounded by a constant
times itself times $1+b(U^{-1}v)^{-2j}$ by the chain rule.
On $b(U^{-1}v)\ge D/16$ integrate directly. Below this threshold
use $b^{-2j}e^{-1/b}\le C_j e^{-1/(2b)}$ and divide by the
lower bound to get a bounded ratio. At nonpositive arguments
use flatness. Consequently $|X_1\cdots X_j\log w|\le
C_j(1+D^{-2j})$ also for ordered incident-link derivatives.
There is no derivative of the maximin.

For the incident set in (6) take a product of fixed small balls
about the replacement links, leaving the other links fixed.
All $Z$ there satisfy $E_M(Z)\le5E_M(U)/8$ and $E_p(Z)\le2s_0$
on incident faces, by the uniform Lipschitz bound, $|I(M)|\le6k$
and $E_M(U)\ge c_\tau k$. The product Haar volume is at least
$e^{-C_\tau k}$. For two admitted endpoints, the sign contour
of [lift §2](lift.md) gives
$\|D_m(U)-D_m(Z)\|_1\le C k$ from the rank of the changed
Wilson stencil, and the affine interpolation of the two matrices
retains real part $\ge m$. Thus $p_m(U)\le e^{C k/m}p_m(Z)$.
This price uses the declared mass interval. No gauge-field path
between topological sectors has been used.

Write $J_M$ for the integral in the $M$ links of $p_m$ times all
incident $e^{-\beta E_p/6}w(U_p)/w(1)$. For $G\subset I(M)$,
multiply that integrand at $U$ by $\prod_{p\in G}e^{c/D(U_p)}$,
$c\le1/2$. Its collar price is at most $e^{Ck}$ by the upper
bound above. The replacement balls have uniformly positive
collar. Integrating the comparison gives an upper bound
\[
 J_M\exp[-\beta E_M(U)/16+C_\tau k+C k/m]
          \le J_M e^{-\gamma_0\beta k}.
\]
For a specified face of $F$ use all masks on its list touching
it, with $G=F\cap I(M)$. At least one comparison holds, hence
their positive sum dominates on the event. All remaining face
tests are unchanged on the exterior. Integrate the original
$M$ links at cost one. The factor $J_M$ restores exactly the
original unmarked probability with the remaining tests, with
the same partition function. Induction on $|F|$ now proves
(1), since the extra sum is bounded by
$\sum_{k\ge1} e^{C_\tau k-\gamma_0\beta k+6\gamma\beta k}<1$
for $6\gamma\le\gamma_0/2$ and sufficiently large $\beta$.
This domination by a fixed finite list needs no measurable
choice of the auxiliary gauges. For the derivative assertion
split marked faces at a fixed small chord on which $D\ge1/2$,
then pay all fixed inverse powers on its complement by (1).
Hölder gives the joint bounds including another specified
rough event.

## 6. A stronger line estimate

In [lines §1](lines.md) take $\lceil\beta^3\rceil$ selected bonds
spaced by $\lceil\beta^7\rceil$ in an interval of length at least
$\lceil\beta^{11}\rceil$. Use $\lceil\beta^3\rceil$ terms for
both truncations of the log determinant difference. The maximal
loop length is below the spacing and the telescoped error is
$O(e^{-c\beta^2})$, since $m^2\ge\beta^{-1/4}$. If at least
half the selected bonds fail their staple test, select a witness
face at each failure. The witnesses are distinct, have fixed
positive deficit and admit at most $2^q6^q$ choices for $q$
bonds. Equation (1) bounds the probability by $e^{-c\beta q}$.
The remaining product contraction costs $C g^{-4}e^{-c g^2 q}$.
Thus replacing the interval product by independent Haar now
costs $C e^{-c\beta^2}$ at unit supremum, uniformly in the
entire exterior reading as in lines §1. For an exterior
multiplier with polynomially bounded second moment the same
conclusion holds with a reduced exponent, by Cauchy–Schwarz on
the conditional error bounded by two. These estimates stay
negligible under any fixed polynomial in the inverse spacing
on the logarithmic coupling of tiles (1).
