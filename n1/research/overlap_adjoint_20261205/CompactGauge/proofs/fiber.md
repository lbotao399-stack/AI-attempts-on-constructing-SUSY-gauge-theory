# Compact integration at widths three and nine

## The domain and the stationary point

This is an alternative to iterating a logarithm across zeros of the
compact weight. Fix $b=3$ or $9$. Use the [composed means](block.md)
on even final boxes. Free constants below can be chosen simultaneously
for these two widths. The relative sizes of the positive couplings of
different factors need not be bounded. Write $g$ for their maximum.
Take the radii of [the physical law](finite.md) sufficiently small in
the order below, once for the entire construction. No radius depends
on a mesh, a period, a spin sign or a derivative order.

Denote the outgoing links by $B$, with no external center probe here.
On each root cell gauge-fix the increasing-coordinate tree by $b^4-1$
independent site translations, fixing the root. This tree is for Haar
coordinates only. The mean still uses the centered paths. The first
$b-1$ edges of each root line are fixed and its final edge is $B$.
Thus $3(b^4-1)$ free links per cell and $b^4-1$ probability Haar orbit
variables remain. Keep every occurrence of an orbit variable in the
transformed sources. A stabilizer of a holonomy gives no stabilizer
of this based tree action since each tree starts at a fixed root.

Use the bi-invariant metric of the kinetic form in the identity chart.
Let $\epsilon$ bound the length of all supported plaquette logarithms
there. Filling the coarse square by $b^2$ conjugated faces proves the
output is identically zero unless the component plaquettes are trivial
and every coarse log has length at most $b^2\epsilon$. Include the
boundary. Use a slightly larger region, up to $2b^2\epsilon$, for
real differentiation. In these domains let $U^0$ be one internally
and the corresponding $B$ on every crossing. Its faces are one or a
coarse plaquette. Each internal tree-closed edge is reduced to the
tree by adjacent interchanges. For a crossing edge move the transverse
coordinates across the length-$b$ root line, then cancel the other tree.
For both operations $4b^2$ switches suffice. In particular every
supported free link is uniquely

$$
 U_e=\exp(v_e)U_e^0,\qquad |v_e|\le4b^2\epsilon .
$$

The statement holds for all components, including nontrivial permutations
of ideals. Inside the log chart lift a corrected small face by the unique
sheet through the identity. The folded law on it is the ordinary product
upstairs, with no factor $|\Gamma|$ left over. In orthonormal coordinates
the density $\mathcal J(v)$ is the Haar density at zero, including
$1/|F|$, times
$\det\int_0^1\exp(-t\operatorname{ad}v)\,dt$. It is smooth and
strictly positive in this chart, also on singular adjoint orbits.
Indeed every real rotation block of speed $\omega$ contributes
$(\sin(\omega/2)/(\omega/2))^2$ with extension one at zero.

On each kinetic block let $S$ be the sum of the squared faithful
Hilbert–Schmidt plaquette chords. The Wilson part is the exact
constant $\prod_p e^\beta$ times $\exp(-S/g_0^2)$ there.
The Hessian at zero in the free variables has a common positive
interval $[h,H]$ for all sufficiently small coarse curvature.
To prove the lower bound, differentiate the switch words at $U^0$.
Variation of a conjugating path $A$ costs at most
$C\epsilon\|dA\|$ since the conjugated element can first be reduced
by one. All word lengths and incidence counts are bounded by functions
of $b$. Summing squares gives, for variations $v$,

$$
 \|v\|_2^2\le C_b\|dP(0)v\|_2^2+C_b\epsilon^2\|v\|_2^2,\qquad
 S''(0)=2\,d(LP)^*d(LP)+E,\quad\|E\|\le C_b\epsilon .
$$

Here $P$ lists the faces, and $LP$ denotes their represented matrices
on the local sheet. The differential is equivalent to the Lie norm by
faithfulness. To get a block estimate follow the transported simple
slots, including their permutations on crossing edges. Each orbit has
one coupling. On the torus take all slots together. The estimate
therefore applies separately to the terms of the action scaled by
different couplings. The upper bound uses the same incidences. On a
fixed small surrounding ball all third derivatives have uniformly
bounded local sums.

At zero the supremum norm of the gradient is at most $C_b\epsilon$.
The inverse Hessian has bounded absolute block row sums. Indeed, with
$M>H$ sum the series in $1-S''(0)/M$ divided by $M$.
Each power $j$ is supported within range $C_b j$ and has operator
norm at most $(1-h/M)^j$, paying at most $C_b(1+j)^4$ per row.
Consequently $v\mapsto v-S''(0)^{-1}S'(v)$ contracts on the ball
of twice the first displacement for small $\epsilon$. Denote the
solution by $v_*$ and the corresponding field by $U_*$. It has
$\|v_*\|_\infty\le C_b\epsilon$. Its Hessian $H_*$ has the same
bounds with $h/2,2H$. This calculation uses no logarithm of a collar
factor at zero.

The same faces give the useful reserve

$$
 \sum_{\substack{\mathrm{kinetic\ blocks}\\\mathrm{orbit\ couplings}}}
 S(v_*)/g_0^2
 \ \ge\ c_b'\sum_{\substack{P\\\mathrm{coarse\ faces}}}
                   \|\log B_P\|^2/g^2 .
$$

Indeed on our small chart each coarse log is bounded by the sum of
its $b^2$ fine lengths, which are equivalent to the small chords.
Square and count incidences. The stronger version with each orbit's
own $g_0$ holds by the same argument. This suppresses rough coarse
faces in the undivided weight. It is not a normalized probability
estimate conditioned on the other links.

## Lift at both widths

Write $c_b=(1-b^{-1})/2$, $t_b=1/(b c_b)$, $P_b=Q_b^TQ_b$ and
$L_b=D_m+t_bP_b$, $0\le m\le1$. Require the represented plaquette
chords on the surrounding chart to be at most $10^{-6}$.
This concerns finitely many short paths and is possible before the
physical radii are set. On the whole chart,

$$
 \operatorname{Re}L_3\ge1/95,\qquad
 \operatorname{Re}L_9\ge1/100000 .
$$

The first bound is [Coercivity](lift.md). For nine, each hierarchical
path has length at most $8+3\cdot8=32$. Two such paths and one edge
give a closed internal walk of length at most 65. Sorting its steps
by axes and canceling opposite pairs needs at most $\binom{65}2$
switches. Swapping different axes stays in the cell. The direct-sum
error is at most $2\binom{65}2\,10^{-6}<1/100$. The nonconstant
singular values of the free path difference are
$2\sin(j\pi/18)$ for $1\le j\le8$, by the cosine basis at half sites.
The first is greater than $1/3$ by the triple-angle identity.
For unit $v$ with $\|Q_9v\|^2\le1/100$ the bound on $W$ in
[lift](lift.md) now gives

$$
 2\langle W\rangle_v\ge( (99/100)/3-1/100)^2,\qquad
 \langle W\rangle_v\le1-\sqrt{1-30\cdot10^{-6}}+14\|Dv\|.
$$

Thus $\|Dv\|>1/300$. Otherwise $t_9\|Q_9v\|^2>1/400$.
All bounds are valid for the adjoints.

Use the same weighted resolvents and Taylor argument as in
[lift](lift.md) with $c=1/100000$, $\alpha=10^{-9}$, path lengths
$32,64$ for $Q_b,P_b$ and $b^4$ in place of 81. In detail
$840\alpha/(1-\alpha)+64\alpha/(1-64\alpha)<c/2$.
Replace $K_P$ by $b^4\cdot192A e^{64s}$, $Q_*$ by
$b^2e^{32s+32Ar}$ and the upper constraint on $r$ by $1/(64A)$.
The contour and inverse sums are unchanged. Let $G_b=L_b^{-1}$.
The exact scalar after the fine Berezin integral and the remaining
quadratic blocks at fixed links are

$$
\begin{aligned}
 T_{\rm sc}&=c_b^{n_b/2}\operatorname{Pf}(CL_b)>0,\\
 A_b&=c_b^{-1}C_b(1-t_b Q_bG_b Q_b^T),\\
 M_b&=G_b Q_b^T/(c_b\sqrt b),\qquad H_b=G_b C^{-1}.
\end{aligned}
$$

Complete the skew square as in the joint Schur calculation. Earlier
linear tags are included by first conditioning the joint noise of
[retained scales](block.md) on the last noise. Explicitly for $j<b$
a retained width, subtract
$N_{jb}N_{bb}^{-1}(\chi_b-T_b\lambda)$ from $\chi_j-T_j\lambda$.
The residual covariance is
$N_{ij}-N_{ib}N_{bb}^{-1}N_{bj}$ and all cross terms vanish.
These maps are finite paths of bounded incidence. This use of an
inverse involves only the reference noise.

A useful strengthened bound follows. Write $\theta$ for *all* original
coordinate tags, earlier tags and terminal field slots. Before the
gauge integration the conditional polynomial $\mathcal P$ is $T_{\rm sc}$
times the exponential of the resulting quadratic form. Its matrix has
absolute row and column sums at most a common $B_0$ by the exponential
bounds and the fixed spin-color count. For arbitrary nonnegative radii
$r_i$,

$$
 \sum_{\substack{I\subset\{\mathrm{slots}\}\\\mathrm{ordered\ subsets}}}
 \left(\prod_{i\in I}r_i\right)
 \int |[\theta_I]\mathcal P|\,G_\beta\,dU
 \ \le\exp\left(\frac{B_0}{2}
       \sum_{\substack{i\\\mathrm{slots}}}r_i^2\right)
       \int T_{\rm sc}G_\beta\,dU .
$$

Use the weighted coefficient norm of the exponential and
$2r_i r_j\le r_i^2+r_j^2$. Any gauge pushforward decreases this
absolute estimate. The right side uses the lifted body before terminal
integration. After terminal integration the scalar is the actual
$\operatorname{Pf}(CD_m)$, not $T_{\rm sc}$.

## Local support accounting

For fixed output links an atom has a connected support $X$ of cells
containing its integration variables, all field and tag slots, marked
link locations and connecting paths. Keep distinct atoms separately.
Use the absolute canonical exterior norm with field radius two and
positive tag radii. Include the real Taylor coefficients of the output
links through a prescribed finite order $k$ with radius $\rho$ and
multi-index factorial denominators. Multiplication costs one by the
exterior and truncated convolution inequalities. Sum the resulting
costs with weight $e^{s|X|}$ over all atoms containing each chosen cell
and take the supremum. Fix a positive reserve by reducing $s$ as needed.
The majorants below are uniform over the real output domain. Dependence
on the fixed output parameters is measured by their response jets.
Only actual integration dependencies enter independence tests.

Here are details ensuring that the support count is exponential in
**cardinality**, not just in diameter. In the inverse Hessian series
attach a shortest path between the two endpoints of each unmarked
inverse. Every real derivative of $v_*$ solves the differentiated
stationarity equation with this inverse and local derivatives of the
action. At order at most $k$ these give finitely many trees of bounded
valence. Each edge costs $C e^{-\kappa\,{\rm dist}}$ for some
$\kappa>0$. Sum from the leaves. If the anchor lies on an edge, the
two distances to it add to the path length, so a smaller exponent pays
for summing both endpoints. The same argument applies to the log of
the lifted scalar at $U_*$, using the homotopy in [lift](lift.md).
Unmarked diagonal constants are assigned to their sites.

For dependence on the actual free variables, expand the lifted log
and all quadratic entries around $U_*$ by the convergent marked series
of the preceding section. Exponential coordinates
$\log(\exp(v_*+u)\exp(-v_*))$ have absolutely summable Taylor series
in each block on a uniform small ball by the matrix exponential and
the log series at one. Take that ball sufficiently small to map into
less than one quarter of the marked radius. Thus every nonconstant
term has an actual link mark. Join the resolvent paths between all
marks and endpoints. A network length $\ell$ on the fine lattice
meets at most $1+\ell$ cells. To root at a path interior point use
the preceding two-distance estimate or split the summand there.
For a trace, open one propagator at the anchor edge, sum both ends
with its remaining exponent, and use the row and column bounds on
the rest. Summing the possible cuts costs at most the number of
factors times the length plus one. The strict geometric margins in
[lift](lift.md) absorb this and any fixed number of differentiated
factors. The same margin bounds derivatives after composition with
the trees for $v_*$. This construction does not require unmarked
coefficients to be finite polynomials in the background links.

One may replace $u$ in these fermionic series by its smooth radial
saturation at the above ball, equal to $u$ on a smaller ball. Do so
also for local rows when needed. Insert a smooth chart cutoff per
free link supported on that smaller ball, one on a still smaller ball
containing the entire physical support. Outside the chart the original
weight is zero. This operation is exact for all real output links under
consideration, including real responses. Smooth external rows carry
their own derivative costs. Coordinate rows have no regularity loss.

## Choice of constants before integration

Let $H_*$ denote the direct sum of the unscaled orbit Hessians.
For fixed $M>2H$ use the positive finite polynomial

$$
 T_J=M^{-1/2}
 \sum_{\substack{0\le j\le J\\\mathrm{binomial\ series}}}
 \binom{2j}j4^{-j}(1-H_*/M)^j,\qquad E_J=T_JH_*T_J-1 .
$$

Its range is at most $C_b(1+J)$, its eigenvalues are in
$[M^{-1/2},\sqrt{2/h}]$ and its row and column sums of norms are
bounded uniformly by the earlier power estimate. Those of $E_J$
are at most $C_b(1+J)^{C_b}(1-h/(2M))^J$, by the scalar tail and the
finite range. The fixed-order derivatives follow by marking powers,
or by the inverse trees above. The same path argument bounds
$\log\det T_J$ through the trace series in $1-T_J/M'$ for
$M'>\sqrt{2/h}$. The latter series uses its spectral bound and the
polynomial counts of endpoints at fixed $J$.

Use $u=v-v_*=g_0 T_J\phi$ separately in every orbit, with independent
standard real Gaussian vectors $\phi_i$, one at each free link.
An elementary short factor below depends on a ball of these variables
of radius at most $C_b(1+J)$. Include orbit variables as independent
Haar coordinates. Color the finite incidence graph of short factors
by $p$ colors so factors of each color have disjoint integration
dependencies. One plus the maximal degree suffices, at most a polynomial
in $1+J$ since only the residual pairs, link and face factors occur.
Any selected subset inherits this coloring.

We specify the order of the smallness choices.

1. Use the wider chart and positive Hessian interval above and fix
   the fermion series radius there. Choose $s$ and a cluster budget
   $a_*>0$ small multiples of $(1+J)^{-4}$ so enlarging each mark by
   its $T_J$ neighborhood preserves the earlier exponential reserve at
   $s+2a_*$. The enlargement costs at most $C_b(1+J)^4$ sites per
   original site. Take $J$ large enough that the weighted incidence
   sum of $8p$-norms of
   $\exp(-\phi_i^T(E_J)_{ij}\phi_j/2)-1$ for ordered pairs is below
   $a_*/64$. Indeed each norm is at most $C_d p\|(E_J)_{ij}\|$
   when $16p\|(E_J)_{ij}\|<1/2$, by
   $|e^x-1|\le |x|e^{|x|}$ and Gaussian integration.
   The polynomial overlap loss is absorbed by the geometric tail.
2. Fix the saturation and cutoff balls small enough that the total
   rooted supremum of all varying fermion exponential deviations
   at radius two is below $a_*/64$. This follows by scaling the
   nonconstant absolutely convergent series at a smaller radius.
   Independently shrink the action remainder extension as below.
   Now choose all physical collar radii so small that the support,
   stationary point and their differences have the stated margins.
   All conditions on those radii are finite and independent of $k$.
3. Fix a smaller good **output** curvature $\theta>0$ so that
   $\max_P|\log B_P|\le2\theta$ gives
   $w(P(U_*))/w(1)\ge1/2$ for each block of each face.
   Use continuity, the stationary bound and $w(1)>0$.
   Take $g$ small after these choices. Shrink the source radii and
   then $\rho$ for each prescribed jet order. In particular the
   value of the physical collar is common to all derivative orders.

The width-nine calculation uses the same choices by taking the more
restrictive of the two requirements. This is a finite intersection,
without any condition on stationary Hessians at unbounded block size.
