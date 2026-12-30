# Why a small shell protects the integer

Write $\mathcal E$ for
$\frac14\int-\operatorname{Tr}_{\bf2} F\wedge *F$.
Let $\Delta>0$ be a fixed margin below $2\pi^2$.
We work on a lifted Euclidean ball with one center
suppressed from the notation.

## 1. Filling a sphere from one side

We use the local small-curvature gauge theorem on a
three-dimensional ball, in its $p=2$ form
([K. Uhlenbeck, 1982, Theorem 1.3](https://doi.org/10.1007/BF01947069)).
On a fixed Euclidean ball, small curvature in $L^2$
in dimension three gives a gauge with connection
form small in $W^{1,2}$. In particular the critical
$L^{3/2}$ smallness holds by Hölder. Here is the
short passage to the surface and the filling used below.

Suppose the action on $B_{4d}\setminus B_d$ is at
most $\delta$. Rescale $d$ to one. Coarea gives
a radius in $(2,3)$ on which the restriction to the
three-sphere has curvature $L^2$ norm at most
$C\sqrt\delta$, in fixed sphere units. Apply the
ball theorem in two overlapping stereographic charts
slightly larger than hemispheres. On the compact
subcharts used, the metric factors are bounded in both
directions. The two connection forms have $W^{1,2}$
norm $O(\sqrt\delta)$. We may use smooth gauges on
slightly smaller subcharts. Indeed the local
$W^{2,2}$ gauge is continuous in dimension three.
Smooth approximations projected back to $SU(2)=S^3$
converge in $W^{2,2}$ there. For smooth initial data
the transformed forms then converge in $W^{1,2}$.

For the transition $g$ on a connected equatorial band,
$dg$ is a sum of the two connection forms multiplied
by $g$ on one side. Thus $\|dg\|_6=O(\sqrt\delta)$.
Morrey's inequality and multiplication by a constant
put $g$ uniformly within $O(\sqrt\delta)$ of one.
Differentiating once more gives
$\|\nabla dg\|_2=O(\sqrt\delta)$, using $L^6$ for
both factors of quadratic terms. On the band the
principal logarithm is small in $W^{2,2}$. Interpolate
the gauges there by exponentiating a cutoff times
that logarithm. This gives one smooth sphere frame
with form $a$ satisfying

$$
 \|a\|_{W^{1,2}(S^3)}+\|a\|_{4}\le C\sqrt\delta .
$$

Retain the original connection on the exterior of
the chosen sphere. In the new inner trivialization
use the angular form $\chi(r)a$, zero in the inner
half and equal to $a$ near the sphere, with no radial
component. Its curvature is bounded in $L^2$ by
$C(\|a\|_{W^{1,2}}+\|a\|_4^2)$. The outer connection
in the radially extended frame is also in radial gauge
near the sphere. The tangential values match. A
smooth match can be made by continuing the original
smooth radial gauge a short distance inside and
cutting the difference to zero in that thin strip.
The difference vanishes at the sphere, so the
extra derivative is bounded for this fixed smooth
connection as the strip thins. Its action cost tends
to zero. The strip thickness can depend on the
connection.

In the original units the result is a smooth filling,
unchanged outside $B_{4d}$ and costing at most
$C\delta$ inside the chosen sphere. The new frame
need not extend the old interior frame. Indeed it is
the **relative** second Chern number that must now
be checked.

## 2. A ball with one unresolved interior

Let $c$ cover all paths in [Projection](projection.md),
enlarged if necessary, and put $\eta=1/(100c)$.
Take a large fixed $\lambda$ and a small $\delta$
chosen below. Suppose a smooth connection $A_1$ obeys

$$
 \mathcal E(A_1;B_{4R})\le 2\pi^2-\Delta,\qquad
 \mathcal E(A_1;B_{4R}\setminus B_{R/\lambda})\le\delta.
 \tag{9}
$$

Use a radius function equal to $\eta R$ on $B_{R/2}$,
between $s_0$ and $\eta R$ on the transition, and equal
to $s_0>0$ near and outside $\partial B_R$, with
$s_0\le\eta R$. One fixed smooth radial cutoff suffices.
We claim the projection at these radii over $B_R$ is
isomorphic to the original bundle **with the boundary
identification given by shrinking the radius** as in
[Projection](projection.md). Throughout the boundary
collar the smaller balls stay in the small-action shell.

First, (3) there gives a gap on the transition. On
$B_{R/2}$ split the curvature integral at $R/\lambda$.
The inner contribution after multiplication by
$(\eta R)^{-2}$ is at most $C/(\eta\lambda)^2$
by the action bound and Cauchy–Schwarz. The rest is
$O(\sqrt\delta)$ on the integration ball. Thus the
original averaged bundle exists.

Apply §1 with $d=R/\lambda$ to make $A_0$ identical
outside $B_{4R/\lambda}$ and with action $O(\delta)$
in $B_{4R}$. Glue $A_1$ and the orientation reversal
of $A_0$ along their common collar in $B_R$. For the
relative integer $k$ the Chern–Weil bound gives

$$
 2\pi^2|k|\le
 \mathcal E(A_1;B_R)+\mathcal E(A_0;B_R)<2\pi^2 .
$$

The first inequality uses
$|\operatorname{Tr} F\wedge F|\le
-\operatorname{Tr} F\wedge *F$ in absolute density.
It can equivalently be applied to the difference of
the two Chern integrals with common boundary connection.
On the double of the ball the transition is a map
$S^3\to SU(2)=S^3$, whose degree, up to convention, is
$k$. Degree zero extends over the ball. The identity
on a smaller common collar therefore extends as a
bundle isomorphism, with no assertion of gauge
equivalence of the two connections.

To compare the projections, use their common frames
outside $B_{4R/\lambda}$ and any measurable identification
inside it. For centers outside $B_{R/2}$ all the paths
avoid that inner ball. For the other centers the
radius is $\eta R$. The probability that a coordinate
polygon between two sampled points meets the inner
ball is at most $C/(\eta\lambda)^3$. For each axis
segment its three transverse coordinates must lie
in the indicated small intervals. The weighted point
densities have bounded rescaled marginals. The squared
Hilbert–Schmidt distance between the two kernels is
at most eight times this probability. Therefore the
two projection bundles have a polar identification
equal to the identity near the boundary.

Finally $A_0$ has small action throughout $B_{4R}$.
Its projection shrinks everywhere to the original
$A_0$ bundle. Compose the three identifications.
On the boundary they give the specified shrinking
identification for $A_1$. This proves the claim.
Choose $\lambda$ first to satisfy the two absolute
smallness tests, then $\delta$ to preserve the gap
and the strict margin $\Delta$.

Only the smooth comparison has been filled. We
have charged no action of an artificial interior to
the physical probability measure.
