# Exact convexity of the actual overlap collar on physical one-link Haar fibers

Keep the exact compact SU(2) overlap collar
\(w=f*f\), \(f(\theta)=\exp[-1/(1-240^2(2-2\cos\theta))]\)
under the existing cutoff, with unit round \(S^3\) metric and geodesic angle
\(\theta\). This is the actual positive-type collar, not a favorable new bump,
Laplace approximation or Wilson-measure substitution.

## Exact identification of the radial convolution

Put \(r_0=2\arcsin(1/480)<1/200\),
\(g(x)=f(|x|)\operatorname{sinc}|x|\) on \(\mathbb R^3\), zero outside its
support. For \(0<\theta<2r_0\), the spherical law of cosines and normalized
Haar give
\[
w(\theta)=\frac1{\pi\sin\theta}
 \int f(r)\sin r\,dr\int_{|\theta-r|}^{\theta+r}f(s)\sin s\,ds .
\]
The same triangle-domain radial formula in Euclidean dimension three gives
\[
(g*g)(\theta)=\frac{2\pi}{\theta}
 \int f(r)\sin r\,dr\int_{|\theta-r|}^{\theta+r}f(s)\sin s\,ds .
\]
Indeed \(ds=(\sin\theta\sin r/\sin s)dc\) up to orientation, where \(c\)
is the uniform directional cosine, and Euclidean radial measure has the
inverse Jacobian \(s/(\theta r)\). There is no folding at angle \(\pi\)
because \(\theta+r<3r_0\). It follows, including the limit at the origin,
\[
 w(\theta)=\frac{1}{2\pi^2}\frac{\theta}{\sin\theta}(g*g)(\theta).
\]
Positivity holds exactly when \(\theta<2r_0\) (midpoint for sufficiency),
with zero outside. Thus both the convolution geometry and boundary are
exactly those of the published fixed collar.

## A volume-independent convexity constant

Let \(p(r)=1-2\cdot240^2(1-\cos r)\). For \(r<r_0\), we have
\[
(1/p)'=2\cdot240^2\sin r/p^2,\qquad
(1/p)''=2\cdot240^2\cos r/p^2+8\cdot240^4\sin^2r/p^3.
\]
Both radial and tangential Euclidean Hessian eigenvalues of \(1/p\)
are at least \(\kappa=240^2\), using \(\cos r,\sin(r)/r\ge1/2\).
The radial function \(\log(r/\sin r)\) is convex, since its first derivative
is nonnegative and its second derivative is \(1/\sin^2r-1/r^2\ge0\).
Therefore \(u(x)=g(x)e^{\kappa|x|^2/2}\) is log-concave including its zero
extension. Completing the square gives
\[
 (g*g)(x)=e^{-\kappa|x|^2/4}
 \int e^{-\kappa |z|^2}u(x/2+z)u(x/2-z)\,dz .
\]
The last integral is log-concave by [Prékopa's marginal theorem](https://acta.bibl.u-szeged.hu/14411/)
applied to the displayed joint log-concave integrand. Thus the negative
logarithm of the Euclidean convolution has Euclidean Hessian at least
\(\kappa/2\). For \(r\le1/100\), use
\(\sin r\ge r(1-r^2/6)\) and \((1-z)^{-2}\le1+3z\) for
\(z=r^2/6\le1/60000\). Both Hessian eigenvalues of
\(\log(r/\sin r)\) lie between 0 and \(1/2\). Hence the Euclidean radial
Hessian of \(-\log w\) is at least \(28799\).

The round SU(2) radial Hessian eigenvalues of a radial \(V\) are \(V''\)
and \(V'\cot r\). Since \(r\cot r\ge 99/100\) throughout this support,
the actual spherical collar potential is at least \(28000\)-convex.
The Wilson contribution \(-\beta\cos r\) has spherical Hessian
\(\beta\cos r\ge(99/100)\beta\). These are lower bounds on the
entire positive support, including the limit approaching any edge.

## Actual conditional Poincaré inequality, no uniform exterior slack needed

Hold all other variables fixed. A varied free group coordinate on the
first actual ordered-product Haar block either varies a single fine link,
or jointly varies one free link and its solved link. In the latter case
the solved link is of the form \(Aq^{-1}B\) with fixed \(A,B\). If these
two fine links are collinear axial sites in the same three-link line,
no elementary plaquette contains both; thus every affected plaquette
is an isometric image of \(q\) or \(q^{-1}\) with fixed translates.
The exact conditional support with positive Haar volume is the intersection
of its small, strictly geodesically convex centered balls. Frozen factors
cancel. Its gauge potential has round Hessian
\[
 \nabla^2 V_g\ \succeq\ n_p(28000+0.99\,\beta) I
\]
with the original actual affected-plaquette count \(n_p\). There is no need
to inscribe a uniform reference ball in a pinched admissible fiber.

For the exact source-free first-lift law, multiply by the actual
\(\operatorname{Pf}(C L)\), \(L=D_m+Q^TQ\). This Pfaffian is positive
by the original orientation and C01 gap. Its logarithmic Hessian is
bounded on any fixed compact \(m\)-range uniformly in volume along the
at most two varied original links: C02's trace norms and C01's inverse
control both terms
\(\frac12\mathrm{Tr}(G L''-G L'G L')\). The isometric inverse/translate
parametrizations give uniformly bounded link tangents. Denote the
resulting absolute Hessian bound by \(C_{\rm Pf}\). For
\(\kappa_\beta=n_p(28000+0.99\beta)-C_{\rm Pf}>0\), the true normalized
one-coordinate conditional lifted law satisfies
\[
 \mathrm{Var}_\nu F\ \leq\
 (\kappa_\beta+2)^{-1}\int |\nabla F|^2\,d\nu .
\]
The +2 is unit-round Ricci. To justify the boundary, the actual potential
tends to \(+\infty\) at the boundary since each vanishing smooth collar
factor contributes \(+\infty\). Smooth compact regular sublevels exhaust
the positive domain; strong geodesic convexity makes each such boundary
convex. On each sublevel Neumann integration of Bochner gives
\(\int (\mathsf L F)^2\ge(\kappa_\beta+2)\int|\nabla F|^2\),
with a nonnegative second-fundamental-form term. Spectral resolution yields
the normalized variance inequality, extended to the original support
by dominated/monotone convergence for bounded smooth tests. This treats
actual conditional Haar support and Pfaffian even for pinched exteriors.

This is a new uniform single-coordinate statement for the genuine compact
overlap lift, not a Wilson transfer theorem. It does not prove the
multi-coordinate Hessian: if several links are varied in one plaquette,
the nonlinear second derivative can multiply the unbounded radial collar
force. Nor does it prove Dobrushin comparison of changing supports or
the connected full coarse quartic norm C07. A move that changes the native
coarse product is not covered by a fixed-fiber Poincaré assertion. It can
serve as a rigorous source-free single-coordinate supplier in a later
rooted, same-exterior covariance argument.

## Sharp obstruction to extending this convexity to the full compact fiber

There is an explicit genuinely two-coordinate counterexample, even above
the **flat** coarse connection in based increasing-coordinate forest
coordinates. In a large compatible periodic box, use one cell with
\(x=(0,0,1,0)\) in its local coordinates. Vary the adjacent internal fine
links \(q=U_1(x)\), \(r=U_2(x+\hat1)\), all other fine links identity.
Neither varied edge belongs to the based increasing-coordinate tree
(the nonzero higher coordinate 3 comes after either edge direction),
nor is either on a retained coarse axis. Their exactly unique common
elementary plaquette is \(P=qr\). All other affected plaquettes contain
only one of those links and are strictly in the interior when
\(q=r=\exp(\theta e_3/2)\), \(\theta<2r_0\). The exact same coarse
products are identity, with no altered gauge measure.

In product group geodesic coordinates use
\(q(t)=q e^{tX},\ r(t)=e^{tY}r\), with imaginary unit quaternions
\(X=e_1\), \(Y=-e_1-\epsilon e_2\), \(\epsilon=1/1000\). For the
target plaquette use the cyclic trace to move the product \(qr\) to
the left of \(e^{tX}e^{tY}\). Writing \(\Theta(t)\) for its geodesic angle,
\[
 \Theta'(0)=0,\qquad
 \Theta''(0)=\cot\theta\,|X+Y|^2+2(X\times Y)_3
             =\cot\theta\,\epsilon^2-2\epsilon .
\]
This follows by expanding the scalar part:
\(c''(0)=-\cos\theta|X+Y|^2-2\sin\theta(X\times Y)_3\) and
\(c(t)=\cos\Theta(t)\). Since \(\theta\ge r_0\ge1/240\) near the
boundary, the second derivative is at most
\(240/10^6-2/1000<-1/1000\).

The strongly convex radial potential \(-\log w(\theta)\) tends to
\(+\infty\) at the finite endpoint \(2r_0\), hence its first derivative
tends to \(+\infty\). Because the path has \(\Theta'(0)=0\), its total
collar Hessian tends to \(-\infty\) from this one plaquette. Other
plaquette angles stay near at most \(r_0\), so their derivatives are
bounded. The Wilson Hessian at fixed finite \(\beta\) and the entire
positive lifted Pfaffian Hessian are bounded along this path and
cannot restore a uniform lower bound. The support itself is not
geodesically convex in these actual joint coordinates: put the
midpoint plaquette just above \(2r_0\) by a sufficiently small
positive multiple of \(t^2\); the exact negative second derivative
puts both endpoints at \(\pm t\) inside the collar for small \(t\).
All other plaquettes and retained coarse products stay admissible.
Thus single-coordinate pinched-fiber control and global Haar-fiber
curvature are genuinely different. It remains possible to prove a
rooted covariance bound by a normalized coupling, convex reference
with explicit complement, or cluster expansion, rather than a
global geodesic Hessian argument.
