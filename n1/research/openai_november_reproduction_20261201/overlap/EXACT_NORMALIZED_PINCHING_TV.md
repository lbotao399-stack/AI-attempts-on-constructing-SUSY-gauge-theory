# Quantitative normalized pinching obstruction for actual overlap heatbath

Use the actual overlap C01–C04 first lift \(L=D_m+Q^TQ\), positive
source-free Pfaffian \(\operatorname{Pf}(CL)\), and the original smooth
collar \(w=f*f\) (no modeled cutoff). Set
\(R=4\arcsin(1/480)=2r_0\); it is the exact positive support radius.
This strengthens the purely geometric failure of uniform inscribed-ball
slack: even the **normalized** true conditional laws can change nearly
maximally under a vanishing perturbation of just two fine exterior links.

## Actual same-coarse exterior

Use one cell on a compatible periodic lattice of each period at least
six. Put the released \(U_1(x)=q\) at residual \(x=(0,1,1,0)\).
The two private parallel links at \(x\pm\hat2\) are
\(a_\eta=\exp[(R-\eta)e_3]\), \(b_\eta=a_\eta^{-1}\).
All remaining links are identity; none of these three is on a retained
coarse path or in the increasing-coordinate tree since its higher
coordinate 3 is nonzero. The two private parallel links cannot lie in a
common elementary plaquette, being two steps apart. Each shares exactly
one plaquette with the released edge. Every other affected face contains
one chosen link only. Thus all frozen plaquettes stay in the strictly
positive collar, the fixed coarse configuration is identity, and the exact
Haar conditional on q has positive support
\[
 \mathcal D_\eta=B(a_\eta,R)\cap B(b_\eta,R)\cap B(1,R).
\]
The first two balls already imply \(d(q,1)<R\) for small \(\eta\).
The actual conditional gauge weight is a product of one \(W_\beta\)
about each of \(a_\eta,b_\eta\) and four \(W_\beta\) about 1.
The nonvanishing frozen factors, even if small, cancel exactly.

For \(q=\cos s+\mathbf n\sin s\), both opposing tests imply
\[
 \cos R<\min(\cos d(q,a_\eta),\cos d(q,b_\eta))
 \leq \cos s\,\cos(R-\eta).
\]
Therefore \(s\le C_R\sqrt\eta\). This is only the support upper
bound; the volume of the conditional distribution at that width is not
assumed.

## Normalized full-density comparison

Say \(V=-\log w\). If \(\theta=R-\delta\), the geodesic midpoint ball
of radius \(\delta/4\) between two collar centers has distance less than
\(r_0-\delta/4\) to both. For each factor there,
\(1-240^2(2-2\cos r)\gtrsim_R\delta\) by the mean-value theorem near
\(r_0\). Thus
\[
 w(R-\delta)\ge c_R\delta^3 e^{-C_R/\delta},\qquad
 V(R-\delta)\le C'_R/\delta
\]
for \(0<\delta\le R/4\). Since \(V\) is convex radial, its derivative
at \(R-\delta\) is bounded above by the following chord to
\(R-\delta/2\), giving \(0\le V'(R-\delta)\le C_R''/\delta^2\).
This uses the exact small-angle spherical convolution convexity,
not a presumed asymptotic profile of the collar.

Let \(\rho_\eta\) be the unnormalized conditional gauge product times
the actual first lift Pfaffian. The gauge product itself is maximized
at 1: the actual negative log gauge potential is convex on this
geodesically convex lens and invariant under inversion \(q\mapsto q^{-1}\)
because the opposing centers swap and the other centers are 1.
The conditional Pfaffian logarithm is Lipschitz on this support
with a uniform constant from C01/C02; use the radial geodesic to 1.
Consequently \(\sup_{\mathcal D_\eta}\rho_\eta\le C\rho_\eta(1)\).
Throughout the ball of radius \(\eta^2/4\) about 1 all opposing margins
are at least \(\eta/2\); the derivative bound just proved and the
bounded Wilson slope give
\[
 \rho_\eta(q)\ge c\,e^{-C\beta\eta^2}\rho_\eta(1)
 \quad(q\in B(1,\eta^2/4)).
\]
The Pfaffian direction cost is bounded as above, uniformly in fine volume
and compact \(m\)-ranges. Haar mass of this ball is comparable to \(\eta^6\).
Thus if \(\beta\eta^2\le1\), for any measurable \(E\) we have
\(\nu_\eta(E)\le C\eta^{-6}\operatorname{Haar}(E)\), where
\(\nu_\eta\) is the exact normalized positive first-lift conditional.

Choose the second exterior with \(\eta'=\eta^5\), preserving all coarse
products and changing only the two selected parallel links, each by \(O(\eta)\).
It has support inside \(B(1,C\eta^{5/2})\), of Haar mass \(O(\eta^{15/2})\).
The first normalized law puts at most \(C\eta^{3/2}\) there while the
second law puts probability one there. In the convention
\(d_{\rm TV}=\sup_E|\nu(E)-\nu'(E)|\),
\[
 d_{\rm TV}(\nu_\eta,\nu_{\eta^5})\ \ge\ 1-C\eta^{3/2}.
\]
This holds at fixed beta, or with growing beta provided
\(\beta\eta^2\le1\), along exact originally admitted exteriors. There is
no claim that these exteriors have typical annealed probability.
It rules out a uniform small-motion TV comparison on *all* actual
exteriors (even when each conditional is uniformly strongly convex)
and says why an annealed, Wasserstein, or rooted rare-support argument
is needed for C07. It does not preclude such arguments and earns no score.
