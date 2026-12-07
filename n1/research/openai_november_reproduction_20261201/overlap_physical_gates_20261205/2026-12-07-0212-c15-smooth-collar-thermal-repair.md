# C15 thermal-moment repair for the literal smooth positive-type collar

The hard-intersection volume proof at Dec 6 20:12 used the Wilson action and a uniformly comparable terminal Pfaffian, but did not include the varying smooth collar \(w=f*f\) in its effective action. It is not valid to treat \(w\) as uniformly comparable near an arbitrary hard boundary. This note includes the exact main [gauge weight](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/gauge_weight.md) and recovers the same thermal-distance estimates about the minimizer of the **full** conditional action. Work on the same fixed-width all-good positive terminal law where the terminal inverse is uniformly bounded; if an additional hard all-good restriction is used, it must be an intersection of plaquette caps as in the original fiber proof. No ambient prevalence or equilibrium mixing is asserted.

## Exact small-ball spherical convolution

Write a unit quaternion as \(\cos r+\mathbf n\sin r\), so r is geodesic radius in the unit \(S^3\) and the fundamental operator norm of \(U-I\) is \(2\sin(r/2)\). The input cutoff radius is \(r_0=2\arcsin(1/480)\), and
\[
 f(r)=\exp\!\left[-\bigl(1-2\cdot240^2(1-\cos r)\bigr)^{-1}\right]
\quad (r<r_0),\quad f=0\text{ otherwise}.
\]
Put \(F(y)=f(|y|)\sin|y|/|y|\) on \(\mathbb R^3\) with its continuous value at zero. For \(0<r<2r_0\), normalized Haar in radial and axis variables is a constant times \(\sin^2 s\,ds\,d{\bf n}\). The angle t of \(U^{-1}V\) has
\(\cos t=\cos r\cos s+\sin r\sin s\,z\), with z uniform in [-1,1] for a Haar axis, and t ranges from \(|r-s|\) to \(r+s\) (all angles here sum to less than \(\pi\)). Its integration measure has factor \(\sin t/(\sin r\sin s)\). Thus
\[
 w(r)=\frac{c}{\sin r}\int_0^\infty f(s)\sin s
          \int_{|r-s|}^{r+s} f(t)\sin t\,dt\,ds
      =c'\frac{r}{\sin r}(F*_{\mathbb R^3}F)(r).
\]
The second equality uses the exact Euclidean three-dimensional radial convolution formula. It includes r=0 by continuity. The support of \(w>0\) is exactly \(r<2r_0\): beyond this, triangle inequality prevents overlap; strictly inside, the geodesic midpoint gives positive intersection volume. This gives the actual radius, not merely the weaker necessary cap \(||I-U||<1/120\).

## Strong log-concavity of the literal w in a fiber

On the positive support put \(a(r)=2\cdot240^2(1-\cos r)\), \(g(r)=(1-a(r))^{-1}\). Then \(g''\ge a''\) and \(g'/r\ge a'/r\), so radial and tangential Euclidean Hessian eigenvalues of \(g\) are at least \(10^5\) throughout \(r<r_0\). The extra term \(\log(r/\sin r)\) has nonnegative radial second derivative and radial first derivative (the latter starts at zero). Thus \(F\), extended by zero over the convex ball, is \(10^5\)-strongly log-concave on \(\mathbb R^3\). In detail \(F(y)=e^{-10^5|y|^2/2}F_0(y)\) for log-concave \(F_0\); completing the square in the two factors and applying Prékopa gives \(F*F\) strongly log-concave with coefficient \(5\cdot10^4\). On \(0<r<2r_0<0.01\),
\[
 (\log(r/\sin r))''=\frac{r^2-\sin^2r}{r^2\sin^2r}<1
\]
by \(r-r^3/6\le\sin r\le r\). Therefore \(L(r)=-\log w(r)\) is radial convex increasing (\(L'(0)=0\), \(L''>0\)). Its spherical radial Hessian is \(L''\,dr^2+L'\cot r\,g_{\rm tangent}\), hence nonnegative inside the relevant hemisphere.

At a fixed actual link exterior, every touching plaquette is a left/right rotation and possibly inversion of the varied quaternion, so \(w\) on it has this same convex profile around its own staple center. The allowed fiber is a geodesically convex cap intersection. The correct effective potential (excluding the uniformly comparable Pf) is
\[
 V_\beta(u)=\beta\sum_{p\ni\ell}(1-u\cdot c_p)
             -\sum_{p\ni\ell}\log w(\arccos(u\cdot c_p)).
\]
Here \(c_p\) are the actual exterior staple centers; multiplicities, where used, are the ones in the original action. On the fiber the Wilson Hessian is at least \(c\beta\,g\) and the collar contribution is convex, hence \(V_\beta\) has strong convexity \(c\beta\) uniformly. Its constrained minimizer \(u_\beta\) may depend on the exterior and beta and need not be the pure Wilson minimizer. Infinite values where \(w=0\) are excluded; on any additional closed hard face use a feasible one-sided geodesic. The actual bounded terminal inverse and one-link trace-norm derivative ensure the Pf ratio is uniformly comparable as before; it is not included in the convexity requirement.

Let \(h=V_\beta-\inf V_\beta\). The geodesic contraction sublevel Haar ratio satisfies \(V_{\rm vol}(s)\le(s/t)^3 V_{\rm vol}(t)\), exactly as 20:12; it uses convexity of this **new** h, not of H alone. Integrate \(e^{-h}\) using unit sublevel t=1 and integer shells to get uniformly bounded moments of h. Since \(h\ge c\beta\,d(u,u_\beta)^2/2\), the original smooth-collar conditional distribution satisfies
\[
 \mathbb E[d(u,u_\beta)^{2j}\mid \mathrm{exterior}]\le C_j\beta^{-j}.
\]
For two independent conditional draws, this implies the same update second/fourth moment estimates. For a touching plaquette use \(e_p(u)\le2e_p(u_\beta)+C d(u,u_\beta)^2\) in both directions; hence \(\mathbb E[\delta^2e_p]\le C\beta^{-1}\mathbb E e_p+C\beta^{-2}\) with the same physical law and \(\delta\) the update distance. Untouched plaquettes are exterior measurable.

For the matched global Haar pressure proof the extra collar causes no logarithmic loss. By Cauchy–Schwarz \(w(U_p)\le w(I)\) everywhere, so it may be stripped from the upper partition bound after dividing by the flat product. In the lower spanning-tree identity box of link radius \(O(\beta^{-1/2})\), all plaquettes are near identity; \(w>0\) smooth, central and inversion even gives \(\log(w(U_p)/w(I))\ge-C\|1-U_p\|^2\). The product costs at most a further \(O(V)\) in the logarithm. The previous matched Haar exponents and terminal Pf pressure comparison thus still give \(\mathbb E e_p\le C/\beta\) in the actual fixed-width translation orbits on \(\beta=4\log N\).

This repairs the basic update-distance and plaquette product inputs of the native C15 local current bounds, including the 01:12 Dirichlet estimate, 01:42 finite-time susceptibility and 02:12 reversible-current bracket. It does not assert the pure Wilson minimum is the right center under the original \(f*f\) factor. No static full-law covariance, toron ergodicity, ambient C15 gate, or score gain follows.

Independent audit verified the exact class convolution, spherical curvature, sublevel contraction and matched Haar pressure, with the same normalized collar retained in both partitions.