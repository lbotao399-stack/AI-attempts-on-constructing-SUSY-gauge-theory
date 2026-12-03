# Fixed-chart Schur contact and the information retained by native blocking

Consider a fixed finite strong-staple ratio-three patch at inverse coupling \(\beta\) with a common rooted gauge frame in both steps. This statement is conditional on a chart comparison, so it separates the finite-dimensional mechanism from the needed uniform signed measure estimate.

In scaled chart coordinates \(X\) let \(Y_\beta,Z_\beta\) be first and next physical curl/source coordinates built from the actual group words. Their linearizations are \(AX,BX\); choose independent coordinates of \(A\), with \(A\Sigma A^T\) invertible for the reference centered Gaussian covariance \(\Sigma\). In coordinates \((u,v)\) with \(u=AX,v\in\ker A\), use \((u,v)\mapsto(Y_\beta(u,v),v)\), not a density on redundant plaquette words. Let \(M=B\Sigma A^T(A\Sigma A^T)^{-1}\), \(S=B\Sigma B^T-MA\Sigma B^T\). Write \(R_\beta=Z_\beta-MY_\beta\). A sufficient fixed-chart estimate consists of:

1. After the displayed change of variables, weighted \(L^1\) distance of the normalized chart density from the corresponding Gaussian density bounded by \(\varepsilon\), with weight sufficient for both \(\|R\|\) and \(\|R\|^2\) where \(R=BX-MAX\).
2. An \(L^1\) bound \(\mathbb E(\|R_\beta-R\|(1+\|R_\beta\|+\|R\|))\le\varepsilon\) in the changed coordinates. Chart boundaries or the Gaussian tail must be included in the two estimates.

For any bounded retained test \(\phi\), multiplication by \(\phi(Y_\beta)\) is now multiplication by the same function of \(u\). Gaussian independence of \(u,R\) and the displayed weighted bounds give
\[
 \big|\mathbb E \phi(Y_\beta)R_\beta\big|
 +\big|\mathbb E \phi(Y_\beta)(R_\beta R_\beta^T-S)\big|
 \le C\varepsilon\|\phi\|_\infty
\]
in any fixed matrix norm. On a finite scale-aligned positive good chart, Taylor expansion of exact group words, the Jacobian \(I+O(\beta^{-1/2}\|X\|+\delta)\) of the change, and weighted Laplace comparison are the route to \(\varepsilon=O(\beta^{-1/2}+\delta)\); this rate is conditional on the nondegenerate chart, density comparison, and tails, not a volume-uniform estimate for the signed Pfaffian. For nonzero Schur direction the bounded-test covariance stays nonzero when its error is small. For the physical ratio one needs the current-weighted chart error and complement marked contribution to be \(o(s)\), with \(s\) the actual retained current signal; a small complement probability cannot substitute for that estimate.

If the first step instead retains all first-step rooted edge words determining the next boundary word, the next word is exactly their ordered product and its conditional variance is zero. This is distinct from a projection keeping linear physical components or individual conjugacy classes. As an explicit native group-word obstruction to class-only retention, two independent rooted chord plaquettes \(P=\cos\theta+i\sin\theta\,n\cdot\sigma\), \(Q=\cos\theta+i\sin\theta\,m\cdot\sigma\) have the same two class angles for all \(n,m\), while \(\tfrac12\operatorname{tr}(PQ)=\cos^2\theta-\sin^2\theta\,n\cdot m\) ranges from \(\cos2\theta\) to 1. This ambiguity is order \(\beta^{-1}\) for \(\theta=O(\beta^{-1/2})\), precisely the native quadratic scale. Rooted adjacent plaquettes can be realized by two independent chords after a local spanning tree is fixed. It does not prove failure of a blocking retaining the ordered words.

## Pure independent suffix control (exact group product)

On the frozen isolated-layer reference, suppose \(M\) unmarked suffix factors on each of two paths are independent central SU(2) Wilson increments after the ordered deterministic rotations. For stiffness \(s\le S\), the spin-\(n/2\) probability multiplier is \(I_{n+1}(s)/I_1(s)\). The ratio \(I_{k+1}/I_k\) solves \(R'=1-R^2-(2k+1)R/s\) and starts strictly below the increasing positive root of the right-hand side; the root cannot be crossed. Hence each nontrivial Fourier component after \(M\) products is bounded by \(u^n\), \(u=\exp[-M\operatorname{asinh}(3/(2S))]\). Summing dimensions squared, both path transition densities jointly are within
\[
 \kappa=\left(\frac{1+u}{(1-u)^3}\right)^2-1
\]
of Haar uniformly. For \(M\ge4S\ge4\), \(u\le\exp[-4\operatorname{asinh}(3/2)]\) (the function \(S\operatorname{asinh}(3/(2S))\) is increasing), and \(\kappa<1/5\). For a local centered signed pushforward \(\sigma\) with zero total mass, the conditional normalized parent evaluation is bounded by \(\kappa\|\sigma\|_{\rm TV}/(1-\kappa)\) against the independent unmarked suffix, by subtracting the Haar density in the numerator and bounding its unmarked kernel in the denominator. This proof uses exact nonlinear products but does not give independence or a comparison when suffix factors carry the original shared Pfaffian or source. It is a benchmark for the large-depth criterion above.
