# Flat holonomies and a compact covariant lift of the local Gaussian mean

Use the actual centered October gauge histories of [PR 201][linear], with the positive gauge coefficients in fixed compact intervals. The complete stationary Gaussian mean on its one-step rooted forest is \(S_j=L_j^{-1}c_jQ_j^\dagger\) at identity, using the minimized fine precision \(H_j\) and the actual predictor derivative \(Q_j\). We extend the uniform estimates to arbitrary flat terminal holonomy and give a compact covariant exponentially local continuation of these mean maps on a fixed small intrinsic-curvature domain.

## Exact flat holonomy extension

Let every fundamental plaquette of terminal \(V\) be identity. Parallel transport on the cover gives a frame flattening \(V\); its fundamental monodromies commute, by the torus fundamental group and exact flatness. In each coherent finer staircase \(E_j(V)\), the monodromies are the same, since straight paths between retained roots reproduce the corresponding coarse links. Choose the parallel frames on the cover coherently at one root. Their values at all retained roots agree across adjacent scales by the same straight-path identity and path independence on the cover.

In right-link Pauli coordinates, transforming to a flattened frame rotates the angle by the parallel frame at its target. Thus the periodic original angles on level \(j\) become twisted arrays
\[
 u(x+N_{j,\nu}e_\nu)=\rho_\nu u(x),\qquad \rho_\nu=\operatorname{Ad}h_\nu,
\]
where \(h_\nu\) are the commuting fundamental monodromies (all signs may instead be reversed by changing parallel-frame convention). Tree angles equal to zero stay zero. All local linear operators of the original quadratic energy are exactly their identity formulas on these twisted arrays: the Wilson curl and original predictor are gauge equivariant and their frames at retained endpoints agree. All original tags choose their common smooth branch at this flat base.

The commuting orthogonal \(\rho_\nu\) decompose into joint unit characters over the complexification. For \(\rho_\nu=e^{i\vartheta_\nu}\) the allowed level-\(j\) momenta are \(p_\nu=(2\pi n_\nu+\vartheta_\nu)/N_{j,\nu}\). For a coarser momentum \(p\) the finer aliases \((p+2\pi l)/L\) obey the same character condition on the finer period \(L N_{j,\nu}\). The exact quotient and alias calculation of [PR 201][linear] therefore gives the same analytic \(H_j(p)\) at these momenta. Where \(p=0\) exists, it is the harmonic sector and has zero minimized energy as in that proof. All symbol and gap constants are unchanged.

For an exponentially summable cover kernel \(K\), twisted periodization is exactly
\[
 K^\rho(x,y)=\sum_{n\in\mathbb Z^4} K(x,y+N n)\rho(n),\qquad
 \rho(n)=\prod_\nu \rho_\nu^{n_\nu},
 \tag{1}
\]
with the periods of its input lattice. Returning to original coordinates rotates by the parallel-frame isometries at both endpoints. Unitarity and the cover distances bound weighted row and column sums by their original cover bounds. The forest pattern is periodic with the root blocks and its restriction commutes with twisting. The one-step precision and corresponding Schur shift are consequently the exact twisted periodizations of the infinite operators. The inverse follows by multiplying absolutely summable kernels, and the inverse square root by periodizing the resolvents in the fixed contour around the uniform positive spectral interval, or by the twisted Bloch fibers. Thus the quadratic history identity and one-step locality are uniform for all flat terminal holonomies.

## Exponential curl primitive for the exact mean

On the infinite cover set \(B_j=S_j-E_{j,\mathrm{lin}}\), with \(E_{j,\mathrm{lin}}\) the original centered one-level staircase. The difference is uniformly exponentially local. It annihilates coarse gradients: for \(a=d\alpha\), the staircase is the fine gradient of the coarse \(\alpha\) extended constantly in centered cells. Its fine curvature and forest angles vanish, and its original \(Q_j\) is \(a\) by covariance. The uniform rooted precision makes it the unique minimizer. This first proves \(B_jd\alpha=0\) for compactly supported \(\alpha\) and then for polynomial growth by exponential summation by parts.

Fix a fine output edge \(e\) and its coarse source-cell anchor \(x\). For any bounded coarse angle field \(a\), let \(\phi(y)\) be its sum along the coordinate-ordered cover path \(x\to y\), so \(\phi\) grows at most linearly. Subtract its gradient in the \(e\)-row, which does not change \(B_ja\). A coarse link value \(a(f)-(d\phi)(f)\) is the oriented root–link–root word. A bounded coordinate sweep fills it by \(O((1+d(x,f))^2)\) elementary plaquettes, all within \(O(1+d(x,f))\) of \(x\). Substituting into the convergent row gives
\[
                  (B_j a)_e=\sum_p\lambda_{j;e,p}(da)_p .       \tag{2}
\]
All real coefficients \(\lambda\) act as scalars on color by common \(SU(2)\) conjugation invariance. They have uniform exponential weighted row bounds at a smaller positive exponent, since the area and radius costs can be charged to the exponential \(B_j\) row bound. The fillings and paths are translated with \(x\), and there are a fixed number of output edge types per coarse cell, giving the same column bounds. Tree edges have empty rows since both \(B_j\) terms vanish there. The cover identity holds in particular for bounded twisted arrays, with all winding labels intact. The auxiliary \(\phi\) used in its proof need not be twisted.

## Actual compact nonlinear mean reference

For any real coarse \(V\) with intrinsic fundamental curvature \(\delta\) below a fixed small constant, write \(F_p(V)=\log V_p\) on the principal chart. Using fixed coordinate paths \(P_{x,p}\) from \(x\) to the base of \(p\), define the actual compact lift
\[
 {\cal S}_j(V)_e
  =\exp\!\left[\sum_p\lambda_{j;e,p}
                   \operatorname{Ad}(P_{x,p}(V))F_p(V)\right] E_j(V)_e .
 \tag{3}
\]
Here \(E_j(V)\) is the exact one-level staircase. Keep every copy \(p\) from the cover and its actual path, even if it winds. Each summand is based at \(x\). Equation (3) converges absolutely, gives \(SU(2)\) links, is gauge covariant under coarse site gauges extended constantly to the fine centered cells, and is exactly identity on the fine forest. No change to the original predictor is made. For flat \(V\) it is the staircase. Its differential at every flat \(V\), framed on the cover, is exactly the corresponding \(S_j^V\): path derivatives multiply \(F_p=0\), whereas each curvature derivative transports to the linear curl of the twisted angle, so (2) gives the twisted \(B_j\). In particular it matches the actual Gaussian mean at all flat backgrounds, not only a thin-path extension.

This reference has uniform absolute analytic coefficient bounds on the small intrinsic-curvature rectangle. Give every coarse link a complex right Pauli mark of common absolute coefficient radius \(s\). The coarse plaquette satisfies \(\|V_p(\zeta)-I\|_s\le C(\delta+s)\) by its fixed four factors. Its logarithm series therefore has coefficient norm \(O(\delta+s)\). Along a path of length \(\ell\), the adjoint on this algebra costs at most \(e^{Cs\ell}\), since each compact real factor and its inverse have unit matrix norm and the right Pauli exponential has this bound. Each summand of the correction in (3) has a connected declared support from the link anchor, the plaquette and its path. The size and length are \(O(1+d(x,p))\), so choosing \(s\) and a support exponent below the exponential decay of \(\lambda\) gives a uniform complete rooted coefficient norm bounded by \(C(\delta+s)\). For roots on an intermediate path site, the number of possible initial anchors at a given length is polynomial and covered by the remaining exponential. Products of these atoms at the same output anchor remain connected, so the exact matrix exponential in (3) is summable in the same coefficient budget, up to a fixed factor. Counts are on the cover before projection to any periodic torus.

On the full real compact domain, a smooth conjugation-covariant clipped logarithm agreeing with the principal logarithm near identity and vanishing before its cut defines (3) everywhere. The convergent sum yields a real reference field, with Haar measure preserved exactly by multiplying each independent fine link by this mean and its relative fluctuation at fixed coarse field. Applied coarse to fine this gives an exact triangular Haar translation even for rough histories. The analytic conclusions still refer to the admitted small curvature rectangle. This coordinate construction alone does not give uniform analytic bounds on the *actual* nonlinear scalar effective interaction or the exact relative lower bound required for compact bad collars. Those estimates and the independent physical Majorana source scaling are still needed for a step-invariant output class.

[linear]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/201
