# Full temporal column mixing in Wilson gauge law, with exact native Pfaffian/anchor transfer pressure

Fix k pairwise spatially nonadjacent columns on the torus. Start with the unrestricted Wilson gauge probability G at the original \(\beta\); put the original shell, Pfaffian and anchor factors into the nonnegative \(\omega=1_{\mathcal E}p_W\operatorname{Tr}W_-\). Constants such as \(Z_0\) cancel in the normalized physical anchor law \(P=\omega G/G(\omega)\); assume \(G(\omega)>0\). Let E denote the exterior of the chosen **entire** columns of temporal links. Temporal links may have Nt as large as the physical torus side; no artificial seam truncation.

## Gauge-only conditional theorem

Each elementary plaquette contains at most one removed link: either it contains no temporal links or its two temporal links sit in adjacent spatial columns at one time. Thus the exact Wilson conditional over all removed link variables is independent, even across time, with one-link density proportional to \(e^{\kappa \cos\theta}\) after shifting by the staple orientation, \(0\le\kappa\le c_0\beta\) uniformly. Degenerate staples give Haar. For SU(2) the fluctuation after the shift is central, so it can be commuted through any *fixed* staple orientation in law. The full Polyakov loop on each chosen column is therefore a fixed shifted product of Nt independent central fluctuations. The different columns remain conditionally independent.

For clarity, here is a cutoff-uniform all-spin mixing estimate without appealing to any large-\(\beta\) Gaussian heuristic. Set \(r=(1+\kappa)^{-1/2}\). Its Haar normalization is comparable to \(e^\kappa r^3\), by integrating \((2/\pi)\sin^2\theta\,d\theta\), with \(1-\cos\theta\gtrsim\theta^2\) globally and \(\sin\theta\gtrsim\theta\) on \([0,1]\). Consequently the density maximum is \(O(r^{-3})\), and the shell \(r/2\le\theta\le r\) has a uniformly positive probability. For any nontrivial spin \(j/2\), let d=j+1≥2. For \(0<\theta\le1\),
\[
 \frac{|\sin(d\theta)|}{d\sin\theta}\le\cos\theta.
\]
When \(d\theta\le\pi\), monotonicity of \(\sin z/z\) gives the bound by \(\sin(2\theta)/(2\sin\theta)=\cos\theta\). When \(d\theta\ge\pi\), use \(1/(\pi\,\mathrm{sinc}\,1)<\cos 1\). Thus the absolute Fourier eigenvalue in every nontrivial representation is at most \(1-c r^2\le1-c'/(1+\beta)\), from the shell probability and \(1-\cos\theta\gtrsim r^2\) there. The argument also controls negative nontrivial eigenvalues.

Remove the first and last link densities from the convolution; the middle convolution is an \(L^2\) contraction on mean-zero functions with factor \((1-c'/(1+\beta))^{N_t-2}\) by Peter--Weyl. Cauchy--Schwarz with the endpoint densities, each of \(L^2\) norm at most \(C(1+\beta)^{3/4}\), gives a pointwise Polyakov density bound
\[
 \big\|f_{\rm Polyakov}(\cdot\mid E)-1\big\|_\infty
 \le C(1+\beta)^{3/2}\exp[-c(N_t-2)/(1+\beta)] .
\]
The fixed staple orientation shift does not affect the norm. The conclusion is uniform in *every* exterior. In the prescribed \(N_t\asymp N,\ \beta=4\log N,\ N\ge36\), its right side is bounded by an absolute constant. Therefore the conditional k-fold trace slab around zero, widths d, has probability \(\le C_k d^k\) **under the gauge-only proxy**. This is stronger than applying a \(\sqrt\beta d\) seam bound one link at a time. It does not assert that conditional link independence survives the fermions, the shell, or the marked anchor.

## Native-transfer pressure (only on Polyakov readouts, not full link paths)

Let \(\mathbf P\) be the k chosen Polyakov readouts and define
\[
 Z(E)=\mathbb E_G[\omega\mid E],\qquad
 F(E,\mathbf P)=\mathbb E_G[\omega\mid E,\mathbf P].
\]
The true original \(P\)-law has exterior \(dP_E=Z(E)dG_E/G(\omega)\), and conditional readout density relative to gauge-only \(G(\mathbf P\mid E)\) exactly \(F(E,\mathbf P)/Z(E)\) where \(Z(E)>0\). Ignore \(Z=0\) exteriors, which have zero original weight. No modification of the original reader or physical law is made. If the following scalar coefficient on the original exterior is bounded,
\[
 \mathscr Q_k=\mathbb E_{\rm tuple}\frac{1}{G(\omega)}
 \int_{Z(E)>0}\frac{\mathbb E_G[F(E,\mathbf P)^2\mid E]}{Z(E)}\,dG_E\le C,
\]
then joint conditional Cauchy--Schwarz and a second Cauchy--Schwarz over the original exterior imply pressure \(O_k(d^{k/2})\) under the actual law. This is a compressed conditional \(L^2\) pressure on readouts, potentially much smaller than the analogous full-column Pfaffian ratio. Its numerator is exactly two independent Wilson column histories conditional on the *same* exterior and *same* \(\mathbf P\), with \(\omega\) on each history; no marked factor is removed. The coefficient is at least one by conditional Jensen. It is **unproved** for the physical native law at present.

For k=8, sample a uniform ordered pairwise nonadjacent tuple from M spatial sites (independent of the gauge field). Whenever at least M/2 are in the dark slab, count tuples greedily: each already selected column rules out at most seven sites (itself and its six neighbors), so the numerator among the dark sites is ≥\((M/4)^k\) if \(M\ge28(k-1)\), while the total denominator is ≤\(M^k\). Thus the conditional all-dark probability on the dark-majority event is at least \(4^{-k}\), and each small physical gap event admits the same counting reduction. The resulting native \(O(d^4)\), **conditional on bounded \(\mathscr Q_8\)**, implies the actual weighted \(O(t^2)\) AP holonomy gap tail, and removes the screened \(V^{-1}\) stencil floor even at log-shifted physical masses. The native curvature return remains separate.
