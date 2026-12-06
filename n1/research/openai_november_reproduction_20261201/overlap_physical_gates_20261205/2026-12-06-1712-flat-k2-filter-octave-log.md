# Four-dimensional flat cutoff benchmark: k=2 has a real logarithmic octave

On the true flat canonical AP \(N^4\) lattice take a commuting toron, so each adjoint color channel has a momentum shift \(\vartheta\) (including AP), bounded modulo integers. The negative-mass-one Wilson overlap has
\[
 h(p)=\tfrac12\left(1+\frac{W(p)-1}{\sqrt{1+2\sum_{\alpha<\nu}(1-\cos p_\alpha)(1-\cos p_\nu)}}\right),\quad
 W=\sum_\alpha(1-\cos p_\alpha),\quad
 p=2\pi(j+\vartheta)/N.
\]
This is \(D^\dagger D\) per spin; \(h(p)=|p|^2/4+O(|p|^4)\) near its only zero, and is uniformly bounded away from zero outside any fixed small neighborhood of that zero. Let \(m=d/N,\mu=c/N\), \(c>0,d\ge0\) fixed, \(a=h+m^2(1-h)\). Per complex momentum and color, spin gives four eigenvalues, and pressure uses half the complex count (one per skew pair). Put \(\widehat P_{\mu,k}=P_{\mu,k}(1+\mu^{2k})^{-n/(2k)}\), \(n=6N^4\). Then
\[
\widehat Q_{\mu,2}=\frac{12c^4}{\pi^2}\log N+O(1),\qquad
\log\frac{\widehat P_{\lambda\mu,2}}{\widehat P_{\mu,2}}
=\frac{3c^4(\lambda^4-1)}{\pi^2}\log N+O(1)
\]
for fixed \(\lambda>1\). Errors are uniform over flat toron shifts and compact \(d,c\) ranges with \(c>0\) bounded away from zero. The pointwise subtraction removes the vacuum term, not the logarithm from the continuum intermediate momentum shells.

To verify the coefficient, outside finitely many centered modes and within \(|p|\le\delta\), replace a single summand \(\mu^4/(a^2+\mu^4)\) by \((c^4/\pi^4)|j+\vartheta|^{-4}\). The errors per summand are bounded by \(C(|j+\vartheta|^{-6}+|j+\vartheta|^{-8}+N^{-2}|j+\vartheta|^{-2})\): the first accounts for \(d\), the second for the filter denominator, the third for the quartic dispersion error. Their totals are \(O(1)\) in four dimensions. The outer region and vacuum subtraction each give \(O(1)\). A comparison of unit cubes to the radial integral gives \(\sum_{2<|j+\vartheta|\le c_\delta N}|j+\vartheta|^{-4}=2\pi^2\log N+O(1)\) (derivative errors \(O(r^{-5})\) are summable). Multiply by the three colors and two skew-spin weights. The log octave follows by integrating the same uniform count formula over \(\log\mu\) on one finite octave. The finitely many resonant modes contribute \(O(1)\) even when \(a=0\).

For \(k>2\) the count instead converges at fixed flat holonomies to the summable expression
\[
2\sum_{\text{color}}\sum_{j\in\mathbb Z^4}
\frac{c^{2k}}{(d^2+\pi^2|j+\vartheta|^2)^k+c^{2k}},
\]
by dominated summation with tail \(O((1+|j|)^{-2k})\). The pure vacuum term is \(O(N^{4-2k})\). At an exact charged AP toron resonance and \(d=0\), four skew pairs can contribute 1 apiece in this limit, so even \(k>2\) does not give a uniformly small count at all flat histories. This does not bound the true interacting tilted law, but invalidates demanding a *uniform over histories* \(k=2\) vacuum-normalized small octave at physical scale as a route to a native proof. The accompanying JS directly sums actual flat untwisted-spatial/AP-time frequencies for \(N=12,20,28,36,48\). At \(N=48,c=1,\lambda=1.2\), \(\widehat Q_{\mu,2}\approx5.87865\), \(\log(\widehat P_{\lambda\mu,2}/\widehat P_{\mu,2})\approx1.54592\), while \(k=3\) gives 0.82330 and 0.25827. The finite numerical replay supports the separately derived asymptotics; it is not a gauge integration.
