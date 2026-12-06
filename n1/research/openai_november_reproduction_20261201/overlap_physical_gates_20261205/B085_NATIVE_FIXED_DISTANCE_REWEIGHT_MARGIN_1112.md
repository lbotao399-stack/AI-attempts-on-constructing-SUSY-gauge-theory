# Exact physical-action reweight test for the fixed-distance massless Ward determinant

On the #405 volume-independent trajectory fix its exact original massless AP finite box and sink time. Write \(E=S_W/4\in[0,L]\), \(L=N^4/4800\) as in the trajectory proof. Let \(d\nu\) be the actual collar–Haar factor. The \(p_0\ge0\) vacuum and the two real ordered undivided coefficients \(u_c,u_\tau\) keep all source terms, signs, and saturations. Define
\[
Z_\beta=\int p_0 e^{-\beta E}d\nu,\quad
F_r(\beta)=Z_\beta^{-1}\int u_r e^{-\beta E}d\nu,\quad
A_r(\beta)=Z_\beta^{-1}\int |u_r|e^{-\beta E}d\nu,\quad r=c,\tau .
\]
Thus the actual \(\delta(\beta)=-F_cF_\tau\), with independent integrations for its two factors; the absolute price \(A_r\) is actual, not modeled and not assumed bounded. No division by a configuration Pfaffian occurs.

Let \(h\) be a real coupling displacement, \(\eta(h)=\tanh(|h|L/2)\), and \(q=e^{-hE}\). Write \(m=\inf q\), \(M=\sup q\) from the full action interval, so \(M/m=e^{|h|L}\); \(b=(M+m)/2\). Then
\[
 \frac{Z_{\beta+h}}{Z_\beta} F_r(\beta+h)
 = b\,[F_r(\beta)+e_r],\qquad
 |e_r|\le \eta(h) A_r(\beta).
\]
This is direct integration using \(q=b(1+\rho)\), \(\|\rho\|_\infty\le (M-m)/(M+m)\), and \(m\le Z_{\beta+h}/Z_\beta\le M\). In particular every allowed displacement of magnitude at most \(d\) preserves the definite baseline signs whenever the two genuine margins \(|F_r(\beta)|/A_r(\beta)>\tanh(dL/2)\) hold. The same equations give the two-sided magnitude test
\[
 e^{-|h|L}\prod_{r=c,\tau} (|F_r|-\eta A_r)_+
 \le |\delta(\beta+h)|
 \le e^{2|h|L}\prod_{r=c,\tau}(|F_r|+\eta A_r).
\]
Indeed a sharper prefactor for the product is \((b/M)^2\) or \((b/m)^2\), respectively, and \((b/M)^2\ge m/M\), \((b/m)^2\le (M/m)^2\). Sign robustness threshold is optimal from just the signed mean, absolute mean and action interval: support the positive and negative parts at opposite extremal actions. Then the minimum allowed numerator is \(m(A+F)/2-M(A-F)/2\) if h>0 and F is taken positive, and equality can yield a root. This is a bound on the original reweighting identity and a sharp algebraic example, not a claim that the native marks attain it.

Apply at \(\bar\beta_n\) and use the allowed #405 displacement \(h=\xi d_n\), \(d_n=e^{-M_n^8}\), \(M_n=32\cdot3^{2n}\). On \(j\le n\), \(L\le M_n^4/4800\), hence \(\eta\le (M_n^4/9600)e^{-M_n^8}\). If a single exact baseline reading vanishes, every chosen \(\xi\) has that reading at most \(C M_n^4 e^{-M_n^8} A_r(\bar\beta_n)\) in magnitude. If both vanish, the determinant is at most \(C M_n^8e^{-2M_n^8}A_c A_\tau\). The fixed-degree original normalized density bound in #405 and polynomial microscopic row size give \(A_r\le \exp(C M_n^4(1+\log M_n))\), since the full-density estimate bounds the absolute undivided source integrals as well. In physical units any fixed power of \(a_n^{-1}\) cannot compensate this displacement cost. In particular the zero-avoidance perturbation may locate a point with \(\delta\ne0\), but cannot independently supply an inverse-polynomial absolute lower bound. An analogous conclusion holds for a very small nonzero baseline magnitude by the same additive estimate. No assertion that the baseline vanishes, or that the actual determinant is small, is implied.

Why a fixed-volume weak-coupling residue alone cannot exclude root proximity to \(\bar\beta_n\): in the abstract exact compact-Laplace form on \([0,2u]\), take vacuum density 1 and signed mark \(x(\mathbf1_{[0,u]}-K\mathbf1_{[u,2u]})\). Fix any desired \(\beta_*\), choose \(K=\int_0^u xe^{-\beta_*x}dx/\int_u^{2u}xe^{-\beta_*x}dx\) to put the root there. Yet its normalized mean satisfies \(\lim_{\beta\to\infty}\beta F(\beta)=1\) by elementary integrals. This demonstrates non-inference from exactly those general inputs, not a new overlap fixture. To prove an actual running margin, it is enough to bound either baseline reading away from its own marked absolute scale and provide explicit absolute magnitudes for both, or control their lower variations directly. The physical link/source contact and ambient signed Ward polarization are still required.

No gate or score is claimed.

Absolute marked norm justification: apply the full-density norm to the same fixed-degree Ward polynomial with the additional bounded Borel gauge multiplier sign(u_r). It has modulus at most one, introduces no change to the gauge/source data or microscopic dual estimate, and its undivided integral is exactly the absolute marked numerator. Smooth approximation in the finite regular measure gives the same estimate if the density norm is first established for continuous spectators.

Companion exact endpoint replay: 1,275,355 rational/integer assertions. No native physical integral was computed.
