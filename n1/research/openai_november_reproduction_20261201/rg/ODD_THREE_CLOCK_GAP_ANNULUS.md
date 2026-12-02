# A three-clock annulus criterion for the native odd trace

Assume the actual odd observable admits a positive measure \(\mu\) with the original AP kernel
\[
H(t)=\int K_N(t,g)\,d\mu(g),\qquad
K_N(t,g)=\frac{e^{-tg}+e^{-(N-t)g}}{1+e^{-Ng}}.
\]
For \(0\le t\le N/2\), \(\tfrac12 e^{-tg}\le K_N\le2e^{-tg}\), and \(K_N\le1\). Suppose for growing \(R\) and fixed integer \(K\ge2\), \(KR\le N/2\), that \(H(2R)\ge cR^{-p}\), \(H(R)\le CR^{-p}\), and \(H(KR)\le C(KR)^{-p}\), with \(p>0\). The \(g>A/R\) contribution at \(2R\) is at most \(4e^{-A}H(R)\). The \(g<b/R\) contribution is at most \(2e^{Kb}H(KR)\). Choose \(A=\log(16C/c)\), \(K\ge(8eC/c)^{1/p}\), and \(b=1/K\). Both tails together cost at most half the lower bound, whence
\[
 \mu([b/R,A/R])\ge(c/2)R^{-p},\qquad H(N/3)\ge(c/4)R^{-p}e^{-AN/(3R)} .
\]
Taking \(R\asymp N/\log N\) yields a polynomial native bound, and the actual contributing gaps need not include zero.

The clock scale matters. Take a \(\mathrm{Gamma}(p,1)\) gap distribution restricted to \(g\ge(\log N)^a/N\) with \(1<a<q\). At all \(t\le N/(\log N)^q\), the deleted Laplace mass relative to the original is \(O([ (1+t)(\log N)^a/N]^p)=o(1)\); the reflected arc and denominator change the result at most by an exponentially small relative factor in \((\log N)^a\). Nonetheless \(H(N/3)\le 2\exp[-(\log N)^a/3]\), and the \(O(\log N/N)\) band can be empty. Finite positive approximations to this measure are realized by independent even/odd two-level swap pairs, with the overall energies fixing the thermal weights. This demonstrates the limitation of earlier clock asymptotics, not a native Wilson example. The three same-observable input estimates remain unproved.
