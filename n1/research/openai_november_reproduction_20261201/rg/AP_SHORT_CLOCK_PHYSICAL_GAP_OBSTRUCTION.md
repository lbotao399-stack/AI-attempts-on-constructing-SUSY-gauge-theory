# Short-clock AP data do not determine the physical transition band

This finite positive-transfer example isolates a limitation of the exact AP spectral representation. It is not a counterexample in the interacting Wilson–Majorana model.

For a positive thermal transfer and an odd Hermitian involution, the normalized two-clock trace is a positive mixture of
\[
 K_N(e,t)=\frac{e^{-te}+e^{-(N-t)e}}{1+e^{-Ne}},\qquad e\ge0.
\]
Fix \(0<\gamma<\alpha<1\), a physical target \(e_0=\lambda/N\) with \(\lambda>0\), set \(\Delta=N^{-\alpha}\) and \(K=\lfloor c\log N\rfloor\). Use Lagrange polynomials \(\ell_j\) on the \(K\) nodes \(j\Delta,\ j=1,\ldots,K\). With \(a=(1+e^{-\lambda})^{-1}\) write \(c_j=a\ell_j(e_0)+(1-a)\ell_j(-e_0)\). Then \(\sum c_j=1\). At \(|e/\Delta|\le1\), multiplying each factor in the interpolation formula bounds \(|\ell_j(e)|\le(K+1)\binom K j\), so \(\sum|c_j|\le(K+1)2^K\). The same multiplication gives the remainder bound \((K+1)e^{te_0}(t\Delta)^K\) for interpolation of \(f_t(e)=e^{-te}\) at either \(\pm e_0\). More explicitly, for \(e=\pm e_0\), each \(|e-j\Delta|\le(j+1)\Delta\), and the interpolation interval's derivative supremum is \(t^K e^{te_0}\); divide the product by \(K!\).

The signed measure \(\nu=\delta_{e_0}-\sum_j c_j\delta_{j\Delta}\) has mass zero. For large \(N\) its two parts have identical mass \(1\le M\le1+(K+1)2^K\). Set \(\mu_\pm=\nu^\pm/M\). On the target, \(K_N(e_0,t)=a f_t(e_0)+(1-a)f_t(-e_0)\) exactly. At each high node with \(0\le t\le N^\gamma\), \(|K_N(j\Delta,t)-f_t(j\Delta)|\le 2 e^{-(N-N^\gamma)\Delta}\). Since \(\sum |c_j|/M\le2\),
\[
 \sup_{0\le t\le N^\gamma}\left|\int K_N(e,t)d(\mu_+-\mu_-)\right|
 \le (K+1)e^{N^\gamma e_0}(N^\gamma\Delta)^K+4e^{-(N-N^\gamma)\Delta}.
\]
This is smaller than every fixed inverse power. At a fixed macroscopic \(t=\theta N\) with \(0<\theta<1/2\), the \(\mu_+\) trace contains an order-\(1/M\) or larger signal at the nonzero physical gap \(Ne=\lambda\); the \(\mu_-\) trace is bounded by \(2e^{-\theta N^{1-\alpha}}\). The same contrast holds for the drop between two clocks \(0<\theta_1<\theta_2\le1/2\), since the kernel decreases strictly up to the midpoint for every \(e>0\). Thus a genuine polynomial physical-gap weight can be invisible even to superpolynomially accurate data over an entire submacroscopic interval.

For realization, for each weight \(w_i\) in a positive law take a transfer doublet of opposite parity with eigenvalues \(s_i e^{\pm e_i/2}\) and an odd involution interchanging them, where \(s_i^N=w_i/[2\cosh(Ne_i/2)]\). The normalized ordinary trace for two odd operators gives exactly \(K_N\). A mirrored copy for every doublet, halving weights and exchanging parities, enforces exact global thermal parity balance. A trivial gauge representation makes the involution Gauss invariant. These are finite transfer algebra examples; one has not constructed the local Wilson–Majorana transfer from them. The practical implication is that identifying an actual near-pole odd floor requires a separate estimate of physical \(O(\log N/N)\) transition weight (or equivalent macroscopic control), not just a short-clock fit or the exact AP representation.
