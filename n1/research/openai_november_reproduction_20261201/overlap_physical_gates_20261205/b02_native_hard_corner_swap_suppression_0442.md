# B02: a hard corner suppresses the swap of two native histories

Use the separated updates in the four-corner identity, with fixed physical separation on the AP torus, the original conditional law, and \(m=c_0/N>0\). Here \(D_{ij}\) denotes the literal massive matrix at each corner. Keep the fixed exterior, and assume that the bare support and density factor between the two update regions after conditioning, as in the four-corner setup. Define the soft event \(S=\{s_{\min}(D_m)<A\log N/N\}\). For each fixed \(J\) choose \(A\) sufficiently large.

If any of the four corners is outside \(S\), the bounded swap score \(\chi=(P-Q)/(P+Q)\) obeys \(|\chi|\le C_JN^{-J}\). Indeed, relabel the two values in one region if necessary to place a hard corner among the two off-diagonal corners; this can invert the odds but does not alter \(|\chi|\). The determinant identity yields \(I-LG_{10}RG_{01}\) up to the exponential rectangle error. Truncate \(L,R\) to their disjoint neighborhoods of radius a small fixed fraction of the separation. The trace-norm error is exponentially small times a polynomial since all massive inverses have norm at most \(1/m\). For the hard inverse, Combes–Thomas gives the cross-neighborhood norm at most \(C s^{-1}\exp(-c sN)\) at gap \(s\). This follows by conjugating the exponentially local massive operator with an exponential of distance: for small weight exponent \(\alpha\), the operator changes by \(O(\alpha)\), so \(\alpha\le c s\) retains inverse norm at most \(2/s\). Bound the other inverse by \(1/m\); each perturbation norm and the matrix dimension contribute at most fixed polynomial powers. Thus the determinant perturbation has trace norm \(O(N^{-J})\), with \(A\) enlarged to absorb the polynomial. Taking its logarithm and the positive Pfaffian square root preserves the smallness. If choosing the other orientation, use the inverse odds. No small-\(m\) estimate besides the literal positive mass floor has been used.

Let \(Z\) denote the fixed exterior, \(\mu_Z\) the true one-history conditional density, and \(F,G\) real observables of the two separate update regions. The exact replica identity reads
\[
 \operatorname{Cov}_{\mu_Z}(F,G)=
 \tfrac12 E_{\mu_Z^{\otimes2}}\big[\chi\,(F-F')(G-G')\big].
\]
This follows by swapping one region in the replica integral, under which the difference product and \(\chi\) each change sign. Put \(p_Z=\mu_Z(S)\), and let \(V_Z(F)\) and \(V_{Z,S}(F)\) denote the true one-history conditional variances before and after restricting to \(S\). Large swap score requires, in particular, both original diagonal histories to be soft. Cauchy–Schwarz on \(\mu_Z^{\otimes2}\) for the hard contribution and on \(\mu_Z(\cdot\mid S)^{\otimes 2}\) for the soft one gives
\[
 \big|\operatorname{Cov}_{\mu_Z}(F,G)\big|
 \le C_JN^{-J}\sqrt{V_Z(F)V_Z(G)}
     +p_Z^2\sqrt{V_{Z,S}(F)V_{Z,S}(G)}
 \le (C_JN^{-J}+p_Z)\sqrt{V_Z(F)V_Z(G)} .
\]
The second term is zero when \(p_Z=0\). The last inequality uses \(p_ZV_{Z,S}(F)\le V_Z(F)\), and likewise for \(G\). The soft law is a restriction of the actual law, not a removed-Pfaffian measure.

This bounds the conditional swap component for separated local observables. The required estimate for the original marks still needs an actual soft-sector probability or restricted variance bound, and ambient covariance still includes the covariance of the conditional means. No full B02 gate or score change follows.
