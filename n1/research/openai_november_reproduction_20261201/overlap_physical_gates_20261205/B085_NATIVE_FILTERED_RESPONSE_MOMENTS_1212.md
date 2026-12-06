# Same-history positive-scale spectral response moments

Let \(p=2k\) and \(q_i=\mu^{p}/(s_i^{p}+\mu^{p})\) over one singular value per physical skew pair. Use the original tilted law \(d\nu_\mu=wP_\mu/Z_\mu\), no changes to the current dictionary or gauge cutoff. Conditional on one gauge history introduce independent auxiliary Bernoulli variables with probabilities \(q_i\), and write \(N\) for their count. Then
\[
 \Pr(N=0\mid U)=\prod_i(1-q_i)=(P_0/P_\mu)^p,\quad
 \Pr(N=0)\le Z_0/Z_\mu\le\Pr(N=0)^{1/p}.
\]
The two bounds follow from \(x^p\le x\) on \([0,1]\) and Jensen, without assuming that massless vacuum zeros have zero pressure mass. The exact factorial moments are \(\mathbb E_\nu e_j(q)=\mathbb E\binom Nj\) and are derivatives at 1 of the generating polynomial
\[
 \mathbb E_\nu (P_{\mu z^{1/p}}/P_\mu)^p=\mathbb E z^N.
\]
Do not move the power or division through the expectation; this is an insertion on the original gauge history. Bonferroni gives a lower bound from any odd truncation. For \(j=3\), \(Z_0/Z_\mu\ge1-\mathbb E_\nu e_1+\mathbb E_\nu e_2-\mathbb E_\nu e_3\). As a synthetic example 2 equal \(q_i=3/5\) give first moment \(6/5\) but strict lower margin \(4/25\). The exact tilt also has \(\partial_{\log\mu}\log Z_\mu=\mathbb E_\nu e_1\) and nonnegative second derivative \(p\,\mathbb E_\nu\sum_i q_i(1-q_i)+\operatorname{Var}_\nu(e_1)\); a first-moment endpoint below \(1\) suffices for an octave gap, but is not necessary. No positive native-law margin has yet been shown.

The modular-free BigInt replay verifies exact factorial moments and every odd/even bound. These are algebraic fixtures, not physical gauge configurations.
