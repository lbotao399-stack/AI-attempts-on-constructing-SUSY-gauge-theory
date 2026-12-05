# Holomorphic native mass-contact jet on the weighted thickness chart

Take the same two actual gauge histories, same AP Wilson operator and same separated on-site mass probes as in RG_NATIVE_SAME_HISTORY_WEIGHTED_THICKNESS. Fix any admissible light real center \(\mu_0\), with lattice mass \(m_N=\mu_0/N\). Continue only the common mass to \(m_N=(\mu_0+z)/N\); the links and all source dictionaries remain fixed during this variation. This is analyticity in the actual bare mass parameter, not in a tuned mass coordinate or in the measure of sampled gauge fields.

For the cyclic four-dimensional metric put \(k(a,b)=(1+d(a,b))^{-3}\). Ball counts give \(\sup_a\sum_w k(a,w)\lesssim N\). For each term in \(\sum_w k(a,w)k(w,b)\) at least one distance is \(d(a,b)/2\) or greater. Split according to which leg is longer and sum the short leg without restrictions, yielding
\[
  \sum_w k(a,w)k(w,b) \le C N\, k(a,b).
\]
At the center the weighted-thickness result gives \(\|G_U(a,b)\|\le C_1k(a,b)\), as well as the same bound for \(V\). Consequently the true inverse
\[
 G_U(z)=G_U(0)\sum_{j\ge0}[-(z/N)G_U(0)]^j
\]
exists holomorphically in a common disk \(|z|<2\rho\) independent of the cutoff, by choosing \(\rho>0\) small enough once for the admissible chart. The formula follows from the exact mass shift \(D_U(z)=D_U(0)+(z/N)I\). Induction using the preceding convolution bounds its point kernel by \(2C_1k(a,b)\) on a slightly smaller closed disk of radius \(\rho\), keeping all AP phases in the actual products.

Since \(D_U(z)-D_V(z)\) is mass independent, repeat the original exact two-history resolvent identity throughout the disk, now using the complex-mass kernel bound. The resulting native separated mass source contact retains
\[
 \sup_{|z|\le\rho}|H_U(z)-H_V(z)|
 \le C_\delta N^{-6}\mathcal T_{x,y}(U,V).
\]
There is no conjugation in the separated trace product defining \(H(z)\). It is therefore holomorphic rather than merely real differentiable. Cauchy's estimate proves at the same history
\[
 \left|\partial_\mu^j(H_U-H_V)(\mu_0)\right|
 \le j!\rho^{-j} C_\delta N^{-6}\mathcal T_{x,y}(U,V)
 \qquad(j\ge0).
\]
In particular the signed light contact itself and its entire finite renormalized bare-mass jet are controlled in the original \(N^{-6}\) units by the same spatial thickness, rather than comparing different endpoint fields. Central contact signs are as in the parent result; the derivative estimate by itself supplies no slope sign, critical mass proof, or physical Gibbs typicality. Differentiating a gauge average would still require its native covariance term.

A standalone extension of the actual 144-dimensional AP Wilson finite-field replay checks four genuine mass Taylor orders, including inverse recurrence, mixed exact two-history insertions, and the ordered full separated contact telescoping in that same gauge pair. It passes 248,836 additional exact comparisons. The analytic Cauchy radius comes from the proof, not from finite checks.
