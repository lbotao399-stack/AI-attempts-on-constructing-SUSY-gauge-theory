# C15: scalar-pressure inflation controls gauge-mixture tails and resolves index sectors

Use the 13:42 positive multi-affine activity polynomial on the actual mixed-Weyl frame and one original gauge fiber, with untreated gauge measure \(d\mu_g\) before multiplying by the vacuum Pfaffian. Denote by \(\mathbf u\) the actual charge-pair activities and define the normalized joint law on gauge fields and occupied pair sets by density proportional to
\(a_I(U)\mathbf u^I\,d\mu_g(U)\). In particular the probability measure on \(U\) is the actual scalar tilt, not a vacuum replacement. We assume the denominator \(\int F_U(\mathbf u)d\mu_g\) is nonzero. Define \(I_i=1_{\{i\in I\}}\), \(p_i(U)=\mathbb E[I_i\mid U]\) and \(m_i=\mathbb E I_i\).

## Exact index activity
Let \(q(U)=\tfrac12(h_+(U)-h_-(U))\), one half of the operator's lattice index in these charge-pair conventions. The coefficient selection at each fixed \(U\) gives
\[
 |I_+|-|I_-|=q(U) \quad\text{on all nonzero weights}.
\]
For any \(\zeta\ne0\) multiply plus activities by \(\zeta\) and minus activities by \(\zeta^{-1}\). Then the original fixed-field pressure changes by exactly \(\zeta^{q(U)}\), with the convention that unsupported fields remain zero. After original gauge integration its Fourier coefficients on \(|\zeta|=1\) give the individual nonnegative sector pressures, without inserting any external normalization or choosing a continuum theta-angle convention. In particular the chirality-weighted intrinsic covariance at fixed \(U\) is *identically zero*; in the gauge mixture
\[
 \sum_j \sigma_j\,\operatorname{Cov}(I_i,I_j)
   =\operatorname{Cov}_{\pi}(p_i(U),q(U)),\qquad
 \operatorname{Var}\!\left(\sum_j\sigma_j I_j\right)=\operatorname{Var}_{\pi}(q(U)).
\]
Here \(\sigma_j=\pm1\) for the chirality, and \(\pi\) is the actual scalar gauge tilt. This identifies a precise part of the missing connected response as index fluctuations; it does not identify all absolute row sums with index fluctuations.

## Inflation budget for gauge covariance of any local dictionary
For a set \(J\) of retained pairs put \(N_J=\sum_{j\in J}I_j,\ S_J(U)=\mathbb E[N_J\mid U]\). Inflate the activities only in \(J\) by \(e^t\) at fixed field and fixed original gauge fiber; let
\[
 R_J(t)=
 \frac{\int F_U(\mathbf u\,e^{t1_J})d\mu_g(U)}
      {\int F_U(\mathbf u)d\mu_g(U)}
 =\mathbb E e^{tN_J}.
\]
The ratio is of the original positive scalar polynomial, with no factorization across independent gauge fields. For \(t>0\) still in the positive-terminal interval it is a physical auxiliary-terminal observable and Jensen gives \(\mathbb E_\pi e^{tS_J}\le R_J(t)\). Then for \(0<m_i\le1\),
\[
 \sum_{j\in J}|\operatorname{Cov}_{\pi}(p_i,p_j)|
 \le \mathbb E_\pi[p_i S_J]+m_i\mathbb E_\pi S_J
 \le \frac{m_i}{t}\left(2\log R_J(t)+\log\frac1{m_i}\right).
\]
The last step applies Jensen under \(p_i\,d\pi/m_i\) to the first expectation, using \(p_i\le1\), and under \(\pi\) to the second. If \(m_i=0\) the left side is zero. Thus a uniform local inflation budget bounds the omitted signed gauge covariance row with no size factor from the local dictionary; rare occupations have the explicit \(m_i\log(1/m_i)\) gain. This is sufficient, not necessary; a global inflation ratio could be extensive even if fluctuation covariances were short-ranged.

The same budget gives \(\Pr(N_J\ge x)\le e^{-tx}R_J(t)\) under the **actual gauge mixture**, without comparing a center separately on each history. On the full mixed frame \(N\ge|q(U)|\), hence the same criterion controls the index tail of the actual scalar gauge tilt. With a second positive inflation one gets uniform fixed-order moments on any such tested set by \(x^k\le k! t^{-k}e^{tx}\); this is compatible with the conditional Poisson-binomial estimate of 14:12. To genuinely close C15 one still needs the cutoff-uniform pressure ratio (or suitable decay for distant \(J\)) in the original fibers. Finite rank alone supplies only a trivial \(R_J(t)\le e^{t|J|}\); do not turn it into a uniform extensive estimate.

The exact checker compares joint expectations, Laurent index weights, and scalar-inflation derivatives using unnormalized positive sums and rational activity histories. These are algebraic fixtures, not physical gauge samples.

Replay: 3,360 exact integer checks on tilted occupation histories, including charge-weighted covariance and tail-inflation identities.
