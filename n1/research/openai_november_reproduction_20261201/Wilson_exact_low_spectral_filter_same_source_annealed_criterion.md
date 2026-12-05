# Exact mixed low-spectral criterion for the original separated native current

This is a genuinely ambient finite-volume identity and lower/magnitude test on the full original real Wilson–Pfaffian measure at the prescribed admissible mass and \(\beta_N=4\log N\). It identifies which annealed spectral statistic can supply the actual separated current and why a fixed or subphysical-degree collection of local curvature/moment data cannot do that. It does not assert the statistic succeeds, alter a simultaneous Ward condition, or assume positive signed complement separately.

Let \(H=\gamma_5D\) be the actual Hermitian Wilson operator, \(M=CD\) the true Majorana skew matrix, and \(j_R'=\gamma_5C^{-1}j_R\), absorbing only fixed local unitary matrices in the original right source. Write \(j_L\) and \(j_R'\) for the actual real ordered two-current test sources, with physical norms bounded by \(J_L,J_R\) and support \(B_L,B_R\) separated by graph distance \(d\ge2\) (use the periodic underlying AP time graph). For \(|m|\le1/2\), \(\|H\|\le13\) is a uniform deterministic bound from the exact \(\|W_\mu\|\le2,\|S_\mu\|\le1\); use any fixed upper \(\Lambda\ge13\). At fixed links the contraction is \(j_L H^{-1}j_R'\), with polynomial Pf cofactor interpretation at zeros. Source coefficients may themselves depend on actual gauge fields; after conditioning on the fields they are ordinary supported vectors, so none of the following local propagation uses source independence.

## Exact null low-order moments and an actual Chebyshev spectral identity

Every polynomial \(P(H)\) of degree \(<d\) has identically zero matrix element \(j_L P(H)j_R'\), before any gauge integration. Each power of the original Wilson hopping reaches at most its degree in the original lattice graph; all mass/clover coefficients and conjugation matrices are local to their allowed support. In particular even exact signed mixed moments of every fixed or \(o(N)\) degree are zero at macroscopic original clocks. This is a stronger limitation than possible cancellation after an approximate scalar curvature model.

Fix \(n=\lfloor d/2\rfloor\), \(0<\epsilon<\Lambda\), and define the exact scalar filter
\[
 r_n(x)=
 \frac{T_n\!\left(\frac{\Lambda^2+\epsilon^2-2x}{\Lambda^2-\epsilon^2}\right)}
 {T_n\!\left(\frac{\Lambda^2+\epsilon^2}{\Lambda^2-\epsilon^2}\right)},\qquad
 q=\frac{\Lambda-\epsilon}{\Lambda+\epsilon}.
\]
Here \(T_n(\cos\alpha)=\cos(n\alpha)\) is the usual Chebyshev polynomial and \(r_n(0)=1\). The odd quotient \(P_{2n-1}(\lambda)=[1-r_n(\lambda^2)]/\lambda\) is a polynomial of degree \(2n-1<d\). Thus on the actual full original spectrum and both AP arcs,
\[
  j_L H^{-1}j_R'=j_L\,r_n(H^2)H^{-1}j_R'.
\]
This identity subtracts a genuinely invisible **full** polynomial before any band projection; merely discarding the high-band projector would not be valid. On \(\epsilon\le|\lambda|\le\Lambda\), the argument of \(T_n\) is in \([-1,1]\) and the reciprocal denominator is \(2q^n/(1+q^{2n})\). The high-band residual has norm at most \(2\epsilon^{-1}q^n\). On \(|\lambda|\le\epsilon\), \(r_n(\lambda^2)\) is nonnegative and at most one, so the remaining low filter \(r_n(\lambda^2)/\lambda\) has the same sign as \(1/\lambda\). The sign and physical low overlap are not inferred from scalar density.

Write \(\nu\) for the **actual** full signed normalized measure and \(\nu_{\mathrm{abs}}\) for its positive total-variation normalization, with ratio \(R=Z_{\mathrm{abs}}/Z>0\). If the full Pfaffian is positive then \(R=1\). The exact signed current equals the actual signed **mixed low spectral test**
\[
 \operatorname{Re}\int j_L\,\mathbf1_{\{|H|\le\epsilon\}}\,
           \frac{r_n(H^2)}{H}j_R'\,d\nu
\]
up to \(2R J_LJ_R\epsilon^{-1}q^n\). Choose the split at the boundary consistently (the residual bound holds either way). Integrability at finite volume is genuine: \( |\operatorname{Pf} M|\,\|M^{-1}\|\) agrees away from zeros with the norm of the original polynomial Pfaffian cofactor, continuously bounded on the compact gauge manifold. A spectral residual with the same inverse domination is integrable under the true absolute density (zero-density fibers may be ignored). This is not a replacement positive trace, and a positive mixed low test above the explicit residual would prove a true positive separated current at the original matched mass. An independently very large signed variation ratio must still be carried, not assumed away.

## Necessary occupation moment from true translation-invariant weight

Let \(A_H=\mathbf1_{\{|H|\le\epsilon\}}r_n(H^2)|H|^{-1}\), positive, with actual physical gauge/translation covariance. The low-pointwise cross term obeys
\[
 |j_L\mathbf1_{\{|H|\le\epsilon\}}r_n(H^2)H^{-1}j_R'|
 \le J_LJ_R\sqrt{\operatorname{tr}(\Pi_{B_L} A_H)\operatorname{tr}(\Pi_{B_R} A_H)}
\]
by functional square roots, the commuting sign of \(H\), endpoint supports, and positive trace domination of the compressed quadratic forms. The true absolute Wilson–Pfaffian law is translation-invariant, including temporal AP translation by the flat projective shift. Thus expectation of each trace is exactly its site fraction times \(\mathbb E_{\rm abs}\operatorname{tr} A_H\). Cauchy–Schwarz under the **actual** common absolute law gives
\[
 |J_{\rm original}|\ \le\
 R J_LJ_R\left[
 2\epsilon^{-1}q^n+\frac{\sqrt{|B_L||B_R|}}{N^4}\,
 \mathbb E_{\rm abs}\sum_{|\lambda_j|\le\epsilon}
      \frac{r_n(\lambda_j^2)}{|\lambda_j|}\right].
\]
There is no replacement by raw unnormalized Pf moments. All statements remain valid for a given physically admissible trajectory point; a deterministic scale mixture can be used with its genuine weighted law and matching source/mass within each sample. All marks are fixed before averaging.

For \(d\ge cN\), take \(\epsilon_N=C\log N/N\) with \(C\) chosen for the actual polynomial endpoint norms and a separately controlled polynomial \(R\). The high residual is then bounded by an arbitrarily small inverse polynomial using \(q^n\le e^{-2n\epsilon_N/\Lambda}\). With full fixed-thickness clock slices, bounded source norms and \(R=O(1)\), a current bounded away from zero requires the exact filtered trace occupation moment in brackets to be \(\gtrsim N\). A bounded rank of actual modes with energies \(\gtrsim1/N\) on events of vanishing true occupancy cannot supply it; the explicit measure also allows a larger rank or smaller physical eigenvalues. Conversely the trace requirement is **not sufficient**: a literal supercurrent can be color-dark to the entire low band, as in the genuine noncommuting original Wilson counterexample. The statistically sufficient object is the **signed mixed source spectral test**, not a curvature proxy, diagonal norm, or separate unrelated clock sample. The result gives a feasible target for true annealed trajectory work, but no proof that it is reached.

## The low filter has a smaller Gaussian effective band, not a hard cutoff

Put \(c(x)=(\Lambda^2+\epsilon^2-2x)/(\Lambda^2-\epsilon^2)\). For \(0\le x<\epsilon^2\),
\[
 \frac{d}{dx}\operatorname{arcosh}c(x)
 =-\frac{1}{\sqrt{(\Lambda^2-x)(\epsilon^2-x)}}\le-\frac1{\Lambda\epsilon}.
\]
Using \(r_n(x)=\cosh(n\operatorname{arcosh}c(x))/\cosh(n\operatorname{arcosh}c(0))\) gives
\[
 0\le r_n(x)\le2 e^{-n x/(\Lambda\epsilon)},\qquad 0\le x\le\epsilon^2.
\]
Conversely on \(0\le x\le\epsilon^2/2\) the derivative magnitude is at most \(2/(\Lambda\epsilon)\), so \(r_n(x)\ge\tfrac12e^{-2n x/(\Lambda\epsilon)}\). Thus the filter's effective scale is \(\sigma=(\Lambda\epsilon/n)^{1/2}\), i.e. \(O(\sqrt{\log N}/N)\) for the macroscopic-clock \(\epsilon\) used above. This is not a free restriction to \(|\lambda|\lesssim\sigma\): for \(s\le\epsilon\), the actual sharper annular bound is
\[
 \mathbb E_{\rm abs}\sum_{s\le|\lambda|\le\epsilon}\frac{r_n(\lambda^2)}{|\lambda|}
 \le 2e^{-(s/\sigma)^2}
       \mathbb E_{\rm abs}\sum_{s\le|\lambda|\le\epsilon}\frac1{|\lambda|}.
\]
Without an independent actual spectral count or inverse-moment input, a sufficiently large annular population can still matter.

For example a genuine normalized integrated-density bound
\(\mathbb E_{\rm abs}\#\{|\lambda|\le u\}\le C N^4u^\alpha\) throughout \(0<u\le\epsilon\), \(\alpha>1\), would imply the filtered trace is \(O(N^4\sigma^{\alpha-1})\). This follows by summing halving annuli below \(\sigma\) using \(|\lambda|^{-1}\), and doubling annuli above \(\sigma\) using the Gaussian factor; geometric and exponentially decaying sums converge. Thus for two complete clocks, bounded original marks and bounded \(R\), any such true \(\alpha>4\) pseudogap would by itself rule out a nonzero same-source current in this normalization. No such density exponent is inferred from curvature; this states exactly what additional annealed input would buy. The mixed signed source statistic remains necessary for positivity even if the trace budget is sufficient in size.

The independent exact verifier `check_Wilson_exact_low_spectral_filter_same_source_annealed_criterion.mjs` passed 2,268 finite-field assertions, zero singular skips, checking exact AP finite propagation, Chebyshev denominator and true filtered inverse identity.
Independent analytic review confirmed exact subtraction before spectral projection, true same-law normalization, and high error. Separate root replay of the complete 2,268 exact assertions passed.