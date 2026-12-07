# X3: exact native Pf logarithmic derivatives produce an infrared spectral counter

Keep the original dense slab AP comparison with two macroscopic pinned spacers, native uniform gaps at joint/isolated Wilson-sign endpoints, actual product bare chart factors, and literal mass \(m=m_0=c/N>0\) with c in a positive compact interval. This is a statement about a derivative combination of the *original* physical mass family, not a change of action, source or normalization. The derivative combination is pointwise before any gauge-law integration.

**Algebraic removal of the ultraviolet part.** On every true gauge history set \(H=\gamma_5D\), \(s=\log m\), \(P(m)=\operatorname{Pf}(C D_m)>0\). Exact GW gives \(D_m^\dagger D_m=m^2+(1-m^2)H^2\). With
\[
 p_m(t)=\frac{m^2(1-t^2)}{m^2+(1-m^2)t^2}
\]
we have \(\partial_s\log P=\frac12\operatorname{Tr} p_m(H)\), including protected kernel modes and the unmodified free reference. Since \(\partial_s p_m=2p_m(1-p_m)\), for j≥1
\[
 J_j(m):=\tfrac12\prod_{h=1}^{j-1}\left(1-\frac{\partial_s}{2h}\right)\partial_s\log P(m)
    =\tfrac14\operatorname{Tr}p_m(H)^j .
\]
At j=2 this is exactly \(\frac14(2\mathbb E[K\mid U]-\operatorname{Var}(K\mid U))\) for the true conditional degree law, so the leading ultraviolet Bernoulli susceptibility has canceled. Higher powers follow recursively, without identifying a derivative of a normalized gauge expectation with a fixed-history cumulant. For fixed j, eigenvalues in a fixed positive high spectral band contribute \(O(N^{4-2j})\), but the following sharper construction suppresses all eigenvalues outside a genuine \(1/N\) window without assuming a spectral density bound.

**Exact derivative counter at the physical scale.** Fix constants \(0<a<b\) and a threshold t0 strictly between \(1/(1+b^2)\) and \(1/(1+a^2)\). Let \(\ell=\lceil L\log N\rceil\), \(k=\lceil \ell t_0\rceil\), and
\[
 B_\ell(p)=\sum_{u=k}^{\ell}\binom{\ell}{u}p^u(1-p)^{\ell-u}.
\]
This is a polynomial with no constant term (threshold positive) and coefficient absolute sum at most \(3^\ell\) by its binomial expansion. The exact linear combination of native \(J_j,\ j\le\ell\), with these polynomial coefficients is
\[
 I_{\ell}(m)=\tfrac14\operatorname{Tr} B_\ell(p_m(H)).
\]
On every physical overlap spectrum \(|t|\le1\), the filter is monotone decreasing in |t|, is in [0,1], and at \(t=0\) is exactly 1. Uniform elementary binomial Chernoff bounds with a fixed positive gap to \(t_0\) give \(B_\ell(p_m(t))\ge1-e^{-\kappa\ell}\) for \(|t|\le a m\), and \(B_\ell(p_m(t))\le e^{-\kappa\ell}\) for \(|t|\ge b m\). Thus \(4I_\ell\) is bracketed by the original soft spectral counts at these two scales, with absolute errors at most \(O(N^4e^{-\kappa\ell})\); choose L large for any desired inverse power. This uses derivatives at the *literal* native mass, not an evaluation on a substituted reader or a different chart.

**Cutoff-uniform original joint-versus-isolated contrast.** On the same gauge history put joint-plus-free on one side and the two exact isolated native histories on the other. Use the parameter-independent two-copy Hermitian lift of the retained soft box from the previous proof, with \(d=N/(A\log N)\) and rank \(r=O(\log^4 N)\). Approximate only the cross hard resolvent blocks with arbitrarily inverse-power error on a fixed complex \(s-s_0\) disk \(|s-s_0|\le R\), small enough that \(m=m_0e^{s-s_0}\) lies in the verified mass disk. On that disk the exact original oriented log Pf contrast is the analytic sum of the two determinant contrasts at \(z=\pm im/\sqrt{1-m^2}\), times 1/4; constants and the equal-dimensional \(\log(1-m^2)\) factor cancel. The lifted Hermitian operators are not assumed GW, but the same determinant representation defines their comparison, so all logarithmic derivatives of their trace functions are legitimate. The hard deletion error here can be chosen \(N^{-K}\) with K arbitrarily large before taking derivatives.

To ensure the \(\ell\)-dependent derivative combination does not lose that accuracy, by Cauchy the error of the order \(q+1\) derivative is \((q+1)! R^{-q-1}O(N^{-K})\). For \(J_j\), the coefficient of the derivative of order \(q+1\) is half the elementary symmetric coefficient \(e_q((2h)^{-1}:1\le h<j)\), up to sign. Bounding \((q+1)!\le j\,j^q\) for \(q<j\) gives total amplification at most
\[
 \frac{j}{2R}\prod_{h=1}^{j-1}\left(1+\frac{j}{2Rh}\right)\le C_R^j.
\]
The last estimate follows by bounding the product by the integer binomial coefficient with upper argument \(j+\lceil j/(2R)\rceil\). Include the Bernstein coefficient bound \(3^\ell\); since \(\ell=O(\log N)\), choosing A, hence the hard accuracy K, large relative to L controls the full filtered error by arbitrary inverse power.

For either lifted auxiliary spectrum the same \(p_m(t)\) is decreasing on \(0\le t^2\le1\). Outside \([-1,1]\) it is negative but \(|p_m(t)|\le m^2/(1-m^2)\) for all real t; the raw Bernstein polynomial there has magnitude at most \(2^\ell (2m^2)^k(1+2m^2)^\ell\), superpolynomially small even times the entire dimension. Thus replace it by zero outside \([-1,1]\) for this comparison only. The clipped even spectral function is bounded by 1 with total variation 2 independent of N and \(\ell\). The lifted Hermitian pair differs by rank at most \(2r\); rank interlacing and integration against the scalar total variation give trace difference \(\le4r\). Hence on every original admitted same history,
\[
 |I_{\ell,AB}+I_{\ell,0}-I_{\ell,A}-I_{\ell,B}|\le C(\log N)^4 .
\]
Writing \(n_U(a)=\#\{|\lambda(H_U)|\le am\}\), this gives bilateral sharp-scale comparisons, e.g.
\[
 n_{AB}(a)+n_0(a)\le n_A(b)+n_B(b)+C(\log N)^4,
\quad
 n_A(a)+n_B(a)\le n_{AB}(b)+n_0(b)+C(\log N)^4 .
\]
Constants depend on the fixed a,b and on the physical geometry, not on the gauge history or N. Integrating the filtered derivative comparison under the very same true joint law is valid without removing gauge-law drift between differing normalized measures. Further, with the true time-slab log-likelihood bound \(O(\log^4N)\), an isolated-product probability estimate for its \(b\)-window count exceeding L transfers to the genuine joint \(a\)-window event with O(log⁴N) threshold slack and factor \(\exp[C(\log N)^4]\); no strong such isolated probability estimate is assumed. Neither an equality of sharp counts at an untested threshold, nor all-good prevalence, nor a signed odd or full Ward hypothesis is established. No scoring credit.

Exact algebra replay: 50 quartic-pair mass factors over F_1009, taking a truncated formal log of a+b exp(2s) then applying the full derivative recurrence through J_12. All 600 coefficients agreed with p^j. This checks the replacement-free mass-filter algebra, not the geometry or gauge probabilities.
