# Growing compensated pressure controls the annealed local spectral trace

The pathwise determinant derivative for X3 contains the nonnegative local trace
\[
 L_e(U)=\operatorname{Tr}\big[W_e\,|D|(|D|^2+r^2)^{-1} W_e\big],\qquad r=m/\sqrt{H_k},\quad H_k=\sum_{j=1}^k\frac1j.
\]
Here the trace uses the literal original AP overlap spectrum, and \(W_e\) is a fixed exponential scalar spatial-temporal weight near the edge. The scales \(m'>m\) below are positive auxiliary regulator levels in a partition-ratio estimate, not a physical target or a changed massless gate.

Write \(Z(m)\) for the actual positive normalizer with \(G_k(m)\), holding the value of \(k\), AP, gauge law and cutoff fixed. For the single-slot contribution \(f_m(s)=\frac14\log(s^2h_k(m^2(s^{-2}-1)))\), its exact logarithmic mass derivative is
\[
 \partial_{\log m}f_m(s)
 =\frac12\prod_{j=1}^k\frac{jx}{1+jx},\qquad x=m^2(s^{-2}-1).
\]
This extends to \(s=0\) with derivative \(1/2\). It follows from \(x I'_k(x)=\prod_j jx/(1+jx)\) for \(I_k=\log h_k\). The expression is nonnegative at all \(s\); when \(x\ge H_k\), it is at least \(1/(2\exp(1))\) by \(\log(1+u)\le u\).

For \(0<t\le1/2\), let \(m_t=4\max(m,t\sqrt{H_k})\), assuming \(m_t\le1\) to stay in the original positive mass interval. For each \(s\le t\) and \(m'\in[m_t/2,m_t]\) we have \(x\ge3H_k\) since \(1-s^2\ge3/4\). Thus the literal singular count \(N_U(t)\), with multiplicity and including kernel slots, obeys
\[
  N_U(t)\le \frac{2\exp(1)}{\log 2}\log\frac{G_k(m_t;U)}{G_k(m;U)}.
\]
Integrating in the original \(G_k(m)\)-weighted ensemble and using concavity of \(\log\) gives \( \mathbb E_m N_U(t) \le C\log[Z(m_t)/Z(m)] \). In fact \( \mathbb P_m(N_U(t)\ge n)\le [Z(m_t)/Z(m)] e^{-cn}\) by the same pointwise comparison. The proof uses neither a density of independent low singulars nor a lower estimate on the bare massless determinant.

For \(m\le1/16\), use dyadic \(t_j=2^j r\) for \(j=0,\ldots,J\), where the last scale is the largest \(t_j\le1/(4\sqrt{H_k})\). On the lowest band the trace has weight at most \(1/(2r)\), on each band \((t_{j-1},t_j]\) it has weight at most \(2/t_j\), and for all remaining slots the weight is \(O(\sqrt{H_k})\). Original torus translations, with the compensating AP sign frame, make the expectation of the local spin-color diagonal trace independent of site. Therefore
\[
 \mathbb E_m L_e
 \le C\left[\sqrt{H_k}
   +\frac1{V}\sum_{j=0}^{J}\frac{\log[Z(m_{t_j})/Z(m)]}{t_j}\right]
\]
uniformly in \(e\). The sum of the squared exponential site weights is bounded uniformly; exact zeros counted on the right contribute zero to \(L_e\).

This converts the pressure comparison on the original translation-invariant law into a local trace estimate and a spectral-count tail criterion. In particular a proved \(O(Vt^{1+\eta})\) bound for the pressure increments on the microscopic bands would yield a summable small-band contribution for any \(\eta>0\), whereas a scale-independent \(O(V/\beta)\) loss leaves an inverse microscopic factor. This implication is not a proof of the necessary pressure bounds. A deterministic surgery path or a conditional fixed exterior is not the translation-invariant law \(\mathbb E_m\); estimating that path additionally requires a change-of-law or genuinely conditional comparison. No score credit is claimed.
