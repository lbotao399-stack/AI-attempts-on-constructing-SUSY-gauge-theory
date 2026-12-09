# Bounded soft-likelihood test in the original compact heatbath

Let \(P\) and \(Q\) be the actual massless and positive-mass normalized adjoint overlap measures, with the same gauge action, AP boundary conditions and collar. Write \(Q=\omega Q^\perp+(1-\omega)Q^+\), where \(Q^\perp\) charges the massless-Pf zero set and \(Q^+\) is restricted to its complement. Assume both nonzero normalizers on the common support. Put \(r=dQ^+/dP\) and \(G=\log(p_m/p_0)\) on that support; every pair difference of \(G\) equals the corresponding difference of \(\log r\). No inequality below discards \(\omega\). Use \(H^2(P,Q)=2(1-\operatorname{Aff}(P,Q))\), where \(\operatorname{Aff}=\int\sqrt{dP\,dQ}\).

## Exact conditional loss and the actual reversible clock

For any reversible original-\(P\) compact update \(K\),
\[
 {\cal E}_K(\sqrt r,\sqrt r)
 =\mathbb E_{U\sim Q^+,\,U'\sim K(U,\cdot)}
       \left[1-\operatorname{sech}\frac{G(U')-G(U)}2\right].
\]
Indeed \((\sqrt{r'}-\sqrt r)^2=(r+r')[1-\operatorname{sech}((\log r'-\log r)/2)]\); detailed balance equates the two terms after integrating with the Dirichlet factor \(1/2\). In particular if \(K\) is the actual independent conditional heatbath on a fixed exterior, the conditional variance of the square root likelihood equals the displayed bounded expectation. If the conditional massive law has singular mass \(\omega_e\), then its squared-affinity deficit is \(\omega_e+(1-\omega_e)\mathbb E[1-\operatorname{sech}(\Delta G/2)]\), with expectation on the common-support mixed pair. The swapped two-draw TV on common support equals \(\mathbb E_{P_e\times Q_e^+}|\tanh(\Delta G/2)|\), by writing both product densities relative to \(P_e\times P_e\). These are exact and do not require an absolute or exponential moment of a log likelihood.

For \(m=a/N\), \(\lambda=m^2/(1-m^2)\), and a patch changing at most \(k\) links, the pairwise native high/soft decomposition at any \(0<u<1\) is
\[
 \Delta G=\Xi_u+O(\delta_u),\qquad
 \Xi_u=\int_0^u\frac{\lambda}{s(s^2+\lambda)}
      [n_{U'}^+(s)-n_U^+(s)]\,ds,\qquad
 \delta_u=C k\lambda u^{-2}(1+|\log u|).
\]
Here \(n^+\) counts positive quaternionic slots at singular value \(\le s\). Both completions are invertible almost surely under the common-support pair law. The high term is the difference of the clipped \(\tfrac12\log((s^2+\lambda)/(s^2(1+\lambda)))\) traces. Its variation and Lipschitz constants are \(O(\lambda/u^2)\) and \(O(\lambda/u^3)\); the native compact rank/trace-tail bound with polynomial degree \(O(1+|\log u|)\) gives \(\delta_u\). The actual bounded loss is comparable to \(\min(1,\Xi_u^2)\) up to two-sided constants and additive \(O(\delta_u^2)\). Signed cancellations take place before truncation.

## Full exterior averaging without a second assumed marginal comparison

Index actual heatbaths by \(b\), their exterior data by \(e_b\), and write \(P_{b,e}=P(\cdot\mid e_b=e)\), \(Q^+_{b,e}=Q^+(\cdot\mid e_b=e)\). Let \(r_{b,e}=dQ^+_{b,e}/dP_{b,e}\) and \(\bar r_b=dQ^+_{e_b}/dP_{e_b}\). Then exactly
\[
 \mathbb E_P\operatorname{Var}_{P_{b,e_b}}(\sqrt r)
   =\int Q^+_{e_b}(de)
      \big[1-\operatorname{Aff}(P_{b,e},Q^+_{b,e})^2\big].
\]
This follows from \(r=\bar r_b(e)r_{b,e}\), including zero-\(\bar r_b\) exteriors by their zero multiplier. The exterior measure is the genuine massive common-support marginal, not a geometric midpoint or an unweighted choice of exterior. The conditional deficit on the right is the original same-exterior bounded pair test above.

Consequently if one independently proves the actual massless variance inequality
\[
 \operatorname{Var}_{P}(f)\le C_{\rm var}
       \sum_b w_b\,\mathbb E_P\operatorname{Var}_{P_{b,e_b}}(f),
 \qquad w_b\ge0,\quad\sum_b w_b=1,
\]
then
\[
 1-\operatorname{Aff}(P,Q)^2
 \le \omega + C C_{\rm var}\sum_b w_b
      \mathbb E_{Q^+_{e_b}}[
         \mathbb E_{P_{b,e}\times Q^+_{b,e}}\min(1,\Xi_{u,b}^2)
           +\delta_{u,b}^2].
\]
This avoids a separate comparison of the two exterior marginals but prices the true clock's inverse gap. If the selected update cannot mix components, the stated global variance inequality may be false; conditional comparison alone does not replace it.

For the same fixed nonnegative local physical source \(X=m^2\operatorname{Tr}\chi|D_m|^{-2}\le Ck\), the \(L^2\) triangle gives
\(\sqrt{\mathbb E_P X}\le\sqrt{\mathbb E_Q X}+\sqrt{Ck}\,H(P,Q)\).
Thus this provides an original-measure route to transfer an annealed physical log gain if the right side of the squared-affinity deficit bound is \(O(1/\log N)\). None of the massive-only pressure \(\omega\), original unrestricted clock inequality, or soft mixed count estimate is shown here. No score or gate changes.
