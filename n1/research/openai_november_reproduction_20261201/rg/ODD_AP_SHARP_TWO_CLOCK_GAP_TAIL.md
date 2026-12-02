# Sharp relative marked-gap cutoff from two ordinary AP clocks

Let \(H(k)>0\) be the native positive odd-source clock and \(K_N(k,g)=e^{-kg}+e^{-(N-k)g}\) its two-image gap kernel, absorbing the common gap measure into \(\mu_N\). For \(r<t\le N/2\) use the normalized measure \(\nu_t(dg)=K_N(t,g)\mu_N(dg)/H(t)\) and
\[
q(g)=\frac{K_N(r,g)}{K_N(t,g)}=\frac{\cosh((N/2-r)g)}{\cosh((N/2-t)g)},\qquad
\rho=\int q\,d\nu_t=H(r)/H(t).
\]
The function \(q\) increases strictly away from \(q(0)=1\): differentiate \(\log q\) and use that \(k\tanh(kg)\) increases in \(k\ge0\). For any \(B>0\) the discarded relative signal obeys
\[
\nu_t(g\ge B)\le \min\{1,(\rho-1)/(q(B)-1)\}.
\]
This is optimal given the ratio alone. If \(\rho\le q(B)\) a probability measure on \(0,B\) attains equality; otherwise an atom at \(q^{-1}(\rho)\ge B\) attains one. If zero gaps are excluded, small positive gaps approximate the two-point bound. Since \(q(g)\ge\cosh((t-r)g)\), a certified ratio upper \(\bar\rho\) gives omitted mass at most \(\epsilon>0\) with \(B\ge (t-r)^{-1}\operatorname{arcosh}(1+(\bar\rho-1)/\epsilon)\), taking strictly positive \(B\).

This is a bound on the fraction of the original nonzero marked signal, independent of any absolute Gibbs energy quantile. The positive gap measure still contains the common thermal weighting and both AP arcs. The bound does not determine the absolute physical signal or the sign of a difference of sources. Certification needs a native ratio upper, or a separate marked estimate; no ratio is supplied here.
