# B08.5: a bounded four-positive-mass surrogate for the cubic companion

At each same original AP overlap history keep \(a_i=h_i+m^2(1-h_i)\in[0,1]\) per skew singular pair, \(t=\mu^2\le1/2\), and \(m_j^2=(m^2+jt)/(1+jt)\), \(j=1,2,3,4\). Set \(p_j(U)=|\mathrm{Pf}(C D_{m_j}(U))|>0\) at one and the same history; literal source contacts and any ambient mark remain fixed. Define
\[
T(U)=\log p_4-3\log p_3+3\log p_2-\log p_1 .
\]
The circle identity gives \(T=\frac12\sum_i[d(a_i)-d(1)]\), \(d(a)=\log[(a+4t)(a+2t)^3/((a+3t)^3(a+t))]\). This follows from the positive squared massive eigenvalue \((a+jt)/(1+jt)\). Its exact vacuum subtraction is automatic, even at \(a_i=0\). In particular \(d(0)=\log(32/27)\); the hard \(a_i\ge a_*>0\) contribution is \(O(n t^3/a_*^3)\) by the third finite-difference integral \(d(a)=2t^3\int_{[0,1]^3}[a+t(1+\sum u_i)]^{-3}du\).

With \(g(a)=t^3/(a^3+t^3)\), the cubic companion count is \(\widehat Q_{\mu,3}=\sum_i[g(a_i)-g(1)]\). The following exact comparison is cutoff- and history-uniform:
\[
\tfrac1{32}\widehat Q_{\mu,3}\le T\le\widehat Q_{\mu,3}.
\]
For \(a>0\), putting \(x=a/t\), the derivative ratio is
\[
\frac{-d'(a)}{-g'(a)}=
\frac{2(x^3+1)^2}{x^2(x+1)(x+2)(x+3)(x+4)}.
\]
It is at least \(1/16\): write \(P(x)=32(x^3+1)^2-x^2\prod_{j=1}^4(x+j)\); on \(x=1+u\) its ascending coefficients are \(8,-10,173,394,380,176,31\), whose first quadratic is strictly positive; on \(x=(1+u)^{-1}\), \((1+u)^6P(x)\) has positive ascending coefficients \(8,58,343,558,456,192,32\). For \(x\ge1\), the ratio is at most 2 by \(x^3+1=(x+1)(x^2-x+1)\le x(x+1)^2\) and \(\prod_{j=1}^4(x+j)\ge(x+1)^4\). Integrate from \(a\) to 1. If \(a<t\), the upper difference bound follows instead from \(d(a)-d(1)\le d(0)=\log(32/27)\le5/27\) and \(g(a)-g(1)\ge1/2-1/9=7/18\). The endpoint \(a=0\) follows continuously. Ran 48,870 integer comparisons against the rational derivative certificates, separate from the analytic proof.

This gives a real-mass test in the *unchanged* true \(bP_{\mu,2}\) law, \(b\) the original nonnegative weight (e.g. \(b=|J|\) for a signed literal mark). In the preceding original \(k=2\) phase decomposition \(\phi=L+r\) after vacuum normalization with \(L=-5\log p_1/2+4\log p_2-3\log p_3/2\), \(0\le r\le5\widehat Q_{\mu,3}/3\le(160/3)T\). For any \(s>0\) measure just two joint positive moments
\[
 M_\pm=\mathbb E_b \exp(\pm L+sT),\qquad M=M_+M_- .
\]
By Cauchy \(\mathbb E_b e^{sT}\le \sqrt M\), so \(\mathbb E_b T^2\le 2(\sqrt M-1)/s^2\); moreover \(\operatorname{Var}_b L\le M-1\) by the independent-copy \(\cosh\) comparison and \(T\ge0\). Removing only the deterministic phase \(\theta_0=\mathbb E_bL\), the absolute difference between the true filtered signed integral and the real part of the original complex Pfaffian integral (restore known vacuum magnitude) is at most
\[
\frac{Z_{b,\mu}}2\left[\sqrt{M-1}+\frac{160}{3s}\sqrt{2(\sqrt M-1)}\right]^2 .
\]
Use \(1-\cos x\le x^2/2\) and the \(L^2\) triangle inequality. These two moments compare four genuine positive physical masses on each sampled history without changing the underlying \(k=2\) weight or resampling the source. At an exact charged toron resonance \(T\) itself has an order-one contribution from four zero pairs, so this sufficient criterion need not be small uniformly in history. No interacting bound on \(M-1\), gauge-signed relative denominator, or acceptance gate is claimed.
