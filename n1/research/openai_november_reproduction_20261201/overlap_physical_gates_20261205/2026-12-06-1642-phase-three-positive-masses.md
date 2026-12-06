# Complex overlap Pf phase from three true positive masses

At the literal history put \(a_i=h_i+m^2(1-h_i)\), \(t=\mu^2\), \(z^2=(m^2+it)/(1+it)\), using one \(a_i\) per skew singular pair. The continuous oriented \(k=2\) phase is \(\phi=\frac12\sum_i[\arctan(t/a_i)-\arctan t]\), including angle \(\pi/2\) before the factor \(1/2\) when \(a_i=0\). Use the three positive masses \(m_j^2=(m^2+jt)/(1+jt)\) for \(j=1,2,3\) and fixed-history positive \(p_j=|\mathrm{Pf}(C D_{m_j})|\). Define \(L=-\frac52\log p_1+4\log p_2-\frac32\log p_3\). No trace differentiation, reweighting into separate histories, or source change is required.

Precisely,
\[
\phi=L-\tfrac n2 d(t)+\tfrac12\sum_i d(t/a_i),\quad
d(q)=\arctan q-r(q),\quad
r(q)=-\tfrac52\log(1+q)+4\log(1+2q)-\tfrac32\log(1+3q).
\]
Indeed the three coefficients sum to zero, so the singular terms \(\log a_i\) cancel in the physical Pf combination. The ratio identity for each mass introduces exactly the constant involving \(r(t)\). At \(a_i=0\) the limiting expression is finite because the three logarithmic coefficients sum to zero. The three-mass fit cancels the quadratic term:
\[
d'(q)=\frac{10q^2}{(1+q^2)(1+q)(1+2q)(1+3q)},\quad
0\le d(q)\le\min\left\{\frac{q^2}{1+q^2},\frac{10}{3}q^3\right\}.
\]
For the first upper bound compare derivatives, using \((1+q)(1+2q)(1+3q)-5q(1+q^2)=1+q+11q^2+q^3\ge0\); the second follows from the denominator bound. Thus the residual above the real-mass observable and the deterministic constant is between 0 and \(Q_\mu/2\), where \(Q_\mu=\sum_i t^2/(a_i^2+t^2)\). On hard \(a_i\ge a_*>0\) its total is \(O(n\mu^6/a_*^3)=O(N^{-2})\) for \(\mu\asymp N^{-1}\), \(n\asymp N^4\).

A sharper vacuum-normalized form is essential at physical \(\mu\asymp1/N\). Directly \(d'/g'\le5/6\) for \(g(q)=q^2/(1+q^2)\), since \((1+q)(1+2q)(1+3q)-6q(1+q^2)=1+11q^2\). As \(a_i\le1\), \(q_i=t/a_i\ge t\), and the exact constant cancels the vacuum part. Hence
\[
0\le\phi-L\le\tfrac5{12}\widehat Q_\mu,\qquad
\widehat Q_\mu=\sum_i[g(q_i)-g(t)]=\partial_{\log\mu}\log\widehat P_\mu,\quad
\widehat P_\mu=P_{\mu,2}(1+\mu^4)^{-n/4}.
\]
In particular \(a_i=1\) produces precisely zero residual. This subtraction avoids a raw extensive vacuum count of order \(n\mu^4\), which need not go to zero.

For any common nonnegative mark \(b\) with finite nonzero native tilted normalizer, let \(\mathbb E_b\) be the true \(bP_{\mu,2}\) law (also \(b\widehat P_\mu\) after normalization) and \(B_\pm=\mathbb E_b e^{\pm L}\), the *same* law for both. Independent copies and \(\cosh x\ge1+x^2/2\) give \(\operatorname{Var}_b L\le B_+B_--1\). With \(\widehat R_b=\widehat Z_{b,\lambda\mu}/\widehat Z_{b,\mu}\) and \(c_\lambda=\log\lambda\,(1+\mu^4)/(1+\lambda^4\mu^4)\), one has \(\mathbb E_b e^{c_\lambda\widehat Q_\mu}\le\widehat R_b\). Indeed with \(u=\mu^4\), a count summand is \(u(1-a_i^2)/[(a_i^2+u)(1+u)]\), and its value at \(v\ge u\) is at least \((1+u)/(1+v)\) times its value at \(u\). Integrate the exact logarithmic-scale pressure derivative. It follows that \(\mathbb E_b\widehat Q_\mu^2\le 2(\widehat R_b-1)/c_\lambda^2\).

For \(\theta_0=\mathbb E_bL\) and a real original signed mark \(J\), put \(b=|J|\). The difference between \(\int J P_{\mu,2}\) and \(\Re[e^{-i\theta_0}(1+\mu^4)^{n/4}\int J\,\mathrm{Pf}(CD_z)]\) has absolute value at most
\[
\frac{Z_{b,\mu}}2\left[\sqrt{B_+B_--1}
+\frac5{12c_\lambda}\sqrt{2(\widehat R_b-1)}\right]^2 .
\]
Only a deterministic global phase is removed, no configuration-dependent rephasing and no division by a cancelling signed mark. This is a sufficient original-phase criterion, not an estimate of smallness; the leading UV log of \(p_j\) also cannot be converted into independent mass averages. The companion JS performs 19,440 exact arithmetic checks of the rational derivative certificates (including the sharper vacuum-normalized bound).
