# A shared cofactor covariance certificate for the physical Ward ratio

Collect the complete original one-history signed readout polynomials \(X=(c_1,c_2,\tau_1,\tau_2,s_1,s_2)\) in fixed original units. Include all contact terms and keep the Pfaffian sign inside these entries. Under a positive reference gauge weight let their mean and covariance be \(\mu,\Sigma\). If the true positive weight differs by a factor \(a\le w\le b\), \(a>0\), its normalized mean lies in
\[
x=\mu+\Sigma u,\qquad u^\top\Sigma u\le\eta^2,\qquad \eta=(b-a)/(2\sqrt{ab}).
\]
Indeed \(\mathbb E[(w-a)(b-w)]\ge0\) bounds \(\operatorname{Var}(w/\mathbb E w)\) by \(\eta^2\), and Cauchy–Schwarz applied to each linear combination of \(X\) gives precisely the ellipsoid (also when \(\Sigma\) is singular). Normalize the common signed vacuum only after this step: multiplying all entries by the same nonzero scalar cannot change determinant signs or their ratio.

For any quadratic readout \(q_A(x)=x^\top A x\), with rational symmetric \(A\), certify \(q_A(x)\le-\delta\) uniformly by any rational \(t\ge0,\delta>0\) satisfying the exact PSD condition
\[
\begin{pmatrix}
t\Sigma-\Sigma A\Sigma&-\Sigma A\mu\\
-\mu^\top A\Sigma&-\mu^\top A\mu-t\eta^2-\delta
\end{pmatrix}\succeq0 .
\]
Evaluate its quadratic form on \((u,1)\). This is root-free and works on the range of singular \(\Sigma\). Take \(A\) for \(-D\) to certify \(D>0\), then for \(P-rD\) and \(lD-P\) to enclose the physical ratio \(P/D\in(l,r)\), where \(P=s_2\tau_1-s_1\tau_2\), \(D=c_1\tau_2-c_2\tau_1\). Both ratio constraints use the same covariance and therefore retain the cancellations of a common normalization or nearly parallel source variations. On a prescribed mass trajectory, replacing \(r,l\) by \(\pm\epsilon_N/N\) gives a finite cofactor target for the original small ratio, if realized uniformly at actual cutoffs.

For an independent-pair readout \(F=X_L^\top A X_R\), its second moment under the product positive reference is exactly \(\operatorname{Tr}(A M A M)\), \(M=\mathbb E(XX^\top)\); no fourth-order same-history mark is needed. Its variance gives a distinct scalar likelihood-error test on the product, using the paired interval \([a^2,b^2]\). Exact rational correlated fixtures establish that the joint ellipsoid can retain sign information lost by separate coordinate intervals. The actual cofactor means, covariance, and physical signed denominator remain to be certified on the native trajectory.
