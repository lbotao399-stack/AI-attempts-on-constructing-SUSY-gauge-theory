# B08.5: bulk scalar-contact cancellation in the literal mixed log

Use the original terminal Gaussian in the fixed-\(\lambda\)-blocking frame of [the local mass calculation](B085_LITERAL_LOCAL_SPURION_TERMINAL_PFAFFIAN_AND_MARK_SCALES.md). This statement is for the body with no additional external rows: the latter retain their actual contact and source jets. Let \(A=D+\alpha P\) and put \(S=A^{-1}\) on the actual regular fields. Write \(p(m)=\operatorname{Pf}[C(m+RAR)]\), \(R=(1-m)^{1/2}\). For two scalar site profiles \(f,g\) with \(m=sf+tg\), the exact one- and two-mark fieldwise logs are
\[
 \ell_f=\tfrac12\operatorname{Tr}f(S-I),\qquad
 \ell_{fg}=-\tfrac12\operatorname{Tr}[(S-I)f(S-I)g],
 \quad \ell=\log p(m).
\]
This does **not** drop the mixed mass contact. Rather, it includes and cancels its explicit local bulk piece. Use the precongruence formula
\(p(m)=\det(1-m)^{1/2}\operatorname{Pf}[C(A+m(1-m)^{-1})]\).
Its three contributions to \(\ell_{fg}\) are
\(-\frac12\operatorname{Tr}(fg)\), \(+\operatorname{Tr}(Sfg)\) from the actual mixed matrix of \(m(1-m)^{-1}\), and \(-\frac12\operatorname{Tr}(SfSg)\). Cyclicity and \([f,g]=0\) give the formula; the sign depends on differentiating the positive-exponent body in its original orientation.

Put \(K_+=\operatorname{Re}S-I\) and \(K_-=(S-S^\dagger)/2\). Since \(A^\dagger=\Gamma A\Gamma\), \(K_+\) is chirality-even Hermitian and \(K_-\) chirality-odd skew Hermitian. The mixed traces vanish by chirality. For nonnegative profiles, this gives the exact separated-scale test
\[
 \ell_{fg}
 =\tfrac12\|f^{1/2}K_-g^{1/2}\|_{\mathrm{HS}}^2
  -\tfrac12\|f^{1/2}K_+g^{1/2}\|_{\mathrm{HS}}^2 .
\]
There are opposite signs, no positivity assertion for the complete response. The GW identity \(\operatorname{Re}D=D^\dagger D\) gives exactly
\[
 K_+=\alpha(1+\alpha)S^\dagger PS-\alpha(S^\dagger P+PS).
\]
Thus the even term uses a finite-rank portal (rank \(\le3\operatorname{rank}P\)); only the odd term uses the full opposite-chiral source Green kernel. If on one actual comparison class that kernel satisfies \(\|(K_-)_{xy}\|\le C b^{-3}\) for all \(x\in\operatorname{supp} f,\ y\in\operatorname{supp} g\) at fixed positive physical separation, then, for original broad mass units \(f,g=O(b^{-1})\) and both supports of size \(O(b^4)\), the odd budget above is \(O(1)\) by summing both actual endpoints. This power count states the required Green estimate and does not establish it. A weighted integrated Hilbert–Schmidt bound in that same norm would also suffice for this specific component.

The raw full mixed body on a regular field is \(p_{fg}=p(\ell_{fg}+\ell_f\ell_g)\). At a true Pf zero **only this combination**, expressed in the raw Pf polynomial before dividing, is asserted to extend. Neither individual fieldwise log term is a generally safe integrand on its own, and there may be genuine original saturated pressure on vacuum-null fibers. Subtracting a product of **integrated** first responses from the integrated raw second yields the connected coefficient, not the integral of the displayed fieldwise log. Nothing here changes the actual gauge and terminal source law, resolves the physical normalization, or closes the gate.
