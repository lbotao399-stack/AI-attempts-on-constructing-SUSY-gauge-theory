# Physical local source control directly in the native massless law

Use the literal AP adjoint overlap \(A=\Gamma_5D\), \(S=A^2\), and actual Wilson/collar measure \(d\lambda\). For additive regulator \(l\ge0\) set \(p_l=\det_{\mathbb C}(S+l^2)^{1/4}\), \(Z_l=\int p_l\,d\lambda\), \(q_l=p_l\,d\lambda/Z_l\). At \(l=m/\sqrt{1-m^2}\) this is the original normalized physical law for \(D_m=D+m(I-D)\); the field-independent factor cancels. For fixed gauge-scalar local envelope \(\chi\ge0\), with \(\operatorname{Tr}\chi\le Ck\), let \(X_a=\operatorname{Tr}[\chi a^2(S+a^2)^{-1}]\).

For \(0\le l\le a<b\), Jensen on the actual base \(q_l\) gives
\[
 \mathbf E_{q_l}\operatorname{Tr}\log[(S+b^2)(S+l^2)^{-1}]
 \le 4\log(Z_b/Z_l).
\]
At \(l=0\) the left is on the positive massless-Pf support; the expectation of the positive likelihood ratio is \(\le Z_b/Z_0\), not necessarily equality, since the original \(Z_b\) also contains massive-only support. This is not a change in the base law.

For every relevant \(s\ge0\), put \(t=a^2/(s^2+a^2)\). The scalar logarithm is at least \(\log(1+[(b^2-l^2)/a^2]t)\), because \(s^2+l^2\le s^2+a^2\). By concavity from \(t=0\), this is at least \(t\log(1+(b^2-l^2)/a^2)\). Translation invariance of the actual torus law therefore yields the **tunable comparison**
\[
 \mathbf E_{q_l}X_a
 \le \frac{4\bar\chi\,\log(Z_b/Z_l)}
           {\log(1+(b^2-l^2)/a^2)},\qquad
 \bar\chi=\frac{\operatorname{Tr}\chi}{\operatorname{Tr}I}.
\]
The ratio is in the same AP ensemble and no marginal or conditional law is transferred. For \(b=1\) a native bulk \(\log(Z_1/Z_l)\le C V\) gives \(C k/\log(1/a)\) for small \(a\). In particular at \(l=0\) and \(a=m/\sqrt{1-m^2}\), \(X_a\) is exactly \(\operatorname{Tr}[\chi m^2 |D_m|^{-2}]\) evaluated under the original massless measure. The same bound holds under the physical massive law \(q_a\), keeping its massive-only support. A smaller rigorously estimated \(Z_b/Z_l\) can be inserted without any additional source hypothesis. The same bound times two controls the local weighted spectral projector onto \(|A|\le a\).

For a genuine shared exterior \(e\) of a fixed full compact patch, compare the mixed pair \(q_0(\cdot|e)\times q_l(\cdot|e)\) with exterior weight \(d\mu_E=\sqrt{dq_0^E\,dq_l^E}\). In the common frozen-shell gauge, take the known true endpoint compact factor \(A'-A=\chi^{1/2}T\chi^{1/2}\) with \(\|T\|\le C(\epsilon(U)+\epsilon(U'))\) and actual face-moment control \(\mathbf E_{q_j}\epsilon^2\le C_R/\beta\) for \(j=0,l\) at fixed patch size \(R\). Then
\[
 a^2\left|\operatorname{Tr}[(A'-ia)^{-1}-(A-ia)^{-1}]\right|
 \le C(\epsilon(U)+\epsilon(U'))\sqrt{X_a(U)X_a(U')}.
\]
This is the usual resolvent identity with two actual anchored Hilbert–Schmidt resolvents. For the first endpoint term, the exterior average is at most
\((\mathbf E_{q_0}[\epsilon^2 X_a]\ \mathbf E_{q_l}X_a)^{1/2}\): apply Cauchy under the geometric weight and conditional Jensen to each factor. The other term is symmetric. With \(b=1\) and \(X_a\le Ck\) this gives an averaged smooth relative count bound \(C_R k/[a\sqrt{\beta\log(1/a)}]\) for \(a\ge l\). In a fixed-ratio thermal band \(a\asymp\beta^{-1/2}\) this is \(O_R(k/\sqrt{\log\beta})\). The smooth count estimate does not control the true one-sided inertia at physical scale \(a\asymp1/N\); the raw bound loses \(1/a\). Neither the direct same-source estimate nor the thermal comparison changes an original gate or score.
