# Quotient the complete heavy residual by the exact null reader

Use the original marked Hilbert space, signed vacuum, and both thermal arcs of PR #292, commit e29f4c008f45ef84958ac43ecf7689e26127646a, residual_gram_ward_orientation §6. Write \(D=\partial_0^c\chi\), \(A=\partial_0^cc_1\), \(G=-\partial_0^cc_2\), \(B=G I+A\gamma_0\), and let \(R=D+\tfrac34\gamma_0(\chi^E-\chi^B)\) be the full reconstructed source. No coefficient of \(R\) is dropped. The existing exact identity reads
\[
\tfrac32 P/Z_N^2= -\langle D,BD\rangle+\operatorname{Re}\langle BD,R\rangle .
\]
The orthogonality that improves the residual estimate is
\[
\langle BD,\gamma_0\chi\rangle=G A +A(-G)=0 .
\]
In particular the affine replacement \(\chi^E\mapsto\chi^E+a\chi\) changes \(R\) by a scalar multiple of \(\gamma_0\chi\) when \(\chi^B=\chi-\chi^E\) changes correspondingly. It does not change the original antisymmetric numerator. This does **not** discard this component from mass/bracket checks or other Ward identities.

If \(G>|A|\), the same-weight sufficient test of §6 can replace \(\|R\|_B^2\) with the sharper exact quotient
\[
\|R\|_B^2-\frac{|\langle\gamma_0\chi,BR\rangle|^2}{W},\qquad
W=\langle\chi,B\chi\rangle=\langle\gamma_0\chi,B\gamma_0\chi\rangle.
\]
Indeed \(D\) is orthogonal to \(\gamma_0\chi\) in the \(B\) metric. The projection formula is also valid on the underlying real space with the real part of the pairing, where the numerator uses its square. Large transported terms aligned with the exactly cancelling direction need no small norm. All *transverse* terms remain in the same physical norm.

A separate sufficient condition does not require the slope matrix \(B\) to be positive. Let \(T=\langle D,BD\rangle\), \(v=BD\), and let \(R_\perp\) be the ordinary marked projection off \(\gamma_0\chi\). Then \(T>0\) and \(\|R_\perp\|\,\|v\|<T\) suffice. Here \(T=(G+A)\|\Pi_+D\|^2+(G-A)\|\Pi_-D\|^2\) is an exact signed, measurable combination, not a Gram singular value. For \(v\ne0\) the factor \(\|v\|\) is the optimal coefficient for an ordinary norm bound on this projected residual. One can use a tighter signed estimate of the actual scalar \(\operatorname{Re}\langle v,R_\perp\rangle\) instead. Relative physical control of the projected residual and a positive \(T\) are not established at the prescribed coupling. This reduction does not close B08.3.3.
