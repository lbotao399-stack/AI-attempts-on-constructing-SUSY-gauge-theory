# Native Ward: cofactor mass comparison with a soft spectral count

Use the original anti-periodic adjoint overlap matrix on the admissible collar, the physical \(D_m=mI+(1-m)D\), and the original Wilson factor at \(\beta=4\log N\). In the comparison below both masses are evaluated on the very same gauge field. The comparison leaves the source marks and time clock unchanged.

Let \(A_m=CD_m\) be the skew Majorana matrix, with \(C\) unitary, and let \(s_1\le\cdots\le s_d\) be the singular values of \(D\) counted once per skew singular pair. The exact overlap circle gives
\[
 a_i(m)^2=m^2+(1-m^2)s_i^2,\qquad
 |\operatorname{Pf}A_m|=\prod_{i=1}^d a_i(m).
\]
The ordering of the \(a_i\) is independent of mass in \([0,1]\).

For any \(2r\) actual Grassmann source vectors arranged as columns of \(H\), the corresponding unnormalized alternating contraction has magnitude
\[
 |\operatorname{Pf}A_m|\left|\operatorname{Pf}(H^{\mathsf T}A_m^{-1}H)\right|
 \le \Big(\prod_{j=1}^{2r}\|H_j\|\Big)\prod_{i=r+1}^d a_i(m).
\]
Indeed the square of the smaller Pfaffian is a determinant. The exterior-power norm of \(A_m^{-1}\) on \(\bigwedge^{2r}\) is \(\prod_{i=1}^r a_i(m)^{-2}\), and the two exterior vectors of rows and columns contribute at most \(\prod_j\|H_j\|^2\). This works with complex source vectors and the transpose in the Berezin pairing; the left exterior vector is paired using complex conjugation in the Hilbert-space norm bound. Polynomial extension gives the same bound at \(m=0\). The reservoir of small singular values loses **at most \(r\) pairs** to the insertion.

For \(0\le m\le m_0\le1\), put \(u=m/m_0\), choose \(0<\eta<1\), and define \(\nu=\#\{i:s_i=0\}\), \(h=\#\{i:0<s_i\le\eta m_0\}\). Dividing the preceding product estimate by \(|\operatorname{Pf} A_{m_0}|\) gives
\[
 \frac{|\text{unnormalized contraction at }m|}
 {|\operatorname{Pf} A_{m_0}|}
 \le \left(\prod_j\|H_j\|\right)m_0^{-r}
 u^{(\nu-r)_+}
 \left[\min\{1,\sqrt{u^2+\eta^2}\}\right]^{[h-(r-\nu)_+]_+}.
\]
The \(r\) removed denominators are each at least \(m_0\); each surviving exact zero contributes \(u\), each surviving positive soft pair contributes at most \(\sqrt{u^2+\eta^2}\) since \(a_i(m_0)\ge m_0\), and all other ratios are bounded by 1. Interpret \(0^0=1\).

For the six original two-source Ward readers this applies with \(r=1\), before dividing by a partition. Each actual source summand retains its clover field and AP signs. The one-slice sink has Euclidean norm bounded by a constant times \(N^{3/2}\), and the local probe has bounded norm, with finitely many spin components and centered shifts. For any measurable native subset with \(\nu\ge p\ge1\), \(h\ge H_0\), the absolute integral of each complete raw reader is consequently bounded by
\[
 C N^{3/2} m_0^{-1}u^{p-1}
 \big[\min\{1,\sqrt{u^2+\eta^2}\}\big]^{H_0}
 \int_{\text{subset}} e^{-S_W}\,|\operatorname{Pf}A_{m_0}|\,dU .
\]
In particular, the one-sided comparison at \(m_0=4/N\) has a genuine extra damping for each nonzero pair below \(\eta m_0\) if \(m/N^{-1}\) is sufficiently small. The inequality controls the numerator on these sectors. It supplies neither the relative massless partition bound nor a sign from the index-zero complement. No physical gate is closed and no score entry changes.
