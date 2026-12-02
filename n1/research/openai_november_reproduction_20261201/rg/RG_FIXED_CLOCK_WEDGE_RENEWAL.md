# Coarse wedge stability at the original thermal clock

Use the same positive dominating one-history law on both native independent histories, absorbing the signed weights into the complete undivided marks \(x,y\). Write \(C\) for conditional expectation onto the coarse data and \(Q=I-C\); \(C_2=C\otimes C\). For \(W=x\otimes y-y\otimes x\) and a complete original kernel \(K\), orthogonality gives
\[
\langle K,W\rangle-\langle C_2K,C_2W\rangle
=\langle K_{QC},W_{QC}\rangle+\langle K_{CQ},W_{CQ}\rangle+\langle K_{QQ},W_{QQ}\rangle .
\]
The mixed wedge is \(Qx\otimes Cy-Qy\otimes Cx\). Its norm square retains the interference term \(-2\operatorname{Re}[\langle Qx,Qy\rangle\langle Cy,Cx\rangle]\); the \(QQ\) square equals \(2\det\operatorname{Gram}(Qx,Qy)\). In the symmetric reference product one can first antisymmetrize \(K\), then the two mixed error bounds are equal. This controls external mark leakage relative to the actual kernel pieces; separate absolute mark bounds do not provide a native relative numerator estimate. Apply to numerator and determinant in the same normalization.

For a contraction \(T\), denote \(A=CTC,\ B=CTQ,\ D=QTQ,\ E=QTC\). Split a return to the coarse space by its first excursion, to get
\[
 CT^tC-A^t=\sum_{j+\ell+r=t-2} A^j B D^\ell E\, CT^rC .
\]
Consequently the norm difference is at most \(\|B\|\|E\|\sum_{\ell=0}^{t-2}(t-1-\ell)\|D\|^\ell\). This is bounded by \(\|B\|\|E\|\min\{t(t-1)/2,(t-1)/(1-\|D\|)\}\), dropping the second alternative if \(\|D\|=1\). For self-adjoint transfer the prefactor is \(\|[C,T]\|^2\). The quadratic dependence is real: a two-state symmetric transfer with diagonal \(1-\theta\), off-diagonal \(\theta\), and projection onto the first basis vector gives leading discrepancy \(t(t-1)\theta^2/2\) for \(t\theta\ll1\).

Use this on each original AP arc separately and telescope around the complete marks; replacing the clock by a blocked coordinate requires a proved semigroup intertwining. The connection between commutator errors and the true native denominator scale is still open.

An actual insertion \(U\) between the two arcs need not preserve \(C\). If \(m_a=\sum_{j=0}^{a-1}\|D\|^j\), the off-diagonal transfer bounds are \(\|CT^aQ\|\le\|B\|m_a\) and \(\|QT^bC\|\le\|E\|m_b\). For \(CT^aUT^bC-A^a(CUC)A^b\), expansion into four \(C,Q\) blocks gives the upper norm bound
\[
 (\epsilon_a+\epsilon_b)\|CUC\|
 +\|CUQ\|\|E\|m_b+\|B\|m_a\|QUC\|
 +\|B\|\|QUQ\|\|E\|m_am_b ,
\]
where \(\epsilon_a,\epsilon_b\) are the renewal bounds. The middle terms are first order in off-diagonal transfer and may not be dropped.

Even exact coarse determinant modeling does not pay absolute source errors. Let \(e_0,e_1,e_2\) be orthogonal unit marks, \(C\) project to \(e_0,e_1\), \(x=a e_0,\ y=a(e_1+e_2)\). Test the wedge against \((e_0\otimes e_i-e_i\otimes e_0)/2\), taking \(i=1\) for the determinant and \(i=2\) for the numerator. The determinant stays \(a^2\) under compression, but the numerator falls from \(a^2\) to zero. There is order-one ratio drift with arbitrarily small absolute leakage.
