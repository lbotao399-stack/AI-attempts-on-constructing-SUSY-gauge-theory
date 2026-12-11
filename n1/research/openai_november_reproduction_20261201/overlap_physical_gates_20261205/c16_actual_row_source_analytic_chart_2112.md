# C16 source chart for the actual isolated retained-row family

Consequence of the native isolated-row log determinant bound at positive physical mass, not a sign claim or a full second-layer result.

Let \(A=D_m+E+\sum_{i\notin I_0}P_i\) be the actual accretive matrix, with \(E\succeq0\) and the same fixed omitted cluster \(I_0\) of actual rows as in the packing estimate. Write their weighted stack \(Q\) so that \(Q^\dagger Q=\sum_{i\in I_0}P_i\). Define \(H=\Re A=mI+(1-m)D^\dagger D+E+\sum_{i\notin I_0}P_i\), \(G=QH^{-1}Q^\dagger\) and \(S=QA^{-1}Q^\dagger\). By the accretive factorization, for all source vectors \(u,v\),
\[
 |u^\dagger S v|\le (u^\dagger G u)^{1/2}(v^\dagger G v)^{1/2}.
\]
The original native gauge law has \(\mathbb E\log\det(I+G)\le C\) by actual translated row packing. On any event \(\log\det(I+G)\le K\), it follows that \(\|S\|\le\|G\|\le e^K-1\), with constants independent of total volume. By Markov this event has probability at least \(1-C/K\) for \(K>C\); for exteriors where the native conditional mean is bounded, the same assertion holds in the true conditional law with that bound. There is no conclusion about a particular chosen orientation or a massless endpoint.

**Literal row sources.** For every complex row matrix \(M\), the exact normalized determinant with independent source insertion \(Q^\dagger M Q\) is
\[
 \frac{\det(A+Q^\dagger M Q)}{\det A}=\det(I+MS).
\]
Thus for \(\|M\|\le (2\max(1,e^K-1))^{-1}\) the endpoint is invertible and the holomorphic source logarithm through \(M=0\) has the absolutely convergent series
\[
 \log\det(I+MS)=\sum_{j\ge1}\frac{(-1)^{j+1}}{j}\operatorname{tr}(MS)^j .
\]
The number of row coordinates is fixed. In particular each fixed-order source coefficient in this chart is uniformly bounded in the cutoff after accounting for its exact row-matrix normalization. For chiral, color, or spin marks this applies only if their actual insertion really is \(Q^\dagger M Q\); it does not assume all original Ward or coarse source terms have that form. A compatible Majorana Pfaffian branch gives half the displayed logarithm, with the same holomorphic chart and without determining its real orientation away from it.

**Exact reinsertion and coarse normalization.** For \(A_+=A+Q^\dagger Q\), Woodbury gives \(S_+=QA_+^{-1}Q^\dagger=S(I+S)^{-1}\). Accretivity alone gives \(\|S_+\|\le1\) from \(\Re A_+\succeq Q^\dagger Q\). The unit-penalty row Schur operator \(I-S_+\) equals \((I+S)^{-1}\), so it is invertible and its inverse has norm at most \(1+\|S\|\le e^K\) on the same event. All nonunit physical row penalties are to be included in \(Q\) before making this assertion. This is a bounded finite omitted-cluster source chart, not a volume-uniform inverse for the full coarse operator. To use it for C16 one must identify the original row stack and its normalizations, then show the other actual coarse source terms, signed determinant and second-layer gauge integration stay controlled.
