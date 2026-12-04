# Sharp symmetric midpoint placement error from five native moments

Use the true positive spatial effect \(0\preceq E\preceq I\) of the [padded AP setup](WARD_HEAVY_NATIVE_ONE_PADDED_PERIOD_MASK.md). Let \(v\) be an original coherent source vector in Hilbert–Schmidt amplitude space with the original vacuum normalization and \(S\) the previous long-arm positive contraction for one extra bare step. The three effect placements in the **same** two-step padded geometry are
\[
 \langle v,ES^2v\rangle,\quad \langle Sv,E Sv\rangle,\quad
 \langle S^2v,Ev\rangle.
\]
For \(N_t=38\) these are slices \(26,27,28\) up to reversing which arm is written first. Take the Hermitian average of the two off-center readings; no reflection hypothesis on the source, exterior, or mask is used. Its difference from the center equals \(\frac12\langle v,[S,[S,E]]v\rangle\), so there is no term with just one \(I-S\).

Write \(\mu_k=\langle v,S^kv\rangle\) for \(0\le k\le4\), with the native unmarked period-\((36+k)\) values referred to the same \(Z_{36}L^k\) normalization when \(S=T/L\) in this arm. Set \(W=[v,Sv,S^2v]\), \(H=(\mu_{i+j})_{0\le i,j\le2}\), and \(A_{02}=A_{20}=1/2,\ A_{11}=-1\), all other entries zero. The discrepancy is \(\operatorname{tr}(E W A W^\dagger)\). The Hermitian rank-at-most-three operator \(W A W^\dagger\) has trace zero and at most one positive eigenvalue (by the inertia of \(A\)). Thus the exact sharp abstract bound is its unique positive eigenvalue \(\lambda_+\), or zero when all eigenvalues vanish. Extremizers are the positive or negative spectral projections; these need not be physical masks. Its nonzero spectrum is that of \(H^{1/2} A H^{1/2}\) off zero. The explicit cubic is
\[
 4\lambda^3-(\mu_0\mu_4+3\mu_2^2-4\mu_1\mu_3)\lambda-\det H=0.
\]
The largest root is nonnegative. For \(q>0\), \(q\ge\lambda_+\) iff the cubic evaluated at \(q\) is nonnegative, since the other eigenvalues are nonpositive. This works for singular \(H\) and permits interval or rational tests without a pseudoinverse.

Without that root solve write \(Q=V^\dagger(I-S)^2V,\ R=V^\dagger(I-S)^4V,\ G=V^\dagger V\) for source-map columns, \(M=(aG+a^{-1}R)/2\) for any \(a>0\). The Hermitian off-average minus center obeys \(-M-Q\preceq\Delta\preceq M\). This follows from \(\operatorname{Re}\langle v,E(I-S)^2v\rangle-\langle(I-S)v,E(I-S)v\rangle\), Cauchy, and \(0\preceq E\preceq I\). Five unmarked moment reads and the three co-reads are distinct: period-36 and period-38 retention alone cannot give an error of order of its loss. For \(S=\operatorname{diag}(1,0)\) and \(v=(\sqrt{1-p},\sqrt p)\), the exact abstract discrepancy bound is \(\sqrt{p(1-p)}/2\). The radius/hole tests certify slice addressing but do not substitute for the required native Haar moments. If the midpoint is directly accessible it ought to be co-read, not approximated by this bound without reason.

[Exact midpoint algebra replay](check_ward_native_symmetric_midpoint_moments.mjs).
