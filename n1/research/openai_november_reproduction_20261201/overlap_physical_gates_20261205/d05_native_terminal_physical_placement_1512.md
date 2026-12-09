# D05: terminal placement bound at the physical soft cut

Original AP adjoint half-overlap, strict collar, \(N=32\cdot3^j\) and \(\beta=3\log N/\pi^2\). Use the fixed-rank normalized terminal map \(Q\) and only the active compact charge templates whose fillings preserve it exactly. For any actual incoming \(U\), put \(D=D(U)\), and write \(D(V_i)-D=B_i C_i B_i\), \(\|C_i\|\le C\), \(\sum_i B_i^2\le CI\) on the separated placement grid. The last estimate is the bounded-overlap sum of exponential weights around the geometrically separated fixed template supports. All bounds below are upper estimates for covered activations, not activation lower bounds.

## Resolve the terminal row before taking the placement supremum

Let \(P_s=1_{\{|D|\le\lambda\}}\), \(P_h=1-P_s\), \(R=D^{-1}P_h\) (inverse on \(P_h\) only), \(\eta=\|QP_s\|\), and \(h_i=\|QRB_i\|_{\rm HS}\). Then
\[
\sum_i h_i^2\le C\|QR\|_{\rm HS}^2\le Cr/\lambda^2,\qquad r=\operatorname{rank}Q.
\]
On a minimally charged output \(V_i\), write \(E_i\) for an isometric four-mode kernel embedding. Its equation gives \(P_hE_i=-RB_iC_iB_iE_i\). The terminal determinant volume \(d_i=(\det(E_i^\dagger Q^\dagger Q E_i))^{1/2}\) satisfies \(d_i\le C\{\eta^4+\min(1,h_i^4)\}\). Use the minimal saturated D05 source, zero on nonminimal outputs. Thus \(\sum_i d_i\le C(V\eta^4+r/\lambda^2)\), where \(V=N^4\). At \(\lambda\asymp 1/N\) the hard contribution to the mean over the full placement grid is \(O(N^{-2})\), without any off-diagonal heat scale restriction. The true odds need not sample that mean.

## Original odds and their terminal co-location term

For bounded incoming soft rank \(q=\operatorname{rank}P_s\), on the moderate-hard histories of the preceding compact-flip bound, the paired-failure odds in the original \(G_P\) weight are at most \(N^{-b+o(1)}(1+CN a_i)^p\), \(a_i=\operatorname{Tr}(P_sB_i^2)\), \(p=q/2\), \(b=27/5-3\epsilon_0/\pi^2\). Keep the actual \(a_i\). The outgoing source divided by \(G_P\) is at most \(Cd_i\) by the positive floor, so two-state balance bounds the covered detected contribution divided by \(J_P\) by \(CN^{-b+o(1)}\) times the incoming \(G_P/J_P\) expectation of
\[
 \eta^4\!\left(V+N^p\sum_i a_i^p\right)
 +\|QR\|_{\rm HS}^2+N^p\,\operatorname{Tr}(QR W_s R^\dagger Q^\dagger),
 \qquad W_s=\sum_i a_i^p B_i^2.
\]
For \(q=0\) drop the \(N^p\) soft terms. This follows from \((1+CN a)^p\le C_q(1+N^p a^p)\), and \(\min(1,h_i^4)\le h_i^2\). Equally, the last trace can be replaced by the smaller of itself and \(\sum_i a_i^p\), using the clipped determinant bound before summing. There is no assumption that high-odds anchors and terminal hard leakage are independent. The trace isolates the required co-location estimate on the original incoming fields.

For \(q\ge2\) and \(a_*=\max_i a_i\), bounded overlap gives \(\sum_i a_i^p\le Cq\,a_*^{p-1}\) and \(W_s\le C a_*^p I\). If \(q=12\) and \(b>5\), \(a_*=O(N^{-\gamma})\) with \(\gamma>1/2\) suffices at \(\lambda\asymp1/N\): the exponents are bounded by \(4-b,\,6-5\gamma-b,\,2-b,\,2+6(1-\gamma)_+-b\), all negative. This is a sufficient upper bound on a restricted stratum, not a prevalence estimate. A smaller co-location trace would improve the hard contribution even on fields with a few large \(a_i\).

## Exact massive terminal reader

For \(D_m=mI+(1-m)D,\ L_m=D_m^{-1}\), the outgoing kernel identity reads
\[
QE_i=mQL_mE_i-(1-m)QL_mB_i C_iB_i E_i .
\]
Use \(\rho_m=\|mQL_m\|\) in place of \(\eta\) and \(R=L_m\) in each terminal hard-norm expression above, keeping the same incoming odds assumptions. Bounded overlap gives \(\sum_i\|QL_mB_i\|_{\rm HS}^2\le Cr\rho_m^2/m^2\). The overlap circle \(\operatorname{Re}D=|D|^2\) gives exactly
\[
 m^2Q|D_m|^{-2}Q^\dagger=(1+m)\operatorname{Re}(mQL_mQ^\dagger)-mQQ^\dagger .
\]
In particular the subtraction is \(mI\) on a coisometric terminal space. The left-hand side is positive and its norm is \(\rho_m^2\); the trace bound removes no original modes. This isolates an original massive terminal response whose smallness would suffice rather than assuming it. For the scalar identity, integer cross-products matched on 8,855 rational circle-point/mass choices; the proof is the circle identity and normality, not this check.

Still open: the native expectation on histories failing the moderate-hard/visibility criteria, the actual charged fraction, and comparison with the independent physical separated calibrator. This note changes neither ledger nor complete D05 gate.
