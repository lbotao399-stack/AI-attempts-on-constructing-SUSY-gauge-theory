# Actual thermal Fisher from a local Schatten-one hard pin

The previous near-thermal argument used a localized Hilbert–Schmidt inverse norm and hence a smaller split-cap radius. The literal hard trace needs only a doubly attached *first* inverse moment. Its natural-action budget, and stability for genuine one-link changes, suffice at the thermal radius itself.

Use the same actual admitted local positive-contact \(M=D+W+\epsilon I\), \(W\ge0,\epsilon\ge0\), uniformly bounded and with the same true finite-star pin locality and difference hypotheses as in B085_NATIVE_NEAR_THERMAL_PIN_FISHER_0742.md. In particular \(\mathcal H=\left(\begin{smallmatrix}0&M^\dagger\\M&0\end{smallmatrix}\right)\) has uniform exponential locality and a moved link changes \(\mathcal H\) by \(J_i K_i J_i\), with \(\|K_i\|\le C\) times its change magnitude. These hypotheses must be verified for the actual \(W\), not inferred for an arbitrary nonlocal terminal. Write
\[
 \delta=\tau/\sqrt{k},\quad \tau\asymp\beta^{-1},\quad 1\le k=O(\log\beta),\quad
 S_\delta=(\mathcal H^2+\delta^2)^{-1/2},\quad
 b_i=\operatorname{Tr}(J_iS_\delta J_i).
\]

## Log-free count and mean local first moment

For the actual right singular space \(F_s=\mathbf 1_{[0,s^2]}(M^\dagger M)\), every \(u\in F_s\) has \(\mathrm{Re}\langle u,Mu\rangle\le s\|u\|^2\). Accretivity and the literal normal GW identity give \(\langle u,D^\dagger D u\rangle\le s\|u\|^2\). The same inequality holds on the left singular space by using \(M^\dagger\). The native curvature form \(D^\dagger D\succeq cL-U\) and \(\sum_x U(x)^2\le C E_W\) are those of [the original curvature CLR proof](OVERLAP_NATIVE_CURVATURE_CLR_AND_MASS_PRESSURE.md). Consider \(c L+N^{-2}\), whose heat diagonal is bounded by \(Ct^{-2}\) under the true AP unitary transports. The operator-valued [Frank CLR theorem](https://ems.press/journals/jst/articles/12465), applied to the positive scalar potential \(U+2s+2N^{-2}\), bounds the count below zero by \(C\sum_x(U(x)+2s+2N^{-2})^2\). Its negative subspace has dimension at least \(\dim F_s\) by the strict variational inequality on \(F_s\). Therefore
\[
       \operatorname{rank}F_s\le C(Vs^2+E_W+1),\qquad V=N^4.
\]
The same is true for the doubled singular count up to a fixed factor. Summing real dyadic shells from \(\delta\) to the operator norm yields
\[
 \operatorname{Tr}S_\delta
      \le C[V+(1+E_W)\delta^{-1}].
\]
Indeed a dyadic shell at radius \(r\) contributes at most \(C(Vr+(1+E_W)/r)\), including the initial \([0,\delta]\) bucket in this bound. Summability of the squared pins implies \(\sum_i b_i\le C\operatorname{Tr}S_\delta\). At the original action scale \(E_W\le C V/\beta\), the per-site mean is \(O(1+\sqrt k)\). By choosing a fixed large constant, the set \(b_i\le A=C_0(1+\sqrt k)\) contains all but a chosen small fraction of original temporal starts. An independent deterministic Wilson energy count supplies the same statement for all incident angles \(\le C_1/\sqrt\beta\).

## Local stability at the full thermal radius

For any \(\lambda\ge\delta\), put \(R_\lambda=(\mathcal H-i\lambda)^{-1}\). The spectral multiplier \(S_\delta^{-1/2} R_\lambda S_\delta^{-1/2}\) has norm at most one, so \(\|J_i R_\lambda J_i\|\le b_i\). For one actual change \(\mathcal H'=\mathcal H+J_i K_iJ_i\), the localized inverse identity gives
\[
 R'_\lambda J_i=R_\lambda J_i\,(I+K_i J_iR_\lambda J_i)^{-1}.
\]
Thus if \(C\rho b_i\le1/2\) for radius \(\rho\), all these right legs have Hilbert–Schmidt norm at most twice their old values. Now use the positive spectral representation
\[
 b_i=\pi^{-1}\int_0^\infty
       t^{-1/2}\|R_{\sqrt{\delta^2+t}} J_i\|_2^2\,dt.
\]
It follows that \(b_i'\le4b_i\) under these genuine cap moves. Crucially, this uses operator control of the doubly attached resolvent, not its potentially much larger whole-column or singly attached inverse norm. For \(b_i=O(\sqrt k)\) and \(\beta\gg k\), the condition holds throughout a cap of radius \(\rho=c/\sqrt\beta\).

For distant selected caps use actual interpolations and telescoping as before, with spacing \(\ell=L\delta^{-1}\log(2+\beta)\) both cyclically in time and between the selected spatial columns. Weighted resolvents at \(\lambda\) give
\[
 \|R'_\lambda J_i-R_\lambda J_i\|_2
 \le C\rho\lambda^{-2}
       \sum_{j\ne i}e^{-c\min(\lambda,1)\,d(i,j)}.
\]
Indeed write each difference with the literal two-pin update at \(j\); one resolvent has norm at most \(\lambda^{-1}\) and the other has the exponentially weighted connection between \(i,j\). On either history \(\|R_\lambda J_i\|_2\le C/\lambda\). Use the difference of squared norms in the positive representation and bound the integral against \(t^{-1/2}\lambda^{-3}\) by \(C\delta^{-2}\), using \(\lambda^2=\delta^2+t\). The packing sum contributes \(O(e^{-c'\delta\ell})\), uniformly. Thus all distant moves change \(b_i\) by at most \(C\rho\delta^{-2}e^{-c'\delta\ell}\), arbitrarily small in \(\beta\) after increasing \(L\). The anchor-label test with threshold slack and late freezing of extra rejects works just as before; it depends only on labels/exterior. Geometric common-cap admissibility and actual path locality remain hypotheses.

## Fisher and original budget

The hard scalar kernel \(xF'(x^2)\) satisfies
\[
 |xF'(x^2)|\le C(x^2+\delta^2)^{-1/2}.
\]
This is the genuine previous PV identity and follows from separating \(|x|\le\delta\) and \(|x|\ge\delta\). The hard log is \(\operatorname{Tr}F(\mathcal H^2)/8\), so its one-link derivative is \(\operatorname{Tr}[\mathcal H F'(\mathcal H^2)\partial_i\mathcal H]/4\). Compress this doubled kernel with \(J_i\), using its \(S_\delta^{1/2}\)-sandwich and a bounded middle multiplier. Its compressed trace norm is \(\le Cb_i\), and \(|\partial_i\mathcal L_h|\le C b_i\) by the actual derivative factorization. The linkwise tilt of the actual Wilson and collar is then \(O(\sqrt\beta)+O(\sqrt k)\) on each verified thermal cap. Its oscillation is bounded, so the post-absorption smooth split law satisfies \(I_i=O(\beta)\) at radius \(c/\sqrt\beta\), and a genuine four-reserve choice is \(K=O(\beta\log\beta)\). The spacing still leaves \(N/\ell\gg K\), and it supplies the earlier hard commutator decay at scale \(\tau\ge\delta\).

This supplies true post-hard Fisher on enough labeled caps on natural-action histories, not original shell typicality for arbitrary anchored pressure. In particular the current independent B08.5 shell needs its own action budget, contact locality, and literal mixed soft/source energies. The bound does not identify the renormalized mass or close an ambient signed gate. The selected links and labels are estimating operations in the exact cap disintegration, not a modification of the physical measure.

An exact companion replays 19,416 modular identities for the attached positive resolvent product and its local update, and rational confluent scalar inequalities. It does not replace the physical heat-kernel bound or the original pressure comparison.
