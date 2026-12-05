# Native AP odd low-gap band from a two-sided trial and source overlap

Use the actual Gauss-projected interacting positive one-step transfer \(T\), \(Z=\operatorname{Tr}T^N\), actual separated fine clock \(n=N/3\), and Hermitian gauge-dressed fermion-odd source rows \(A_i\). \(T\) is even. The real symmetric native Gram is \(C(n)_{ij}=\operatorname{Re}\operatorname{Tr}(T^{N-n}A_iT^n A_j)/Z\), with both AP thermal orientations retained upon real symmetrization. As in the old separated-band packets assume the displayed traces are finite. The following differs from a ratio test of the full source at two clocks: a separate low-commutator trial dictionary can witness a band even when the full source has a large UV component.

## Two-sided map in the actual AP ensemble

Put \(a=N/2-n=N/6>0\), \(S=T^a\), \(B_i=T^{n/2}A_iT^{n/2}\). Work in the real Hilbert–Schmidt inner product \(\operatorname{Re}\operatorname{Tr}(L^\dagger R)/Z\). Write
\[
 U_i=(SB_i+B_iS)/2,\qquad V_i=(SB_i-B_iS)/2.
\]
Then \(C(n)=U^*U+V^*V\), where rows are viewed as columns in the operator Hilbert space. Indeed on an ordered pair of positive eigenvalues \(t,s\), the sum of the squared two transfer weights is \((ts)^n(t^{2a}+s^{2a})/2\), the symmetrized original separated thermal weight. A transfer-null endpoint contributes zero since \(n>0\), exactly as in the original separated AP expression. With \(P\) denoting orthogonal restriction of operator entries to \(g=|\log(t/s)|\le \Lambda/N\), its true physical band contribution is
\[
 G_n([0,\Lambda/N])=U^*PU+V^*PV.
\]
There is no \(T^{-1}\), vacuum subtraction, or additional contact. The time powers are defined spectrally for the actual positive \(T\); on a cutoff not divisible by six the midpoint step can be fractional and has to be evaluated as such, not rounded to a different clock.

For any finite genuine Gauss-invariant odd trial dictionary \(\widetilde A_j\), for example linear combinations of competing gauge-dressed odd insertions and their even-transfer dressings, take \(Y_j=T^{n/2}\widetilde A_j T^{n/2}\). Require that the two operations below are Hilbert–Schmidt. Put \(X_j=(SY_j+Y_jS)/2,\ J_j=(SY_j-Y_jS)/2\). Ignore transfer-null endpoints (for this dictionary they vanish). Since for positive \(t,s\),
\[
 \left|\frac{t^a-s^a}{t^a+s^a}\right|=\tanh(ag/2),
\]
the actual trial leakage obeys
\[
 X^*(1-P)X\preceq\kappa^{-2}J^*J,\qquad \kappa=\tanh(\Lambda/12).
\]
One need not evaluate the spectral projector to use this inequality.

## Finite trial-source certificate

On a linearly independent retained trial dictionary form the genuine measured matrices \(G=X^*X>0,\ K=J^*J,\ H=X^*U,\ C=C(n)\), all in the same AP trace. Suppose
\[
 K\preceq\kappa^2\epsilon^2 G,\qquad H^*G^{-1}H\succeq\alpha^2 C,\qquad 0\le\epsilon<\alpha.
\]
Then
\[
 \boxed{\ G_n([0,\Lambda/N])\succeq(\alpha-\epsilon)^2 C(n)\ }.
\]
Indeed \(Q=XG^{-1/2}\) is an isometry in the trial space and \(\|(1-P)Q\|\le\epsilon\). For each source contrast \(c\), \(\|Q^*Uc\|\ge\alpha\sqrt{c^*Cc}\) by the overlap condition. Splitting off the high-band term costs at most \(\epsilon\|Uc\|\le\epsilon\sqrt{c^*Cc}\); the retained term has norm at most \(\|PUc\|\). Squaring and adding the nonnegative \(V^*PV\) proves the claim. For the same trial/source trace, the entries of \(G,K\) are weighted anticommutator/commutator Gram matrices, and \(H\) is a mixed physical source reading. In the one-row case this is directly a bound in terms of \(\langle X,U\rangle\), \(\|J\|\), and the original normalization. Linear dependence can be removed before measuring \(G^{-1}\); no inverse of a transfer null block is taken.

Operationally, from any candidate finite native odd dictionary take the generalized low eigenspace of \((K,G)\) below \(\kappa^2\epsilon^2\), restrict the trial rows to that space, and test the mixed overlap \(H\) with the original sources. This is a genuine finite trial optimization, not a replacement of the physical sources by the trials. The test can use outward matrix bounds with explicit certification; for example a bound \(K\preceq K_+\), \(G\succeq G_->0\), with \(K_+\preceq\kappa^2\epsilon^2 G_-\) proves the first inequality. Small or vanishing overlap cannot be bypassed. To obtain nonvanishing in the continuum this must still be combined with an independent lower bound for the original \(C(n)\) at its physical renormalization scale along the same interacting tuned history. No existence of a useful nearly commuting odd dictionary in the interacting theory is asserted.

The exact verifier uses genuine finite graded diagonal transfers and Hermitian off-diagonal odd words, reconstructing the original two thermal weights on four independent opposite-parity pairs. It checks full \(2\times2\) Loewner inequalities by exact rational principal minors. The common factor \(2/Z\) of the unordered pair representation is suppressed from every checked matrix. On the test dictionaries, the full-source midpoint comparison fails even on each diagonal, while a separate noisy but low-commutator trial succeeds. Transfer-null endpoint rejection is checked. The script passed 433 exact comparisons in 48 fixtures. These are algebraic checks, not a measured physical mass-gap or score result.

### Reading the trial matrices at physical transfer separations

For the stated \(Y_j=T^{n/2}\widetilde A_jT^{n/2}\), define the mixed real clock reading \(\mathcal C_{\widetilde A,A}(k)\) as the average of the two thermal orientations for each trial/source pair, in the original \(Z\) units. No coincidence occurs at \(k=n,N/2\). Expanding the two-sided factors gives
\[
 G=\tfrac12\big(\mathcal C_{\widetilde A,\widetilde A}(n)+\mathcal C_{\widetilde A,\widetilde A}(N/2)\big),\quad
 K=\tfrac12\big(\mathcal C_{\widetilde A,\widetilde A}(n)-\mathcal C_{\widetilde A,\widetilde A}(N/2)\big),\quad
 H=\tfrac12\big(\mathcal C_{\widetilde A,A}(n)+\mathcal C_{\widetilde A,A}(N/2)\big).
\]
The factors follow from \((t^a\pm s^a)^2/4=(t^{2a}+s^{2a}\pm2(ts)^a)/4\). Thus when \(6\mid N\) all needed inputs are ordinary original-clock readings, but on a larger actual source dictionary rather than the full-source ratio alone. For \(N\) odd, a true fractional transfer power is still necessary for this particular implementation. No clock shift or seagull is hidden in the mixed block.
