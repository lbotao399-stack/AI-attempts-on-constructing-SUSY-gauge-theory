# C16 actual mixed axial kinetic rows at positive mass

This extends the literal isolated-row Gaussian chart to the kinetic part of the original axial source. It is a fixed-fine-history bound, not a proof of its differentiated gauge integral.

[Original blocking notes, §4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0db2ff6877dbcad0645d7fe72ad54e410580f7c/n1/research/overlap_adjoint_20261205/uv20_exact_blocking.md) include a leftover axial row \(b^{-1/2}Q_b\gamma_5D\) and a transformed \(\gamma_5(1-D)\) source. They do not in general factor through the undifferentiated \(Q_b\) row alone. The kinetic factor itself gives a separate uniform estimate.

On the original composed two-step fine endpoint write \(A=D_m+E+\sum_{\rm ret}P_i\), with \(E\) and the retained row energies positive and \(H=\Re A\). Let \(Q_A\) denote the literal composed rows on a fixed omitted cluster, with any terminal penalty scaling tracked separately. The native log-determinant marginal event \(\log\det(I+\frac34Q_AH^{-1}Q_A^\dagger)\le K\) gives
\(\|Q_AH^{-1/2}\|^2\le\frac43(e^K-1)\). The exact physical overlap identity gives \(H\succeq(1-m)D^\dagger D\). Normality of \(D\) also gives \(H\succeq(1-m)DD^\dagger\). Therefore
\[
 \|DH^{-1/2}\|\le (1-m)^{-1/2},\qquad
 \|H^{-1/2}D\|\le (1-m)^{-1/2}.
\]
These control any bounded output row \(B D\) in the appropriate one-sided energy norms, with no \(1/m\) cost and no assumption on fine spectral rank.

For the actual oriented Majorana Gaussian its covariance is \((C_f A)^{-1}=A^{-1}C_f^{-1}\), with \(C_f\) a fixed unitary spin-color pairing in the given convention. The compatibility \(D^T C_f=C_fD\) implies
\[
 A^{-1}C_f^{-1}(BD)^T=A^{-1}D C_f^{-1}B^T .
\]
Thus every mixed contraction between an omitted literal row and a kinetic row is bounded by
\[
 \|Q_A A^{-1}C_f^{-1}(BD)^T\|
 \le \frac{(4/3)^{1/2}(e^K-1)^{1/2}}{\sqrt{1-m}}\|B\|.
\]
Here \(A^{-1}=H^{-1/2}K_AH^{-1/2}\) with \(K_A\) a contraction. Two kinetic rows have contraction at most \(\|B\|\|B'\|/(1-m)\). Two literal omitted rows use the original bound and the exact \(C\)-intertwining of real tree transports. The original axial factors \(B=b^{-1/2}Q_b\gamma_5\) are bounded with their stated normalization; for \(Q_b\gamma_5(1-D)\), decompose into a literal row with its spin polarization and the kinetic row, when the literal part belongs to the selected family. These inequalities persist for any finite stacked collection with the corresponding fixed normalization.

Normalized Wick coefficients formed only from these rows are Pfaffians of finite contraction matrices, so each fixed coefficient is cutoff-uniform on the same positive-native-probability event. This does not make an arbitrary fine source a kinetic row, bound derivatives of \(D\) or the row transports with respect to gauge variables, or control the full lifted top coefficient and its signed coarse integration. In particular it cannot certify a restriction of other finite sources that are absent from this row family.

**Connected fixed-history mass and breaking derivatives.** The explicit breaking matrix \(B_{\rm ax}=2m(1-D)\gamma_5(1-D)\) in the original affine convention has
\(\|H^{-1/2}B_{\rm ax}H^{-1/2}\|\le2\), since \(H\succeq mI\) and the normalized overlap has \(\|I-D\|\le1\). The same estimate with constant \(1\) holds for \(B_m=m\,\partial_m A=m(I-D)\) at fixed gauge history and fixed row energies. Inserting either bounded form between two covariances gives mixed estimates with exactly the same row factors: for example
\(\|Q_A A^{-1}B_{\rm ax}A^{-1}Q_A^\dagger\|\le2\|G_A\|\), \(G_A=Q_AH^{-1}Q_A^\dagger\). This controls the connected derivative of a normalized finite Wick coefficient with the listed frozen source rows. Any derivative of an explicitly mass-dependent row or contact must be included separately. The unconnected extensive vacuum trace is not bounded by this argument; its subtraction is the derivative of the Gaussian normalization.

For the literal isolated row determinant *ratio*, the vacuum difference reduces exactly to the finite row trace: with penalty-absorbed \(Q\) and \(S=QA^{-1}Q^\dagger\), its derivative along \(B\) is
\[
 -\operatorname{tr}\big[(I+S)^{-1}QA^{-1}B A^{-1}Q^\dagger\big]
\]
when \(Q\) is held fixed. Since \(S\) is accretive, \(\|(I+S)^{-1}\|\le1\); the connected bound controls this trace by a fixed multiple of the permitted row log event norm. This does not include differentiating the gauge measure, derivative of row transport, or the full Ward chronology.

**Full retained Gaussian and actual fiber average for this restricted subfamily.** For the fully retained two-step matrix \(A_+=D_m+\frac34 Q_{12}^\dagger Q_{12}\) (and optional compatible \(E\succeq0\)), the deterministic inequality \(\Re A_+\succeq\frac34 Q_{12}^\dagger Q_{12}\) replaces the omitted-row event for contractions with literal full retained rows. Thus \(\|Q_{12}(\Re A_+)^{-1/2}\|\le 2/\sqrt3\) on every admitted field at positive mass. Combined with the kinetic bound, the preceding normalized finite Wick coefficients and the connected insertions of \(B_{\rm ax},B_m\) are uniformly bounded at every admitted fine history, when the other fine sources are exactly zero and the listed marks use the actual source normalization.

Moreover the normalized two-step Haar disintegration multiplies the original positive measure on that fiber by the lifted constant coefficient \(\operatorname{Pf}(C_f A_+)\) times the common intermediate determinant normalization. This body has positive orientation at \(m>0\): the compatible positive row insertion path starts at \(C_fD_m\), has invertible skew matrices by accretivity, and cannot change its real Pfaffian sign. Consequently a pointwise bound of a raw coefficient by a cutoff-independent constant times that body survives actual fiber integration, then division by the actual integrated lifted body. In this restricted subfamily it is a bound on the original integrated finite coefficients, not just on a selected fine-history set. This argument does **not** interchange the derivative and the normalized fiber average: the derivative of that average also contains covariance with the derivative of the body and derivatives of the gauge-fiber law and transport. Nor does it show that the integrated body's massless normalization is bounded below uniformly in the cutoff. At fixed finite cutoff, polynomial continuity preserves the raw bound as \(m\downarrow0\), but quotient claims require a nonzero body and the complete limit still requires its own proof.
