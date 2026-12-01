# Gauge-penalty cancellation for the original marked physical source

Use the actual tagged density of October `YM/RG/Block.lean` lines 35–66 at pin b379615f559643d30b49fb2e05e1efb83d755fc8, the ratio-three startup #253 (9b1710adfe114f536021ab803ba76a927d679cf0), and the normalized Majorana kernel and complete source identity (13)–(14) of #157 (dcca26f87e9dd50114da3be53f0aa06591ec14cc). Distinguish the normalized retained two-leg coefficient at fixed \(V=1\) from the original two-point or Ward insertions; the former contains the positive \(1/\lambda\) term derived in the Bloch packet.

## 1. Exact penalty differentiation after the complete block

Let \(p_U(t)\) be the original all-site/all-bond tag probability and \(Q_t(U)\) the prediction at that tag. Put \(n_e=4V_c\), \(E_t=\sum_e\operatorname{price}(V_eQ_t(U)_e^{-1})\), and \(\bar p_\lambda\) the mean one-bond price under normalized \(\exp(-\beta\lambda\mathrm{price})d{\rm Haar}\). For each tag separately,
\[
 K_t=p_U(t)Z_\lambda^{-n_e}e^{-\beta\lambda E_t},
 \qquad \partial_\lambda K_t=-\beta(E_t-n_e\bar p_\lambda)K_t,
 \qquad \int dV\,\partial_\lambda K_t=0 .
\]
The derivative includes the **entire** normalized noise factor. Conditional on \(U,t\), change each \(V_e\) by Haar translation by the actual prediction. The site/link tag probabilities and predictions are independent of penalty (the Branches predicates depend on their separate cuts/axial factor). Thus no replacement of a mixed tag branch by an average is required. Likewise the auxiliary normalized Majorana contact has unit integral in the retained generators for each incoming fine field, by #157 Eq.(14).

Apply this at finite volume to the raw generating polynomial with all original unblocked sources present, before doing any derivatives in those sources or dividing by a signed partition. Its full coarse Berezin and \(V\)-Haar evaluation is the original fine generating polynomial, with vanishing \(\lambda\)-derivative. Hence differentiated Ward amplitudes (all original clover/current derivatives and both arcs), vacuum, and all actual two-independent-history Wronskians have exactly zero derivative. Algebra uses unnormalized polynomials and is valid at configurations on which \(D_W\) has a zero; only to form a physical normalized expectation is one required to assume nonzero signed vacuum. This conclusion does not extend to the coefficient at fixed coarse \(V=1\) obtained by freezing the original source push.

## 2. Explicit closed source cancellation at the Gaussian order of the \(1/\lambda\) term

Write \(B=L^{-1/2}Q_L\), \(G=(D_W+B^*c^{-1}B)^{-1}\), \(A=D'=c^{-1}-c^{-1}BG B^*c^{-1}\), and use
\[
 {\cal L}=G B^*c^{-1},\qquad {\cal R}=c^{-1}BG .
\]
The exact two endpoints of the mixed source are the left factor \(F{\cal L}\) in Eq.(13) and its charge-compatible right transpose. If \(C_f,C_c\) are the **charge matrices**, Schur completion with the source \(\eta\) on the left uses the retained shift \(-A^{-1}C_c^{-1}{\cal L}^{T}F^{T}\eta\). The induced quadratic source exponent is \(-\eta^{T}F{\cal L}A^{-1}C_c^{-1}{\cal L}^{T}F^{T}\eta/2\), of the **same** sign as the direct contact. Since \(G^TC_f=C_fG\) and \(B,c\) are spin-trivial with \(B C_f^{-1}=C_c^{-1}B\), one has \(C_c^{-1}{\cal L}^T={\cal R}C_f^{-1}\). In the next display suppress these fixed charge matrices, i.e. write the Dirac-linear source contraction. With the left-ordered \(\eta\) convention the actual generating exponent always contains the negative direct contact of Eq.(13) and the exact two mixed legs. After exact retained Gaussian evaluation, the oriented source two-point is represented by
\[
 G+{\cal L}A^{-1}{\cal R}=D_W^{-1}
\]
in the invertible chart (otherwise use its polynomial adjugate/Pfaffian version from (13)–(14)). This equality is a block Gaussian identity, not an approximation by an averaged inverse. Prefer the antiperiodic trivial-holonomy mass-zero flat point for the expansion; there are no exact massless zero modes there, and inversion is only used in a neighborhood for this fixed regulator.

One independent coarse root Gaussian mode in the Bloch proof is a fine pure gradient lifted from \(\zeta\), with covariance \(1/(\lambda|\hat q|^2)\). Choose any periodic fine lift of the corresponding root gauge transformation, with adjoint matrices \(U_f=e^{tY}\) on fine vertices and \(U_c=e^{tX}\) on the roots. It preserves the AP spin seam. Covariance of **every** open path in the exact contact gives
\[
 G(t)=U_fG_0U_f^{-1},\quad A(t)=U_c A_0 U_c^{-1},\quad
 {\cal L}(t)=U_f{\cal L}_0U_c^{-1},\quad
 {\cal R}(t)=U_c{\cal R}_0U_f^{-1}.
\]
These identities follow by transporting \(D_W,B,c\); they also hold for the shifted normalized fluctuation polynomial in Eq.(13). The actual physical sources either transform covariantly (with their Wilson path or color contractions) or are changed by the inverse endpoint color matrices when comparing their gauge-invariant contraction. The original Ward source is in this closed gauge-invariant class. After removing its fine endpoint matrices, the direct \(G\) contact is constant by itself; it does **not** pay a nonlocal cancellation. The other term between the two mixed physical-source maps is exactly
\[
 {\cal L}_0 e^{-tX}\,(e^{tX}A_0^{-1}e^{-tX})\,e^{tX}{\cal R}_0.
\]
Consequently the longitudinal quadratic term vanishes pointwise for each \(\zeta\), not just after summing over its Gaussian covariance.

For a term-level invoice, set \(C=A_0^{-1}\), \(A_1=[X,A_0]\), \(A_2=\tfrac12[X,[X,A_0]]\), where subscript 2 is the Taylor coefficient, not the second derivative. The retained inverse terms are
\[
 C_1=-CA_1C=[X,C],\qquad
 C_2=-CA_2C+CA_1CA_1C=\tfrac12[X,[X,C]].
\]
The second mixed-leg terms on the two sides and their one-one pairing yield \(+\frac12[X,[X,C]]\); the pairings of either first mixed leg against the first inverse give \(-[X,C_1]\). The sum with \(C_2\) is zero. In particular the seagull \(A_2\) that contributes to the retained mass coefficient is not an uncancelled direct fast contact: its propagated contribution \(-CA_2C\) combines with the repeated first-order retained vertex and with the first- and second-order original-source legs. Freezing just one of these ingredients is not exact. A scalar wave renormalization, even \(\lambda\)-dependent, cannot implement these local adjoint changes; exact covariant field renormalization preserves them only with the pulled-back physical source and full Berezin factor.

This vanishing controls the original gauge-invariant two-point and Ward polynomial at the **same Gaussian order** for each slowly varying or ultraviolet root gauge mode. To see it in the flat-\(V\) chart used for the additive-mass calculation, the constant and first jets of a complete color-singlet physical source are fixed/zero at the flat field (constant SU(2) invariance excludes a first adjoint derivative). Thus its scalar Hessian in the linear pure-gradient direction equals the second derivative along the exact gauge orbit, which is zero. The scalar Pfaffian likewise has orbit-constant value by exact gauge covariance. The separate longitudinal Gaussian variable has zero cross covariance with the transverse conditioned sector, so no mixed derivative generates a replacement \(1/\lambda\) term at this order. This is not a claim that the entire fixed-\(V\) physically sourced conditional integral is \(\lambda\)-independent: its **transverse** covariance and conditional normalization can depend on \(\lambda\); the complete invariance in Section 1 requires the final \(V\) integration.

## 3. Literal finite AP truncation checks

The checker `replay_longitudinal_source.py` builds the original spatial-zero ratio-three temporal block, with \(B=1/3\) for each centered temporal site and AP signs on wrapped endpoints. At mass zero its exact retained \(\gamma_0=\pm1\) matrices are \(I-T_c^{\pm1}\) with the AP shift, as in the audited thermal anchor. For a coarse root gauge of wavenumber \(\pi\), take \(X=i\,\mathrm{diag}((-1)^x)\) in one charged eigenchannel and use a fine lift which is zero off roots. Compute both first and second contact derivatives independently from the literal finite \(B^*B\), and replay both spin and charge signs at coarse periods \(4,6,8\). Exact rows verify the physical direct contact and full paired-leg quadratic cancellation, and detect failure if one freezes the mixed maps (retaining only the averaged inverse coefficients) or merely propagates the averaged quadratic correction. For this nonzero probe the failures already occur in every checked spin/charge row. The exact one-mode fixed-\(V\) cancellation does not determine any required signed infrared size after summing all interacting modes. No historical score criterion is altered.
