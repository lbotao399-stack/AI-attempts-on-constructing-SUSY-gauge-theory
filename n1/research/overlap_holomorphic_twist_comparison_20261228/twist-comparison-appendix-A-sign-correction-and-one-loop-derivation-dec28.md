# Correction receipt: immutable LLC Appendix A sign and independent one-loop product derivation

Previous draft (not approved for publication) used \(+ig\,\partial_b\) in the odd auxiliary functional derivative. Exact immutable LLC TeX eq-A-16 explicitly gives \(\delta/\delta C=\Theta/(ig)\partial_L/\partial c-ig\partial/\partial b\) on its b/c components. The functional derivative has **total even** parity after the odd Berezin-measure shift: it commutes with the auxiliary coordinate in the b derivative. Thus \(\delta C(\Theta')/\delta C(\Theta)=\Theta-\Theta'\), and the original eq-A-17 edge pairing reproduces the two component b–c contractions. This withdraws the sign \(+5g^3/(3072\pi^4)\) of the previous Q2 candidate and replaces it by \( -5g^3/(3072\pi^4)\). The corrected note and checker use this exact component formula rather than an independent sign convention. No physical Q2 had been announced.

The one-loop coefficient is unchanged by the input sign because there are two input b derivatives. As an independent structural test beyond even-power parity, for \(u=b\cdot b\), \(P=u^2\), \(A=(\partial_{+\dot a} b_D)(\partial_+{}^{\dot a} c^D)\) and \(B=(b_D\partial_{+\dot a} b_D)(b_E\partial_+{}^{\dot a}c^E)\), the exact SU2 second derivative contraction gives
\[
 Q_1u=g^2A/(16\pi^2),\qquad
 Q_1P=g^2(2uA-B)/(8\pi^2).
\]
The original one-loop marked coefficient \(m_1(u,u)=-g C_{XYZ}(\partial_{+\dot a} b_X)(\partial_+{}^{\dot a} b_Y)b_Z/(16\pi^2)\) then satisfies
\[
 Q_0 m_1(u,u)=g^2(B-uA)/(8\pi^2)=2uQ_1u-Q_1P.
\]
For the first equality take \(Q_0\partial b=-g[\partial c,b]\) after constant ghost terms cancel on the invariant. Its two terms have identical color contractions \(B-uA\), using \(\epsilon_{abc}\epsilon_{ade}=\delta_{bd}\delta_{ce}-\delta_{be}\delta_{cd}\) and the alternating dotted contraction. This directly verifies the original first-loop product derivation identity (6.16), with the unchanged Q1 and m1 signs. It is not a separate cohomology lifting statement. The exact third-loop prefactor follows from the four input derivatives \((-ig)^4=g^4\), paper fan factor \((-1)^3i^4=-1\), symmetric endpoint color matrix \(80I\) and odd dotted exchange factor; it gives the unchanged \(-5g^4/(1769472\pi^6)\).

The corrected two-loop sign is independently reviewable from the direct three-input product \((-ig)^3=+ig^3\), original prefactor \(i^3=-i\), so their product is positive before the color contraction \(-40\,T_b\). Both signed factors come from the immutable paper, not graph parity guessed by continuity. The pure-c exterior relation and physical conditional \(\xi\) criterion were unaffected.
