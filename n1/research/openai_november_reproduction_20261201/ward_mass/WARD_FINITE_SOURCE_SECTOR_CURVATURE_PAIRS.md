# Native sector curvature pairs from finite-source partitions

For real same-cut magnetic Majorana marks \(M_f,M_g\) with commuting gauge coefficients, CAR give \(M_f^2=\|f\|^2I,\ M_g^2=\|g\|^2I\). Thus both \((M_fM_g)^\dagger(M_fM_g)\) and its reverse equal \(\|f\|^2\|g\|^2I\), without assuming the two Clifford vectors anticommute. The exact two-arc bound applies to this pair mark if it is the actual insertion at that cut.

For \(D_p=1-\operatorname{tr}_2(U_p)/2\), let \(X_p=D_p(2-D_p)\in[0,1]\); this is the full squared adjoint curvature coefficient in the quaternion basis. Weighted Cauchy on the original clover terms bounds \(\|f\|^2\) by a fixed positive linear combination of \(X_p\), with the supplied clover coefficients retained. Full same-cut moments are derivatives of the sector partition
\[
 Z_e(\eta)=\operatorname{Tr}\big(P_e B^N e^{-\sum_p\eta_pD_p}\big).
\]
For example \(\operatorname{Tr}(P_eB^NX_pX_q)\) is \([(-2\partial_p-\partial_p^2)(-2\partial_q-\partial_q^2)Z_e](0)\), including all contact terms when \(p=q\). Use derivatives of \(Z\), not \(\log Z\). A finite Fourier combination of twisted partitions implements \(P_e\).

One can avoid derivatives if four finite-source positive-sector partitions can be certified. For \(0\le X,Y\le1\) commuting at the same cut set \(Z_e(s,t)=\operatorname{Tr}(P_eB^N e^{-sX-tY})\). Write \(\Delta=Z_e(0,0)-Z_e(s,0)-Z_e(0,t)+Z_e(s,t)\). Then
\[
 \frac{\Delta}{st}\le\operatorname{Tr}(P_e B^N XY)
 \le\frac{\Delta}{(1-e^{-s})(1-e^{-t})},\qquad s,t>0.
\]
This uses positive equal-cut Hilbert trace and the elementary scalar inequalities for \(1-e^{-sX}\); it does not require a pointwise positive Pfaffian gauge integrand.

At distinct cuts \(\operatorname{Tr}(P_e B^a X B^b Y)\) need not be positive even for positive commuting marks. In a three-dimensional example let \(C\) be symmetric with diagonal 3 and \(C_{12}=1/10,C_{13}=1,C_{23}=-1\), positive by strict diagonal dominance. Take \(B=C^{1/a}\), \(b=2a\), and \(X,Y\) the first and second coordinate projections. The trace is \(C_{12}(C^2)_{12}=-0.04\). The correct mixed bound is two-arc Cauchy followed by the same-cut moments on \(X^2,Y^2\). No native finite-source partition values have been evaluated.
