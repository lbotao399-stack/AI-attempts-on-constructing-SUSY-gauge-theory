# Conjoined ordinary clock readings for the heavy Ward sign

At the original \(t=N/3\), use \(G=G_+(t), A=\partial_0^cc_1(t)\) and \(\lambda_s=A+sG\) for \(s=\pm1\). For each output spin, assign \(X_s=\sqrt{|\lambda_s|}E_s,\ Y_s=\sqrt{|\lambda_s|}B_s\) when \(\lambda_s\ge0\), and interchange \(E_s,B_s\) when \(\lambda_s<0\). Write \(X=X_++X_-\), \(Y=Y_++Y_-\). Spin orthogonality and the exact [electric--magnetic clock contrast](WARD_ELECTRIC_MAGNETIC_CLOCK_CONTRAST.md) yield
\[
P/Z_N^2=\tfrac12\delta_t(C_X-C_Y),\qquad C_M(k)=\|M\|_k^2.
\]
Keep \(\lambda_s\) evaluated only at the original clock. No positivity of the full reader weight is imposed. The sign can thus be tested by two ordinary conjoined positive norms at \(t\pm1\), with the same original source columns and source normalization. For \(J_M=C_M(t-1)-C_M(t+1)\), \(J_X-J_Y\ge\epsilon>0\) yields \(P/Z_N^2\le-\epsilon/4\).

The polarized part alone is the reflected slope of one ordinary conjoined mark: \(U=E_++B_-\), \(V=E_-+B_+\). Coherent adjunction exchanges \(U,V\) up to the original unitary spin frame, so \(C_V(k)=C_U(N-k)\), while \(C_U-C_V=C_1^E-C_1^B\). Its slope is \(\delta C_U(t)+\delta C_U(N-t)\). Do not assume \(U\) is self-coherent or that either slope has a fixed sign. A sufficient condition is that their sum be at most \(-M\) and \(|\delta_t(C_2^E-C_2^B)|\le m\) with \(GM>|A|m\).

Spinless scalar reflection data cannot decide this sign. On two equal-gap dominant transitions of opposite spins take identical \(\chi=1\). Set \(E=1/2+su,\ B=1/2-su\) and add the coherent reverse, with real \(u\ne0\). Replacing \(u\) by \(-u\) preserves all spinless \(E,B,\chi\) clocks and has \(A=0,G>0\), but reverses the polarized difference. A native estimate must keep conjoined orientation information. No such comparison is asserted.

A sufficient positive-margin test uses the unweighted midpoint Hilbert--Schmidt entry measure of \(U\), including the original fixed padding and \(N^3Z_N\) normalization. Let \(M\) denote its midpoint-sandwiched marked matrix and let \(\Omega\) be the signed logarithmic transfer ratio with the convention \(\delta C_U(k)=\langle M,e^{(k-N/2)\Omega}\sinh(\Omega)M\rangle_{\rm HS}\). Then the reflected slope equals \(2\langle M,\sinh(\Omega)\cosh(h\Omega)M\rangle_{\rm HS}\), \(h=N/2-t\). Set \(D(a)=\|\mathbf1_{\Omega\le-a}M\|^2-\|\mathbf1_{\Omega\ge a}M\|^2\). The layer-cake identity gives that slope as
\[
 -2\int_0^\infty [\cosh a\cosh(ha)+h\sinh a\sinh(ha)]\,D(a)\,da .
\]
A nonnegative \(D\) with margin \(\eta\) on \([a_1,a_2]\) pays \(M_{\rm gap}=2\eta[\sinh a_2\cosh(ha_2)-\sinh a_1\cosh(ha_1)]\) in the sufficient condition above. This uses signed orientation but neither a hard gap nor an electric--magnetic cross Gram. The dominance of actual midpoint tails is open.
