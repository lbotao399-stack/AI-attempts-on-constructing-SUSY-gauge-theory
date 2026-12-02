# A scale-local criterion for common-history limits

This is a consistency criterion for a supplied coarse hierarchy, not
a proof that the Wilson–Majorana blocks obey it. Use common normalized
coordinates on the nested depths \(N<M\), at fixed physical tuning
parameter \(x\). Write \(p_L=T_L(p_L;x)\), \(L=N,M\), and
let \(\pi_N\) be the restriction to the first \(N\) coordinates
in the *same* blocked variables. Uniform contraction of each
\(T_L\) is not by itself consistency across depths. Define the
actual comparison residual
\[
 r=T_N(\pi_N p_M;x)-\pi_N T_M(p_M;x).
\]
Assume the comparison line segment stays in the common chart, and
the ordinary row-sum norm of the derivatives of \(T_N\) is bounded
by \(Q<1\). Then the difference of the two fixed points satisfies
\((I-J)(p_N-\pi_Np_M)=r\) with the integrated segment derivative
\(J\). In the scale-weighted norm
\(\|v\|_\kappa=\sup_s e^{\kappa(N-s)}\|v_s\|\),
the operator norm of \(J\) is bounded by \(q_\kappa<1\) if
\(\sup_s\sum_j e^{\kappa(j-s)}\|\partial_j(T_N)_s\|\le q_\kappa\).
This hypothesis follows in a finite-band chart of range \(h\)
from \(Q<1\) and \(\kappa<-\log Q/h\).
If \(r\) is the sum of a bulk error bounded by \(\epsilon_N\)
in ordinary norm and a UV boundary error bounded by \(D\) in
the weighted norm, resolve the two sources with the same \(J\).
Then for every coordinate \(s\),
\[
 |(p_N-\pi_Np_M)_s|
 \le \epsilon_N/(1-Q)+D e^{-\kappa(N-s)}/(1-q_\kappa).
\]
This makes a depth-independent UV discrepancy invisible at fixed
scales, *provided* the actual defect is concentrated there. If
the map is exactly range \(h\), a residual supported on the last
\(h\) coordinates first affects coordinate \(s\) after
\(\max(0,\lceil(N-h+1-s)/h\rceil)\) powers of \(J\).

For actual signed tuning one would next compare the signed numerator
and determinant at that same normalized scale, prove a determinant
floor and a unique strictly transverse limiting root, and obtain
root convergence by the numerator difference divided by the slope
floor. A terminal positivity anchor or a family of positive finite
measures alone does not give these properties. For example
\(T_N(p;x)=(x+(-1)^N/4,0,\ldots)\) has contraction constant zero,
but an alternating first coordinate and alternating zeros of the
observable \(p_1\). It fails residual locality. No actual jointly
tuned history, transferred terminal readout, or score follows.
