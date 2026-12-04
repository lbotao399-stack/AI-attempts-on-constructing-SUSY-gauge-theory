# A noncommuting native spectator lifts the residual mirror variance

Keep the original heavy N36 AP Wilson–Majorana geometry of WARD_NATIVE_NONCENTRAL_SEVEN_ROW_ACCEPTANCE, including the dynamical direction-one bond at clock 0 and the fixed pulse \(U_{11}=(399/401,40/401,0,0)\) on the same spatial bond. Now freeze a third bona fide parallel *spatial bond*, at clock 5, to \(U_5=(399/401,0,40/401,0)\). It is on the second color axis and does not commute with \(U_{11}\). It does not share an active Wilson plaquette, hence the original staple remains \(H=6\beta=48\log6\), and the **same** \(y\mapsto-y\) reflection remains exactly weight preserving. The archived all-origin clover audit at lags 11, 12, 13 excludes source support at clock 5; the new link perturbs only the native oriented sea and propagation, and the original AP copies are independent. This isolates a failure of axis-based cancellation caused by the fermion environment, not by a wrong Wilson weight.

For the full signed row \(p=t_1\) with its two original clover factors restored, let \(f(q)=[p(q)+p(Jq)]/2\) where \(J\) changes the first imaginary component \(y=q_1\). Using \(q_0=399/401,\ q_1=1/32,\ q_3=0,\ q_2=\pm\sqrt{(40/401)^2-(1/32)^2}\), outgoing directed intervals give
\[
 f(q_+)\in(4.65951,4.65953)10^{-23},\qquad
 f(q_-)\in(-4.65768,-4.65765)10^{-23}.
\]
The second value can be computed with \(q_2>0\) and the sign of \(U_5\)'s imaginary part reversed: a global conjugation by a \(\pi\) color rotation about axis 1 relates that point to the same fixed exterior with \(q_2<0\). At the first of these quaternions deleting \(U_5\) gives about \(9.24638\cdot10^{-27}\); replacing it instead by a pulse on axis 1 gives \(3.73812\cdot10^{-22}\). Orienting \(q_2=0\) and the transverse component along axis 3 at the noncommuting exterior gives \(9.24779\cdot10^{-27}\). These are directed complete native arithmetic statements, not sign fits. The noncommuting pair difference at one **fixed** exterior will be used below, not a difference between exteriors.

## Deterministic lower bound for variance on the entire one-link conditional

The positive measure here is the true normalized Wilson-only conditional with density \(e^{H(q_0-1)}/Z(H)\) relative to \(S^3\) Haar, not the signed-vacuum nor the absolute-current proposal. Let \(g=f-E_H f\). As a native separated one-link cofactor row, \(g\) is a polynomial restriction of degree at most 10, also after mirror and subtraction. Since \(f(q_+)-f(q_-)>9.31\cdot10^{-23}\), at least one node \(q_*\) has \(\lvert g(q_*)\rvert >4.655\cdot10^{-23}\) even without evaluating that mean.

In stereographic tangent coordinates \(v\) centered at this point use the whole cube \(B=[-1/24,1/24]^3\), volume \(1/1728\), and set \(Q(v)=(1+|v|^2)^{10}g(q(v))\). This is polynomial through degree 20 and \(Q(0)=g(q_*)\). For the on-cube midpoint evaluation norm, Legendre orthogonality gives
\[
 \int_B Q(v)^2\,dv\ \ge\ \frac{|Q(0)|^2}{1728\,K},\qquad
 K=\!\sum_{i+j+k\le20}\prod_{n\in\{i,j,k\}}(2n+1)P_n(0)^2<498.
\]
The exact replay evaluates the dyadic-rational sum. Since \(\|v\|^2\le1/192,\;\|v\|<3/40\) and the projection of the real-axis direction onto the tangent has norm \(40/401<1/10\), the stereographic identity gives \(1-q_0(v)<2/401+1/96+3/200<1/32\). Thus the Boltzmann factor exceeds \(1/16\) for \(H<87\) (the elementary atanh series gives \(\log 16>87/32\)). The normalized Haar Jacobian is \(4\pi^{-2}(1+|v|^2)^{-3}\); including \(Q^2\) denominator, Haar×Boltzmann costs at most the reciprocal of \(1/48\) by Bernoulli's inequality. Finally \(Z(H)\le\sqrt{2/\pi}H^{-3/2}<1/900\) for \(H>84\), by the scalar \(S^3\) marginal and Gamma integral. These give
\[
 \sqrt{\operatorname{Var}_H f}>4.655\cdot10^{-23}
       \sqrt{\frac{900}{48\cdot1728\cdot498}}>2.16\cdot10^{-25}.
\]
The previous full-sphere replay bounds the mirror-averaged \(t_1\) *RMS*, with no spectator, by \(4.92\cdot10^{-26}\), hence its standard deviation is no larger. The new conditional standard deviation therefore exceeds even that prior RMS by more than a factor 4.3. The native mirror remains **unbiased** with the correct Wilson-only measure; it is the spectacular previous variance suppression that cannot be inherited unchanged. This example supplies no ambient sign or lower bound on the typical exterior variance.

Replay uses the same directed free AP Fourier table and a \(36\times36\) actual spin/color bordered update; row readouts are at positive-pivot points only, while the polynomial argument is on the complete original raw row and not a division by the sea. It checks every stated \(t_1\) point interval, the dyadic Legendre bound and the final variance scale. This is a finite calibration, no B08.3.3 or score claim.
