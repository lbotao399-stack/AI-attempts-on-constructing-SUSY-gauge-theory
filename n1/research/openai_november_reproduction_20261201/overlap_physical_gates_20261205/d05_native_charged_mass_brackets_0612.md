# Stable finite-mass brackets for the native D05 charged coefficient

Pin: main ce301a0aa5a4d3428e4f948e7f7bd04e8845f23d. Use the original AP half-overlap source, regulator family, and gauge law from [the separated Wick excess](../../joint60_20261209/overlap/separated_wick_excess.md). When using the existing D05 pressure trajectory this means \(\beta=3\log N/\pi^2\) and \(N=32\cdot3^j\). The positive masses below are proof probes at a single fixed \(N\), not the massless target or a redefinition of the physical source.

## Finite-volume exact bracket

Let \(u=m^2\) and define \(F_N(u)=\int_{\nu=+4}\mathrm{Pf}(CD_{\sqrt u})\,d\mu_{\beta}\), using the exact index sector and the [native globally oriented spectral polynomial](../../overlap_adjoint_20261205/spectral_mass.md). The quartet saturation formula gives
\[
F_N(u)=u\sum_{r\ge0}a_{r,N}u^r,\qquad
a_{r,N}\ge0,\qquad
a_{0,N}=W_{4,N}=\int_{\text{pure }+\,\text{quartet}}p_{\rm red}\,d\mu_\beta.
\]
Indeed in index \(+4\) the two complex chiral nullities differ by four and are even; \(\dim_{\mathbb C}\ker D=4+4\ell\). The fixed-matrix formula is \(u^{1+\ell}\prod_{\Im z>0}[|z|^2+(1-|z|^2)u]^{\mathrm{mult}(z)/2}\). It includes all accidental opposite-chirality zeros. Only \(\ell=0\) contributes to \(a_0\); no artificial projection is used at positive probe mass.

For a chosen \(0<s<1\) and \(u>0\), let
\[
T_j=\frac{F_N(s^j u)}{s^j u},\qquad
P_k(X)=\prod_{i=1}^k\frac{X-s^i}{1-s^i}
       =\sum_{j=0}^k b_{k,j}X^j,\qquad
L_k=\sum_{j=0}^k b_{k,j}T_j.
\]
By positive coefficients, \(L_k=\sum_r a_{r,N}u^r P_k(s^r)\). The value at \(r=0\) is one; the next \(k\) values vanish. All remaining residuals have sign \((-1)^k\) and magnitude bounded by
\[
e_k(s)=\frac{s^{k(k+1)/2}}{\prod_{i=1}^k(1-s^i)}.
\]
Consequently odd \(k\) give \(L_k\le W_{4,N}\), even \(k\) give \(W_{4,N}\le L_k\), and in both cases \(|L_k-W_{4,N}|\le e_k(s)T_0\). These enclosures require no singular-value lower bound, spectral-projector convergence, or assumption about absolute partition size.

The same formulas hold after dividing by any positive independently fixed scale \(J_N\) shared by the probe masses. For an independent opposite-Weyl composite calibration \(C_N>0\) in original vacuum units, take \(J_N=Z_0 C_N\) and multiply the bounds by two to read the D05 normalization ratio \(2W_{4,N}/(Z_0 C_N)\). A sufficient certificate is a physical sequence \(u_N>0\) and a fixed odd \(k\) with \(\liminf L_k/J_N>0\), together with finite \(\limsup T_0/J_N\). If each normalized probe has a limit for all fixed \(j\), and \(T_0/J_N\) is bounded, the uniform bound \(e_k(s)\to0\) also implies convergence of \(W_{4,N}/J_N\) by taking \(k\to\infty\) *after* the large-\(N\) comparison. No interchange of a derivative and a cutoff limit is assumed. This scalar comparison would still need the same-source separation result and a common continuum hierarchy.

## Stable evaluation and scope

Alternating coefficients do not make the normalized arithmetic ill-conditioned at high order: \(\sum_j |b_{k,j}|=\prod_{i=1}^k(1+s^i)/(1-s^i)\), bounded uniformly in \(k\) for every fixed \(s<1\). Thus a known normalized additive error \(\delta\) on each \(T_j/J_N\) produces at most \(C_s\delta\) error on \(L_k/J_N\). Relative errors are likewise controlled if \(T_0/J_N\) is bounded since \(T_j\le T_0\). This does not turn bulk logarithmic bounds into the needed precision: the charge-sector positive-mass pressure and the mixed-source calibrator must be controlled in the same original law and physical units. In particular an index-zero estimate cannot be plugged in for \(F_N\).

Algebra check: 686 exact dyadic node/order cases checked the anchor, annihilation, error sign and bound. These are polynomial checks, not new charged-sector estimates. No rubric change or score increase.


## Direct axial numerator and separate stable calibrator

The independent 06:12 source audit gives a shorter numerator probe and makes the same interpolation useful for the denominator. In the exact chart of [contact-subtracted site sources](../../overlap_adjoint_20261205/reflected_chiral_powers.md), a constant positive-Weyl source \(t\) in index \(+4\) gives the original charged polynomial \(A_N(t)=t^2 W_{4,N}\) exactly. This follows from axial selection of precisely two positive pairs and the coefficient-one constant profile on each kernel line; accidental larger kernels vanish by saturation. No positive-vacuum-mass extrapolation is needed if this chiral source is used instead.

Independently, take the two previously fixed separated nonnegative physical profiles for the opposite-Weyl calibrator \(C_N\), with common strength \(t\). Keep the entire \(\nu=0\) sector of the original contact polynomial. Axial selection pairs equal degrees in the two chiralities, and coefficientwise positivity follows from the positive-mass centered-line determinant and its undivided massless limit. After subtracting its constant \(Z_0\), this gives \(G_N(t^2)=t^2 \sum_{j\ge0} c_{j,N}t^{2j}\), \(c_{j,N}\ge0\), \(c_{0,N}=Z_0 C_N\). The formula for \(P_k\) thus brackets the calibration denominator using \(G_N(s^j u)/(s^j u)\), with the same stable error. In particular \(G_N(u)/u\ge Z_0 C_N\), so already
\[
\frac{2W_{4,N}}{Z_0 C_N}\ \ge\ \frac{2A_N(\sqrt u)}{G_N(u)}
\qquad(G_N(u)>0).
\]
Using a positive odd bracket for \(Z_0 C_N\) yields the companion upper bound. This pair of probes compares an actual charged and actual neutral observable at the same chosen scale, without fitting the target coefficient or assuming common bulk pressure implies their relative normalization. The quantitative physical-scale ratio remains open.
