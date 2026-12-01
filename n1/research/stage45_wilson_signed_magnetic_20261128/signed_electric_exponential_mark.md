# A positive angular-momentum mark from the complex Wilson kernel

Use the original compact Wilson gauge action and one adjoint Wilson–Majorana fermion with antiperiodic time. Let \(\beta\ge1\) and let the real bare mass be time independent, with spatial profile \(m(x)=m_+(x)-d(x)\), \(m_+\ge0\), \(0\le d\le\delta<1\). The mass here is in the canonical dimensionless normalization. Set \(D_- =\sum_x d(x)\), and let \(\mathbb E_m\) denote the positive physical transfer marginal of the joint link irreps at one temporal boundary. If \(J\) is a set of bonds in that boundary, \(\nu_\ell\) is the irrep dimension at \(\ell\), and \(\eta_\ell\ge0\), then
\[
 \mathbb E_m\prod_{\ell\in J}
 \frac{\sinh(\nu_\ell\eta_\ell/2)}{\nu_\ell\sinh(\eta_\ell/2)}
 \le
 \exp\!\left[\frac{6D_-}{1-\delta}+
       \beta\sum_{\ell\in J}(\cosh(\eta_\ell/2)-1)\right].
 \tag{1}
\]
At \(\eta_\ell=0\) the factor is its limit one. The denominator in (1) is the original signed partition at the given profile, and the mark affects only its one indicated temporal boundary. In particular, every fixed nonnegative moment obeys
\[
 \mathbb E_m(\nu_\ell^2-1)^k
 \le C_k\,\beta^k\,\exp[6D_-/(1-\delta)].\tag{2}
\]
At nonnegative mass these estimates are independent of the full mass profile. They also hold uniformly for signed static profiles with bounded total negative mass per spatial slice. For a negative homogeneous mass of logarithmic size, the displayed mass cost is extensive in the slice, so it does not establish the needed volume-independent signed moment.

## Exact complex-angle mark on one link

Let \(T_a=-i\sigma_a/2\), \(T_n=n^aT_a\) for unit \(n\in S^2\), and let \(W_\beta(U)=\exp[-\beta+\tfrac\beta2\operatorname{tr}U]\). The trace polynomial gives its holomorphic continuation to \(SL(2,\mathbb C)\). Define the marked class kernel
\[
 W_{\beta,\eta}(U)=\int_{S^2}W_\beta(e^{i\eta T_n}U)\,d\sigma(n),\qquad
 \int_{S^2}d\sigma=1.
\]
The unmarked convolution has Peter–Weyl eigenvalue \(a_\nu(\beta)=2e^{-\beta}I_\nu(\beta)/\beta\) on the irrep of dimension \(\nu\). Its character series continues uniformly on compact sets of the extra rotation parameter because \(a_\nu\) has factorial decay in \(\nu\) at fixed \(\beta\). Equivalently one first proves the next identity for a real compact rotation and continues that scalar parameter analytically. The sphere integration is an average over conjugates of \(e^{i\eta T_3}\), so Schur's lemma gives a scalar multiplier on each irrep. Its character divided by dimension is
\[
 b_\nu(\eta)=\frac1\nu\sum_{r=-(\nu-1)/2}^{(\nu-1)/2}e^{\eta r}
            =\frac{\sinh(\nu\eta/2)}{\nu\sinh(\eta/2)}>0.
\]
Thus the convolution for \(W_{\beta,\eta}\) is positive, with eigenvalues \(a_\nu b_\nu\), and is trace class. If \(U=xI-iq\cdot\sigma\) with \(x^2+|q|^2=1\), the real part of \(\operatorname{tr}(e^{i\eta T_n}U)/2\) is \(x\cosh(\eta/2)\). Consequently
\[
 |W_{\beta,\eta}(U)|
 \le e^{\beta(\cosh(\eta/2)-1)} W_\beta(U).\tag{3}
\]
The marked kernel itself need not be nonnegative as a function of \(U\). Its exact value is the positive exponential factor \(e^{-\beta+\beta x\cosh(\eta/2)}\) times \(\sin(\beta|q|\sinh(\eta/2))/(\beta|q|\sinh(\eta/2))\).

For completeness, an elementary differential mark gives a direct moment proof under any nonnegative mass profile. In the scalar class coordinate \(x\), the Casimir \(4\Delta\) acts as \((1-x^2)\partial_x^2-3x\partial_x\). If \(P_k(x)=W_\beta^{-1}(-4\Delta)^k W_\beta\), then
\[
 P_{k+1}=-(1-x^2)(P_k''+2\beta P_k'+\beta^2P_k)
                    +3x(P_k'+\beta P_k),\qquad P_0=1.
\]
Put \(y=\beta(1-x^2)\). Inductively \(P_k/\beta^k=(-y)^k\) plus terms of lower degree in \(y\), with coefficients polynomial in \(x,\beta^{-1}\) that are bounded for \(\beta\ge1\). In checking the induction, \(d/dx=\partial_x-2\beta x\partial_y\); any term with an extra factor \(y\) and only \(\partial_x\) kills the constant leading coefficient. For odd \(k\) this gives the pointwise upper bound \(P_k\le C_k\beta^k\) on the entire compact group. It is not a lower bound. The operator mark is positive with spectral factor \((\nu^2-1)^k\). The nonnegative original Pfaffian law then gives (2) for odd \(k\) at \(d=0\), and interpolation gives all other \(k\). In particular \(P_1=3\beta x-\beta^2(1-x^2)\), exhibiting the obstruction to this direct pointwise argument at signed mass.

## Exact comparison of the signed static profile

In the canonical fermion slice operator, let \(B_+=B_{m_+}\ge I\) and \(B_m=B_+-d\), where \(d\) is extended by identity on the six canonical modes at each site. The pairing congruence is identical at the two masses. Put \(C=B_+^{-1/2}d B_+^{-1/2}\), so \(0\le C\le\delta I\) and \(\operatorname{Tr}C\le6D_-\). For the middle Fock density \(N(B)=\det B\,\Gamma(B^{-1})\), direct conjugation by \(N(B_+)^{-1/2}\) gives the exact relative operator
\[
 \det(I-C)\,\Gamma((I-C)^{-1}).
\]
The factors on an occupation sector are \(1-c_i\) over its unoccupied modes. Hence the complete Fock densities obey
\[
 e^{-6D_-/(1-\delta)}F_{m_+}\preceq F_m\preceq F_{m_+}.
 \tag{4}
\]
This is uniform in the compact spatial links and uses no commutation between \(B_+\) and \(d\).

Let \(D_m=vF_m\) denote the ordinary spatial Fock multiplication, with \(v\) the spatial Wilson weight. Let \(K\) be the original positive multi-link convolution and \(K_H\) the convolution obtained by multiplying its spectral coefficients by \(H=\prod_{\ell\in J}b_{\nu_\ell}(\eta_\ell)\). Both preserve the physical gauge subspace. Their positive transfer sandwiched by \(D_m^{1/2}\) is denoted \(T_m(K)\) and \(T_m(K_H)\). The numerator of the one-boundary mark is exactly
\(\operatorname{Tr}_{\rm phys}(T_m(K)^{N_t-1}T_m(K_H))\). The spectral probabilities of the joint irreps are nonnegative because their insertion is a positive operator and they sum to one at \(H=1\). This marginal does not require a positive two-slice gauge law. Schatten Hölder gives
\[
 \mathbb E_m H\le
  \left(\frac{Z_m(K_H)}{Z_m(K)}\right)^{1/N_t},\qquad
 Z_m(L)=\operatorname{Tr}_{\rm phys}T_m(L)^{N_t}.
\]
Apply (4) on the common physical Hilbert space using the isospectral transfer representation \(L^{1/2}D_mL^{1/2}\). The min–max comparison gives the lower factor \(e^{-6N_tD_-/(1-\delta)}\) for \(Z_m(K)\) relative to \(Z_{m_+}(K)\), and the upper factor one for \(Z_m(K_H)\) relative to \(Z_{m_+}(K_H)\). These comparisons use scalar eigenvalues, without assuming that powers preserve the Loewner order.

The original oriented Pfaffian at \(m_+\ge0\) is pointwise nonnegative by Wilson accretivity and continuation from strictly positive mass. At this profile (3) can therefore be applied to every gap in the path integral for \(Z_{m_+}(K_H)\), even though the marked gauge factor can change sign. The absolute bound gives
\[
 Z_{m_+}(K_H)\le
 \exp\!\left[N_t\beta\sum_{\ell\in J}(\cosh(\eta_\ell/2)-1)\right]
 Z_{m_+}(K).
\]
Combining these inequalities proves (1). All finite gauge and Fock normalizations are kept in the same traces, and the factor \(1/N_t\) is why only one spatial slice's mass cost remains.

Taking \(\eta=\beta^{-1/2}\) in the single-bond bound, \(b_\nu(\eta)\gtrsim e^{\nu/(4\sqrt\beta)}\) with a numerical constant, since \(\sinh x/x\gtrsim e^{x/2}\) for \(x\ge0\) and \(\eta\le1\). The right side of (1) then costs a fixed constant in addition to its mass factor. This implies (2) for all fixed moments. More generally, a joint event \(\nu_\ell\ge M_\ell\) for all marked bonds is at most the right side of (1) divided by \(\prod_{\ell\in J}b_{M_\ell}(\eta_\ell)\), since \(b_\nu\) increases in \(\nu\). At a single bond, choosing \(\eta\) proportional to \(M/\beta\) on \(\sqrt\beta\le M\le c\beta\) gives a Gaussian moderate tail, up to a polynomial in \(M/\sqrt\beta\) and the mass factor. The displayed product estimate can also amortize that same one-slice mass cost when estimating a large set of simultaneous high labels. It leaves open the uniform signed mass estimate for each individual bond on a cubic logarithmic trajectory.

## Improved uncut second moment in homogeneous signed slabs

At homogeneous \(m=-t\) in a fixed compact subinterval of \((-1,0]\), the [positive irrep entropy bound][spectrum] gives, individually on each bond,
\[
 \mathbb E_m\phi_\beta(\nu_\ell)\le C,\qquad
 \phi_\beta(\nu)=\sqrt{\beta^2+\nu^2}-\beta.
\]
It follows by marking an entire boundary with \(e^{c\sum_\ell\phi_\beta(\nu_\ell)}\), comparing its convolution to \(K_{2\beta}\) by the Bessel Riccati bound, and using the pure-gauge upper and vacuum-compression lower comparison in the same physical partition. Spatial translation then gives the individual first moment.

Together with (1) this yields the improved actual signed second moment
\[
 \mathbb E_m\nu_\ell^2
 \le C\left(\beta+\frac{tV_s}{\log(2+tV_s/\beta)}\right),
 \tag{5}
\]
where \(V_s\) is the spatial slice volume. To see this, put \(B=\beta+tV_s\), \(L=\log(1+B/\beta)\) and take \(\eta=2L\) on the selected bond. Since \(L\ge\log2\) and \(\beta(\cosh L-1)\le C B\), (1) gives \(\mathbb E_m b_\nu(2L)\le e^{CB}\). The maximal weight term in the character sum gives \(b_\nu(2L)\ge e^{(\nu-1)L}/\nu\). Thus for sufficiently large fixed \(A_0\), with \(A=A_0(1+B/L)\),
\[
 \mathbb E_m\nu^2\mathbf1_{\nu>A}
 \le e^{CB}\sup_{\nu>A}\nu^3 e^{-(\nu-1)L}\le C.
\]
On \(\nu\le A\), the identity \(\nu^2=(\sqrt{\beta^2+\nu^2}+\beta)\phi_\beta(\nu)\) bounds the remaining expectation by \(C(\beta+A)\). Simplifying \(B/L\) gives (5).

In particular (5) yields the desired \(O(\beta)\) second moment whenever \(tV_s=O(\beta)\), even though the negative-mass factor in (2) need not be bounded. For masses of order \(g^2\) this includes slabs with \(V_s=O(\beta^2)\). Together with the exact [full electric source reduction][difference], it gives the uncut \(O(g^2)\) separated two-source bound on those slabs. On the cubic logarithmic sequence, \(V_s\gg\beta^2\), so (5) still leaves a volume-dependent term.


## Joint high-label counting on logarithmic slabs

If \(\log(3eV_s)\le C_0\beta\), a joint use of (1) further improves the volume term in (5) to
\[
 \mathbb E_m\nu_\ell^2
 \le C_{C_0}\left(\beta+
       \frac{t^2V_s}{\log^2(2+tV_s/\beta)}\right). \tag{6}
\]
Indeed, at threshold \(u\ge A_{C_0}\beta\) choose \(\eta=2\log(u/\beta)\) on every selected bond. The maximal weight term in \(b_u\) gives a one-bond exponent
\[
 c_\beta(u)=\log b_u(\eta)-\beta(\cosh(\eta/2)-1)
   \ge \tfrac12 u\log(u/\beta)\ge2\log(3eV_s)
\]
for sufficiently large \(A_{C_0}\). For any set of \(k\) bonds, (1) bounds their simultaneous high event by \(e^{D-c_\beta(u)k}\), where \(D=6tV_s/(1-\delta)\) is paid only once. Let \(K_u\) count all high bonds. The union over sets of \(k\) gives
\[
 \mathbb P_m(K_u\ge k)\le\min\{1,e^{D-c_\beta(u)k/2}\}.
\]
Spatial translation for the selected bond orientation gives \(\mathbb P_m(\nu_\ell\ge u)\le V_s^{-1}\mathbb E_m K_u\). Summing in \(k\) bounds this by \(C(t/c_\beta(u)+V_s^{-1})\); when \(c_\beta(u)\ge4(D+1)\) the stronger \(CV_s^{-1}e^{-c_\beta(u)/4}\) holds.

The contribution to the second moment from the truncated variable \(\min(\nu_\ell,A_{C_0}\beta)\) is \(O(\beta)\) by the one-bond \(\phi_\beta\) bound. The lower estimate for \(c_\beta(u)\) exceeds \(4(D+1)\) above a threshold \(U\le C(\beta+D/\log(2+D/\beta))\). Summing the middle tail in the second moment costs at most
\[
 C t\sum_{A_{C_0}\beta\le u\le U}\frac1{\log(u/\beta)}+C\frac{U^2}{V_s}.
\]
Splitting the sum at \((\beta U)^{1/2}\) bounds it by \(C U/\log(U/\beta)\) when the interval is nonempty. The exponential tail above \(U\) is bounded. For \(V_s\ge\beta\) the displayed costs are bounded by the right side of (6), using \(D\asymp tV_s\). For \(V_s<\beta\), (5) already gives \(O(\beta)\). This proves (6), including the logarithmic cubic case, without assuming independence of the high labels. At \(t=O(1/\beta)\), \(\beta\asymp\log N\), \(V_s=N^3\), its volume term is \(O(V_s/\beta^4)\). Uniformity in \(N\) at the original logarithmic scale is still open.

[spectrum]: signed_thermal_electric_spectrum.md
[difference]: signed_thermal_electric_difference.md
