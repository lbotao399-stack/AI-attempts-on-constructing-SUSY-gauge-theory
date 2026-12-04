# Entire native third-link exterior covered by a directed Schur comparison

Work at \(N=36\), \(m=-1/2\), \(\beta=4\log36\), with all original AP clover sources and oriented Pfaffian conventions of WARD_NATIVE_FULL_TWO_LINK_INTEGRAL. The two old variable links \(A\) are on direction-one bond \(x=0,y=z=0\), at clocks 0 and 11. Allow **any actual \(SU(2)\) value** on a third direction-one link \(E\) at \(x=0,y=z=18,t=5\). Every other link remains identity. This is a nonflat exterior for the two-link calculation (unless the extra link is identity). The three links share no plaquette; their Wilson conditional weights therefore factor. New electric/magnetic clover support is only at clocks \(4,5,6\), which cannot enter any source pair at lags 11–13, also after periodic indexing of gauge fields. Existing endpoints, gauge source maps, and fermionic AP seam factors are unchanged. This is not an ambient unrestricted field law.

For each external \(q_E\), the following bounds apply after doing the **entire** independent two-link Wilson–Haar integral, with oriented cofactor marks and including its previously tested chart complement. At fixed \(q_E\), divide out the same oriented single-link sea \(p(E)>0\) from all components. Then the normalized two-link averages satisfy
\[
 \big\|(\bar\tau,\bar s,\bar c)_E/p(E)
       -(\bar\tau,\bar s,\bar c)_0/p(\mathrm{flat})\big\|_\infty
 \le 5\cdot10^{-27}.
\]
Here \(\bar{}\) includes the normalized pure-Wilson conditional gauge averaging, not normalization by a separate fermionic vacuum.

## Exact resolvent constants and a useful close-to-one sea bound

Let \(G\) be the true heavy flat Wilson inverse; use its same real two-spin block on the selected site geometry (the other block is an exact duplicate). Write \(V_A,V_E\) for the hop perturbations; their norm is at most two because the endpoint swap uses complementary Wilson half-spin projectors and adjoint color rotations. For \(T_A=G_{AA},T_E=G_{EE}\), the original exact directed Fourier replay gives (spectral operator norm unless stated)
\[
 \|T_A\|,\|T_E\|\le .318,\qquad
 \|T_A-(T_A)_{\rm isolated}\|\le10^{-4},\qquad
 \|G_{AE}\|,\|G_{EA}\|\le 74\cdot10^{-12}.
\]
Here the selected A endpoints number four, the E endpoints number two, and color is the identity in the flat inverse. For the spatial offset \((18,18)\) multiply the exact AP momentum summand by \((-1)^{n_y+n_z}\); contributions odd in the transverse sine still vanish, including the surviving magnetic source projection. Each directed scalar entry needed from far timestamps is bounded by \(13\cdot10^{-12}\), giving the indicated Frobenius bound. Each actual summed clover-to-A row or column, with that pulse's source-color vector factored out, has norm at most .37; at E the corresponding far norm is at most \(74\cdot10^{-12}\) (electric has at most four entries, each from two endpoint coefficients; magnetic has at most two entries, each from two doubled coefficients). The direct flat source-source scalar magnitude after extracting the two color norms is at most \(10^{-3}\). All these bounds are independently asserted by the checker using the exact native source conventions and matched full Fourier weights, not generic exponential falloff guesses.

For a single isolated direction-one pulse \(q=(\sqrt{1-r^2},v)\) with \(r=|v|\) (or either scalar hemisphere), reflect the two endpoint spatial propagators into their \(\gamma_1\) eigenspaces. The projected coefficient for both active endpoint directions is \(d=g_{\rm diag}(0,1)-g_{\gamma_1}(0,1)\in[-.032,-.031]\); the zero-time spin offdiagonal changes sign under endpoint swap, and the opposite hopping projectors therefore give this same coefficient. In that basis each spin sector has only one directional update, so the nontrivial selected determinant is the product of the two three-color factors \(\det[I-d(\operatorname{Ad}q^{\pm1}-I)]\). An adjoint rotation fixes the real axis and has conjugate eigenvalues \(\exp(\pm2i\theta)\) with \(\sin^2\theta=r^2\). Thus
\[
  \det K_{\rm isolated}=(1+4d(1+d)r^2)^2\in(0,1].
\]
Adding solely the A cross-clock block is a rank-at-most-eight correction (each pulse update has rank at most four in a real irrep). With inverse bound \(\|(I+(T_A)_{\rm isolated}V_A)^{-1}\|\le(1-2\cdot .318)^{-1}\), this yields
\[
 0<\det K_A\le (1+2\cdot10^{-4}/(1-2\cdot .318))^8<1.01.
\]
Positivity of all selected determinants considered here follows by the perturbation norm below one along the scaling homotopy of the selected couplings, with the original flat orientation; polynomial continuation extends the same orientation irrespective of interpolation. The isolated \(p(E)/p(\mathrm{flat})=\det K_E\) is positive uniformly. No divided Pfaffian ambiguity occurs.

## Uniform arbitrarily oriented exterior comparison

For readability put \(a=.318,\ell=.37,c=74\cdot10^{-12}\) and \(w_A=2/(1-2a)\). After dressing only A, \(\|G^A_{EE}-T_E\|\le d_E:=c^2w_A\). The exterior resummed factor is bounded by \(w_E=2/[1-2(a+d_E)]\). Thus dressed source-endpoint factors at E have norm at most \(c(1+\ell w_A)\) times the respective source-color magnitude, and the extra propagator term has magnitude at most \(L_E=[c(1+\ell w_A)]^2w_E\) times \(r_0r_{11}\). The old propagator bound is \(L_0=10^{-3}+\ell^2 w_A\) in the same factored units. The full relative Pfaffian, divided by the common isolated exterior sea, is \(\det K_A\) times
\[
 D_E=\frac{\det(I+G^A_{EE}V_E)}{\det(I+T_EV_E)}.
\]
This identity uses the original selected Schur factorization, without independent ensemble or center assumptions. Set \(\zeta=d_E\,2/(1-2a)\). The bounded perturbation for \(D_E\) has rank at most four and operator norm at most \(\zeta\), so \(|D_E-1|\le\eta=(1+\zeta)^4-1\) and \(D_E>0\). Therefore each actual occupied source pair contributes absolute error at most
\[
 \frac{1.01\,r_0r_{11}}{8\,36^4}\big[(1+\eta)L_E+\eta L_0\big]
\]
to an unmixed or mixed component, in the indicated common oriented units. There is no scale replacement: the \(8\cdot36^4\) factor is the historical clover leaf/spin, bilateral spatial and all-origin tape factor. The two-link conditional has the same normalized independent scalar Wilson law for every fixed \(q_E\). The exact scalar moment check gives \(\mathbf E r_0r_{11}\le\mathbf E r^2<.04\), averaging even though the bound itself is uniform in the link axes. Each component of \(\tau,s,c\) contains at most twice the one-pair error by the complete original stencil support list; moved-time terms are not silently truncated. This gives the displayed raw mean bound.

## Full native three-link conditional signs without any chart exclusions

In the same units, insert the original fully integrated two-link mean vector and this uniform component error into the exact ordered spin determinants \(P=2(\tau_- s_+-\tau_+ s_-)\), \(\widehat\delta=-2(c_+\tau_-+c_-\tau_+)\) (factors from their assigned histories). The outward test gives \(P<-6.4\cdot10^{-51}\) and \(\widehat\delta>7\cdot10^{-51}\) after division by the two respective positive isolated sea factors, for **every** ordered pair \(q_E,q_E'\) of exterior values. In particular the signs persist if the external link is integrated over its whole actual positive Wilson–Haar law independently in both histories. That is a signed independent-history result on the entire three-link conditionally variable \(SU(2)^3\), not a tiny box and not a pointwise mark claim. It neither controls any other exterior links nor gives an ambient heavy endpoint sign or score change. It is robust against this particular remote third link because all additional source propagation requires two cross legs and the exterior-only sea is a common factor.

The standalone replay retains the full 225-evaluation exact polynomial cubature for the original A mean (one can replace it by the equivalent 20-evaluation Gaussian variant). It asserts the exact AP constants, support patterns, operator inequalities, expectation of the link radii and ordered determinant margins. No third-link angle quadrature, sample fit, or extrapolation enters.

For common flat units, the isolated formula gives \(p(E)/p(\mathrm{flat})>(1-4\cdot .032)^2>.76\) uniformly in \(q_E\). Thus in the entire **normalized** three-link pure-Wilson conditional, the undivided physical pair marks in \(p(\mathrm{flat})^2\) units satisfy \(P<-3.69\cdot10^{-51}\) and \(\widehat\delta>4.04\cdot10^{-51}\), using the stated conservative directed margins. This bound needs no knowledge of the third link's particular positive Wilson density beyond normalization.
