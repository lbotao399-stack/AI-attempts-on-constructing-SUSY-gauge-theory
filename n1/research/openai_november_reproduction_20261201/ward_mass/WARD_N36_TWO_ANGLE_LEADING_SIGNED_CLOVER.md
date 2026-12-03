# Leading both-angle N36 local magnetic clover read

Use the [two-link conditional flat geometry](WARD_N36_BOTH_LINK_ANGLE_CUBATURE.md) with \(r_1,r_2\) small, both independent orientation laws, and the actual local \(12\)-clover pair at \(y=(0,0,1,0)\), \(x=(12,0,1,0)\). Keep the original ordered Pfaffian numerator relative to the flat vacuum. Write \(g\) for the free compressed AP spin inverse and \(L_1,L_2\) for the first Wilson hop insertion matrices (with forward \(-P_-\), reverse \(+P_+\), including their actual link endpoints). The first adjoint link variations are \(2r_i L_i\otimes[n_i]_\times\). Throughout use the \(P_\sigma\) projection of the local clover fixture, not a spatial sum.

The first surviving coefficient in \(r_1,r_2\) is \(r_1^2r_2^2\), and its exact angular formula is
\[
 \frac16\operatorname{tr}[P_\sigma(gL_1gL_2g)_{xy}]
 +\frac1{12}\operatorname{tr}(gL_1gL_2)\operatorname{tr}[P_\sigma g_{xy}] .
\]
Here the global \(\Gamma\) convention is as in the original pair; \(\Gamma=\gamma_1\gamma_2\) commutes with \(P_\sigma\) so it cancels in the spin trace. The reversed propagation ordering annihilates the endpoint color vectors. The surviving color contraction includes \(1-z^2\), averaging to \(2/3\). The crossed log Pfaffian has coefficient \(4z\,\operatorname{tr}(gL_1gL_2)\); multiplying the direct clover product and using \(\mathbb E z^2=1/3\) gives the second term. No lower mixed degree survives orientation averaging.

Actual floating AP sums on the \(36^4\) fine lattice at the selected displacements give \(\operatorname{tr}(gL_1gL_2)\approx7.54747356405\,10^{-12}\), with full signed coefficients approximately \(+8.45255332967\,10^{-19}\) and \(-3.52429669938\,10^{-18}\) for \(\sigma=+,-\), respectively. The propagation-only parts are about \(+5.52918\,10^{-20}\) and \(-1.42207\,10^{-18}\), so dropping the vacuum response would substantially change the result. The angular algebra is exact; the selected Fourier evaluations here were not outward. No evaluation of full radii, actual Ward mixing or unrestricted signed Haar average is claimed.
