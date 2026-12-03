# Correct spin orientation would supply both heavy signs, not just a residual

Use the AP reversal and source identities of the [native orientation analysis](../gram_changed_source_20261202/residual_gram_ward_orientation.md), equations (3), (5)–(7), (20), (22), (23). Orient the unequal pair to \(\lambda_r<\lambda_s\), write \(\omega=\log(\lambda_s/\lambda_r)>0\), \(f=\sinh\omega\), \(z=\tanh[(N/2-t)\omega]\). The dominant and reversed arc weights \(w_d,w_r\) include the same original \(N^3Z\) prefactor; \(z=(w_d-w_r)/(w_d+w_r)\). Reversal exchanges \(\gamma_0\) spin in the original coherent adjoint convention. For a source \(Y\) and spin \(\pm\), use \(d\nu_{Y,\pm}=(w_d+w_r)\|\Pi_\pm Y_{rs}\|^2\) in the dominant orientation. Define all \(d\nu_Y\) and leakage intensities on strictly unequal pairs. At exact equal gaps no dominant spin is assigned: \(c_1^0=0\) by coherent reversal and both \(\tau_i^0=0\) since \(f=0\), whereas \(c_2^0\) is the actual nonnegative full-current Gram mass, including any E/B overlap.

Suppose the native electric column lies in spin \(+\) and the native magnetic column in spin \(-\) in those dominant unequal pairs. Put \(n_Y,k_Y,i_Y,j_Y=\int(1,z,f,fz)d\nu_Y\) from the correctly oriented sectors. Then the native normalized rows obey \(\tau_1=-j_E,\ \tau_2=-i_E,\ c_2=n_E+n_B+c_2^0,\ c_1=k_E-k_B\), hence
\[
 \widehat\delta/Z^2=(n_Ej_E-k_Ei_E)+n_Bj_E+k_Bi_E+c_2^0j_E .
\]
The isolated electric term is a positive covariance since \(z\) and \(f\) are nondecreasing in the same \(\omega\). With nonzero gapped E and B mass the determinant is positive. The original P identity under the same spin assignment gives \(P/Z^2=-(i_Ej_B+i_Bj_E)<0\) when both gapped masses are nonzero. This condition closes the missing determinant orientation that [a small heavy residual alone](WARD_CENTER_CONDITIONAL_WINNER_SIGN_OBSTRUCTION.md) cannot settle.

There is an explicit stable determinant test when the incorrectly oriented sectors are small. For each weight \(w=1,z,f,fz\) let \(S_w,L_w\) be the native correctly and incorrectly oriented diagonal intensities. Put \(Q_w=L_w+2\sqrt{S_wL_w}\), \(T_w=L_w+\sqrt{S_wL_w}\). By keeping the E/B overlaps and applying Cauchy, the row losses are bounded by \(Q_z,Q_1,T_{fz},T_f\) in \(c_1,c_2,\tau_1,\tau_2\), respectively; \(c_2^0\) is already kept exactly. Relative to the ideal determinant \(\delta_0\) above, a sufficient estimated loss bound is
\[
 Q_z(i_E+T_f)+|k_E-k_B|T_f+Q_1(j_E+T_{fz})+(n_E+n_B+c_2^0)T_{fz}.
\]
This follows by expanding the two product differences with original mixed terms retained. If it is less than \(\delta_0\), the physical determinant orientation is positive. Use the signed heavy residual test independently for P, unless the actual polarization comparison also controls its errors. Exact unequal-arc algebra and the covariance sign were verified on 4,800 finite arithmetic fixtures. Actual native wrong-spin and equal-gap magnitudes at \(m=-1/2\) were not bounded.
