# B08: the original native first contrast has a strictly positive input slope at large tied coupling

Inputs are the precise first-law assumptions and \(\Delta=P_V/(C_g+8/\rho)>0\) of [the locked-noise contrast](ward_B08_native_tied_noise_large_beta.md), at fixed positive \(\rho\), mass \(m\), StepData and nontrivial stripe \(V\). This is an input slope in bare \(\beta_W\) with \(k=\rho\beta_W\), not the diagonal gain of the W6 trial reset.

At any \(\beta=\beta_W\) in this family the common Haar noise normalization cancels in the contrast \(C=\log Z_I-\log Z_V\). Write \(Z_q=\sum_t\int f_m\ell e^{-\beta A_q}\,dH\), \(A_q=S_g+\rho R_q\). Since the finite action is bounded, the tags and \(f_m\) do not vary along this derivative, and the Pfaffian is positive on the original first lift,
\[
 \frac{dC}{d\beta}=E_{V,\beta}A_V-E_{I,\beta}A_I,\qquad
 E_{V,\beta}A_V\ge\Delta .
\]
Use \(\beta=0\) solely as an auxiliary pressure endpoint of this same fixed integrand, not as an admitted stage. With
\[
 D_\rho=2\rho V_cA_0^2+
 V_f[48+6\log(B/\kappa)+4\log16],
\]
the ordinary upper \(Z_I(0)\le P_+\) and the native identity-cube lower \(Z_I(\beta)\ge P_+e^{-D_\rho-6V_f\log\beta}\) give by convexity
\[
 E_{I,\beta} A_I
 \le [\log Z_I(0)-\log Z_I(\beta)]/\beta
 \le [D_\rho+6V_f\log\beta]/\beta.
\]
Thus \(dC/d\beta\ge\Delta-[D_\rho+6V_f\log\beta]/\beta>0\) as soon as the displayed explicit error is below \(\Delta\), with \(\beta\ge\max(1,\epsilon_0^{-2})\). No assumptions about the sign of an individual covariance or smoothly selected minimum are used.

For completeness the limit of the slope is the essential infimum of \(A_V\) under the original finite pre-noise field-and-tag measure, and lies in \([\Delta,\rho M h^2/2]\), where \(M=32768\) is the changed bond count. For any bounded real action, an arbitrary neighborhood above its essential infimum has positive base mass, and the normalized tilted probability above that neighborhood decays exponentially via a smaller such interval; hence the tilted expectation converges to the essential infimum. The identity cube gives essential infimum zero for \(A_I\). The same cubes make \(A_V\) arbitrarily close to \(\rho R_V(Q=I)=\rho M h^2/2\) for all tags, giving the upper limit without asserting continuity of the selected branches.

An independent proof review verified the sign and the pressure endpoint. A moving \(m,\rho,V\) or StepData has extra derivative terms; neither diagonal gain of the reset trial parameter, original physical face sign, nor any continuation in the signed second layer follows from this result.
