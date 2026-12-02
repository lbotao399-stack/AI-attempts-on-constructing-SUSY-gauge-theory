# A one-clock variational test for actual odd physical-gap weight

This test is a sufficient criterion in the native positive, gauge-projected AP transfer representation. It is not an estimate of the near-pole input. Write \(C_X(t)=Z^{-1}\operatorname{Tr}(T^{N-t}X T^t X)\) for an odd Hermitian trial, with the actual \(T\), ordinary AP thermal trace and actual normalization \(Z=\operatorname{Tr}T^N\). Work on the positive spectral support; limiting zero eigenvalues can be included via infinite gaps. Polarize \(C_X(t)\) over real Hermitian operators. Let \(\|\cdot\|_\rho\) be the zero-clock norm. In the transfer eigenbasis the normalized gap multiplier is
\[
 K(e,t)=\frac{\cosh[(N/2-t)e]}{\cosh(Ne/2)}.
\]
For \(0<t\le N/2\), this is decreasing in \(e\ge0\), since \(u\tanh(ue)\) is increasing for \(u\ge0\).

Let \(O\ne0\) be the native odd test, \(q_O\) its normalized spectral gap law, and \(X_i\) a finite trial family on the same Gauss Hilbert space. At a clock \(\ell\), let \(G_t\) denote the polarized trial Gram and \(D=G_0-G_\ell\succeq0\). Write \(b_i=\langle X_i,O\rangle_\rho/\|O\|_\rho\). For \(\eta>0\), the spectral resolvent of the multiplication operator \(B_\ell=1-K(e,\ell)\) on \(O/\|O\|_\rho\) equals the supremum over all real Hermitian vectors \(Y\) of \(2\langle Y,O/\|O\|_\rho\rangle_\rho-\langle Y,(1+\eta B_\ell)Y\rangle_\rho\), by completing the square. Restricting to the trial span gives the lower bound \(S=b^\mathsf{T}(G_0+\eta D)^\dagger b\), where null directions have zero pairing. Splitting at \(e=\Lambda\) gives the upper bound \(u_\Lambda+(1-u_\Lambda)q_O(e\le\Lambda)\) on the same resolvent, with \(u_\Lambda=[1+\eta(1-K(\Lambda,\ell))]^{-1}\). Thus
\[
 \frac{C_O(N/2)}{C_O(0)}
 \ \ge\ \operatorname{sech}(N\Lambda/2)
 \left[\frac{S-u_\Lambda}{1-u_\Lambda}\right]_+.
\]
For odd \(N\), replace midpoint by either neighboring integer for this inequality. With \(\ell=1,\eta=N,\Lambda=\kappa/N\), one has \(u_\Lambda\to[1+\kappa\tanh(\kappa/2)]^{-1}\). A uniformly positive \(S\) would then yield an order-one relative midpoint floor by choosing fixed sufficiently large \(\kappa\). The floor is relative to \(C_O(0)\); the required normalization of \(O\) must still be supplied. This estimates the low band including zero, not a positive gap separated from zero.

The one-clock diagonal obeys the exact trace pairing
\[
 D(X,X)=\frac{\operatorname{Tr}([T,X]^\dagger[T^{N-1},X])}{2Z}.
\]
Termwise this has the nonnegative product \((\lambda_i-\lambda_j)(\lambda_i^{N-1}-\lambda_j^{N-1})|X_{ij}|^2\); it contains both original thermal arcs. The test therefore needs only a trial overlap and actual zero/one-clock Grams, not access to \(\log T\) or sampled eigenstates. It pinpoints a concrete remaining task: provide a trial with physical overlap and a small normalized one-step defect on the actual tuned trajectory. A contact floor alone supplies neither.

A log-free positive supplier follows by telescoping \([T^{N-1},X]=\sum_{r=0}^{N-2}T^r[T,X]T^{N-2-r}\):
\[
 D(X,X)=\frac1{2Z}\sum_{r=0}^{N-2}
  \|T^{r/2}[T,X]T^{(N-2-r)/2}\|_{\mathrm{HS}}^2.
\]
It is enough to control this actual sum by \(O(C_X(0)/N)\); the formula includes short endpoint arcs as well as the interior. For a uniform finite-\(N\) threshold, when \(N\ge\max(2,\kappa)\) and \(\kappa\ge2\), factor \(1-K(\kappa/N,1)=(1-e^{-\kappa/N})(1-e^{-\kappa+\kappa/N})/(1+e^{-\kappa})\) to get \(N(1-K)\ge\kappa/4\). A lower bound \(S\ge s>0\) and \(\kappa\ge8/s\) imply \(C_O(N/2)/C_O(0)\ge(s/2)\operatorname{sech}(\kappa/2)\). Any fixed trial coefficient vector lower-certifies \(S\) by the variational polynomial; matrix invertibility is not required.
