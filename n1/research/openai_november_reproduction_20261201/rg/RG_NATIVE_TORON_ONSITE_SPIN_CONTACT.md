# Retain the charged spin vector in the compact AP source determinant

On the same flat spatial toron and native AP time mesh as the [mass contact](RG_NATIVE_TORON_MASS_CONTACT_SCALING.md), resolve the coincident Wilson inverse by adjoint charge before forming a positive onsite spin mark. The charged onsite blocks are exactly
\[
 G_\pm=g(\Theta)I\mp i\gamma_\parallel v_N(\Theta)
\]
by reflecting each transverse momentum separately. For transverse \(c,\kappa,A=e^{-N\kappa}\) from that note, the compact spatial momenta \(q_f=(2\pi f+\Theta)/N\) give
\[
 \frac1N\sum_f\frac{\sin q_f}{\cosh\kappa-\cos q_f}
     =\frac{2A\sin\Theta}{1-2A\cos\Theta+A^2}.
\]
To see this, expand the imaginary part of the geometric series \(\sum_{\ell\ge1}e^{-\ell\kappa}e^{i\ell q}\) and average; only multiples of \(N\) survive. Thus \(v_N=N^{-3}\sum_{\mathbf p_\perp} A\sin\Theta/[c(1-2A\cos\Theta+A^2)]\). AP time gives \(A\le Ce^{-c_0 R}\), \(R=2\pi|n|\), \(n\in(\mathbb Z+\frac12)\times\mathbb Z^2\), and a uniform denominator bounded away from zero. For \(m=\nu/N^4\), \(N^3v_N\) converges uniformly on compact \(\nu,\Theta\) to
\[
 v_\infty(\Theta)=\sin\Theta\sum_n
       \frac{e^{-R}}{1-2e^{-R}\cos\Theta+e^{-2R}}.
\]
The scalar difference \(g(\Theta)-g(0)=O(N^{-6})(1-\cos\Theta)\) follows from the scalar one-site mass derivative on the same AP history, since the neutral block is unchanged.

Let \(\Pi\) be a bounded color-scalar, Hermitian nonnegative spin mark on a single site, compatible with the Majorana bilinear so that its oriented sea ratio is given by the continuous positive square root of the determinant ratio. Put \(K=I+g(\Theta)\Pi\) and \(H=K^{-1/2}\Pi^{1/2}\gamma_\parallel\Pi^{1/2}K^{-1/2}\). In this fine window the scalar inverse is positive for large \(N\) uniformly in \(\Theta\): its scalar integral tends to the positive \(m=0\) infinite-volume Wilson integral (the single low-momentum ball is integrably dominated using the AP gap). Hence \(K\) is positive. The **two charged blocks together** contribute
\[
 \log\det K+\tfrac12\log\det(I+v_N^2H^2)
\]
to the exact marked log Pfaffian, before adding the neutral contribution independent of \(\Theta\). Here \(\det(K+i v_N\Pi^{1/2}\gamma_\parallel\Pi^{1/2})\) and its conjugate multiply, and taking their positive square root retains the factor \(1/2\). In a bounded strength interval (including zero) the conjugate-vector term has nonnegative size \(O(N^{-6})\). Its \(N^6\)-scaled limit is \(\frac12 v_\infty^2\operatorname{tr}(H_\infty^2)>0\) if \(\sin\Theta\ne0\) and the indicated compression of \(\gamma_\parallel\) is nonzero. The total contact's sign does not follow because the scalar piece changes as well.

The same estimate holds after fixed finite differentiation in a bounded onsite mark strength, directly by the positive inverse \(K^{-1}\) and its rational derivatives. Consequently any bounded compact-holonomy spectator has covariance \(O(N^{-6})\) with such a score under any positive compact **flat** prior, including the actual flat AP sea tilt. At zero marking strength the covariance of two one-site scores considered solely as functions of \(\Theta\) is \(O(N^{-12})\); it is not the connected fermionic Hessian. This flat calculation neither controls distributed spin marks nor identifies the interacting exterior law. It shows specifically which contact is lost if the spin/color trace is taken before the source determinant.
