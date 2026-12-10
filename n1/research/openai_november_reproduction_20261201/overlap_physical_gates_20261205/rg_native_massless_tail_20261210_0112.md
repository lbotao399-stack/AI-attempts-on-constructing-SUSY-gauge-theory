# Native overlap: exact massless tail after the regularized pressure comparison

Keep the literal AP adjoint overlap and original Wilson/collar measure. This note uses the two-sided regularized pressure comparison but makes **no** massless lower-bound assumption. It identifies how far the native determinant estimate continues and where it stops.

Let \(s_i\) be the quaternion singular values (with multiplicity). Choose \(\lambda_*=\beta^{-B}\), \(\lambda_2=\beta^{-b}\), \(B>b\ge1\), and let \(q_*\) be the true normalized positive law at squared additive floor \(\lambda_*\); the corresponding physical mass is \(\sqrt{\lambda_*/(1+\lambda_*)}\). Write \(p_\lambda=\prod_i(s_i^2+\lambda)^{1/2}\), \(Z_\lambda=\int p_\lambda\,d\mu_{\rm bare}\). Log-concavity of \(\log(1+cx)\) on \(0\le x\le1\), or just its chord, gives for each \(s_i\)
\[
 \log\frac{s_i^2+\lambda_2}{s_i^2+\lambda_*}
 \ge \frac{\lambda_*}{s_i^2+\lambda_*}\log\frac{\lambda_2}{\lambda_*}.
\]
This includes \(s_i=0\). Jensen applied to the actual partition ratio bounds the expectation of the sum of the left-hand sides by \(2\log(Z_{\lambda_2}/Z_{\lambda_*})\). The two-sided pressure estimate at the two regulators and the free inverse-square bound therefore give
\[
 \mathbf E_{q_*}\sum_i\frac{\lambda_*}{s_i^2+\lambda_*}
 \le C_{B,b} V(1+\log\beta)/\beta .
\]

## A normalized intermediate law, with no pressure cost per site

For \(0<v\le\sqrt{\lambda_*}\), put
\[
 C_v=\frac12\sum_i\log\left(1+\frac{\lambda_*}{\max(s_i,v)^2}\right).
\]
Split at \(s_i=\sqrt{\lambda_*}\): above the split, \(\log(1+\lambda_*/s_i^2)\le2\lambda_* /(s_i^2+\lambda_*)\); below it, each mode has soft weight at least \(1/2\). Consequently
\[
 \mathbf E_{q_*} C_v/V\le
 C_{B,b}\frac{1+\log\beta}{\beta}\left[1+\log(1+\lambda_*/v^2)\right].
\]
This is \(o(1)\), for example, down to \(v=\exp[-\beta/(1+\log\beta)^2]\). Define the exact intermediate law
\[
 dq_{\mathrm{clip},v}=\frac{e^{-C_v}\,dq_*}{\mathbf E_{q_*}e^{-C_v}},
 \qquad Z_{\mathrm{clip},v}=Z_{\lambda_*}\mathbf E_{q_*}e^{-C_v}.
\]
Jensen and \(C_v\ge0\) show \(\log Z_{\mathrm{clip},v}=\log Z_{\lambda_*}+o(V)\) for these floors. Since the free AP change at \(\lambda_*\) is \(O(V\lambda_*)\), this intermediate partition is already free-relative at entropy density \(o(1)\). It is not the physical massless partition.

On invertible fields define \(X_v=\int_0^v n_U^+(s)\lambda_*[s(s^2+\lambda_*)]^{-1}\,ds\), where \(n_U^+(s)\) counts the positive spectrum at most \(s\). Set \(X_v=+\infty\) whenever there is an exact zero. Layer cake then gives the exact ratio
\[
 Z_0/Z_{\mathrm{clip},v}=\mathbf E_{q_{\mathrm{clip},v}} e^{-X_v}.
\]
A free-relative massless lower at entropy density \(o(1)\) is equivalent to an event under this specific tilted law of probability \(e^{-o(V)}\) on which \(X_v=o(V)\). One direction restricts the expectation. For the other, if \(d_N=-V^{-1}\log \mathbf E e^{-X_v}=o(1)\), discard the contribution from \(X_v>Vd_N+\sqrt V\), which is at most \(e^{-Vd_N-\sqrt V}\). In particular a low clipped cost under \(q_*\) cannot simply be intersected with an arbitrary rare zero-free event. On an invertible event with only \(r_N\) singulars below \(v\), all at least \(w_N\), the sufficient remaining bound is \(r_N\log(v/w_N)=o(V)\). For \(w_N\) a negative power of \(N\), this would require \(r_N=o(V/\beta)\), stronger than the present first count and on a specified event.

## Native obstruction to a fieldwise extrapolation

A constant flat temporal Cartan link can shift the charged AP temporal Fourier momenta by \(\pm(\pi/N-\epsilon_N)\); take \(\epsilon_N=e^{-N^5}\). All plaquettes remain the identity. On the charged spatial-zero branches the nearest physical momentum is \(\pm\epsilon_N\), hence the true AP overlap has four quaternion singulars of order \(\epsilon_N\), and no exact zero. The unregularized Pfaffian pressure per site tends to \(-\infty\) on this family (all singulars are at most one, while \(\log p_{0,F}=O(V)\)). The same flat family has the regularized fieldwise pressure comparison at every fixed inverse-polynomial \(\beta\) floor. Thus regularized control and vanishing curvature cannot imply a fieldwise massless estimate. This example does not refute the integrated massless lower; the relevant question is the native probability of zero-free histories with small excess.

This leaves the original physical-scale, source-weighted, and signed-complement gates open. No credit is assigned.
