# Low-action actual-current obstruction for the native heavy-spin residual

The [native heavy-spin identity in PR #292](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md) leaves the original spatial Wilson–Dirac part. This example shows that small plaquette action cannot bound the resulting mark *pointwise relative to the same original full clover source*, even after a long separated temporal propagation. It is not a statement of its integrated prevalence.

Take \(12\mid N\), \(m=-1/2\), \(U_2(x)=\exp[\varepsilon\cos(\pi x_1/2) T_3]\), all other links identity, with the original generator convention \(T_3=-i\sigma_3/2\) up to the fixed basis orientation. For \(a_n=\varepsilon\cos(\pi n/2)\), the two spatial clover angles at coordinate \(n=x_1\) are \(a_{n+1}-a_n\) and \(a_n-a_{n-1}\), each appearing twice in the oriented four leaves. The original traceless clover gives exactly
\[
 F_{12}(x)=\big[\sin((a_{n+1}-a_n)/2)+\sin((a_n-a_{n-1})/2)\big]T_3
          =-2\sin(\varepsilon/2)\sin(\pi x_1/2)T_3 .
\]
All other planes vanish, so this is the actual full original clover source evaluated on this background. Every plaquette deficit is \(O(\varepsilon^2)\). Its current couples only to neutral color 3, with exactly free AP transport, and the spatially summed current selects precisely \(k=\pm(\pi/2)e_1\) in the gluino. For either such momentum the spatial symbol is \(L_s=1\pm i\gamma_1\), so \(L_s L_s^\dagger=2I\) there. The temporal prefactor in the heavy-spin factorization preserves this support and therefore cannot turn the spatial row-norm ratio into \(o(1)\).

In the full separated same-current cofactor, the two spatial momenta cancel the term odd in \(\gamma_1\). At these momenta the neutral free Wilson scalar denominator in the temporal Fourier coordinate is \(17/4-3\cos p_0\). Put \(E=\operatorname{arcosh}(17/12)\) and \(s=\sinh E=\sqrt{145}/12\). The exact AP inverse of the scalar denominator at \(0<t<N\) is
\[
 G(t)=\frac{e^{-Et}-e^{-E(N-t)}}{3s(1+e^{-EN})}.
\]
This follows from the infinite-line geometric kernel and alternating images. The original coherent same-source spin matrix, up to common nonzero scale and fixed cutoff-independent spin isometries, is therefore
\[
 C(t)=e^{-Et}(1/12+s\gamma_0)-e^{-E(N-t)}(1/12-s\gamma_0).
\]
Indeed the even spatial numerator has scalar part \(3/2-\cos p_0\), so off contact the forward and backward scalar numerators are \(3/2-\cosh E=1/12\). The centered temporal derivative has the opposite sign from the derivative term in the inverse numerator. The magnetic clover spin factor commutes with \(\gamma_0\) and is a scalar times a unitary, so the same-current Frobenius norm ratio for the genuine heavy-spin mark is
\[
 \frac{\|(\nabla_0^c-\tfrac34\gamma_0)C\|_{\rm HS}}{\|C\|_{\rm HS}}
 \ge \frac{(s-\tfrac34)-(s+\tfrac34)e^{-E(N-2t)}}{1+e^{-E(N-2t)}}>\frac15
 \quad(t=N/3,\ N\ge36).
\]
The two image spin factors have equal Hilbert–Schmidt norm; apply the reverse triangle inequality in the numerator and the triangle inequality in the denominator. For the last bound \(e^E>2,\ s-3/4>1/4,\ s+3/4<2\). Both AP images have been retained. The differentiated times \(t\pm1\) are separated.

At identity the full free squared singular value is \((\sum_\mu w_\mu-\tfrac12)^2+\sum_\mu(2w_\mu-w_\mu^2)\ge1/4\), with \(w_\mu=1-\cos p_\mu\). By orthogonal spin projectors the ripple changes just one projected hopping unitary by norm at most \(|\varepsilon|\). Thus for \(0<|\varepsilon|<1/4\) the original matrix stays invertible and the Pfaffian orientation stays positive, using the positive identity orientation from the AP mass continuation on these even periods. The cofactor includes the same nonzero Pfaffian in numerator and denominator; charged colors do not cancel out of the physical gauge integral, only out of this fixed-field ratio. One can take \(\varepsilon=o(N^{-2})\) to make even the total unweighted plaquette deficit vanish while retaining the bound, and each nonzero finite-\(N\) fixture persists in an open neighborhood by continuity. The normalized ratio is not defined at exactly \(\varepsilon=0\), where the clover source vanishes. This identifies ultraviolet source-selection as a missing integrated estimate, not a falsification of the interacting negative sign.
