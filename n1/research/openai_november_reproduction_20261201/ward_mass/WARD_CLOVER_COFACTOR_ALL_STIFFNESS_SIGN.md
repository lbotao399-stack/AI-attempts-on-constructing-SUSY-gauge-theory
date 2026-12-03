# Strict sign of the aligned clover–cofactor covariance at every positive tilt

The [physical N=48 one-link fixture](WARD_NATIVE_LINK_CLOVER_COFACTOR_COVARIANCE.md) has a coefficientwise positive difference between the full and frozen cofactor. For the same exterior alignment it is strictly positive for **every** positive Wilson staple tilt \(s>0\), not only at the rational enclosure of \(24\log48\). No statement about the complete Ward row is needed in the proof.

Write \(q=(x,q_1,q_2,q_3)\) and \(m_k=\mathbb E_s(1-x^2)^k\) under \(e^{s x}\) times radial Haar. Sphere integration conditional on \(x\) gives
\[
\operatorname{Cov}_s(q_3^2,R_{33}^2)
 =-\tfrac8{15}m_2+\tfrac89 m_1^2+\tfrac{32}{105}m_3-\tfrac{32}{45}m_1m_2 .
\]
For example conditional on \(x\), \(q_3^2=(1-x^2)Z\), where \(\mathbb E Z^k=1/(2k+1)\), and \(R_{33}=1-2(1-x^2)(1-Z)\). Positive Bessel integrals give \(m_k=(2k+1)!! I_{k+1}(s)/(s^k I_1(s))\). Put \(r=I_2/I_1\), \(v=I_3/I_1=1-4r/s\); the recurrence also gives \(I_4/I_1=r-6v/s\). Consequently
\[
\operatorname{Cov}_s=\frac8{s^4}\big[(s^2+16)r^2-(s^2+24)v\big].
\]
Here are the sign details rather than a numerical Bessel comparison. For \(z=s^2\), \(u=r/s\), set \(D(z,u)=z(z+16)u^2+4(z+24)u-(z+24)\). The Bessel Riccati equation is \(2zu'=1-4u-zu^2\), with prime now in \(z\). At \(z=0\) its analytic solution has
\[
u=\tfrac14-\tfrac z{96}+\tfrac{z^2}{1536}-\tfrac{z^3}{23040}+O(z^4),\qquad
D(z,u(z))=\tfrac{z^3}{5760}+O(z^4).
\]
If \(D=0\) for \(z>0\), then \(u'=-4u^2/(z+24)\); the total derivative there becomes
\[
\frac{d}{dz}D(z,u(z))=\frac{z u^2}{z+24}\big[z+32-8(z+16)u\big].
\]
The unique positive algebraic zero of \(D(z,\cdot)\) lies below \(w=(z+32)/(8(z+16))\), since \(D(z,\cdot)\) is strictly increasing for positive \(u\) and \(D(z,w)=z(z+16)/64>0\). Hence at any positive zero the total derivative is positive, so the function cannot have a first zero after its initial strictly positive interval. This proves the strict sign.

The sign approaches zero at Haar tilt, with leading term \(s^2/720\). Separately, continuity gives an open exterior neighborhood for any fixed positive tilt; the [native tube bound](WARD_NATIVE_LINK_CLOVER_COFACTOR_OPEN_TUBE.md) gives a quantitative example. With the four-leaf clover normalization the covariance retains a common \(1/16\) factor. There are 500 exact integer evaluations of the algebraic barrier identity and 120 floating point checks of the Bessel expression; the proof of strict sign is analytic. The result rejects freezing a particular original cofactor channel, not the interacting Ward gate.
