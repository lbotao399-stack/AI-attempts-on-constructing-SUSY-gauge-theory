# R177: exact midpoint parity and the plane force in the literal endpoint difference

D06 Issue #300 / evidence PR #303; operator Renko6626; native ChatGPT
Astra independent mathematics. Original adjoint Wilson–Majorana,
spatial P and temporal AP, exact parent
66962ae526c6059d2af33d6ffc52535c3e95da7e; observed main
b6890d80f0ae15e2ecb77a7dd2d9c30a6d74a8b4. Use R176
[e14_soft_clover176.md](e14_soft_clover176.md) and the original E14
covariant translation (4), immutable blob
c0622959cf28b586e86b71bf18abdea4ca146998. No change to D06 acceptance.

## 1. Midpoint inversion is exact on the torus; its gain needs an emission moment

Write \(Y_{i,z}=Y_i(\epsilon=\delta_z)\), with the **original** clover and
two endpoint factors. Use the original real oriented \(r_v=P/G_v\)
on the true positive law \(\nu_v\propto e^{-\beta E_W}G_v\).
Let \(\xi_x\) be the same centered scalar \(q_{\mathrm{poly}}\)
mark in both slots, at homogeneous mass. Literal translations and
the inversion of all four axes are symmetries of this law and of
\(r_v\); they do not exchange spin seams. Any shift of the seam
representative is repaired by site signs of determinant \(+1\)
on the 12-component site block, and site-block permutations and
the proper spin lift of inversion also have determinant \(+1\).
The mark is translation-covariant and a scalar under proper
inversion. The clover E14 generator is a polar vector with
basepoint carried along by this inversion: both face directions
reverse and the oriented link-velocity is reversed, giving
\(Y_{i,z}\mapsto -Y_{i,-z}\).

At a fixed separation \(h\), write
\[
K_h(z)=\mathbb E_{\nu_v}[\xi_0\xi_h\,Y_{i,z}r_v].
\]
Invert all coordinates, translate by \(h\), and exchange the two
identical scalar slots. This gives
\[
 K_h(z)=-K_h(h-z).
\]
It is an identity in the finite torus group and requires no
additional field regularity. The product may also be tested on
a fixed original signed denominator after multiplying by the
constant \(Z_v/Z\), provided that \(Z>0\). For reciprocal-lattice
\(k\) and **any** integer lift of \(h\), including odd coordinates,
\[
 e^{-ik\cdot h/2}\sum_z e^{ik\cdot z}K_h(z)
   = i\sum_z\sin(k\cdot(z-h/2))\,K_h(z).
\]
Indeed \(z\mapsto h-z\) toggles the sine and leaves the cosine
unchanged. There is no midpoint torus relabeling by \(h/2\);
changing lifts of \(h\) only multiplies both sides by the same
sign. For two inequivalent source readers the first identity
exchanges their labels, so use the symmetric two-slot version.

The genuine gauge-motion contact
\(\mathbb E_{\nu_v}[r_v Y_{i,z}(\xi_0\xi_h)]\) obeys the same
identity. Held centers in this contact are scalars fixed at the
base law. Each derivative has finite emitted support within
\(R+O(1)\) of one of the reader supports for a fixed read radius
\(R\). With a shortest periodic lift of \(h\), its Fourier modulus
therefore costs at most
\[
 C\min(1,|k|(d_T(0,h)/2+R+1))
 \sum_z\mathbb E_{\nu_v}|r_vY_{i,z}(\xi_0\xi_h)| .
\]
Choose a lift of \(z\) close to the appropriate endpoint to prove
this bound; periodicity of the Fourier character allows that
choice. There is no \(O(|k|R)\) bound for separated slots from
this support argument. Nor is the bulk \(K_h\) finite locally
in \(z\): \(r_v\) is not a local scalar even when its two tests
are. A gain after the physical \(1/|k|\) sine normalization
requires the actual source-weighted centered emission moment or
another estimate. The improved fermionic and heat/contact terms
of the all-AP strict-window R160 identity have not been replaced.

## 2. The fourth-leaf endpoint remainder is a difference of *plane* Wilson forces

For a fundamental based face let \(\mathrm{Alg}(Q)=Q-Q^{-1}\).
Fix two directions \(\nu\ne\mu\). At a site \(x\), abbreviate the
four based leaf Lie elements by
\[
\begin{array}{ll}
 A=\mathrm{Alg}(Q_{+\nu,+\mu,-\nu,-\mu}),&
 B=\mathrm{Alg}(Q_{-\nu,+\mu,+\nu,-\mu}),\\
 C=\mathrm{Alg}(Q_{+\nu,-\mu,-\nu,+\mu}),&
 D=\mathrm{Alg}(Q_{-\nu,-\mu,+\nu,+\mu}).
\end{array}
\]
Let \(C_j\) mean forward parallel transport of a site multiplier,
and use the same notation after applying \(\operatorname{ad}\).
All these loops are fundamental, contractible and seam-free.
Rebasing either face at the shifted root and cancelling an inverse
edge gives
\[
 C_\mu^{-1}A=-C,\quad C_\mu^{-1}B=-D,\quad
 C_\nu^{-1}A=-B,\quad C_\nu^{-1}C=-D .
\]
The minus sign is inverse **orientation**, not an approximation.
The R176 positive-\(\mu\) two-leaf multiplier is
\(\mathcal B_{\nu\mu}=\operatorname{ad}(A-B)/4\). With the
actual basis \(T_a=-i\sigma_a/2\) and
\(\langle X,Y\rangle=-2\operatorname{Tr}(XY)\), the partial
Wilson force on link \((x,\nu)\) due to its two \(\nu\mu\)
faces is precisely \(F^g_{\nu;\mu}=(A+C)/8\). In fact for each
rooted plaquette \(Q\) starting on that forward link,
the variation of \(1-\frac12\operatorname{Tr}Q\) along left
generator \(X\) is \(-\operatorname{Tr}(XQ)/2
=\langle X,Q-Q^{-1}\rangle/8\).
Consequently the true transported two-leaf difference and its
fourth-leaf endpoint second difference are exactly
\[
\begin{split}
 (I-C_\mu^{-1})\mathcal B_{\nu\mu}
    &=2(I+C_\nu^{-1})\,\operatorname{ad}(F^g_{\nu;\mu}),\\
 (C_\mu+C_\mu^{-1}-2)\mathcal B_{\nu\mu}
    &=2(C_\mu-I)(I+C_\nu^{-1})
                      \operatorname{ad}(F^g_{\nu;\mu}).
\end{split}
\]
These are literal identities on all fields, including rough ones.
They also apply to the first-difference term of R176's nonconstant
endpoint profile, with its true extra profile difference retained.

Moving the finite transports onto smooth tested cofactor coefficients
in the original unnormalized integral yields a pairing of the form
\(\sum_{\mu\ne\nu}\langle F^g_{\nu;\mu},J_\mu\rangle\) on each
\(\nu\)-link. The true conservation law is only for the **total**
force \(F^g_\nu=\sum_{\mu\ne\nu}F^g_{\nu;\mu}\). Thus, putting bars
for the direction mean,
\[
 \sum_{\mu\ne\nu}\langle F^g_{\nu;\mu},J_\mu\rangle
 =\langle F^g_\nu,\bar J\rangle
       +\sum_{\mu\ne\nu}\langle F^g_{\nu;\mu}-\bar F^g,
                                           J_\mu-\bar J\rangle .
\]
For the first term compact Haar integration by parts with the
original \(e^{-\beta E_W}\), \(\beta>0\), replaces the total
force by \(\beta^{-1}\operatorname{div}_{\mathrm{Haar}}\bar J\).
Keep all Pfaffian, \(G_v\), polynomial adjugate, and source factors
inside the actual coefficient; their differentiated terms are not
discarded. The second term is not covered by this signed
Schwinger–Dyson step. Even a symmetry interchanging two plane
directions need not kill a product of two corresponding contrasts.
The Wilson hop, profile, and transported adjugate all carry
direction indices, so replacing each plane force by the total
force without paying this residual is invalid.

For a literal weak-field pointwise illustration, set all links to
identity except \(\nu\)-links \(U_\nu(y)=\exp(f(y)T)\)
for a fixed generator \(T\); take \(f(x)=0\),
\(f(x\pm\mu)=t\), \(f(x\pm\lambda)=-t\) for
distinct \(\mu,\lambda\ne\nu\), with the remaining \(f\) zero.
At the target \((x,\nu)\) the two plane forces are nonzero
and opposite for small \(t\ne0\), while the total force there
is exactly zero. This is not evidence for an annealed
lower bound on the actual cofactor-weighted contrast.

These exact reductions isolate the missing tested plane-force contrast
and the genuine midpoint emission moment. Neither is estimated here;
no physically tuned margin, angular closure, or AP/P-to-all-AP
marked transfer follows.
