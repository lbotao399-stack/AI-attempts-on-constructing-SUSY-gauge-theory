# B08: integrate the common SU(2) orbit before testing the second face

Inputs: owner [#173 frozen final](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6f35f9b6f6f9a4b23df8cd97ceab08ab6ab3e5f8/n1/research/cliff40_20261126/16/native_body_face/native_body_face.md), sections 1–3 (complete simultaneous conjugation of the actual positive tagged first law), and the native stripe of the [prior #163 contrast proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/163/commits/8d327f12e7cda01c2be73b72d1013fe9f0e835a4). This sharpens the available bound in the opposite direction on that same first **body**, not on a different canonical chart or a later signed physical partition.

Write \(M=32768\), \(k=\beta_{\rm noise}\,\mathrm{penalty}\), \(p=h^2/2\), \(b=h\sqrt{1-h^2/4}\). Use the scalar and vector parts of the actual unit-quaternion predictions \(Q_e^{-1}\) on the \(M\) changed bonds. Let \(X\) be the sum of scalar parts and \(\mathbf S\) be the sum of vector parts, with the stripe's native signs absorbed in \(\mathbf S\). One fixed sign convention for the imaginary quaternion basis suffices. The original log-likelihood contrast is \(W=-kpX+kb\,\widehat n\cdot\mathbf S\) for a fixed unit stripe axis \(\widehat n\). The prediction coordinates need not be independent; they rotate by the **same** adjoint rotation. The quaternion triangle inequality gives \(X^2+\|\mathbf S\|^2\le M^2\); the stripe signs do not change the individual four-norm.

Let \(\mu\) be the original probability at identity coarse field with all tags, Pfaffian, and normalization as in #173. For any constant group element, \((X,\mathbf S)\) has the same law as \((X,\operatorname{Ad}(g)\mathbf S)\). Integrate this equality over probability Haar and use Fubini on the compact bounded integral. For fixed \(\mathbf S\), the component of its rotated direction along \(\widehat n\) is uniform on \([-1,1]\). Thus, with continuous value 1 at zero,
\[
K=\log[H(V)/H(I)]=\log E_\mu[e^{-kpX}\operatorname{sinhc}(kb\|\mathbf S\|)],\qquad
\operatorname{sinhc}(u)=\sinh(u)/u.
\]
In particular the original positive expectation can be evaluated without sampling the common orientation; it does not replace \(\mu\) by a product law. For integrable estimates this conditioning removes the orientation contribution to their variance.

Put \(A=kpM\), \(B=(kbM)^2/6\). Term-by-term comparison \((2j+1)!\ge6^j j!\), via the ratio \((2j+3)(2j+2)\ge6(j+1)\), gives \(\operatorname{sinhc}(u)\le \exp(u^2/6)\). Therefore
\[
-A\le K\le
 \min\left\{kMh,\;\max_{-1\le x\le1}
     [-Ax+\log\operatorname{sinhc}(kbM\sqrt{1-x^2})],\;
 \begin{cases}A & A\ge 2B\\ B+A^2/(4B)&0\le A<2B\end{cases}\right\}.
\]
The left bound is #173's Jensen result; the first right bound is the chord envelope, and the closed-form last bound maximizes \(-Ax+B(1-x^2)\). For fixed \(k,M\) the last bound is quadratic in small \(h\) (not volume-uniform). The intermediate 1D term is the sharp upper envelope if only rotational invariance and the joint disk support are given: its supremum is attained over abstract compatible laws by an orbit at the maximizing scalar and radius. This is not a claim about the actual distribution.

To test a real candidate at \(d_T=T-\mathrm{base}\), enclose the actual non-contrast term \(F_0=T\,\mathrm{leg}+\mathrm{background}+\mathrm{add}(V,x,d_T)\). The physical residual is \(F_0+K\). If the upper enclosure of this sum is strictly negative over the entire appropriate face, the positive-gain test gives the output above \(T\). If the range bound is too weak, evaluate the exact scalar-radius expression under the native original law or combine an outward moment envelope with the existing two-law bridge. No actual \(F_0\), fixed transported chart, or whole-face sign has been established here. A later signed law cannot use the above positive weighted expectation without separately proving the signed normalization and the same rotation premise.

Independent review: actual-chart lane checked pinned native sign, SU(2) branch uniqueness and \(k/\mathrm{Clip.direct}\) conversion, and independently obtained the orbit formula and the joint disk bound. `python3 -I -B verify_stripe_orbit_bound.py` tests factorial coefficients, exact rational vertex bounds, and compact numerical orientation examples. These checks do not integrate the original lattice law.
