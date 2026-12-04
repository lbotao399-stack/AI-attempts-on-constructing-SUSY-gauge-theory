# The connected native scalar Hessian has a controlled fermion contact

Use [the extensive native scalar strip](RG_EXTENSIVE_NATIVE_SCALAR_HISTORY.md) and its exact signed retained-zero history. All fine gauge links, tags, noises, terminal contact and collapsed lift are the same in the signed and angular-positive comparison, with the same original AP seam. The mass profile \(q=(q_x)\) is deterministic and bounded in that strict strip, with the donor's depth range. Let \(V=N^4\), \(P_x\) be the actual fine-site scalar projector, \(B_v=\sum_x v_xP_x\) for a real site direction \(v\), and \(R=A_q^{-1}\) for the positive angular precision of a single history. Let \(\mathbb E_+\) denote the angular law at this same profile and depth. No inverse of a signed configuration is used.

Define \(g_v=\frac12\operatorname{ReTr}(R B_v)\). Then, in the original signed normalization,
\[
 \partial_v\partial_w\log Z(q)
 =\operatorname{Cov}_+(g_v,g_w)
 -\tfrac12\mathbb E_+\operatorname{ReTr}(R B_v R B_w)
 +\mathcal E(v,w),\qquad
 |\mathcal E(v,w)|\le C e^{-c\beta^2}\|v\|_2\|w\|_2 .
\]
Here \(\beta=4\log N\); constants are uniform over allowed profiles and depths at sufficiently large admissible \(N\). Finite cutoff derivatives are ordinary scalar-source derivatives, including coincident-site contact. For the positive angular histories \(\partial_v \log p(A_q)=g_v\), by the oriented Pfaffian identity. Differentiating \(R\) gives \(-R B_w R\); logs of the full positive normalizer therefore produce the indicated covariance and contact. The kernels other than the Pfaffian do not change with \(q\), and the fixed gauge flags do not generate extra derivatives. To return to \(Z\), use the donor's signed versus angular local complex jets around the same \(q\). Their normalized logarithms differ by \(O(e^{-c_0\beta^2})\) on a fixed \(\ell^1\) ball. For \(x\ne y\), the two-source bidisk of half that radius bounds each mixed derivative by Cauchy; for \(x=y\), use one disk. The entrywise exponential bound gives an \(\ell^2\) operator error at most \(CV e^{-c_0\beta^2}\), absorbed because \(V=e^\beta\). This step uses fixed two-source coefficients over the full volume, not a volume-uniform complex radius along an extensive direction.

## The contact costs only a four-dimensional logarithm

The pointwise positive lower form is \(H=\theta W_U+h I\), \(h=c_*/\beta\). Write \(R=H^{-1/2}S H^{-1/2}\). The normalized precision \(H^{-1/2}A_qH^{-1/2}\) has real part at least \(I\), so its inverse \(S\) obeys \(\|S\|\le1\) without assuming that the Wilson–Majorana precision is normal. For \(C_v=H^{-1/2}B_vH^{-1/2}\), trace cyclicity and matrix Hilbert–Schmidt duality give
\[
 |\operatorname{Tr}(R B_vR B_w)|
 =|\operatorname{Tr}(S C_v S C_w)|
 \le \|C_v\|_{\rm HS}\|C_w\|_{\rm HS}.
\]
Indeed \(\|S C_v S\|_{\rm HS}\le\|C_v\|_{\rm HS}\), and trace duality does not require \(S\) symmetric. In site blocks,
\[
 \|C_v\|_{\rm HS}^2
 =\sum_{x,y}v_xv_y\|(H^{-1})_{xy}\|_{\rm HS}^2
 \le\sum_x |v_x|^2\,\operatorname{tr}(H^{-2})_{xx}.
\]
The inequality uses \(2|v_xv_y|\le v_x^2+v_y^2\), symmetry of the squared block norm, and the full sum over \(y\). Thus the diagonal needed is \(H^{-2}\), not the cruder \(h^{-1}H^{-1}\).

For the same full covariant Wilson half-Laplacian \(W_U\), the heat kernel expansion as a sum of scalar path weights multiplying unitary transports gives
\[
 \|(e^{-\theta t W_U})_{xx}\|\le C[(1+t)^{-2}+V^{-1}].
\]
The AP signs are unitary and disappear **only** in this upper bound; the scalar majorant is the periodic walk on the fine four-torus. On the latter, each coordinate return sum is bounded by \(C[(1+t)^{-1/2}+N^{-1}]\): for \(t\ge1\), bound each Fourier factor by \(\exp[-c t k^2/N^2]\), with \(|k|\le N/2\), and dominate the positive sum by a Gaussian integral plus its zero mode. For \(0\le t\le1\) use that the scalar return is at most one. Taking the fourth power and using \((x+y)^4\le8(x^4+y^4)\) gives the stated estimate. Fiber dimension is fixed. Therefore the heat representation of \(H^{-2}\) yields
\[
 \sup_x\operatorname{tr}(H^{-2})_{xx}
 \le C\int_0^\infty t e^{-ht}\big[(1+t)^{-2}+V^{-1}\big]\,dt
 \le C'\big[1+\log(1+\beta)+\beta^2/V\big].
\]
For the first integral split at \(1\) and \(1/h\) when \(h\le1\); the central part costs at most \(\log(1/h)\) and the exponential tail is bounded. The second integral is exactly \(1/(Vh^2)\). The bound is unchanged by nonnegative terminal lifts, including genuinely non-Abelian histories, and requires no decay bound on the score covariance.

### Sharpness for lower-form information alone

In the scalar flat abstract comparison \(A=H=hI+\theta W_0\), \(v_x=1\), the contact per site is \(\operatorname{tr}H^{-2}/V\), with no covariance if the history is deterministic. Each dyadic momentum box of radius \(r\) with \(N\sqrt h\lesssim r\lesssim cN\) contains \(\gtrsim r^4\) lattice modes and has eigenvalues \(\lesssim r^2/N^2\); hence it contributes a constant lower bound to this contact per site, even with an AP shift. There are \(\gtrsim\log(1/h)\) such disjoint shells along the running path. This is a comparator showing that coercivity and the covariant heat bound alone cannot remove the logarithm, not a conclusion about the true Wilson–Majorana operator. A better actual bound must use the first-order Dirac structure or gauge-history input.

## Scope and use in a mass path

Since the covariance is positive semidefinite in real site directions, the **native signed** pressure satisfies
\[
 \partial_v^2\log Z(q)\ge
 -C\big[1+\log(1+\beta)+\beta^2/V\big]\|v\|_2^2.
\]
In particular for uniform mass, the density \(V^{-1}\log Z(m\mathbf1)\) has second derivative bounded below by the same logarithmic constant, not \(O(\beta)\) or \(O(V)\). For an allowed ordered or unordered real extensive interpolation from \(q\) to \(q+v\), the signed pressure lies at least its tangent minus half the stated constant times \(\|v\|_2^2\). This compares derivatives and normalizers along one actual history family, rather than two independently normalized mass endpoints. At fixed nonzero strip margin it rules out arbitrarily fast *negative* curvature in the integrated response. It supplies no upper bound on the score covariance or its summable spatial decay; gauge-angle mixing would be a separate positive-law input. It does not reach the physical pole, odd transfer, or signed Ward endpoint.

[Exact finite matrix replay](check_rg_native_scalar_contact_hessian.mjs) exercises nonnormal witness products, the trace contraction, and the heat-summation weight inequality.
