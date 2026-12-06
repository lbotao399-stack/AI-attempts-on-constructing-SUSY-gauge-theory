# Six-staple native Ward projection: exact common force and improved contrast dipole

Retain the actual angular Stein reduction in B085_NATIVE_CLOVER_ANGULAR_STEIN_1012.md. At a nominated mutable link q disintegrate original link Haar keeping the exterior fixed. For each of the six incident oriented staples write s_i in the right endpoint frame, and let m_i(q) be the literal three source components contracting the skew adjoint of q†s_i. Include the original clover orientations, genuine transported Ward row, signs from a reversed plaquette, collar, saturated Pfaffian/contact factors, any selector and the other weights in m_i. In particular all basepoint transports that depend on q are inside these marks, not frozen. Sum repeated terms assigned to the same staple; if a staple is absent use m_i=0. Write the native radial Wilson factor as W(q)=exp[β∑ Re(q†s_i)], up to harmless constant, in the SU(2) half-trace convention. If the Wilson convention gives another coefficient in the exponent, replace β below by that literal coefficient. All integrals below are unnormalized; restore the original signed Ward normalization only after integrating the exterior.

Put q†s_i=A_i+B_i with A_i real, B_i imaginary. The skew adjoint contraction is 2∑ A_i B_i·m_i. Split pointwise
\[
 \bar m=\tfrac16\sum_i m_i,\qquad u_i=m_i-\bar m,\qquad \sum_i u_i=0 .
\]
For right-invariant \(R_\alpha f(q)=\partial_t f(q\exp(t e_\alpha))|_{t=0}\), quaternion multiplication gives \(R_\alpha \operatorname{Re}(q^\dagger s_i)=(B_i)_\alpha\). Left/right Haar invariance therefore gives the exact identity
\[
\begin{split}
\int W\, 2\sum_i A_iB_i\cdot m_i\,dq
={}&-\frac{2}{\beta}\int W\sum_\alpha R_\alpha\bar m_\alpha\,dq\\
&+2\int W\sum_i (A_i-1)B_i\cdot\bar m\,dq
 +2\int W\sum_i A_iB_i\cdot u_i\,dq .
\end{split}
\]
A weak or distributional derivative of the zero-extended literal mark suffices for equality (since W is smooth); using a norm estimate requires an actual derivative bound. This is not an identity under a replacement Gaussian, and no division by a source, collar or Pfaffian occurs. A localization may be included in m_i from the start, but its derivative is then one of the terms in the first line; hard interfaces must be read distributionally. Integration by parts must not be performed on the selected region while ignoring its boundary. The undivided saturated mark provides the same identity even at zeros. On a thermal subset with \(\max_i d(q,s_i)\lesssim_K\beta^{-1/2}\), the second-line common-force curvature correction is bounded pointwise by \(C_K\beta^{-3/2}|\bar m|\) in the integrand because \(A_i-1=O(d(q,s_i)^2), |B_i|=O(d(q,s_i))\). This says nothing about the complement or the size of the true divergence.

## Angular contrast after the force split

Assume nonzero staple center, let \(s_i=c(a_i+b_i)\), \(q=c(x+r\xi)\) in the preceding spherical coordinates, and take the thermal branch \(a_i>0,x>0,\ \delta=\max_i|b_i|\ll1\). The common component above is naturally handled globally; the separate contrast is \(2\sum A_iB_i\cdot u_i\). On every angular sphere, using the exact H_k of 1012,
\[
 \sum_i H_{1,i}(\xi)\cdot u_i(\xi)=
 2xr\sum_i[(1-a_i^2)\xi-a_i\,\xi\times b_i+
                   (\xi\cdot b_i)b_i]\cdot u_i(\xi).
\]
This is pointwise cancellation of the originally O(r) common dipole, not a cancellation in expectation under a symmetric fermionic weight. The corrected dipoles have both sup and spherical gradient norm O(rδ); the quadrupoles already have bounds O(r²δ). Thus, for mere integrable marks, use odd angular parts \(u_i^{\mathrm o}=[u_i(\xi)-u_i(-\xi)]/2\) in the dipole and the centered even parts \(u_i^{\mathrm e}-\langle u_i\rangle\) in the quadrupole. Their absolute contributions are respectively bounded by
\[
 C r\delta\sum_i \langle|u_i^{\mathrm o}|\rangle,\qquad
 C r^2\delta\sum_i\langle |u_i^{\mathrm e}-\langle u_i\rangle|\rangle .
\]
The same constants bound the gradient pairings with coefficients 1/2 and 1/6 when true angular weak derivatives of the contrast exist. These are O(β^-1) and O(β^-3/2) multipliers on a thermal cap. They retain the complete original weighted marked variations, which may not themselves be small. If the weight has raw sign nodes, the finite angular differences need no differentiability at those nodes.

The surviving harmonic mean of the contrast is exactly \(2(x^2-r^2/3)\sum_i a_i b_i\cdot\langle u_i\rangle\). At \(a_i>0\) it differs from \(2(x^2-r^2/3)\sum_i b_i\cdot\langle u_i\rangle\) by at most \(C\delta^3\sum_i|\langle u_i\rangle|\). The centered-staple identity \(\sum b_i=0\) does not annihilate this covariance. For a simple exterior fixture choose a pair \(b_1=t e_1,b_2=-t e_1\) and other \(b_i=0\), with the two assigned contrast marks \(u_1=e_1,u_2=-e_1\) and the others zero. These six genuine unit staples have center c and satisfy the required common-frame conditions, and the angular mean at thermal radius r is \(4(x^2-r^2/3)t\sqrt{1-t^2}\neq0\) for small t,r. The marks can be aligned with a transported exterior color direction; this example tests only a proposed algebraic cancellation, not the actual propagated Ward source, physical measure or sign.

This isolates two native analytic tasks at the correct unnormalized source scale: a true common-mark divergence bound and the correlation of the exterior staple contrasts with the actual mean marked contrast. The angular error loses one fewer thermal power than the 1012 unprojected dipole; the signed mean does not. No comparison with the full physical current normalizer or B08.5 credit is claimed.
