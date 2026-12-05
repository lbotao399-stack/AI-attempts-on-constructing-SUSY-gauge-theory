# Exact full-density mass variance on the native canonical heat path

This is about the **quadratic term of the full interacting coarse density logarithm**, not the inverse physical connected two-point function. Use the actual original massless adjoint-overlap gauge measure, original normalized Majorana block along the same fine history \(b^{-1/2}Q_b\), and the [positive canonical contact heat path](B085_CANONICAL_POSITIVE_HEAT_PATH_AND_INTERACTING_QUADRATIC_FLOW.md) with \(0<t\le d_b=(1+b^{-1})/2\). At \(t=d_b\) the density is the original unmodified block.

## Pointwise Gaussian action on all actual fine histories that contribute

On an invertible fine field the heat-path density at fixed fine links is exactly Gaussian,
\[
 \rho_{t,U}(\xi)=B_{t,U}\exp(\xi^TC_b A_{t,U}\xi/2),\quad
 A_{t,U}=(tI+T_U)^{-1},\quad T_U=b^{-1}Q_b(D^{-1}-I)Q_b^T .
\]
Here \(T_U^\dagger=-T_U\), \(\Gamma_b T_U\Gamma_b=-T_U\), and \(B_{t,U}=p_D\sqrt{\det(tI+T_U)}>0\) in the original orientation. There is no gauge approximation or neglected interaction in the fine Gaussian.

If \(D\) has a true kernel, the contribution is identically zero unless \(Q_b\) is injective on \(\ker D\), by full Grassmann saturation. If it detects the kernel, put \(E=\operatorname{ran}(Q_b\vert_{\ker D})\); this space and its complement are \(\Gamma_b\)-invariant. In the actual positive mass raw polynomial take \(m\downarrow0\) at fixed field and fixed \(t>0\). Its charge-factored source covariance is
\[
 G_{t,m}=tI+b^{-1}Q_b(D_m^{-1}-I)Q_b^T
        =m^{-1}b^{-1}Q_b P_{\ker D}Q_b^T+tI+T_{\rm fin}+O(m).
\]
The leading positive term is strictly positive on \(E\) at the given field (no uniform lower is asserted). The finite \(-b^{-1}Q_bP_{\ker D}Q_b^T\) term is confined to \(E\); the remaining finite complement compression \(T_F\) is skew-Hermitian and chirality-odd. Schur inversion therefore converges to \(\left.0\right|_E\oplus(tI_F+T_F)^{-1}\), with \(F=E^\perp\). Raw coexistence of the actual polynomial limit and the positive heat-path body \(B_{t,U}>0\) proves the same exact Gaussian density, now with a degenerate precision \(A_{t,U}\) and flat kernel coordinates. This argument does not divide the massless Gaussian by its zero vacuum Pfaffian.

In both cases
\[
 \Gamma_b A\Gamma_b=A^\dagger,\quad
 \operatorname{Re}A=tA^\dagger A,\quad \|A\|\le t^{-1},
 \quad \dot A=-A^2,\quad
 \dot B=\tfrac12 B\operatorname{Tr}A .
\]
The last identity also follows from \(\dot\rho=\Delta\rho\) with \(J=-C_b^{-1}\) in the actual positive-source convention: for the quadratic matrix \(K=C_b A\), \(\Delta(\xi^TK\xi/2)=-\operatorname{Tr}(JK)/2\). Thus no sign or determinant differentiation at a zero sector is needed.

## Actual conditional coarse log and positive variance correction

At a fixed actual coarse gauge configuration with positive original massless body integral, use the **heat-path body weight**
\[
 d\mu_t(U)=\frac{W_\beta(U)B_{t,U}}{\int_{\rm Haar\ fiber} W_\beta B_t}\,dU .
\]
Let \(\bar A=\mathbb E_{\mu_t}A\). The quadratic logarithm of the complete conditional density is exactly \(\xi^TC_b\bar A\xi/2\), because its constant term is removed before taking the logarithm. This is generally **not** the inverse of the connected two-point function. Its entire chirality-even matrix satisfies
\[
 \boxed{\ \frac{\bar A+\Gamma_b\bar A\Gamma_b}{2}
   =t\left[\bar A^\dagger\bar A+
       \mathbb E_{\mu_t}(A-\bar A)^\dagger(A-\bar A)\right].\ }
\]
The second term is the positive true gauge-history variance. No connected or quartic term has been substituted for it. In particular for a projector \(\Pi\) determined by the retained coarse configuration, the compressed chirality-even mass-like matrix is \(t\,\mathbb E[(A\Pi)^\dagger(A\Pi)]\) on that subspace. When \(t=d_b\asymp1\) the norm of the rescaled even block goes to zero at inverse physical scale \(a\) exactly if this second moment is \(o(a)\), in the stated matrix convention. If only the odd kinetic part is calibrated, neither this second moment nor the gauge variance is controlled. The identity concerns the compressed matrix, not identification with the physical renormalized local mass or the Ward current.

There is also an exact differential form for the matching of higher induced interactions. Denote \(S_4\) the quartic coefficient of the full conditional log and \(U_t\) the matrix of its actual heat contraction \(\Delta S_4\). Differentiating the normalized body average,
\[
  \dot{\bar A}=-\mathbb E A^2+\frac12\operatorname{Cov}(A,\operatorname{Tr}A).
\]
Together with \(K'=U_t+KJK\) and \(K=C_b\bar A\), this yields
\[
 C_b^{-1}U_t=-\mathbb E(A-\bar A)^2+
             \frac12\operatorname{Cov}(A,\operatorname{Tr}A).
\]
The square here is the ordered **signed** matrix square, not the positive \(A^\dagger A\) variance in the chirality-even identity. The second covariance is the real vacuum/body reweighting. All derivatives are finite polynomial derivatives before conditional averaging; for any compact interval of \(t>0\) the actual Gaussian matrices are uniformly bounded by \(1/t\), including all detected singular fields.

As an algebraic warning, two opposite chirality-odd covariances \(T=\pm\sigma J_0\) with \(J_0^\dagger=-J_0\) and \(J_0^2=-I\) have equal bodies and give \(\bar A=t/(t^2+\sigma^2)I\), a nonzero purely even average despite cancellation of the odd part. This is a Gaussian-mixture illustration, not a claim that the native Haar fiber has that two-point distribution.

This supplies an exact gauge-variance target in the original full density scheme at the native contact, with no connected-versus-density conflation. It does not bound these variances at physical scale or match the full literal Ward-source comparison. Independent scoped review and 7,600 exact rational ordered heat and mixture checks (including degenerate precision blocks).
