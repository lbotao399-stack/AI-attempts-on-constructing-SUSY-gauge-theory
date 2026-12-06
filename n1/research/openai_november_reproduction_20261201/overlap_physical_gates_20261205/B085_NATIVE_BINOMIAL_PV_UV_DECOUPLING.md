# Positive binomial normal-square PV split: actual hard error cancels to arbitrary fixed order

This is an alternative estimating proxy, not a replacement of the physical regulator or Pfaffian. Keep \(M=D+W\) literal adjoint overlap with the original nonnegative shift and original Majorana orientation. \(B=M^\dagger M\), \(A_L=MM^\dagger\). On the positive oriented physical branch \(p_W=(\det B)^{1/4}\) with exact zeros. Keep \(\omega=1_{\mathcal E}p_W\operatorname{Tr}W_-\) unchanged. Fix integer k≥1 and \(v>0\) (physical estimate uses \(v\asymp\beta^{-2}\)). Let \(c_j=(-1)^j\binom{k}{j}\), \(0\le j\le k\). Define the positive **hard source proxy**
\[
 F_{h,k}=\exp\!\left[-\frac14\sum_{j=1}^k c_j\,\operatorname{Tr}\log(B+jv)\right],
 \qquad r_k=p_W/F_{h,k}.
\]
Every factor has true same-field W. For λ>0, \(\sum_{j=0}^k c_j\log(\lambda+jv)\le0\), because the forward difference of order k is an integral of the derivative of order k over \([0,v]^k\), whose sign after multiplying by \((-1)^k\) is negative. The scalar factor is zero when λ=0. Thus \(0\le r_k\le1\) on each field, and \(\omega/F_{h,k}\) has the actual shell, full anchor and actual Pfaffian ratio. No alternating sign is introduced into the sampling weight.

**Exact marker derivative, no mixed spectral trace or hard shift contact.** Initially replace \(M\) by \(M+\epsilon I\), preserving the original massless limit and \(\epsilon>0\) invertibility; all statements in this section retain that epsilon until the end. For \(V=\dot M\) an actual link variation (including sign-resolvent and the literal \(\dot W\)),
\[
 \partial\log r_k
 =\frac14\operatorname{Tr}[S_k(B)\dot B]
 =\frac12\Re\operatorname{Tr}[S_k(B)M^\dagger V],\qquad
 S_k(B)=\sum_{j=0}^k c_j(B+jv)^{-1}
       = k!v^k\prod_{j=0}^{k}(B+jv)^{-1}\succeq0.
\]
The scalar rational identity follows by unique partial fractions or successive forward differences. There is **no separate hard shift derivative**, since the added constants are in the normal square and remain fixed when differentiating. The output weight \(H_k=M S_k(B)M^\dagger\) is the right positive filter on the nonzero left singular slots: at \(\lambda>0\), \(H_k(\lambda)=\prod_{j=1}^k jv/(\lambda+jv)\), so \(0\le H_k\le1\). For a genuine pin \(V=X E Y\), the prior exact Cauchy bound becomes \(\|E\|^2\operatorname{Tr}(Y S_k(B)Y^\dagger)\operatorname{Tr}(X^\dagger H_k X)\). In the deep soft region \(S_k(\lambda)\sim1/\lambda\); no claim that upping k removes that honest supplier.

Let \(P_L^h=1_{[s^2,\infty)}(A_L)\), \(P_R^h=1_{[s^2,\infty)}(B)\) and use complements for soft. \(M^\dagger P_L^h=P_R^h M^\dagger\) exactly, and \(S_k(B)\) commutes with \(P_R^h\). Therefore the trace above splits into **soft-soft plus hard-hard**, with both mixed branches zero even for nonnormal shifted M. The hard-hard term obeys
\[
 |\operatorname{Tr}[S_k(B)M^\dagger P_L^h V P_R^h]|
 \le k! v^k s^{-(2k+1)}\|V\|_1 .
\]
Within the admitted gap and bounded local source variation, \(\|V\|_1\le C\) for each unit link tangent, by the literal finite-rank sign-resolvent and exact \(\dot W\). At \(v\asymp\beta^{-2},\ s\asymp\beta^{-1/2}\), even k=2 gives hard amplitude \(O(\beta^{-3/2})\) before thermal averaging; k=3 gives \(O(\beta^{-5/2})\). Therefore the corresponding normalized squared square-root derivative pressure of the high branch alone is \(O(\beta^{-3})\) or smaller (integration under the actual residual weight multiplies by \(\operatorname{Tr}W_-\), and epsilon→0 on this bounded branch is by dominated convergence at each finite N). This does not bound inside-inside Hellinger under an arbitrary proxy with no thermal Poincaré or transport estimate. Anchor derivatives and genuine singular modes below \(s\) stay in the target pressure.

**Compatibility with the actual receiver gate and finite local absorption.** For \(\tau=\sqrt{jv}>0\), use the accretive doubled operator
\[
 \mathcal M_\tau=
 \begin{pmatrix}\tau I&-M^\dagger\\ M&\tau I\end{pmatrix},
 \quad
 \det\mathcal M_\tau=\det(B+\tau^2 I),\quad
 \mathcal M_\tau^\dagger \mathcal M_\tau
   =\operatorname{diag}(B+\tau^2 I,A_L+\tau^2 I).
\]
Its inverse norm is ≤τ⁻¹; its squared Hilbert--Schmidt sum is twice the positive normal-square trace already bounded on the true action shell. The actual derivative matrix is just the literal off-diagonal V and \(-V^\dagger\), with charge/rank irrelevant for this auxiliary determinant. A one-link finite perturbation \(\Delta M=F_\ell E F_\ell\) yields the same localized difference in the doubled matrix, so the actual **receiver** Dyson estimate and compressed source Hessian extend to each regularized factor. Combine the fixed signed coefficients at the final proxy log derivative, tracking constants depending on k. For finite-range absorption use the prior \(M_l\) approximant and finite trace-log on \(M_l^\dagger M_l+jv\); it is positive on the full comparison domain regardless of spectral zeros of \(M_l\), and its truncation degree \(O(v^{-1}\log N)\) gives the same local radius/derivative tolerance. All hard factors are absorbed together; the ratio with the true \(p_W\) remains exact, including the shell and anchor. No cutoff-dependent k or perturbative identity is assumed.
