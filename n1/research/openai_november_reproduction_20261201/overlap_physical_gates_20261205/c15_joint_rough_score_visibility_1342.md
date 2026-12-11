# Joint rough-fiber score and physical one-pair visibility

2026-12-11 13:42 UTC. This links the single-pair C15 cofactor/Fisher cancellation to the same physical positive-mass visibility source used in B02. The calculation is exact on the specified real fibers and removes a crude explicit \(m^{-1}\) price only by exposing a native marked moment. It does not prove the moment or close C15.

On an original history let \(p_0\ge0\) be the vacuum overlap Pfaffian with the fixed orientation and let \(p_m\) be its actual version under \(D_m=D+m(I-D)\), \(0<m<1\). In the physical adjoint pairing the singular quartets give
\[
 p_0=\prod_j\lambda_j,\qquad
 p_m=\prod_j[m^2+(1-m^2)\lambda_j],\qquad
 \lambda_j=\sigma_j(D)^2\in[0,1].
\]
Any history-independent normalization cancels in the stated ratio. For the literal single-pair coefficient \(a_{uv}\) use the original charge-conjugation skew convention, so on nonnull histories it has the form \(p_0 u^T D^{-1}\mathsf C^{-1}v\), up to its fixed orientation sign. Define \(w=\overline u\), \(z=\mathsf C^{-1}v\) and the two physical endpoint moments \(Y_w=w^\dagger |D_m|^{-1}w\), \(Y_z=z^\dagger |D_m|^{-1}z\).

On each singular slot,
\(\sqrt{p_0/p_m}\,\sigma_j(D)^{-1}\le \sigma_j(D_m)^{-1}\): every factor of \(p_0/p_m\) is at most one and the relevant quartet's factor pays the displayed inverse. Normality gives the same operator bound for the absolute value of the scaled inverse. The polar-factor Cauchy–Schwarz inequality therefore yields
\[
 |a_{uv}|\ \le\ \sqrt{p_0p_m}\sqrt{Y_wY_z}.
\]
At an exactly null physical history a single source pair cannot saturate a whole singular quartet, so this cofactor is zero. The bound holds there by the original polynomial definition and continuity, with the massive inverse remaining defined. It need not hold for two pairs saturating a whole quartet.

Consider a genuine one-link conditional gauge reference \(G\) and \(I=\int p_0\,dG\), with physical fermionic heatbath \(dP=p_0\,dG/I\). For this derivative let \(s=\partial\log(p_0\,dG)\) denote the uncentered total varying density score, assuming its squared form is defined on the given real fiber. Put \(F_G=\int p_0 |s|^2 dG\). The normalized score is \(s-\mathbb E_Ps\), including the true conditional contact. Cauchy–Schwarz twice gives the exact joint upper comparison
\[
 \left(\int |a_{uv}|\,dG\right)
 \sqrt{\operatorname{Var}_P(s)}
 \ \le\
 \sqrt{\int p_m Y_wY_z\,dG}\,\sqrt{F_G}.
\]
Indeed the cofactor integral loses only a factor \(\sqrt I\), and the normalization in the Fisher bound costs exactly \(I^{-1/2}\). A bounded actual exterior-measurable incoming factor or bounded propagated reader can be carried explicitly; they are not replaced by new source or gauge laws. If the gauge reference also varies, \(F_G\) is the integral of the *total* raw density derivative squared divided by \(p_0\) in its reference coordinates; a Pfaffian-only envelope is insufficient unless the gauge bit is controlled separately. The bound does not require a lower bound on \(I\) or independent high negative moments of \(p_0\).

Consequently a true joint estimate under the actual ingress/occupation law of the product on the right is enough for a literal single-pair immediate score insertion at the same clock. The endpoint inverse moments carry their original spatial support, rather than the worst \(m^{-1}\) eigenvalue. At microscopic mass the conditional integrated \(p_m\) is the same massive donor used for the physical X3/B02 partition ratio, but its source projection and the rough score still need native estimates. A bound for arbitrary interior Ward histories, multi-pair saturated contacts or the original full C15 asymptotic does not follow.
