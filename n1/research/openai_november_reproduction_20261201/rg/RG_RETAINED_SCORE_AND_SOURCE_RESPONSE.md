# Retained trajectory score and complete source response

Let \(p_\theta\) be differentiable positive matched fine densities and \(s_\theta=\partial_\theta\log p_\theta\) their mean-zero score. Use a common fixed retained-suffix map \(S\), treating the blocking randomness as additional path variables. Under differentiation of the pushforward its exact score is \(u_\theta=\mathbb E_\theta[s_\theta\mid S]\). With \(H^2(P,Q)=1-\int\sqrt{dP\,dQ}\), the Hilbert-space arclength bound for square roots gives
\[
H(P_0^S,P_1^S)\le(2\sqrt2)^{-1}\int_0^1\sqrt{\operatorname{Var}_\theta(u_\theta)}\,d\theta .
\]
Indeed the derivative of the square root is \(u_\theta\sqrt{p_\theta^S}/2\). A volume bound on the unprojected score can substantially overestimate the cost. Under sufficient integrability, this formula only requires the variance of the retained sum of all rows, including its cross terms, not the sum of square roots of their individual variances.

For a complete signed source mark \(B_\theta\), define \(b_\theta=\mathbb E_\theta[B_\theta\mid S]\). Differentiating the density and conditioning separately gives
\[
 \partial_\theta b_\theta=\mathbb E_\theta[\partial_\theta B_\theta\mid S]
 +\operatorname{Cov}_\theta(B_\theta,s_\theta\mid S),\qquad
 \partial_\theta(p_\theta^S b_\theta)=p_\theta^S\mathbb E_\theta[\partial_\theta B_\theta+B_\theta s_\theta\mid S].
\]
For complex signed marks this covariance is bilinear as defined by the derivative (no conjugation of the mark). These formulas apply to the signed vacuum mark as well. Total variation of the raw signed difference, in total-mass norm, is bounded by the integral of the conditional right-hand side's absolute value with respect to \(P_\theta^S\). For the normalized expectation one must also divide by the actual vacuum normalization and center the derivative against its response. Dropping source derivatives would omit contacts.

For disjoint heatbath coordinates conditionally independent given a fixed exterior, centered link scores integrate to zero outside the hull of the map \(S\). For the signed derivative they cancel only outside the joint hull of \(S\) and the complete mark, with the exterior included in the conditioning or averaged afterward by the tower property. Future blocking, Pfaffian cofactors, or signed vacuum response can enlarge this hull. The identities supply neither a native projected variance bound nor a cross-depth alignment theorem.

For parameter-dependent stochastic blocking kernels, use the augmented path density and include the score of each kernel; the retained suffix is then a fixed coordinate projection. A parameter-dependent deterministic map can have moving singular support and need not satisfy this differentiation premise.

An exact toy check distinguishes the two costs: for \(m\ge3\) independent signs of mean \(v\), retain their product \(Y\). Its affinity with the \(v=0\) law is \((\sqrt{1+v^m}+\sqrt{1-v^m})/2\); the conditional mean of the fixed first sign is \((v+Yv^{m-1})/(1+Yv^m)\). The retained law can agree to order \(v^{2m}\) in squared Hellinger while its original marked response changes at order \(v\). A source contact must be tracked separately, not assigned by recentering this example.
