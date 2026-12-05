# What a deeply blocked bare link actually conditions in the same-history tree law

In the original direct straight block of scale \(L=3^s\), measure one transverse component \(\mu\) of a nonzero coarse momentum with \(q_\mu=0\). The fixed-configuration flowed readout \(Y=R_Le^{-tL^2\Delta}A\), \(t>0\) fixed, and the bare hard readout \(X=R_LA\) are linear functionals of the **same** fine coexact Gaussian field. This result concerns the deepest direct bare block and its Gaussian conditional, not the sequence of interacting hard-fiber measures.

Other coarse link polarizations do not affect this conditional covariance at that fixed momentum: only fine \(k_\mu=0\) aliases survive the \(\mu\)-component sum, and their fine transverse projector row is precisely \(\delta_{\mu\nu}\), for all three \(XX,YX,YY\) covariances. Different momenta are Gaussian independent up to the real conjugate pair; take real or imaginary components with the common Fourier normalization. Let \(S=[L^2\lambda(q/L)]^{-1}\asymp|q|^{-2}\), \(\Lambda_0=L^2\lambda(q/L)\), and \(K_L\asymp L\) the already proved bare contact. Write the exact symbols as
\[
 \operatorname{Var}X=S+K_L+E,\quad
 \operatorname{Cov}(Y,X)=e^{-t\Lambda_0}S+R_t,\quad
 \operatorname{Var}Y=e^{-2t\Lambda_0}S+R_{2t}.
\]
Here \(E=O(|q|^2)\) and \(|R_t|+|R_{2t}|\le C_t\) uniformly for \(0<|q|\le1\). The definitions are exact sums of the true nonzero alias contributions; positivity in the bare variance yields \(\operatorname{Var}X\ge S\) (no unknown sign in the denominator). Conditioning **all** hard coordinates at this level is therefore the scalar Gaussian Schur complement at this polarization:
\[
 \operatorname{Var}(Y\mid X)
 = e^{-2t\Lambda_0}\frac{S K_L}{S+K_L}+O_t(1).
\]
To see the uniform error, separate the three \(R_t\) terms after inserting the exact quotient. The cross terms are \(O_t(1)\) since \(S/\operatorname{Var}X\le1\); replacing \(K_L+E\) by \(K_L\) in \(S(K_L+E)/(S+K_L+E)\) costs at most \(O(|E|)\) because its derivative with respect to the contact is bounded by one over the nonnegative interval. The result does not commute conditioning with an independent flowed ensemble.

In the joint limit \(L\to\infty\), \(q\to0\), the bounded error is small relative to the conditional answer, which scales like \(\min(S,L)\). Relative to the actual unconditioned flowed variance,
\[
 \frac{\operatorname{Var}(Y\mid X)}{\operatorname{Var}Y}
 = \frac{K_L}{S+K_L} + O_t(S^{-1}).
\]
Thus for \(L|q|^2\to0\) the bare retained link fixes almost all **relative** flowed variance, despite leaving a generally growing absolute contact-scale residual. For \(L|q|^2\to\infty\) with \(q\to0\), almost the entire flowed variance remains in the conditional fine law: the bare coarse readout has become dominated by its perimeter contact and does not parametrize these physical modes well. For fixed nonzero coarse momentum one likewise gets \(\operatorname{Var}(Y\mid X)-\operatorname{Var}Y=O_t(L^{-1})\) exactly from the scalar quotient. This explains why a fixed first-hard-fiber conditional estimate cannot be promoted to an all-depth physical-path measure without preserving a flowed (or otherwise renormalized) gauge observable. It neither alters the actual regulator nor proves a stochastic interacting comparison or obtains score credit.

Independent review confirmed the exact Gaussian conditional and alias separation. The companion numerical Fourier diagnostic has 240 assertions and is not the proof of the uniform statement.