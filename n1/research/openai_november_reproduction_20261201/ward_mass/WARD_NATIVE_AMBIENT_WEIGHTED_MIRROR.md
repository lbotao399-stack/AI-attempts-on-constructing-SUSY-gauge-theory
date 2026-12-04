# Ambient Ward one-link mirror: exact conditional law, source envelope, and leakage

Retain the original finite-volume Wilson action, AP Wilson–Majorana precision, all three original pairs of signed raw Ward rows \((t,w,k)\), and (if needed) the oriented vacuum row. The pairing below is on a *single* native history; form each \(P=2(t_2w_1-t_1w_2)\) and \(\widehat\delta=-2(k_1t_2+k_2t_1)\) only after population row integration, or with two independent history samples. No same-history determinant or pointwise Pfaffian division occurs.

Choose one link in advance. At every possible exterior \(E\), its genuine fundamental Wilson weight is \(\exp(h(E)\cdot q)\) on \(S^3\), times the genuine exterior Wilson factor. Choose any measurable unit vector \(n(E)\in\mathbb R^4\), independent of the link being reflected, and let \(J_Eq=q-2(n\cdot q)n\). This is an exact involution preserving the one-link Haar measure; no assumption of global symmetry of a frozen gauge field is made. On the hemisphere \(n\cdot q\ge0\) representing the two-point orbit, write for the complete row vector \(p\)
\[
 e=(p(q)+p(Jq))/2,\quad o=(p(q)-p(Jq))/2,\quad
 g=(h\cdot n)(n\cdot q),\quad t=\tanh g,\quad
 W_\star=e^{h\cdot(q-(n\cdot q)n)}\cosh g .
\]
Use normalized Haar pushed to the hemisphere and the exact exterior Wilson factor. Multiplying by \(W_\star\) gives the full native Wilson orbit law \(\rho_\star\), with no normalization change. At each orbit the true conditional raw reader is
\[
 f=e+t o.
\]
Indeed the two probabilities on the orbit are \((1+t)/2,(1-t)/2\). If \(n\perp h(E)\), this reduces to \(e\) for every exterior, not just near flat. This does not assert that the odd part measured on a different mirror matches the new one. The formula also admits an orthogonal action on the quaternion that is not a gauge transformation: evaluate the true complete tape at both points, not a supposed covariant image of the tape.

## What variance and normalization are exactly preserved or improved

Normalize the positive *Wilson-only* reference to a probability \(\rho\). Write \(Z_\rho\) for the unnormalized physical Wilson-only partition if original units are required. The one-copy mean is \(\mathbb E_\rho p=\mathbb E_{\rho_\star} f\); the signed target is unchanged in units of \(Z_\rho^2\). Matrix conditional variance gives
\[
 \operatorname{Cov}_{\rho} p-\operatorname{Cov}_{\rho_\star} f
   =\mathbb E_{\rho_\star}\!\left[(1-t^2)\,oo^T\right]\succeq0.
\]
The orientation is componentwise simultaneous. Combining this with independent-copy variance identities preserves all polarization directions. For a symmetric bilinear Ward matrix \(B\), linear fluctuation \(\mu^T B\Sigma B\mu\) decreases when \(\Sigma\) decreases. The degenerate fluctuation \(\operatorname{tr}(B\Sigma B\Sigma)\) also decreases, by the Loewner monotonicity of \(\Sigma\otimes\Sigma\) on the positive cone. This is a rigorous comparison of the old/new diagnostics under the original Wilson law; it is not a uniform estimate of the residual magnitude.

For positive importance weights \(\lambda_j\), the old reference has \(A=\sum\lambda_j|p_j|\). On the orbit let \(A_\star=E_\rho[A\mid E,\{q,Jq\}]\) and \(A_f=\sum\lambda_j|f_j|\). The exact collapsed old proposal, density \(\rho_\star A_\star\), reads \(f/A_\star\) and uses the original normalizer. One may instead use the new proposal \(\rho_\star A_f\); its correct raw record is \(f/A_f\), with the *new* global normalizer \(Z_f\), respectively. Since \(A_f\le A_\star\) pointwise, \(Z_f\le Z_{\rm old}\). All represented original row means remain exact; sets \(A_f=0\) have zero original integrated source/Vac contribution. Relative to the same \(\lambda\) limits, normalized readouts \(|f_j/A_f|\le1/\lambda_j\) still hold; unnormalized quadratics multiply by \(Z_f^2\), not \(Z_{\rm old}^2\). Reducing the positive normalization can improve the signed signal in this bounded scale, but does not on its own reduce importance-sampling variance or establish mixing. The new reference typically changes the exterior marginal, which must be sampled or reweighted honestly. Keeping the old exterior sequence and using the new conditional without its exterior weights changes the original answer. Do not iterate exterior-dependent link mirrors as though they were a simultaneous invariant quotient.

## A sharp shared-direction tilt leakage control

Suppose computing \(f=e+t o\) exactly is expensive. On a genuine orbit law retain the three quantities
\[
 \mu_0=E_{\rho_\star}(e+\tilde t\,o),\quad
 M=E_{\rho_\star}(oo^T),\qquad
 \epsilon^2=E_{\rho_\star}(t-\tilde t)^2 .
\]
Then the actual raw mean is in the joint affine ellipsoid
\[
 \mu\in \left\{\mu_0+\epsilon\,M^{1/2}u:\ \|u\|\le1\right\}.
\]
For every fixed \(v\), the residual is the original weighted mean \(E[(t-\tilde t)v^T o]\), at most \(\epsilon\sqrt{v^TMv}\) in absolute value, proving the entire ellipsoid by its support functions (including rank deficiency). This can be applied shell-wise with actual orbit laws; weighted signed exact shell centers can be added before taking a determinant. One may also apply it with \(\mu_0\) assessed from the genuine orbit measure only, not the even measure with \(\cosh g\) omitted. A verified PSD upper moment envelope is valid for \(M\); a fitted one is not. If a moment of the residual itself is computable, a centered version subtracts its mean term exactly and uses the smaller residual covariance and odd-vector covariance.

For each physically oriented sign matrix \(B\), a sufficient sign margin is
\[
 \mu_0^T B\mu_0 >
 2\epsilon\sqrt{(B\mu_0)^T M(B\mu_0)}
 +\epsilon^2\|M^{1/2}BM^{1/2}\|_{\rm op}.
\]
The difference is a valid positive lower bound; sharpen via the two signed joint ellipsoid tests if needed. This concentrates the error in the covariance directions of the **complete signed tape**, not in absolute curvature or independent errors on six rows. Use \(\tilde t=0\) only with \(\epsilon^2\le E_{\rho_\star}g^2\). The first-order correction \(\tilde t=g\) has \(|t-g|\le |g|^3/3\) by \(\tanh'(x)=1-\tanh^2(x)\) and \(|\tanh x|\le |x|\), giving \(\epsilon^2\le E_{\rho_\star}g^6/9\) even if some orbits have large \(g\). The old even-only projection near a native row with RMS \(\sim10^{-12}\) of its odd fluctuation can fail already at a \(10^{-12}\) tilt along that row unless there is real directional cancellation. Local low RMS does not certify such cancellation after changing the exterior; use the residual moments under the true orbit laws.

The rational replay includes matrix-valued covariance identities, exact full/unbiased independent-copy determinants with both possible native signs, pointwise reference compression and a sign-flip counterexample where an arbitrarily small representable tilt leaks an amplified odd source. The finite fixtures are arithmetic tests, not actual ambient native orbit measurements or proof of the all-cutoff heavy sign.
