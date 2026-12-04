# Native annealing: innovation controls and exact variance accounting

Use the original positive Wilson anneal for the heavy four-read pilot. Write \(a_i(x)=\exp[-(s_i-s_{i-1})D(x)]\), \(W_i=\prod_{r\le i}a_r(X_{r-1})\), and let \(K_i\) be the actual mutation, applied after multiplying by \(a_i\). The endpoint \(Y=W_KF(X_K)\) uses the complete original signed, unnormalized five-vector \(F\), including the oriented Majorana vacuum. For exact initial law and stationary stage mutations its mean is the original raw physical integral (up to the shared positive reference normalization).

## Do not train against a different endpoint

For any pilot-frozen stage function \(g_i\), use the innovation
\[
M_i(g_i)=W_i\big[g_i(X_i)-(K_i g_i)(X_{i-1})\big].
\]
These controls have zero conditional mean given the whole path through \(X_{i-1}\), whether or not \(K_i\) is stationary. Consequently different stages are orthogonal in path covariance. This splits the stationary before/after control into the innovation and a separate drift \(W_i(K_i g_i-g_i)(X_{i-1})\), whose unconditional centering follows from stationarity and the stage-weighted law. The orthogonality claim is for the innovations only.

The exact continuation values are \(h_K=F\), \(h_{i-1}=a_i K_i h_i\). Conditioning gives \(\mathbb E[Y\mid X_0,\dots,X_i]=W_i h_i(X_i)\); telescoping therefore gives
\[
Y-\sum_i M_i(g_i)=h_0(X_0)+\sum_i M_i(h_i-g_i).
\]
In any fixed scalar direction the exact residual path variance is
\[
\operatorname{Var}(h_0(X_0))+
\sum_i\mathbb E\big[W_i^2\operatorname{Var}_{K_i(X_{i-1},\cdot)}(h_i-g_i)\big].
\]
The vector version uses the corresponding conditional covariance matrices. This provides a training target with physical stage weights squared and local conditional oscillations, rather than a global fit to a bare reference. If the conditional step only moves a chosen link or forest, any exterior-only error cancels. A conditional range bound \(L_i\) for the scalar error gives variance at most \(L_i^2/4\) inside that term. An exact terminal control at the final stage gives Rao–Blackwellization over that update only. Integrating a cheap predictor against an exact single-link heat bath is enough to keep the estimator unbiased; evaluating the full physical row at every stage is not required. Arbitrary predictors need not improve variance.

If \(K_i g_i\) is evaluated with uniform deterministic error \(e_i\), add a raw per-path tube \(\sum_i W_i e_i\) to the confidence arithmetic; to get a deterministic width substitute registered upper bounds on \(W_i\). It is not a centered martingale without exact integration. Alternatively draw an independent ghost from the same conditional update and difference against it; this is exactly centered but adds noise. Fit on separate paths and freeze; then run the common five-vector confidence certificate on independently generated adjusted paths. Do not treat clocks or stages within a path as independent samples.

## Cheap exact conditional features

For a one-link pure-Wilson heat bath after freezing the exterior, the fundamental quaternion \(q\in S^3\) has density proportional to \(e^{h\cdot q}\). In a frame with first axis parallel to \(h\), write \(q=(z,\sqrt{1-z^2}\,n)\), with \(n\) uniform on \(S^2\) and independent of \(z\). The expectation of a center-even polynomial is obtained from moments of \(z\), \(1-z^2\), and the elementary spherical monomial moments. In particular, the chart-free partition function is \(Z(h)=\sum_{k\ge0}|h|^{2k}/(4^kk!(k+1)!)\); tensor numerators are its partial derivatives in \(h\). This formula works also at zero staple. For example \(\mathbb E(q_iq_j)=\partial_i\partial_j Z/Z\). A low-degree local plaquette or adjoint-transport predictor can therefore be centered in the original update while keeping the expensive clover/Pfaffian evaluation at the endpoint. After a finite prefix the scalar series and its fixed-order derivatives have a certified geometric tail once their next-term ratio is bounded below one. The same predictor on a different approximate update is not interchangeable.

## Exact fixture and scope

Two states, initial uniform, incremental tilts (1, 1/2) twice, exact independent stage equilibria ((2/3, 1/3), (4/5, 1/5)), signed F=(-1,5). The endpoint variance is 173/64; exact final integration reduces it to 1/320 and both innovations leave 1/576. The initial variance is not removed by these controls. The replay checks conditional means, pairwise orthogonality and telescoping exactly. This is a synthetic stress test. No covariance reduction, signed heavy endpoint, score credit, or closure of B08.3.3 is claimed on the N36 original ensemble.
