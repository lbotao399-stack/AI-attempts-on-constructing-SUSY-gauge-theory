# Match the quadratic projection before treating the induced quartic as irrelevant

The [native two-star quartic](RG_TWO_STAR_RETAINED_GAUGE_STIFFNESS_RESPONSE.md) enters the aligned retained action with coefficient \(-\lambda/\beta\), \(\lambda=2595/(4\cdot35^4)\), on \(x_1^2x_2^2\) along one common Lie axis. For the original correlated tangent covariance \(v_{ij}\),
\[
 x_1^2x_2^2=:x_1^2x_2^2:_v+v_{11}x_2^2+v_{22}x_1^2+4v_{12}x_1x_2-v_{11}v_{22}-2v_{12}^2 .
\]
In particular \(v_{12}=1260/(1049^2-36)>0\). Removing the raw quartic without first paying its matched cross-root quadratic contribution \(-4\lambda v_{12}/\beta\) misses a genuine first-order gauge term. Other quartics can add to this one; no global gauge coefficient is inferred.

For a concrete explicit next bridge, put the two-star \(X\) in one longitudinal child layer and keep two other layers with their isolated pivots. In the fixed-patch Gaussian limit the parent increment is \(Y=X+Z\) where the independent other increments give covariance \(I/3\) to \(Z\) (parallel fine links in distinct longitudinal plaquette layers do not share a plaquette; the original frozen exterior is held fixed). The largest squared canonical correlation of \(X,Y\) is
\[
 \rho^2=\frac{210/1043}{210/1043+1/3}=\frac{630}{1673}.
\]
For jointly Gaussian variables the conditional expectation on homogeneous Wiener chaos of degree \(k\) is the \(k\)-fold symmetric tensor of the linear conditional correlation operator. This follows by conditioning the Wick generating exponential and comparing degrees, so its norm is at most \(\rho^k\). The matched fourth-chaos component therefore contracts in \(L^2\) by at most \((630/1673)^2\) on this same-history next Gaussian step. As an auxiliary diagnostic, projecting only onto the released centers \(M\) of \(X=M+\xi\), \(\operatorname{Cov}\xi=I/6\), would instead give \(\rho^2=1-\lambda_{\min}(v^{-1})/6=31/180\); this latter projection is not the native parent holonomy. The numbers were checked against the exact two-star precision. These estimates concern the first-order aligned finite-patch coefficient, not a repeated finite-\(\beta\) induction or control of the full nonlinear signed source.
