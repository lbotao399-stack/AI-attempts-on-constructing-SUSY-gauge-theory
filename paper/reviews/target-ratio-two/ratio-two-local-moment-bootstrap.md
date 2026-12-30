# Actual hard ratio-two weak-fiber uniform local moments sharpen true normalized scalar/source errors to O(g²)

Refines actual real weak-fiber covariance pin11:20:03. Same true stationary u_*, same actual gauge/collar/Haar conditional restricted to symmetric proof cube D_g, same interpolation μ_θ and uniform weighted covariance (1) there. No arbitrary hard history. The rough g²S_g⁴ scalar and g²S_g² source losses can be removed, using actual normalized local means rather than sup estimates.

## 1. Exact centered local subgaussian bound

For the smooth convex-wall proof measures used in11:20:03, adding ANY real linear tilt s z_i keeps the same Hessian lower c/2; hence by the Brascamp–Lieb/Poincaré bound Var_s(z_i)≤2/c uniformly in s. For finite volume this says second derivative of the log mgf ≤2/c. Integrating twice gives
  E exp(s(z_i−E z_i)) ≤ exp(s²/c).
Dominated convergence to the actual truncated cube keeps the bound for every s, at every θ, since all tilt normalizations converge. Thus all centered coordinate moments of fixed finite order are bounded independently of side, β, θ. Local finite products by Hölder have the corresponding bound in terms of maximal local mean. This statement does not assert mean zero for θ>0.

## 2. Uniform local mean bootstrap via the same interpolation and actual covariance

The exact local Taylor remainder has gradient bound on D_g
  ‖∇ T_p(z)‖ ≤ C g(1+ Σ_{j∈reads(p)} |z_j|²).
Here each Wilson local cubic remainder is differentiated once, giving actual quadratic z; J gradient has the fixed smooth bound in the weak chart. Every reads(p) is a fixed finite original fine coordinate stencil. Let M(θ)=max_i |E_θ z_i|. By §1, for every local T_p,
  ‖∇ T_p‖_{L²(μ_θ)}≤C g(1+M(θ)²).
The exact normalized derivative d E_θ z_i/dθ=−Σ_p Cov_θ(z_i,T_p), and the weighted covariance (1) of11:20:03 with |∇z_i|=1 and summable local anchor distances, imply
  |(E_θ z_i)'| ≤ C g(1+M(θ)²).
The finite maximum M is continuous, starts at zero by θ=0 Gaussian cube inversion symmetry, and obeys M(θ)≤C g∫_0^θ(1+M(s)²) ds. A bootstrap M≤1 gives M≤2C g for θ≤1, improving the assumption for g<1/(4C). This proves all actual means O(g) independently of volume. Hence all fixed local moments of z itself are uniformly bounded by §1, and in particular ‖∇T_p‖₂≤C g. This uses genuine connected covariance under the SAME normalized restricted conditional; no independent coarse draw or global ∥z∥ estimate.

## 3. Sharp actual weak scalar and source estimates

The global derivative ∇T is a sum of bounded-overlap local row contributions. Therefore E_θ ‖∇T‖²≤C g² V_c, and Var_θ T≤C g² V_c by Poincaré. At θ=0 inversion removes the cubic Wilson and linear J pieces; remaining local Taylor atoms bounded by C g²(1+Σ|z_j|⁴) give |E_0 T|≤C g² V_c. Integrating the exact log-normalization identities yields
  |log(Z_1/Z_0)|≤C g² V_c.
Together with the Gaussian box determinant ratio estimate of11:20:03, this replaces its O(g²S_g⁴) per-cell error by O(g²+e^{-c S_g²}), with the same actual stationary action/J/H_* scalar. This is a volume-uniform *regular restricted scalar*; it does not infer that the entire error is a rooted sum of smooth local arrays.

For a fixed local smooth actual gauge source P evaluated at u_*+g z, coordinate derivatives have ∥∇P∥₂≤C g; Taylor remainder after constant and linear terms is bounded by C g²Σ|z_j|². At θ=0 expectation of linear term zero, so |E_0P−P_*|≤C g². The exact normalized derivative −Σ_p Cov(P,T_p), weighted covariance and local moment bound give uniformly |d E_θP/dθ|≤C g². Thus the genuine actual restricted conditional mean satisfies
  |E_1 P−P_*|≤C g²,
and connected source covariance still ≤C g² exp(−κdist), all fixed local derivatives/support as before. This sharpens the gauge-only target startup's weak source error without using formal Wick expansion. All statements hold in actual gauge-link chart, with original source polynomial coefficients and fixed coarse variables; no fine matter integration or per-background division by a Pfaffian.

As the regular flow's standard w(x)=g t'=g² S_{x'} (up to comparable y,x) is larger than g², the normalized *weak scalar and single local source magnitudes* now have room in that order. However magnitudes are not the full original anchored six-derivative signed E/K local-array norm. The actual full fine hard complement, smooth coarse dependence/derivative locality of regular error and the new classical Schur base through subsequent noisy flow remain unproved. No score.