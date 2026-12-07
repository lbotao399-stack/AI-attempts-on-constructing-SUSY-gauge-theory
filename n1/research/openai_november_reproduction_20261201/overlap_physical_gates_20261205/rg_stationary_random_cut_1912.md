# Stationary random cuts for propagated clock marks

Original physical AP, fixed clock supports, β=4logN, true physical m=a/N and compensated q≥13, same G_q denominator. This follows 18:12 obstruction: no sample-wide deterministic seam Green bound from curvature/action + phase density.

## 1. Actual finite-cut smoothing for propagated clock marks

Choose I a set of ≥cN temporal cuts at fixed positive macroscopic distance from both literal clock supports. Sample t uniformly in I, independently of U∼μ_G. For each t run a single reversible Metropolis seam update against exact original w G_q. For example choose a deterministic spatial patch scheme at this cut, local frame depending only on unchanged spatial links, independent symmetric logarithmic rotations A_b with amplitude ≤a, and propose multiplication of the actual temporal seam links by exp(χA_b). Fixed log negation gives inverse proposal and coordinatewise Haar preservation. Reject endpoints outside original admission, then accept the remaining proposal with min(1,w'G_q'/wG_q). This proves detailed balance separately for each fixed cut; both U,U' marginals are exactly μ_G independently of t. A successful reverse-compatible steering strategy is not assumed.

Write D_m(U')−D_m(U)=B_t C_t B_t, ‖C_t‖≤Ca by sparse endpoint gapped-sign seam locality (also when rejecting C_t=0). Set G_m=D_m^-1, not to confuse with scalar compensated G_q. If true fixed clock mark row and column L(U),R(U) are unchanged when modifying these distant cut links (literal masks are fixed; local bare attached gauge marks qualify), exact ordered resolvent identity and norm Hölder yield
 ‖L(U)[G_m(U')−G_m(U)]R(U)‖_1≤Ca ‖B_t G_m(U')† L(U')†‖_2 ‖B_t G_m(U) R(U)‖_2.
No sign of source enters; apply Cauchy only to bound absolute difference after the original matrix product. Since Σ_{t∈I} B_t²≤CI and both marginals stay μ_G, average absolute norm is bounded by
 (Ca/N) [E_μ ‖G_m† L†‖_2² · E_μ ‖G_m R‖_2²]^(1/2).
This transfers a 1/N gain for a fixed original propagated mark without sample operator seam Green estimate, with full finite rather than first-order perturbation. It does not control signed correlation cancellation or imply propagation norm small relative to requested signed source. Conditioning on rare desired nonresonance transitions would lose the averaging unless separately justified; generic MH acceptance can be tiny.
