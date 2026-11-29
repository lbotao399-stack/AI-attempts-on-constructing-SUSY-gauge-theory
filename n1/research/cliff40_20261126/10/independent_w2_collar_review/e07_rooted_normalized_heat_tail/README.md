# Native Wilson outer-heat cutoff from normalized Gibbs moments

Pins: original N6 AP beta8 m0 and Z=Tr(HK)=Tr X^6 e07_AP_G1_augmented_positive_trace/README.md SHA256 71c7dffa4c8326929006319b903813582b1b62ee883ddf5e23c7b50cbf44326d; factorized normalized Wilson one-link kernel e07_AP_G1_full_Gauss_static_and_graph/README.md SHA256 1a3216a5227def765b43f16810d75dcc4bdfee2c5667a1ebbd6fdf5ab47510cf; directed q_n bound via the Bessel adjacent-ratio integration-by-parts inequality derived below. All operators below act on the physical Gauss Hilbert space. This is an alternative sufficient estimator, not a measured moment.

At the outer heat connector, K=∏_e K_e with commuting irrep projectors E_(e,n) and q_n=I_(n+1)(β)/I1(β). Keep the actual transfer weight H fixed. Positive normalized output label law is
```
π(j) = Tr(P_j K H)/Z,   Z=Tr(KH),   P_j=∏_e E_(e,j_e).
```
The trace here equals Tr[P_j K^(1/2) H K^(1/2)], so it is nonnegative; no pointwise scalar Pfaffian argument. The omission δ_L from the rectangular cutoff is exactly π(max_e j_e>L). Writing C_L=Σ_e 1(j_e>L), δ_L≤Eπ C_L. Exact counts or a certified marginal upper at each physical position suffice. If the actual H, Gauss action and K share full translations and cubic symmetries, 648 times any one rooted edge marginal suffices; with translations and no cubic symmetry, use 216 times the sum over the three orientations. A fixed oriented insertion or fiber must be rechecked before asserting either identity; equal marginals could also be proved independently.

Let E_e(j)=−log q_(j_e), E=Σ E_e and m_L=−log q_(L+1)>0. Then δ_L≤Eπ E/m_L. Per-position mean is exactly minus the derivative at τ=1 of log Tr[H K_except_e K_e^τ], with *only that outer factor* varied. The same global derivative for K^τ yields Eπ E. Differentiation is legitimate, e.g. E_e e^(-τE_e) bounded uniformly for τ near 1 and H trace class. A derivative of the original beta-dependent complete transfer also changes H, Wilson spatial factors, other links, and possibly the chosen mass path; it is not this moment.

For 0<θ<1 define rooted ratio
```
M_e(θ)=Tr[H K_except_e K_e^(1−θ)]/Z.
```
Then M_e−1=Eπ[q_(j_e)^(-θ)−1]≥0. Since the event on edge e entails q_(j_e)^(-θ)−1≥exp(θ m_L)−1, the normalized bound is
```
δ_L ≤ [Σ_e (M_e(θ)−1)] / [exp(θ m_L)−1].
```
No absolute TrH nor changing the physical Z. Global softening K^(1−θ) also works with a single numerator; it can accumulate an extensive shift unnecessarily, as exp(θΣ E_e)−1≥Σ(exp(θE_e)−1). The exact centered difference is essential when M_e is near one. For a target ε, the required physical input is Σ_e(M_e−1)≤ε(exp(θ m_L)−1), or the corresponding first moment/count inequality. If estimating M_e by independent intervals on numerator and Z, denominator and common scale errors must be charged before subtracting 1.

As beta→∞, fixed L is not a strong cutoff because q_(L+1)→1. For fixed n, Laplace expansion gives −log q_n=n(n+2)/(2β)+O_n(β^-2); do not use the fixed-n error uniformly in n. The rigorously available bound for n+1/2≤β is −log q_n≥n(n+2)/(2√2 β). Indeed r=I_(ν+1)/I_ν is the mean under the e^(βt)(1-t²)^(ν-1/2) probability; integration by parts gives (2ν+1)r=β E(1-t²)≤β(1-r²). Taking logarithms and summing -log r≥arsinh((2ν+1)/(2β)) yields the stated lower bound. Thus choosing L+1 at or above c√β (within that range) makes the threshold at least order c². To close a uniform omission goal requires an actual uniform bound on the physical normalized summed heat-energy expectation (or summed centered rooted soft moments at fixed θ), with any volume growth separately paid; an assumption that e0 dominates does not supply it. A physical per-edge representation-count tail is the direct alternative if moments do not show tightness. The rational test verifies the position factors and shared-event versus per-edge count, not any native numerical moment.

Replay: python3 -I -B packet/verify.py.
