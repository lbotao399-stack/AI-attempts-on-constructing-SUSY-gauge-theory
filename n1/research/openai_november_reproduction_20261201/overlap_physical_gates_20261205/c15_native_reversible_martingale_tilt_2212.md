# Polynomial native tilt-response via terminal martingale, no L4 gradient propagation assumed

Same μ_t, actual original one-link heatbath H_t and P_s at fixed t, f_x local physical axial/logPf mark as earlier. Hold f fixed when differentiating t. The log-free fixed-time L4 estimates supply at time 0 only:
 Σ_i ||Q_i f_x||₄ + Σ_i (E|Δ_i f_x|⁴)^(1/4) ≤Cβ^-1, and ||Q_i L||₄≤Cβ^-1 uniformly i. Here Δ_i uses actual stationary single-link conditional redraw and true retained score. We do not assume high local score moments or dissipative L4 gradient at evolved time.

Path fluctuation under original stationary dynamics. For h=f_x, compensated Poisson heatbath jump martingale is M_T=h(U_T)−h(U_0)+∫_0^T H h(U_s)ds. Its predictable quadratic variation is ∫_0^T Γ(h)(U_s)ds with Γ(h)=Σ_i E_i[(h(z)−h(U_s))²], and compensated jump fourth moment expectation is T Σ_i E|Δ_i h|⁴. Stationarity, Minkowski, and Jensen give ||〈M〉_T||₂≤C T β^-2, and EΣ_{s≤T}|ΔM_s|⁴≤C T β^-4; standard jump martingale L4 inequality follows from quadratic-variation Burkholder, estimating squared bracket by predictable bracket plus compensated squared-jump martingale. Drift bound ||∫_0^T Hh(U_s)ds||₄≤C T β^-1. Thus
 ||h(U_T)−h(U_0)||₄≤Cβ^-1 (T+√T+T^(1/4)).
No volume factor: moments summed with actual anchored local decay, despite global jump count. With the same conditional evolution,
 ||P_T h²−(P_T h)²||₂≤||h(U_T)−h(U_0)||₄²
by conditional variance ≤ comparison to h(U_0)^2 (meaning E[(h(U_T)−h(U_0))²|U_0]) and Jensen.

Use exact Duhamel ∂_t P_T h=∫_0^T P_s Σ_i Cov_i(L,P_(T−s)h) ds. For links in ball B_R around x, apply pointwise Schwarz over both i and path/time conditional Markov expectation:
 |(near ∂_t P_T h)(U)|²
 ≤ [∫_0^T P_s Σ_(i∈B_R) Var_i L ds](U) × [∫_0^T P_s Γ(P_(T−s)h) ds](U).
Here Σ Var_i g≤Γ(g) pointwise, and no independence between factors assumed. The SECOND bracket is exactly P_T h²−(P_T h)² by Markov carré-du-champ differentiation. First bracket L² norm ≤C T |B_R| β^-2, by real conditional Jensen and stationary ||Q_i L||₄≤Cβ^-1. Consequently
 ||near derivative||₂ ≤ C β^-2 sqrt(T |B_R|) (T+√T+T^(1/4)).
For links outside B_R keep genuine uniform conditional ||Cov_i(L,g)||₂≤C β^-1/2||Q_i g||₂ and true evolved diffusive L² gradient β^-1 exp[−c min(r,r²/(1+s))]. Choose R=C[sqrt((1+T) log(β(2+T)))+log(β(2+T))] with C large; then the summed semigroup far tail integrated over s≤T is at most C β^-2 times any prescribed inverse polynomial in 2+T. For radii exceeding torus diameter take full ball (bound |B_R|≤C(1+R)^4 still true). This gives an actual polynomial-in-T improvement over exp(CT) for thermal β^-2 tilt derivative, with natural log-weighted localization volume and no change in original law. At strictly fixed T earlier no-log exp(CT) estimate may be sharper; take min of both and the older β^-3/2 T^3 bound.

This is NOT polynomial propagation of each instantaneous L4 gradient, which remains open. It circumvents that assumption for the whole same-history Duhamel response using martingale terminal fluctuation and exact integrated Γ. Polynomial growth is not slow-time decay and gauge-averaging covariance with global L is still required; no entropy variance, score, or susceptibility proof.
Exact reversible improvement: use the actual stationary reverse path over [0,T]. Its compensated martingale Ṽ_T=h(U_0)−h(U_T)+∫_0^T Hh(U_s)ds has the SAME L4 bound as forward M_T by reversibility. Then h(U_T)−h(U_0)=(M_T−Ṽ_T)/2, the drift cancels exactly. Thus replace (T+√T+T^(1/4)) everywhere by (√T+T^(1/4)); with R~√(T log(βT)) at long T the near estimate grows as β^-2 T² log(βT), not T^(5/2). This uses time reversal of the genuine law, not a Gaussian or independent history.
