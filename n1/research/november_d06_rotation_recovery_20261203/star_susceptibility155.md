# Wilson six-plaquette star: conditional radial covariance in operator norm

D06 Issue #300 / PR #303, scientific parent 9eea2dd04ee9411dae9de74dc4cf719681b45be2. Native Dot mathematical analysis. Positive calibrated R134 law only; original signed observables after integration remain a separate matter. No Codex. In contrast to the earlier extensive KL result this gives conditional squared L2 estimates uniform for every direction of an arbitrarily large energy dictionary and every strong exterior. It does not assert independence or a CLT.

**Assumptions/readers.** S has at most one editable link per Wilson plaquette. Fix any held exterior y with |B_e(y)|≥3/8 for every e∈S. β large. Work in product unit S³ round metrics, with c_e(u_e)=⟨B_e/|B_e|,u_e⟩, t_e=1−c_e, λ_e=β|B_e|∈[3β/8,6β]. The actual conditional P_y has log density Σ_e λ_e c_e+F, where F is the full smooth calibrated Wilson–Majorana log tilt, not a sum of one-site terms. Use R134 bounds ||∇_e F||∞≤C and ||Hess_S F||op≤H=C(1+logβ)^2, and the simultaneous conditional gap ≥cβ of R154 mask_gap154.md §§1–2. For each e,
    Q_e=λ_e t_e=β Σ_{p∋e}(1−c_p)−β(6−|B_e|).
This is a genuine local Wilson energy contribution; its conditional covariance equals that of the six-plaquette energy. It is not the mass mark q_x. Q is half the squared chord with the true local, not constant, vMF rate.

**Statement.** For all such y, for each e one has |E_y Q_e−3/2|≤C(1+H)/β, and on ℓ²(S)
    ||Cov_y(Q_e,Q_d)−(3/2)I||op ≤ C(β^(-1/2)+H/β).
Equivalently, for every real vector w specified by y, uniformly in size, support and signs,
    Var_y Σ w_e Q_e=(3/2+O(β^-1/2+H/β)) Σw_e².
In particular the conditional cross covariance error for two weighted star readers is bounded by the same factor times ||w||₂||v||₂. This is independent of the number of links, not a sum of entrywise O(error). R154 provides separately faster decay for distant disjoint gradient supports. In either case the covariance of the unconditioned full stars has the additional held means.

**Moment and scalar calculus.** Given all coordinates except e, the tilt of its normalized vMF density is bounded above and below by constants from the link gradient. Integration of θ^{2k+2} exp(−cλθ²) and a cap lower bound give E_y t_e^k≤C_k β^-k for k=1,2,3; |∇c_e|²=1−c_e²≤2t_e. This conditioning then averaging uses no independence. On unit S³, Δc_e=−3c_e and Hess c_e=−c_e g. Write L=−Δ−∇(Σλ_e c_e+F)·∇ for the positive reversible diffusion. For W=Σw_e t_e, Q=Σw_e Q_e, direct differentiation gives
    LW=2Q−3Σw_e+R,  R=Σw_e[3t_e−λ_e t_e²+⟨∇_e F,∇c_e⟩].
Since E_y L_e F=0 (integrate on the single link first), we also have
    E_y⟨∇_e F,∇c_e⟩=−λ_e^-1 E_y(Δ_e F+|∇_e F|²).
Here the partial Laplacian is bounded by 3H, because it traces one three-dimensional Hessian block. Therefore |E_y R_e|≤C(1+H)/β and E_y L t_e=0 gives the asserted single-star mean uniformly on the strong exterior. From E_y L_e c_e=0 one gets
    λ_e E_y |∇c_e|²=3 E_y c_e−E_y⟨∇_e F,∇c_e⟩=3+O((1+H)/β).

**Why the size-independent error really holds.** The conditional Poincaré bound gives Var_y Q≤C β^-1 Σw_e² λ_e² E_y |∇c_e|²≤C||w||₂². For R's purely geometric part, the gradient is block diagonal with block w_e(3−2λ_e t_e)∇t_e. Its squared mean norm is ≤C β^-1 ||w||₂² by the moments above. For the other part use the product tangent vector X=(w_e∇c_e)_e; covariant differentiation gives the full gradient as
    Hess F[X] + (w_e Hess c_e[∇_e F])_e.
The squared mean norm is at most C(H²/β+1)||w||₂² by the operator norm and one-link gradient bounds, with no cell-volume factor. The conditional gap then proves
    Var_y R≤C(β^-1+H²/β²)||w||₂².
IBP with the centered Q and LW gives exactly
    2Var_y Q + Cov_y(Q,R)=E_y⟨∇Q,∇W⟩=Σw_e² λ_e E_y |∇c_e|².
The right side is [3+O((1+H)/β)]||w||². Cauchy bounds the residual covariance by C(β^-1/2+H/β)||w||². Subtract and divide by two. Symmetry and the quadratic-form characterization give the operator statement without any trace estimate. Normalization 3/2 agrees with the variance and mean of |G_3|²/2; this coincidence of two statistics does not imply a normal limit.

**What it buys.** On a strong exterior, the covariance of local curvature *innovations* is white up to o(1) as an operator for arbitrary extensive signed linear combinations. Their centered overlaps with a mark h are bounded by C||w||₂ Var_y(h)^(1/2); a mode held fixed under this refresh has zero innovation overlap, not zero total overlap. The explicit bulk decomposition Q_e=3/2+[L(1−c_e)−R_e]/2 gives a local conditional-coboundary component without solving a nonlocal Poisson equation. The possibly correlated held energy β(6−|B_e|), the residual exterior dependence E_y Q_e−3/2, and the physical mass-source score itself are not eliminated; β-only suppression cannot be exchanged for a positive power of a=P/N. The operator result is conditional on the simultaneous good mask; no uniform guarantee on bad fibers or on the covariance of unconditional held means. An annealed statement for deterministic weights requires charging the exceptional mask separately. No D06 resolution, no score change.
