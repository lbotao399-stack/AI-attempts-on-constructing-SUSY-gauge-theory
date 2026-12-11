# R152 distinct cross: alternating routing controls actual conditional pressure covariance minors

D06 Issue #300 / evidence PR #303, original Wilson–Majorana, human Renko6626, native Dot root; input 34819983aac836027f753b9df51711f25d118d04. Uses actual core/exterior annuli of replica_routing152.md §§1,4 and the same bounded true R134 scalar source reads and smearing of smeared_transmission152.md. No Codex, no grade or any claim of actual attenuation prevalence. This is a rank diagnostic for the conditional scalar source response on a single held exterior. It does not by itself prove the physical signed angular covariance small.

Fix finitely many actual deterministic normalized scalar source profiles v_j, all deep in one b-side core with buffer R, ||v_j||₂≤C, ||v_j||∞≤C b^-2 (same as normalized Fourier profiles, or another declared profile family). Set X_j=Σ v_j f in the original positive law per mass, and m_j(y)=E[X_j|Y=y] where Y is the actual full outer layer with true normalized pressure. Center each source at its unconditional deterministic per-mass mean. Consider a pair j,k and three independently drawn exteriors y_1,y_2,y_3 with their three actual independent conditional interiors. Write
  A_y=det [[1,1,1],[m_j(y_1),m_j(y_2),m_j(y_3)],[m_k(y_1),m_k(y_2),m_k(y_3)]],
and A_X the identical determinant with actual inner readers X_j and X_k on each of the three paths. The signed alternating character in replica_routing152.md §4 gives on each fixed exterior triple
  A_y = E[A_X T_alt | y_1,y_2,y_3],   T_alt=Π_i det B_i / perm B_i.
All paths are at the same baseline mass and proper original normalized law. The core readers are gauge invariant, the conditional exteriors are not frame-averaged with a different probability. Here |T_alt|≤1 by determinant triangle inequality. Multiply by the actual exterior-measurable A_y and integrate over the genuine three-copy law:
  E A_y² = E[A_y A_X T_alt].                                         (1)
No conditioning of a signed measure, no independence of the relative frames of entire annuli, and no equality with determinant of the standard centered routing matrix.

Let C^Y be the real covariance matrix of the m_j's. For three IID copies of the conditional mean vector, expansion of the determinant square (independent columns) gives
  E A_y² = 3! det E[(1,m_j,m_k)(1,m_j,m_k)^T] = 6 det C^Y_{jk}.     (2)
The second equality is Schur complementation of the constant direction (with our centering the off-diagonal constant terms vanish). For arbitrary real profiles, each X_j has true R134 Bernstein tail C[√(B_m u)+(beta/b²)u], u>=1, and its conditional mean m_j has the same unconditional tail by conditional Jensen of the MGF. For the six core and six exterior profile values, a union bound implies the nonnegative Z=|A_y A_X| has tail
  P(Z > C[B_m² u² + (beta/b²)^4 u⁴]) <= C' e^-u.
Indeed each determinant is a finite sum of products of two reader values. Each such product of four values is bounded by a common fourth power; use (x+y)^4<=8(x^4+y^4). Dependence of all values and of the routing weight is allowed. Put s=E|T_alt|. The weighted layer-cake proof in weighted_attenuation_scope_review152.md with threshold u0=log(C/s)>=4 gives
  0 <= det C^Y_{jk} <= C s [B_m² log²(C/s) + (beta/b²)^4 log⁴(C/s)].  (3)
Integrate derivative in u of the polynomial threshold times e^-u; at u0 this is bounded by C s times the threshold (the tail integrals of powers u through 3 obey elementary integration by parts). For s=0 the bound is exactly zero. This is an actual sufficient rank-two response attenuation criterion, not a proof s is small in Wilson.

For d such real directions in the same core, use all pairs j<k under a single actual covariance C^Y>=0. Its eigenvalues λ_1≥λ_2≥...≥0 satisfy
  E2(C^Y):=Σ_{j<k} det C^Y_{jk}
            = ((Tr C^Y)^2−Tr((C^Y)^2))/2
            = Σ_{i<j} λ_i λ_j.
Consequently λ_2≤sqrt(E2) and the residual operator norm after keeping the largest covariance eigenvector is at most sqrt(E2). Its trace is at most (d−1)sqrt(E2); if the largest λ is bounded below one can use the sharper E2/λ_1. At fixed d or a declared polylog dictionary, (3) bounds these prices with explicit d factors. No rank estimate is presumed uniformly over arbitrary changing exterior geometry.

**Boundary of use.** This is rank control on the actual covariance of normalized conditional means for a single deep core and exterior, unlike the trivial deterministic dimension of the polynomial source dictionary. If one could establish quantitative alternate attenuation plus a structural identification of the surviving rank-one direction as rotationally harmless, it would offer a new route. Neither step is supplied. Averaging covariances across different shapes, translations or masses cannot preserve a rank-one conclusion; full-angle covariance on D06 after averaging separately must be estimated as such. No conclusion on unmarked E14. The alternating channel may stay large even when the standard vector transfer contracts, or vice versa; use its own actual moment.

Finite exact checker verify_pressure_rank152.py tests (1),(2) on a nontrivial normalized finite positive chain and the elementary covariance minor identity, not the analytic measure or the continuum.
