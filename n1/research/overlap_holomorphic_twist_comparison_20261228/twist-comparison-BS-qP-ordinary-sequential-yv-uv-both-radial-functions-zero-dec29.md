# Ordinary local-current (yv,uv) sequential arm: both harmonic radial contributions vanish

This evaluates the SECOND remaining ordinary sequential spin loop's local current-spectator piece, independently of the formal Q1P=0. Same conventions, fixed selected pure-three-spin scalar c2^0 c22^1 c111^2, exact Maxwell decomposition B=-4s f γX+∂H. Longitudinal Ward and actual proper P-source forest remain separate; there is no claim an isolated lattice loop or its point-contact coefficient vanishes.

## 1. Exact local-current graph reduction

Type-I gauge lines x-u,y-v and spin lines y-v,u-v; hard P spin joins the same vertex v as P curvature, and the other spin line is v-u; u emits the soft spin. The current spectator enters B_\lambda^A(u)=-4s f(u)(γ_\lambda X_A(u))_1 after the local Maxwell replacement. Unlike the other sequential arm, after this replacement the emitted soft spin and current spectator polynomials are both evaluated at u. Their product P_k(u) is a homogeneous harmonic polynomial: each is one of the pure compatible null-dual powers 1,p_m,p_n²/2, and p_n,p_m span a mutually null plane, so any product is harmonic. Depending on the unchanged P spectator derivative, k=2 or3. The exact inner convolution is U=G0*(f P_k), with ΔG0=-δ and no bare scaleless subtraction since f is compact. Radial invariance implies
 U(v)=h_k(r) P_k(v)
with a single scalar radial function for fixed harmonic degree k, common across all polarization assignments. It is regular at the origin and decays outside compact f. The derivative is
 ∂_{v,σ}U=h_k(r) ∂_σP_k + h_k'(r) (v_σ/r) P_k.
One may solve h_k'=−r^(-2k-3)∫_0^r t^(2k+3) f(t)dt, but its numerical radial values will not be needed. This is the actual compact spectator profile convolution, not a substitution of f=1 on all of R4.

The outer vertex at v pairs its gauge A leg to the P curvature and its hard spin leg to the P spin, with the other spin end carrying the response through u. Use the two ordinary sequential raw Dirac response factors −g/2 and local current −4s. The outer free vector-curvature line stripped 1/π² has true derivative (m_ν∂yn−n_ν∂ym) D_y^{curv} R^-1, R=|v−y|²; outer hard spin inverse stripped1/(4π²) has ∂y,ρ D_y^{spin} R^-1. The inner spin response convolution is ∂_{v,σ}U with its actual G0 normalization. Gamma product is (γ^ρ γ_ν γ^σ γ_λ)_{β i} (γ_λ)_{1,α}, where β hard P spin, i emitted at u, α current spectator. The canonical vertex prefactors and the fixed outgoing odd slot reordering are the same sequential Dirac convention as previously audited. Exact color sum here is ε_{C D B} ε_{d A C} times P epsilon and the outgoing permutation sign, yielding −2 for all twelve allowed assignments (A current, B hard P, C internal, D P gauge, d emitted). No path reversal or vertex multiplicity beyond the original ordered response is inserted. Common numerical factor is irrelevant to a zero, but for completeness gives +g²/(64π²) after outer free propagator normalizations, sphere area and P/output/Qstar factors, with h_k and h'_k in the actual normalized G0 convolution.

## 2. Independent angular computation for BOTH radial functions

At fixed r>0 strip the homogeneous powers, set R=1 only after taking all outer derivatives. The P hard derivative and curvature derivative lists are exactly those in the previous seven P rows; output color allocations again twelve. For h_k term use the actual polynomial derivative ∂_σ P_k evaluated on S³. For h'_k term use n_σ P_k, n=v/r. Multiply the exact outer Clifford/free derivative polynomials, sum all indices and take exact normalized S³ moment as in the earlier square and first sequential checkers. The two angular coefficients (h,h') for the paired allocations are:
 (0,−2),(0,+2);
 (0,−2),(0,+2);
 (0,−2),(0,+2);
 (0,−8/3),(0,+8/3);
 (0,−4/3),(0,+4/3);
 (0,−4/3),(0,+4/3).
The two entries in each pair have identical P hard/spectator coefficient and color sign −2, and the same harmonic degree k. Thus for each k=2 and k=3 separately the total coefficients of BOTH independent scalar radial functions vanish exactly. No radial approximation, integration by parts at a singular endpoint, or chosen h_k value is used for this cancellation. The checker directly evaluates the full four-gamma product and all moment polynomials; the zero was not imposed from the desired formal qP action.

For completeness the homogeneous radial measure has h_k(r)/r³ and h'_k(r)/r² terms: outer line product degree -6-curv-hard, k=3-minus spectator derivative, volume r³. Either term can have the earlier P-local divergent contribution in individual allocations. The paired angular cancellation holds for all r>0 with a shared radial cutoff, so the entire summed local-current sequential contribution away from the P root is zero. It does NOT determine a separately extracted point-supported Taylor term; in this topology the P-local mixed double-edge child is exactly the common P first-positive proper source analyzed earlier, requiring actual full source/receiver match. Do not assign it zero simply because a punctured angular sum vanished or because the formal prescribed total is zero. The longitudinal response and nonlinear source/normalizer pieces are similarly not erased.

This establishes the second independent sequential local-current ordinary zero beyond the earlier (yu,uv) cancellation. Remaining ordinary nonlocal type-II gauge cubic arm, factorized P local proper source, nonlinear current arm with log-profile constraint, background/endpoints and actual same-scheme high source must still be assembled. No total qP, physical Q2, ring equality or score claim.

Companion check_twist_comparison_BS_qP_ordinary_sequential_yv_uv_local_current_arm_dec29.py.
