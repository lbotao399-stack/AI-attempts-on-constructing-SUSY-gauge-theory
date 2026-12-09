# R95: what the conditional Maxwell estimate actually pays in the mass source

D06 Issue #300, PR #303, human operator Renko6626, native Astra; no Codex. Conditional on the R95 quantitative two-point held-spectator estimate below, an actual part of the strict Wilson–Majorana mass score admits a quantitative exterior cancellation. It is the traced first free Born insertion, not the plaquette energy and not the full physical observable. No selected mass, transport gap, contact renormalization, or H3 claim. Freeze input PR `2286956a15a144cd5ce5f389c6e08ebf2136f033`, original D06 acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Use R78 compressed Gibbs comparison `69cec95f49d52927e6a12e564e7cd27e2de68d43`, R84 singleton `cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9`, R92 rooted Green `55194eedbca562472f73a3b4018121023c26d23e`, R93 rectangle scalar `97e38095f5fa689a67004e551421ca3c2316e42f`, R94 reflected-strip moments `cf11ba11c3c2b4897555913fa5e36de0b4096aee` and R94 local Maxwell `690f98573a880ecdf6849b63c49adbe3049f7804`. On their strict all-AP calendars β=4 log N/K, m∈[-b₂/β,-b₁/β], inner estimates on positive representative μ_r. Constants uniform in strict masses at fixed native parameters.

**Input QW (R95 sibling, separately audited).** In one rooted chart about x, for any two face/color coordinates i,j within o(L) of x, L≈β^{1/4}, and a held observation J of stored links outside the enclosing ball of radius C L,

    |E[F_i F_j J] − 4 P_ij E J| ≤ C_p β^{-1/8} ||J||_p, p>2 or p=∞.          (QW)

Here F_f=√β u(g_z U_f g_z⁻¹) at face base z, P the ordinary infinite-lattice curl projection, acts diagonally in colors. All coordinates/coefficients are deterministic; no assertion on the joint TV distance of a growing cube. Only (QW), not a four-field recurrence, is used. Link support in the centered cube is for the gauge system, with no change to AP fermion seam. An additive sp at polynomial prices is understood.

**Exact carrier.** At x use R92's coordinate-ordered tree, H'=γ₅D in its frame, H₀=γ₅D₀ in the identical AP convention, Δ=H'−H₀, E=E_x, Y=ΔH₀⁻¹E, g_z=spin part of E_z*H₀⁻¹E (color identity). On the protected event the scalar relative to s₀ is the trace of the first Born insertion

    B_x=−(1/2) Re Tr[(H₀⁻¹E)* Δ(H₀⁻¹E) γ₅]

plus (1/2)Re Tr[Y*H'⁻¹Y γ₅], as in R93 (4); replace true inverse on the R78 good event only, with the usual sp comparison. B is defined everywhere, has no interacting inverse, and is gauge invariant: changing the root frame conjugates all rooted loops and leaves their traces unchanged. For each stored non-oriented edge e (one copy of each positive direction), put

    c_e=(1/2) Σ_{(z,w) orientations of e} Re Tr_spin[g_z* b_zw g_w γ₅],

where Δ_zw=b_zw⊗(Ad U'_{zw}−I), b_zw the signed spin hopping block including γ₅ and the native AP seam sign. Reverse edge blocks use the reversed link; their color traces coincide. For U=c I−(i/2)u·σ, SU(2) gives Tr_Ad(U)−3=4c²−4=−|u|², and ||Ad U−I||²_HS=2|u|². Hence, exactly, with A_e=√β u(U'_e),

    β B_x = Σ_e c_e |A_e|²,                    |c_e| ≤ C (1+d_e)^{-6}.        (1)

The latter follows by R93's uniform dyadic free-column bound |g_z|≤C(1+d(x,z))⁻³ and finite hop coefficients; d_e=min endpoint distance in centered torus graph metric. At fixed compact cutoffs no thermodynamic Green-function limit is required. Signs of c_e are not assumed positive. This tree is auxiliary and the remainder must use the same tree. Optional point-group averaging of both pieces preserves all ensuing bounds and their exact sum.

**Tail and local quadratic fan.** For each fixed 1≤t<∞, R94's reflected *adjoint* 2t-strip estimate plus R93's at-most-three adjacent straight-run commutations and the exact adjoint-to-|u| identity yield

    ||A_e||_{2t} ≤ C_t (1+d_e)^{1−1/(2t)}.

If the strip extends beyond the range of the reflected estimate (including a cut edge), d_e≥c N or subdivide the long coordinate run a bounded number of times; the deterministic bound 2√β suffices when d_e≥c N. Do not assume the lift of a center-negative loop is close to +I from an adjoint estimate. Thus, via dyadic shell Minkowski, uniform in N,m,

    ||βB_x||_t≤C_t,    ||Σ_{d_e>R} c_e |A_e|²||_t≤C_t(1+R)^{-1/t}.           (2)

Each shell d≈D costs O(D⁴ D⁻⁶ D^{2−1/t})=O(D^{-1/t}). For 1≪R≪L, truncate and let S_e be the signed integer 2-chain with boundary root-to-z path, then e=(z,w), then the negative root-to-w path. It is the union with orientations of at most three width-one strips formed when commuting the appended e across each later coordinate run. This is a geometric assertion about ordinary lattice chains: the interchange replaces two adjacent word segments with the rectangle having their difference as boundary; shared exterior path portions cancel in the abelian boundary. Total ℓ¹ area ≤C(1+d_e), all faces and paths in a rooted ball C(1+d_e); no holonomy of arbitrarily filled surfaces is being replaced by an abelian flux. Because tree-link A vanishes exactly and A_(−e)=−A_e, discrete linear Stokes gives ⟨S_e,d₁A⟩=A_e, even if the marked edge is itself a tree edge (take S_e=0 there). In a chart of radius C(1+d_e), fundamental links have the *rougher* local bound || ||U'−I|| ||_s≤C_s(1+d_e)/√β by the elementary *fundamental* plaquette moments and the deterministic plaquette telescoping construction. Product expansion of one plaquette then gives

    ||F_f−(d₁A)_f||_s ≤ C_s (1+d_e)²/√β,
    ||A_e−F(S_e)||_s ≤ C_s (1+d_e)³/√β.

Both hold with the supremum over positions outside the L^s norm; F(S)=Σ S(f)F_f. Since ||F_f||_s≤C_s, and ||A_e||_s≤C_s(1+d_e), the difference of squares costs ≤C_t(1+d_e)⁴/√β in L^t. Define Q_{x,R}=Σ_{d_e≤R} c_e |F(S_e)|², B_{x,R}=Σ_{d_e≤R} c_e |A_e|²/β. Then

    ||βB_x−Q_{x,R}||_t ≤ C_t(R^{-1/t} + R²/√β),
    Σ_{d_e≤R} |c_e| ||S_e||₁² ≤ C log(2+R).                                  (3)

Both follow shellwise: weights D²/√β and O(1), respectively. Finite core absorbed into constants. The gauge-invariant truncation B_{x,R} depends only on links in a ball C R; paths can be long but all are in that ball. This is a true spatial localization, not independence.

**Exterior estimate with general spectator.** Set b_{x,R}=12Σ c_e ⟨S_e,P S_e⟩ (sum d_e≤R; P here single color); 12=3 colors × covariance 4. For p>2, 1/t+1/p=1 (t=1 for p=∞), (QW) summed coefficientwise using (3) and Hölder imply

    |E[(βB_x−b_{x,R})J]| ≤ C_p ||J||_p [ R^{-1/t} + R²/√β + β^{-1/8}log(2+R) ].     (4)

This requires disjoint support from the deterministic enlarged ball in (QW), not knowledge of the conditional law there. J=1 centers B with the same estimate. With R=floor(β^{3/16}), ||E[β(B_x−EB_x)|links outside ball C L]||₁ ≤ Cβ^{-1/8}log(2+β) by bounded duality. The conditional assertion is positive-measure only. For |x−y|>C L the same (4) with J=β(B_{y,R}−EB_{y,R}), using (2) in L³ and truncating at y in L^{3/2} against the L³ norm at x, gives

    |Cov(βB_x,βB_y)| ≤ C β^{-1/8}log(2+β).                                   (5)

**Mixed true mass response.** The positive local representative q_(r,y) is supported in its R78 read radius (call it ρ_r, including its finite stencil). Its centered L^p norm, for every fixed 2<p<3, is ≤C_p β^{-1/2}√(1+log β) by R93, at *every* strict mass. For |x−y|>C(L+ρ_r) it is a permitted held J in (4), with all disparate lengths embedded using the torus distance. Given ε>0 choose fixed p<3 sufficiently near 3, then at R=⌊β^{3/16}⌋ the tail R^{−(1−1/p)}≤C β^{−1/8+ε/2}; R²/√β≤C β^{-1/8}. Absorb the logs in ε. Thus

    |Cov(B_x,q_(r,y))| ≤ C_ε β^{-13/8+ε},  |x−y|>C(L+ρ_r).                    (6)

By symmetry of the argument the same holds with x,y exchanged. Define the bounded centered representative of the RESIDUAL by T_x=q_(r,x)−Eq_(r,x)−(B_x−EB_x); nowhere define a raw inverse off the protected event. (5),(6) and exact covariance expansion yield

    |Cov(q_(r,x),q_(r,y))−E[T_x T_y]| ≤ C_ε β^{-13/8+ε}                      (7)

at the same distances. All unconditional gauge-invariant bounded polynomial-price readings of compressed marks admit the R78 signed comparison up to sp, including centered covariances; actual scalar product restoration at disjoint supports uses the native R78 two-source conversion (not blanket comparison of unbounded inverses). If the native physical reading requires a contact term it is not identified by (7). Uniform cutoff-dependent bounds in (5)–(7) are per site pair, **not** summable over the physical window and not O(a^6). The dominant unknown can remain the retained same-history interacting Y*H'⁻¹Y term or its off-contact partner. No small local variance of βB is inferred and no proxy q≈βe is used. β-exponent precision is not evidence that (7) separates a fixed fraction of physical covariance.
