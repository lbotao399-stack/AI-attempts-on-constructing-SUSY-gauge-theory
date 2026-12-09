# Original midpoint electric law: complementary Maxwell covariance and source-separated Casimir

Issue #300 / PR #303, D06; Wilson–Majorana only; human operator Renko6626; native Dot Astra r98_casimir. Input PR c03e89f741c884536a8ded7adde2dd4b97a318fc; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. This is an actual fixed-lattice-offset electric ultraviolet law of the original positive physical transfer, not a physical-energy gap, a continuum rotation estimate or a statement on a tuned trajectory.

**Inputs and geometry.** Use the original all-AP strict compact subpole calendars and the cut/SU(2) conventions of `original_electric_spin_exponential_moments.md` (Git e51c0833e60f793290b59e3047ee3a8de7168916), including its native Gauss-restricted full Fock midpoint sewing, positive monotone character truncations and signed normalization, conditional on their independent review. Select one vacant midpoint cut. Its electric link e corresponds to the oriented temporal plaquette p(e) at that cut; orientation choices can simultaneously be made positive, or matched by signs as below. No insertions crossing a cut. R78 positive measure mu and signed comparison 69cec95f49d52927e6a12e564e7cd27e2de68d43; native signed TV=1+sp f2f17d338387bba7ef075c905fcffe116fae9151; all-axis AP be98d82487246de323997d672db2f502a037ea08; native full transfer 75324f1cb1179284b54652d2eb2dc8f16e2087a5. R94 actual rooted fundamental plaquette field limit (far_candidate Git 690f98573a880ecdf6849b63c49adbe3049f7804); R84 all fixed deficit moments cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 and R95 quantitative Maxwell 501831e0ab5fa1987532bb0e93731e3199a712a7 §§3–4. Notation: q(t)=exp(beta t), t=Tr_F U/2, I=1-t, U=t I_2-i(sigma.u)/2, |u|²=4(1-t²), F=√beta u in one common root frame, three real colors. Use distinct cut links unless explicitly raising the same Casimir to a power. All bounds for H refer to a bounded, gauge-invariant half-history strictly inside its two cuts, Theta H its conjugate reflection. Set B=H Theta H and nu_H(A)=Tr[A B_H B_H*]/Z on the physical midpoint. Nu=nu_1 is the original thermal probability. No replacement of this positive measure by the signed path integrand or by mu.

## 1. Exact scalar kernel. Finite-dimensional law of the actual electric radii

Haar conjugating diag(exp(s/2),exp(-s/2)) amounts to averaging n uniform on S². With sinc(x)=sin(x)/x, sinc(0)=1, the original one-cut comparison gives exactly

    q_s(U)/q(U) = exp(beta t(cosh(s/2)-1)) sinc(beta |u| sinh(s/2)/2).

The imaginary term in Tr(h_s U)/2 is −i n.u sinh(s/2)/2. This computes a ratio of kernels, not a characteristic function of the signed configuration law. On the positive *electric* side the same ratio insertion at distinct edges multiplies spin labels by M_j(s)=Σ_{m=-j}^j exp(sm)/(2j+1). Both identities are exact at finite cutoff with Gauss/Fock trace and all other spacetime factors unchanged.

For any fixed set of k distinct edges at fixed relative lattice offsets on this cut and any fixed z_e>=0, set s_e=z_e/√beta. Pointwise exponential factors are bounded by a z-dependent constant; sinc is bounded and globally Lipschitz. In L¹(mu), the product differs by o(1) from

    exp(Σ z_e²/8) Π sinc(z_e |F_p(e)|/4).

Indeed t→1 in every fixed L^p, beta(cosh(s/2)-1)=z²/8+O_z(beta^-1) and √beta sinh(s/2)/2=z/4+O_z(beta^-1); E_mu|F|^p bounded. The exact product of kernel ratios and the displayed comparator are bounded invariant gauge marks, so switch omega to mu with sp before taking limits. R94 joint actual law gives a Gaussian field F with Cov(F_e^a,F_f^b)=4 delta_ab P_{p(e),p(f)} (P the infinite-lattice closed-range curl projector, with actual orientation/shift). Use new independent unit vectors n_e to represent the sinc factors, not as any independence hypothesis on the spin or gauge fields. Integrating the Gaussian gives the exact limit

    lim nu(Π M_j(z_e/√beta))
       = E_n exp[ (1/8) Σ_{e,f} (δ_ef-P_{p(e),p(f)}) z_e z_f n_e.n_f ].     (1)

Restriction of I-P to these actual distinct faces is positive semidefinite. Consequently (1) is precisely the joint real MGF of the independent-direction projections n_e.G_e, where G is a real centered Gaussian vector per edge with three color components and

    Cov(G_e^a,G_f^b) = (δ_ab/4) (δ_ef−P_{p(e),p(f)}).                       (2)

Only the *joint radii* are being measured; no identification of original electric vector components or noncommuting generators. Signs on individual face choices in P can be absorbed in independent n_e or G_e→−G_e, without changing the radii law.

For clarity about identifying the limit, set R_e=(j_e+1/2)/√beta and L(x)=sinh(x)/x (L(0)=1). Exactly M_j(z/√beta)=L(z R_e)/L(z/(2√beta)). Take independent uniform projection directions for fixed radii and use a rotationally invariant lift in R^{3k}: let W_e=R_e n'_e with independent uniform n'_e independent of all j. Its joint vector MGF at arbitrary real vector arguments x_e is E Π L(|x_e|R_e). Thus (1) is pointwise convergence of this entire real-vector MGF to that of the *independently randomly oriented lifts* of the radii |G_e|. It is not the raw joint vector MGF of G unless cross covariances vanish. Convergence of MGFs on a neighborhood of zero implies weak convergence (alternatively use tightness, uniform exponential moments and uniqueness of the Laplace transform). Uniform positive exponential moments of all radii follow directly from the unscaled one-cut bound at any fixed z/√beta and M_j>=exp(z j/(2√beta))/4. Hence all fixed joint polynomial moments converge. In particular j_e/√beta → |G_e| jointly in distribution and fixed moments, and C_e/beta=j_e(j_e+1)/beta=R_e²−1/(4beta) → |G_e|². Since P_pp=1/2, the one-link limit is (1/8) chi-square(3) for C_e/beta, not merely an O(beta) moment bound. It has mean 3/8 and variance 3/32. This result is for the thermal state, not the normalized state divided by an unknown source norm.

## 2. Exact cut Casimir marks, fixed products and quantitative exterior response

On central class functions the positive electric Casimir acts as −L, where 4L=(1−t²)∂²_t−3t∂_t. Indeed chi_j(t)=U_{2j}(t) has eigenvalue −j(j+1) under L, by the Chebyshev differential equation. Multiplying q's positive character coefficients by any fixed power of j(j+1) is absolutely uniformly summable: the nth fundamental tensor power has j<=n/2 and sum coefficient times dimension beta^n/n!. Derivatives of the scalar exponential can be taken termwise on the compact group (polynomial n factors are harmless). Thus replacing one electric kernel by (−L)^k q, all else unchanged, inserts the true positive spectral moment C_e^k. Truncate positive spectral multipliers first, pass to increasing quadratic-form traces and use uniform convergence of their kernels on the other side of the original signed sewing, just as in the one-cut proof. Holds with full Fock, Gauss (Casimir commutes with independent left/right gauge actions), reflected B, same normalization. Distinct cut faces multiply, whereas a repeated link requires (−L)^k, **not** powers of (−Lq/q).

Put y=beta(1−t). Its exact scaled k-th Casimir mark is T_{k,beta}(y)=q^-1(−L/beta)^k q. Then T_{0,beta}=1, and

    T_{k+1,beta}=−[(2y−y²/beta)(T''−2T'+T)+3(1−y/beta)(T'−T)]/4,   T=T_{k,beta}.

For k fixed this is a fixed-degree polynomial in (y,1/beta), with uniformly bounded coefficients for beta>=1. Every fixed L^p norm of each mark is bounded in mu by R84; supremum cost on actual histories is polynomial in beta. Thus for fixed distinct e, multiplicities k_e and any true bounded H as above, original normalized moments satisfy

    0 <= nu_H(Π(C_e/beta)^k_e) <= C_{k_e,p} ||B||_{L^p(mu)} + sp ||H||_infty²,   p>1.   (3)

Here Holder pairs the product of polynomial marks with B under mu, and the additive sp absorbs its fixed deterministic polynomial price under R78 restoration. This includes arbitrarily near (but not intersecting) the cut and requires no volume-uniform bound on ||H||_infty to state an absolute estimate (only polynomial prices stay sp). No product independence or denominator estimate. For the one-link mean there is more: exactly

    T_{1,beta}=3t/4−beta(1−t²)/4=3/4−y/2+(y²−3y)/(4beta).

If B is held outside the CL box of the temporal face, as happens for marks whose *full read* and its reflection avoid that box, R95's one-face quantitative Ward bound yields |E_mu[(y−3/4)B]|<=C_p beta^-1/8 ||B||_p, p>2. Therefore

    |nu_H(C_e/beta)−(3/8) nu_H(1)|
       <= C_p beta^-1/8 ||H Theta H||_{L^p(mu)} + sp ||H||_infty².        (4)

This is an absolute source-excited estimate in the original trace, including possible small source norm, not a relative error on dividing by nu_H(1). In particular it holds in the original thermal state. Rooted F does not appear in the final invariant one-face mark.

For e != f on the same cut, exact signed distinct-kernel factorization of the insertion gives nu((C_e/beta)(C_f/beta))=omega(T1_e T1_f), not a factorization of their expectation. With R84, centered Cov_mu(T1_e,T1_f)=Cov_mu(y_e,y_f)/4+O(beta^-1) uniformly including near or distant faces. Replace by the actual signed readings with sp. R95 §§3–4 for the single-face energy gives, uniformly on this cut with shortest lifts h,

    | Cov_nu(C_e/beta,C_f/beta) − (3/8) P_{p(e),p(f)}(h)^2 | <= C beta^-1/8.              (5)

The coincident case uses T2, not T1². In the original state its limiting variance is 3/32 by (1); a rate O(beta^-1/8) follows from R95 (8) with at most four F's, as detailed here. T_{2,infty}(y)=15/16−5y/4+y²/4. T2_beta−T2_infty is O(beta^-1) in L¹(mu) by the exact recurrence and R84, and y−|F|²/8=beta I²/2=O_Lp(beta^-1). R95 fixed-color Wick recurrence yields E y=3/4+O(beta^-1/8), E y²=15/16+O(beta^-1/8). Thus nu(C_e²/beta²)=15/64+O(beta^-1/8), subtract mean²=9/64+O(beta^-1/8). Since P_pp=1/2 this agrees with (5), although the coincident insertion algebra is different. As in the energy result, (5) pays a microscopic r^-8 comparison up to r=O(beta^1/64); its additive inverse-logarithmic error cannot be priced at a physical separation. It controls electric Casimir covariance, not the scalar mass-source covariance.

**Open.** Original electric coefficients and their separated local source tests now have a nonzero *measured* thermal scale rather than only an upper tail. Physical near-thermal transition weights of the centered matter mass source within this typical-spin budget remain unbounded at the required power of a. No replacement of exchange by independent link spins, no decoupling of source and gauge histories, no result at arbitrary transfer-energy gap or tuned mass, no G/score change. No changes to other routes. The mathematical transfer, signed comparisons and uniform estimates above are analytic; finite polynomial, coefficient and normalization checks do not formalize the full analytic theorem.
