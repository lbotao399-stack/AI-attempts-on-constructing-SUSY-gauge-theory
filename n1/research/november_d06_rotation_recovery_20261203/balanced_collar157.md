# R157: balanced one-path transfer for the actual signed and absolute collar quantities

D06 Issue #300, evidence PR #303, original Wilson–Majorana only, human operator Renko6626, native Dot mathematical lane. Scientific input fa3d93678ba0bcf0fb24a96290f7a1292caf5456, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex. No score/grade/G change. Same strictly positive ungated R134 complete finite-read representative, real homogeneous strict inner subpole, even all-AP; work at fixed mass, then use only the prescribed annealed averaging. Never disintegrate the original signed law. Source inputs (exact Git blobs): replica_seam151.md c19ba555723f149a20d7c32ae2a0d05fbd909601 §§1–3; replica_routing152.md 8fd60d0008fe61625f560c90957e5d18fd47f431 §§1,4; patch_exchange153.md 8e71962031e089760c9cbe64275a8aa2807d431c, including its exact full-bridge comparison; alternating_splice154.md fd468f203321c90db5658cfe7b15f7c059d2ac46; integrated_collar_information156.md e226e1843a6d4d98f0a12dd7861abc4a9f89135a; smeared_transmission152.md 6477cbb79e9d750b019c049837e52a179d270468 and its first-moment refinement weighted_attenuation_scope_review152.md 6421df867bba210e6d02da5e4b10fc982fcb2be2; odd_pressure_transport153.md 66cf30e2b90a9f0f877fa3d331289f781f9d8d7a. The new part is a no-small-denominator *single-path* operator criterion for both coarse quantities, not the already-known replica collapse or a proof of Wilson collar mixing.

## 1. A conditional exact balance that leaves the real replica density unchanged

Fix the true retained outer states, denoted tau, with n=2 (polarization) or n=3 (alternating) paths in one paired middle block of the already symmetrized bridge. Name the entire inner and outer bands A and B; they contain their complete respective primary seam reads. The remaining collar C reads neither primary. Keep the literal R156 integrated single-middle weight K(a,b) with all Wilson and trace terms. Its strict positivity is essential. The left and right primary kernels at the fixed actual outer labels are alpha_i(a), beta_j(b) > 0. Keep the original Haar frame integration and do not assume these are product measures. Let

    M_ij = integral alpha_i(a) K(a,b) beta_j(b) da db.

This is exactly the unnormalized single-path end-to-end transfer matrix (geometric weights independent of a,b have canceled). Choose positive row and column factors r_i, c_j so that

    P_ij = r_i M_ij c_j / sum_{k,l} r_k M_kl c_l

has all row and column sums 1/n. This needs no uniform bounds on the factors: on the two zero-sum hyperplanes minimize log sum M_ij exp(x_i+y_j). This is coercive there since M is strictly positive and max_i x_i + max_j y_j diverges along any unbounded sequence on the hyperplanes (n fixed). Stationarity gives uniform row/column probabilities. At n=2 the ratios can also be written explicitly: r_1/r_2 = sqrt(M_21 M_22/(M_11 M_12)), c_1/c_2 = sqrt(M_12 M_22/(M_11 M_21)). The scalings multiply every primary permutation product, even or odd, by the same product over all outer labels. Thus they make NO change in the actual positive bridge, any signed relative kernel, or its genuine fixed outer normalization. The logarithmic minimizer is a normalization of one-copy references, not a geometric field registration.

Set u_i(a)=r_i alpha_i(a)/sum_k r_k alpha_k(a) and v_j(b)=c_j beta_j(b)/sum_k c_k beta_k(b). The deliberate **one-copy** path law rho on the two bands has density proportional to K(a,b) times these two denominator factors. It is one genuine finite path mixture over all n² fixed endpoint pairs with the *chosen* weights above. It is not the law of one coordinate of the posterior replica bridge. Its terminal labels are independent CONDITIONAL ON (a,b), with posterior probabilities u(a),v(b). Hence P_ij=E_rho u_i v_j and E_rho u_i=E_rho v_j=1/n. A full C-resolved version of rho uses the original w(a,c,b) and the same primary factors at its ends.

Let matrices U,V have rows u(a_k)^T,v(b_k)^T for k=1,...,n; choose the orientation of the end labels as in the original signed product. Relative to rho^n the actual normalized positive paired middle law and its signed read have densities

    p = per U per V / Z,          L = (det U det V)/(per U per V),
    Z = n! per P,                 E_p L = det P/per P.                    (1)

Both identities follow by expanding each permutation sum and using independence ONLY in the one-copy product reference rho^n (where a_k,b_k are not independent within path). Specifically independently relabel the common rows by one of the permutations, so the relative permutation remains; determinant signs reduce to the sign of that relative permutation. This gives n! per P and n! det P respectively, with no assertion of additional independence under p. For n=3 this works before conditioning on middle path 3. A chosen A transposition leaving path 3 fixed remains valid with its fixed conditional normalization, whose scalar cancels from the local density ratio; average back over path 3 in that very same bridge when applying bounds from this note. At any choice of ordered pair the constants are the same. The original need to restore a pair-averaged orbit read on true three-path expectations is unchanged.

Here Z is bounded below by a positive constant depending only on n. Elementary proof: the graph of P entries at least 1/(2 n³) satisfies Hall, since if k rows have fewer than k neighbors, they can put at most (k-1)/n mass into those columns plus n²/(2 n³) outside, less than their mass k/n. A perfect matching contributes at least (2 n³)^(-n) to per P. No asymptotics of endpoint partition functions were used. For n=2, writing s=u_1−u_2, t=v_1−v_2 gives the sharper explicit formulas

    E_rho s = E_rho t = 0,   c=E_rho s t,  Z=(1+c²)/4,
    dp/d rho² = (1−s_1 s_2)(1−t_1 t_2)/(1+c²),
    d(pL)/d rho² = (s_1−s_2)(t_1−t_2)/(1+c²),   E_p L=2c/(1+c²).

## 2. Keeping both banks: exact weighted cross difference and HS certificate

At fixed tau define Q=rho_A tensor rho_B and f=d rho/dQ=1+h. These are positive finite-volume compact probabilities; f, h are square integrable for fixed N and fixed finite bank scopes. This is not a uniform cutoff bound. Both conditional means of h under Q are zero. Let T:L²_0(rho_B) -> L²_0(rho_A) be the centered conditional expectation operator of rho; its kernel relative to product marginals is h. Set d²=||h||²_{L²(Q)}=||T||²_HS. (Here d is an information norm, not the geometric bank separation.) Define the two-bank wedge on Q²,

    D = f(a_1,b_1)f(a_2,b_2) - f(a_1,b_2)f(a_2,b_1).

Swapping A labels 1,2 preserves permanent factors and flips the signed product. Apply the exact R156 sign-flipped two-point average and read its *absolute* expectation under the normalized actual middle law. Its boundary-conditioned value R is exactly

    R = (1/(2Z)) integral |det U det V| |D| prod_{k>=3} f(a_k,b_k) dQ^n. (2)

For n=3 this is the conditional-third absolute residual averaged over that third at fixed tau; swapping A leaves the third-path factors untouched. To check (2), replace the two-point average outer density by its swap-symmetric version, cancel its denominator, and use the two possible pairing products of f. All separated alpha/beta scale factors are already in the one-path marginals and U,V factors. This does not assert that a registration reading discarded bonds has the required projected endpoint law; it applies to the canonical exact redraw/estimator.

The explicit identity

    ||D||²_(Q²) = 2 (||f||⁴ − ||C_f C_f*||²_HS)
                = 4 d² + 2 (d⁴ − ||T T*||²_HS)                       (3)

uses C_f the full conditional transfer operator with constants. Expand the square: the two diagonals integrate to ||f||⁴ each, and the mixed four factors are exactly ||C_f C_f*||²_HS after integrating b_1,b_2. Constants split orthogonally into an isometric rank-one sector and T. Equivalently the diagonal-free linear double contrast and the quadratic wedge of h are orthogonal. The RHS of (3) therefore contains only the interaction measured relative to the balanced one-path marginals, rather than the full unrelated pair-bank mutual information.

Write G_u=E_rho_A u u^T and G_v=E_rho_B v v^T. Squaring each determinant and expanding independent rows in Q^n gives

    integral |det U det V|² dQ^n = (n!)² det G_u det G_v.

For n=3 each extra f(a_k,b_k) in (2) uses a fresh row under Q^n, so Cauchy–Schwarz applied ONCE under this product law proves the true bound

    R <= (n! sqrt(det G_u det G_v)/(2 Z))
         sqrt(4 d²+2(d⁴−||T T*||²_HS)) (1+d²)^((n−2)/2).              (4)

Cap the bound by 1 or by E_p |L|. Equation (4) is a *sufficient absolute-residual* criterion; it need not be optimal. The probes retain the full banks; the rank-two wedge is not a claim that the angular mass mark can be replaced by positive curvature. This upper bound neither uses small mutual information in R156 nor refutes its narrow-bank witness. A crude TV-only alternative, if desired, follows from (2) using |det U det V|<=1 and triangle versus Q²: R <= 4 TV(rho,Q)/Z. This estimate does not use finite cutoff χ² in an asymptotic way.

## 3. Integrating the full middle before absolute: centered exterior powers (no HS cap)

The absolute residual R is stronger than needed when the original readers are outside the whole middle. Under the primary symmetrized bridge take the signed conditional mean at the fixed retained states tau BEFORE taking absolute. By (1) this exact collapsed block equals det P/per P and its modulus is at most R by Jensen; this recovers the full-bridge comparisons in R153/R152. The factor P_0=(1/n²)11^T acts by 1/n on the constant direction. With u°=u−1/n, v°=v−1/n, define linear maps on the Euclidean zero-sum label space by B_u x=〈u°,x〉 in L²_0(rho_A), and B_v y=〈v°,y〉 in L²_0(rho_B). On the zero-sum label space P−P_0 = B_u* T B_v. Therefore

    |E_p L| <= ( ||wedge^{n−1} B_u|| ||wedge^{n−1} B_v||
                  / (n per P) ) ||wedge^{n−1} T||.                  (5)

The coefficients have a dimension-only bound by Section 1 and ||u°||,||v°||<=1. No χ² initialization or factor proportional to collar boundary area is required for this signed criterion. The sharper labeled coefficients equal sqrt(det G_u° det G_v°) on the zero-sum label spaces; neither is a cut measure normalization. For n=3, one surviving centered direction is ALLOWED: only the product of the two leading singular numbers is charged. The spectral distinction between (4) and (5) is real: if h has centered rank one, (3) still includes 4 d², while the alternating bound in (5) can vanish.

If C is broad enough for additional complete internal seams, choose ordered disjoint concentric cuts with the R151 complete fermionic buffers, and expose the corresponding full original one-path rho. Assign raw local factors to layers or their neighboring pairs, before any optional internal frame integration: finite read plus the complete buffers ensure the nearest-neighbor Markov form with the same balanced endpoint factors. This preserves the literal K(a,b) as the conditional C integral; it does not replace raw frame-sensitive readings by an averaged law. For rho's actual layer marginals rho_j, each mean-zero conditional transfer T_j:L²_0(rho_{j+1})->L²_0(rho_j) is a norm contraction by conditional Jensen. The tower plus nearest-neighbor Markov property gives T=T_0 ... T_{m−1} on the actual single-path marginal spaces (or restrict the first/last layers to their desired bank observations by additional conditional transfers). There is no claim the T_j agree with the root's dense heat-bath operator or with unconditioned Wilson spectra. We obtain:

    ||wedge^{n−1} T|| <= product_j ||wedge^{n−1} T_j||,
    ||T||_HS <= ||T_j||_HS product_{i≠j} ||T_i||  (any one HS slice).

For n=2 the first product is ordinary centered maximal correlations; for n=3 each factor equals sigma_1(T_j) sigma_2(T_j). If at some fixed-cutoff T_j is represented using compact strictly positive continuous kernels then it is HS; this alone supplies NO useful uniform rate. Conceptual payoff: one can try to bound the second singular direction on many thick layers, even when the leading direction persists and the unweighted information is large. Establishing such a bound on the actual, conditioned, balanced law is the unpaid step. The endpoint gauge balance is a deterministic function of the true outer states; the continuity/strict-positive compact variational minimizer permits measurable selection (the logsumexp Hessian is the covariance of x_i+y_j, positive definite on the two zero-sum hyperplanes, so the minimizer is unique).

## 4. Physical interface and an exact separation fixture

Once all retained even layers are fixed, disjoint middle factors in the original symmetrized bridge may be integrated separately, exactly as in R153; neither (4) nor (5) asserts annealed independence of realized annuli. More explicitly, choose one deterministic broad middle block between both deep complete source reads. Write the actual signed symmetrized integral with integrand D_outer L, where D_outer retains both source readers and every other transmission factor and is measurable outside that middle. Boundary-label parities of E[L|tau] agree with those of L, so the resulting product with its physical readers still has the original whole-layer orbit symmetry. True conditional integration gives E[D_outer L]=E[D_outer E[L|tau]]; all other transmission factors have modulus <=1. In the two-copy case the absolute product of the two original source differences has the same moment bounds after orbit averaging (its signs cancel and its complete gauges are invariant). Thus the n=2 R152 weighted L1 refinement may now use the absolute coarse block (or the full resulting product) for its weight. For n=3, retain the actual determinant marks on the two outer reader regions in the R153 alternating formula; the absolute moments used in the original proof likewise remain correct. The conditional means in (5) come BEFORE absolute value; gates depending on any now-integrated middle coordinate, including old strong-sector gates or source tags, are NOT moved through this identity. A gate depending only on retained outside data can be kept with D_outer if it meets the original orbit and gauge requirements. On the actual far dyadic shell radius r, a sufficient expectation over the genuine tau of the capped RHS of (5) is poly(beta) r^(-2−delta) for n=2 from the weighted L1 estimate, or poly(beta) r^(-4−delta) for n=3 from the alternating estimate, delta>0, uniformly in the declared layout family (or its supplier-allowed averages). Equation (4) provides a stronger sufficient control of this same ungated covariance, or of retained-bank residual reads only with the proper R156 swap-invariance and separate verified moment bounds. These reductions preserve the already matched contacts, physical a factors, and mass normalization of the existing estimates. They do not establish the missing width-dependent norm estimate, the complete signed E14 marked supplier, or D06 closure.

In a finite positive model let a=(s,x), b=(t,y) with all variables ±1 and f(a,b)=1+epsilon x y relative to the uniform product, 0<epsilon<1. Let the normalized soft left label posteriors depend only on s, and the right only on t, with e.g. n=2, u_1=(1+lambda s)/2, v_1=(1+lambda t)/2, 0<lambda<1. Then the balanced P is rank one (labels see s,t only), so the exact signed block mean is zero, whereas (2) is strictly positive: with s_1≠s_2, t_1≠t_2, x_1≠x_2 and y_1≠y_2, both label determinants and D=epsilon(x_1−x_2)(y_1−y_2) are nonzero. A 3-copy version uses three soft simplex posteriors on three equiprobable s/t labels, with positive determinants on distinct labels. This is an exact diagnostic of the distinction between signed/full collapse and absolute/retained-bank channels, not a Wilson field or a counterexample to physical reconstruction.

Strict Lean 4.36.0 test lake env lean -t0 -DwarningAsError=true BalancedCollar157.lean exited zero for seven finite rational declarations, printing only propext, Classical.choice and Quot.sound and no sorryAx. The initial Real.Basic import was absent in the cached project and was replaced by the same polynomial assertions over rationals; this is not an analytic formalization. Exact Python replay python3 -I -B verify_balanced_collar157.py PINNED_SCOPE [EXTRA_PINNED_SCOPES] passed 8 source pins, 16 positive balanced tables and 375296 oriented states, including exact Gram, posterior and signed/absolute fixtures. These verify selected algebraic components, not the compact Gibbs disintegration, Hall, exterior-power functional analysis or the missing estimates.
