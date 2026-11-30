# Co-moving clean critical chart and actual Ward contact reference at weak curved coarse targets

Issue #143 / PR #208, Wilson–Majorana C15. Human operator Renko6626; OpenAI ChatGPT Dot, independent Astra research. Original October archive yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464, actual Patch/Block/Branch/forest and pressure/Intake; W5 bare a901387556ac578738baa8c5e0c5360bcc865656 and complete norm 8014eea95b68db9e201be6f1b2e8929e86e68a15; Ward stage30 82be13a88f2fc0b8f30fa39f2201da0fc538b63f. Uses prior reviewed #09 gauge_fixed_rough_boundary.md §1, clean_box_harmonic_transport.md §§1–3, clean_conditional_exit.md (4), ward_warm_source_obstruction.md and flat_ward_fluctuation_reference.md (latest science). No physics/normalization change.

**Scope and new result.** At every real coarse target with uniformly sufficiently small actual coarse plaquette chord (not necessarily flat, nor globally gauge-near I), the original clean chart energy has a unique small co-moving critical minimum, with volume-uniform local influence and actual first ordered coarse derivative. Exact finite-read local truncations approximate it and the physical deterministic degree-two Ward reference with exponential spatial collar error. For the actual full normalized bare first step, moving weak curved targets and an explicit admissible moderately growing volume family, the centered actual degree-two current contact converges in a rooted *endpoint* norm to this co-moving reference, including its true non-small mean and fluctuation contributions. No arbitrary-volume Laplace, global Fisher, full moving conditional derivative estimate, native exponential-cover Hit, arbitrary rough V, effective interaction, #144 all-order or W5 target rate asserted.

## 1. Original intrinsic chart; deterministic clean energy

Fix admitted odd L, patch J, p>0, original branch constants/receipts and bare mass |m|≤min(1/2592,gamma), gamma=2/[L³(L²−1)]. Choose allowed original forest cell shape and sufficiently large compatible periods for fixed local injective lifts (and original nonwrapping tests when using B). Let e range over actual positive residual non-tree fine links. Exact original rooted-H quotient has product Haar on them and independent tag seeds; trunk links I. Write intrinsic coordinates

    Z_e(a,V)=exp(a_e) Z#_e(V),     a_e in R³ imaginary quaternion,
    Z# literal October replica.

Here Z# within cells I, across cell crossing target V_b. This is exactly original residual slice, not a global gauge fixing of coarse V. A cell-constant coarse gauge transformation acts by the same adjoint orthogonal map on a_e at its positive starting cell; the product ball max_e ||a_e||≤t is invariant. Let s=max coarse face chord(V), including all original faces; assume s≤s_clean small fixed. In particular no restriction on nontrivial coarse holonomies is imposed: every use of pure-gauge alignment below is only on the relevant fixed contractible read patch, by the actual local lex square-swap comparator in dense_rough_marginal §6. On such a patch the coarse comparator agrees up to O(s), hence the intrinsic replica is within O(s) of a flat local fine comparator. A local fixed gauge aligns comparator to I for derivative estimates, never changes original global V or forest. When taking a V derivative at its base, hold this comparator gauge fixed; do not differentiate the chosen comparator.

On a fixed small product log ball ||a||∞≤t0 and s≤s_clean/2 (leaving strict clean margin), prior clean_box §1 proves each actual frame/predictor is on literal usesMin/usesBest and analytic, with uniform finite local derivative bounds on a slightly larger clean domain. This uses actual finite anchored IFT, normalized mean, and global-minimality branch check. All original finite tag masses there are uniform, predictors independent of tag and sums exactly one. Thus the clean marginal scalar energy is H_V(a)=sum original fine plaquette prices+p sum original coarse target/prediction mismatch prices, with original probability noise constants independent of a. Physical Ward g=2/sqrt(beta), beta H_V uses October sum of prices (Ward S_W=4 sum price). The Haar/Pf factors are NOT included in H_V and will be retained exactly in the normalized density.

Every term in H_V depends only on a fixed local collection of actual intrinsic coordinates and actual V links in its complete possible read collar; no nominal endpoint-only replacement. Denote a fixed upper interaction range R0 in coarse anchor metric. Uniformly over this clean domain:

    kappa I <= D_a² H_V(a) <= Lambda I,       0<kappa<=Lambda,       (1)
    ||D_a H_V(0)||∞ <= C_b s,
    ||D_a² H_V(a)-D_a² H_V(a')||∞→∞ <= C_L ||a-a'||∞.             (2)

The first lower is the actual clean_box §2 local tangent reconstruction and derivative absorption, summed over whole lattice, and its proof applies to open subdomains with a held a=0 exterior. The upper uses local second derivative sup and bounded number of actual read terms per row. The gradient bound in (2): each price is 1−cos|F| for its actual local face/mismatch log F in a gauge-aligned patch, F(0)=O(s) by actual local pure-gauge comparator and clean predictor Lipschitz, D_a F bounded. Hence each first derivative O(s), fixed finite overlap. The last bound uses actual uniformly bounded order-three derivatives on the fixed clean local patch; D² entries vanish if no common read term, so local dimensional factor finite. We use maximum block Euclidean norm (or scalar max with fixed color factor). This verifies actual uniform sup smallness, not only a global l2 gradient. No global coarse links near identity assumed.

## 2. Small co-moving critical point, analytic germ and local finite-read approximation

For every a in this clean domain the Hessian is finite-range, with spectrum (1). More generally any principal compression or convex average of such Hessians has the same bounds and range. Its inverse has a uniform exponentially weighted absolute row/column norm: choose finite Lambda_1≥Lambda, q=1−kappa/Lambda_1<1. The inverse Neumann expansion Lambda_1^-1 sum_{n≥0}(I-K/Lambda_1)^n has op bound q^n, propagation range≤nR0. Matrix entries decay geometrically in anchor separation (q=0/diagonal case trivial); fixed number of residual coords per coarse cell and integer-shell count give, for some alpha>0, constant C_I,

    sup_i sum_j ||(K^-1)ij|| exp(alpha dist(i,j)) <= C_I

and the symmetric column bound, uniform over volume, arbitrary subsets and clean V. Use smaller alpha for future reserve. For scalar block norms absorb fixed finite color count.

Put K0=D² H_V(0), b0=D H_V(0), R_s=2 C_I C_b s. On the closed product ball of radius R_s choose s sufficiently small that R_s<t0/2 and C_I C_L R_s≤1/2. Define

    T(a)=−K0^-1[b0 + (D H_V(a)−b0−K0 a)].

From (2) the nonlinear bracket difference has sup norm≤C_L R_s||a-a'||∞. Thus T maps this ball to itself and is a contraction with ratio≤1/2. Finite-dimensional complete product norm gives unique fixed point a*(V), ||a*||∞≤R_s. If s=0, b0=0, a*=0. It solves D H_V(a*)=0; by (1) it is unique critical point and strict minimum on the whole clean convex product chart, not claimed a global minimum outside it. This is a reference energy minimum, not an assertion of exact physical posterior mean/mode. Pf/Haar shifts accounted in §4.

Original H_V gauge covariance and uniqueness imply a*(V) transforms by original cell-start adjoint action under any coarse gauge, since ball, energy and solution equation invariant; no local comparator chosen as extra physical variable. Around each actual good V, fixed gauge-aligned finite patch derivative proofs apply on open neighborhoods; finite-dimensional analytic IFT for this genuine critical equation gives a real analytic germ of a* in coarse link Lie variables. For a single actual left coarse direction D_b with generator A at bond b, differentiate:

    D_b a*(V)=−K_*^-1 D_b D_a H_V(a*) ,
    K_*=D_a² H_V(a*).                                           (3)

The vector on right before inverse is supported only in complete original fixed read collar of b (each scalar term whose V reads include b), and sup ≤C ||A||. This includes derivative of literal cross-cell replica and actual target/prediction, not holding a hidden U# term. Thus

    ||D_b a*_e|| ≤ C ||A|| exp(-alpha dist(e,b)).                (4)

This is a first exact reference/germ derivative, no all-order original polynomial direction norm claimed. At prescribed physical scaled current reference it incurs a factor 1/g; it is not automatically a small price. Hard original flags are not differentiated: this is the deterministic analytic reference on the clean open domain, not a derivative of the full law across fallback branches.

### Actual local read approximants (not endpoint-only)

Let A be an arbitrary finite collection of whole coarse primitive cells, fix all exterior residual a=0, and minimize H_V on its active product ball. Only actual scalar terms whose complete possible a reads intersect A need be included, plus the actual complete V reads of those terms; their finite set is contained in A enlarged by a fixed radius R_pad. Their intrinsic replica reads at held links are included, so no outside V is omitted within that pad. K0,A is principal Hessian compression. Exactly same contraction gives unique a*_A with sup≤R_s; extended by zero outside A. Its dependence on V is literally on the finite actual read support above (not on exterior V outside the pad); if two good V agree there, the same critical equation/unique solution gives equality.

For i in A compare a* and extended a*_A. On segment between them at fixed V, averaged Hessian Kbar is symmetric, finite-range and obeys (1). Both gradients zero on A, so

    Kbar_AA (a*_A-global−a*_A-local) = −Kbar_A,A^c a*_{A^c}.

The right side supported in R0 boundary strip, sup≤C s (bounded overlap). Weighted inverse compression bound therefore gives

    ||a*_e−a*_{A,e}|| ≤ C s exp(-alpha dist(e,A^c)),  e in A.    (5)

If A all lattice exact equality (distance to empty complement can be interpreted infinity). This is genuine approximation by finite-read functions on the actual V pad. It holds at arbitrary coarse good V, including distant nontrivial holonomy/large link variation, without an artificial interpolation through bad V. For local source on a finite read set, take A a padded ball or union of balls. IMPORTANT: an exponential-in-radius ball approximation does NOT automatically sum in native exp(w coverNumber(B,X)) support norm, since volume of such balls grows like radius^4 and the native cost can beat exponential radius decay for radius≫B. No such Hit claim.

## 3. The co-moving physical reference and its actual local approximation

Use the genuine Ward row B_x(a,V) of unnormalized S_l at fine x with all four spin components; its finite actual clover reads and endpoint spin/color at x retained. At a* write

    F_{x,*}=B_x(a*,V)/g,    b_{x,i}=D_{a_i} B_x(a*,V),
    S_*=(C_f M(Z(a*,V)))^-1.

Because local alignment of V and a* places all nearby fine faces within O(s) of identity, ||B_x(a*,V)||≤C s, hence ||F_{x,*}||≤C sqrt(beta) s. The derivative tensors b_{x,i} have fixed local support and uniformly bounded coefficients. The physical scaled linearized row at Y is

    F_x^ref(Y)=F_{x,*} + (1/2) sum_i b_{x,i} Y_i ,
    Y~N(0,K_*^-1), K_*=D² H_V(a*).

The 1/2 is required by original physical g=2/sqrt(beta). Define the deterministic full degree-two contact reference for each pair of currents

    C^ref_xz(V)= F_{x,*} S_* F_{z,*}^T
               + (1/4) sum_{i,j} b_{x,i} S_* b_{z,j}^T (K_*^-1)ij.     (6)

This includes the mean-mean term, both mean-linear terms (zero under the centered actual comparison Gaussian), and linear-linear term. Dropping F_* would be wrong, since sqrt(beta)s need not tend to zero at original coarse temp. The current tags are gauge singlet; actual full normalized current-current source contact and reference gauge-covariant/invariant under coarse transformation via unique a* and orthogonal Gaussian covariance. Antisymmetric tag ordering retained: for ordered current tags ζ the Gaussian source exponent convention is −ζ^T C ζ/2, so the coefficient of ζ_i ζ_j, i<j, is −C_ij. No physical source radius changed.

Weighted bare inverse row/column bound of W5/task08 (17d) holds on ALL compact U, including U*=Z(a*,V), fixed L, gamma. S_* between actual sites x,z has exponential decay in anchor separation; b local, K_*^-1 has exponential row bound by §2. Therefore ||C^ref_xz|| ≤C(1+beta s²) exp(-alpha d(x,z)); physical prescribed bounded radii/shell sums give endpoint rooted price ≤C(1+beta s²) (not small). This endpoint price is not the actual full gauge-read support. First reference derivative: (4), complete local row derivative and replica variation imply

    ||D_b F_{x,*}|| ≤ C g^-1 ||A|| exp(-alpha dist(x,b)).

For covariance matrices use D_b M and D_b K_*; each entry has a complete fixed local support and depends on a* by finite-range coefficients/derivatives, so by (4) the derivative entry norm decays exponentially in distance from b to its local support, times C||A||. Actual derivative identities D inverse=−inverse·D K·inverse (also for M) give explicit three-terminal locality. Write T(x,z,b)=min_c[d(x,c)+d(z,c)+d(b,c)], with c ranging coarse anchors and finite local shifts absorbed into constants. For either inverse derivative, nonzero matrix-derivative entries i,j have d(i,j)≤R0' and magnitude ≤C||A||e^(−alpha d(i,b)); the two inverse kernels give sum over i bounded by C||A|| sum_i exp[−alpha(d(x,i)+d(i,b)+d(i,z))]. Reserve a fraction, e.g. alpha/2, to sum the factor exp(−alpha d(x,i)/2) uniformly by finite density, leaving exp(−alpha T/2). Similarly D_b b_{x,i} has support i in original fixed clover read set and bound C||A||exp(−alpha d(x,b)), including both direct replica variation and indirect a*. The mean derivative F costs g^-1, and the other mean F has size O(sqrt(beta)s); a derivative of its covariance costs O(beta s²) with the same tree. Applying product rule to (6) yields

    ||D_b C^ref_xz(V)|| ≤ C ||A|| (1 + beta s + beta s²) exp(−alpha' T(x,z,b)),   (6a)

for a fixed positive alpha'<alpha. This is a genuine three-terminal point-derivative estimate, not an all-degree tree bound. There is no unweighted volume sum. It supplies exact first derivative of the deterministic reference, not a derivative of centered error §4 or a native gauge-read Hit; physical 1/g costs explicitly remain.

To identify true V read support rather than claim endpoint dependence, approximate (6) at x,z by a finite A containing their complete local reads at distance ≥R from A^c (e.g. union of two enlarged radius-R balls), using local a*_A and actual V pad. Replace S_* and K_*^-1 by inverses of PRINCIPAL submatrices on active fine and gauge indices in A, evaluated at extended a*_A with complete held replica read collar. C_f is onsite, so restrict M then multiply by C_f^-1 on A. These matrices still have original compact accretivity/finite-range weighted inverse bound or Hessian spectral bound, by compression, with same constants. Define b,F at this local a*_A; each is a function only of finite actual V pad.

For completeness, compare inverse kernels as follows. At fixed full a*, block inverse equation gives
    P_A M^-1 P_A − M_AA^-1 = −M_AA^-1 M_A,A^c (M^-1)_A^c,A,
where cross term finite-range and row support in boundary strip. Weighted inverse row and bounded matrix entries give exponentially small contribution for row deep in A. Comparing the principal M_AA at global a* to local a*_A by resolvent, its difference entry is finite range with row size ≤C s exp(-alpha dist(row,A^c)), using (5) and actual full local derivative reads (boundary rows use bound Cs). Weighted convolution then gives O(s exp(-alpha' R)) for inverse entries at deep rows, with any smaller alpha'. The identical argument applies to K_* and local K_A evaluated at a*_A, using actual local third derivative coefficient bounds and the spectral inverse bounds. Boundary contribution O(exp(-alpha' R)) independent of s; no uniform small derivative of rough selectors assumed.

The local F difference ≤C sqrt(beta) s exp(-alpha' R), b difference Cs exp(-alpha' R), complete local supports. Inserting these estimates in finite sums (6) proves, for actual finite-read C^ref_A,

    ||C^ref_xz(V)−C^ref_A,xz(V)|| ≤ C (1+beta s²) exp(-alpha' R).  (7)

The finite sums over b's coordinate supports at x,z have fixed cardinal, and mean bound √beta s. This proves genuine collar approximation, beyond mere endpoint locality. Each approximant depends on finite A^pad coarse V reads and can be telescoped by radius for exponential-in-radius locality among globally good V (no extension across hard selector boundary or derivative approximation asserted); it is NOT a sparse connected native-cover bound since those supports are growing-volume balls. No assertion that (7) gives complete chart atom alphabet.

## 4. Actual full conditional mean-centered approximation on a moving weak-curved family

Now specialize to bare FIRST positive Wilson conditional law and compatible moderately growing periods as in flat_ward_fluctuation_reference. Let beta in actual Intake band, r=beta^-2/5 and moving target s=s(beta) satisfying

    N log beta=o(beta^(1/5)),     beta N s²=o(beta^(1/5)).          (8)

Actual first-stage all-good target V (zero native coarse flags) has s≤temp(x) in its actual chord threshold, temp(x)=beta^-1/2+o(1) in band. For explicit N=O(log^8 beta) compatible coarse period ≍large fixed B, (8) holds. More generally require actual displayed conditions; no claim all authorized calendars realize such sizes. Then R_s=O(s)≪r. Good V may have arbitrary global coarse holonomies, no global gauge near I.

Full same-V exit (clean_conditional_exit (4)) applied to A whole lattice, s_o=s and no held residual exterior, trial epsilon=beta^-1/2, gives for small t with actual witness inequality s≤c t,

    nu_V(some residual chord>t)
      ≤ exp[-beta c_*t²+beta K N(s+beta^-1/2)²
                 +C_f N + 4L⁴N(log(12pi)+(3/2)log beta)].

The only held-only issue is absent: all a variables active, while local coarse target comparison used in trial is actual lex pure-gauge alignment on read patches. Use t=r/4 so outside product mean-centered ball Omega*={max_e||a_e−a*_e||≤r} forces some residual chord>t for sufficiently late beta, and s≪r. By (8), positive trial/entropy terms=o(beta r²); thus

    nu_V((Omega*)^c) ≤ exp(-c beta^(1/5)).                         (9)

This is full normalized original law at fixed V, not a posterior restricted to clean before comparison. The actual H energy can be extensive nonzero; no zero-energy assertion. Global concentration merely places full posterior near chosen actual lift (enough to contain mean chart).

Inside Omega*, actual H_V clean analytic, tag sum exactly one and original positive Haar/Pf/noise density retained. With u=a−a*, Y=sqrt(beta)u, stationary critical equation gives

    H_V(a)=H_V(a*) + (1/2)u^T K_*u + O(Nr³).

Remainder from fixed complete local scalar terms with uniformly bounded third derivatives; no global gauge alignment or arbitrary-dimensional smoothness assumption. Subtract H_V(a*) only as actual constant in conditional ratio. Actual log f_m(a)−log f_m(a*) ≤C N r in absolute value via compact per-link Pf derivative and local Lipschitz exponential comparison; Haar log Jacobian difference analogous O(Nr) on fixed clean coordinate neighborhood (smooth positive J(a_e), actual product). Retain all factors. Relative to truncated Gaussian G*=N(0,K_*^-1) on D_beta={max_e||Y_e||≤beta^1/10}, normalized true law conditional Omega* has density ratio exp(±2epsilon_N),

    epsilon_N=C N (beta r³+r) = O(N beta^-1/5).

Gaussian coordinate variances≤1/kappa, dimension ≤12L⁴N, so G*(D_beta^c)≤2(12L⁴N)exp(-kappa beta^1/5/6). Uniform local moments from fixed linear tensors b and covariance gap. All deterministic scaling Jacobians/Pf( a* )/H(a*)/pin normalization factors cancel only in normalized comparison, not modifying original full law.

At actual fixed physical g=2/sqrt(beta), source row F_x(a)=B_x(a,V)/g. On Omega*, Taylor around a* yields

    ||F_x(a)−F_x^ref(Y)|| ≤ C sqrt(beta) r² = C beta^-3/10,
    ||F_x(a)||, ||F_x^ref(Y)|| ≤ C sqrt(beta)(s+r) ≤ C beta^1/10.

The same weighted resolvent bound as flat: ||S(a)−S_*|| weighted row/column ≤C r, since M finite-range bounded first derivatives in compact actual link paths and intrinsic a displacements≤r; no changing V along this comparison. Each x,z block carries exp(-alpha d). Hence actual contact error vs linearized row product on Omega* ≤C beta^-1/5 exp(-alpha d), even with mean F_* because s≪r. The reference integrand in (6) has full Gaussian L1 and L2 bounds ≤C(1+beta s²) exp(-alpha d), using local Gaussian moments plus true mean, and cross terms paid in absolute norm; no independence assumption between x,z. Its density ratio error ≤C(1+beta s²)(exp(2epsilon_N)−1) exp(-alpha d). Remove Gaussian tail by Cauchy-Schwarz; remove true tail using actual all-compact F bound O(sqrt(beta)), weighted actual bare inverse S, so tail cost ≤C beta nu_V((Omega*)^c) exp(-alpha d), actual physical 1/g retained. Therefore

    || E_nuV [F_x(a) S(a) F_z(a)^T] − C^ref_xz(V) ||
       ≤ C (1+N)(1+beta s²) beta^-1/5 exp(-alpha d(x,z)).        (10)

In the explicit actual all-good moderately growing family, N polylog and beta s²=beta^o(1), right tends to zero uniformly across eligible V and endpoint pair after rooted weighted endpoint sum at exponent <alpha. If using broader (8), product (1+N)(1+beta s²) beta^-1/5→0 also follows its two conditions. At zero retained/other sources degree-two normalized source log equals actual contact coefficient (no odd term); retain non-small (6) instead of evaluating at U#. Physical radii unchanged. No target beta^-11/10 rate (much stronger), native support norm, source contact derivative of full conditional remainder, ordinary rough sector, higher degrees or effective interaction claim. Exact source log normalization remains original same-V law.

## 5. Verification

Lean 4.36.0 + Mathlib v4.36.0 isolated project: from lean-tools/audit PATH=../lean-4.36.0-linux/bin:$PATH lake env lean ../../cliff40-09/MovingWardReference.lean exit 0. Five declarations ball_selfmap, moving_exit, split_decay, three_terminal_decay, centered_product each only propext, Classical.choice, Quot.sound, no sorryAx (minor unused-premise linter). python3 -I -B cliff40-09/verify_moving_ward_reference.py exit 0: 39 exact contraction reserve cases, 2130 exact finite compressed critical-point and collar fixtures, 8755 finite three-terminal metric reserve cases, centered mean and power checks. These are finite algebra, not physical simulation. Independent astra_referee reviewed §§1–4 PASS in the stated scope, including local comparator held fixed at base, uniform contraction and actual finite read/compression, derivative star metric (endpoint), mean covariance and physical g scaling, true same-V global normalization/tails and error. AI review, not human refereeing. Actual source-pinned local analytic branch, coercive Hessian, exact quotient, tail and moving Gaussian comparison are written proofs, not entire October Lean formalization. The first analytic reference germ and finite collar approximations in §§2–3 do not rely on moderately growing N; only (9)–(10) use that explicit volume family.
