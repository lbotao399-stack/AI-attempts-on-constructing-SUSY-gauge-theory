# Actual clean Poisson cumulant hierarchy: all-order factorial amplitudes, diameter decay, and three-point tree decay

Independent Astra research #143/PR #208. Source pins and actual original good-domain conditional exactly as in `clean_box_harmonic_transport.md` and `clean_block_wasserstein.md`: October @3456e5e75cf8d4cd558955a5c7638fba2d68f464, W5 @a901387556ac578738baa8c5e0c5360bcc865656, original compact SU2 Wilson/noise, full Pf body, actual positive tag law, exact rooted-H quotient. Work at fixed V on a genuinely clean product log box in active domain A, with held external scalar-read collar and local target satisfying previous analytic/coercivity receipts. Far exterior arbitrary. This may be the good complement in the static held-union construction, but NO restoration to the untruncated all-V law is assumed here. Actual source radii unchanged; finite local source derivative norms paid explicitly.

**Result.** Exact recursive cumulant identity using a single scalar Neumann Poisson solve at each merge yields volume-uniform all-order factorial amplitude and uniform-rate diameter decay of actual clean-domain cumulants, using only C² norms of ORIGINAL source functions. A three-mark tree decay follows from H² Hessian symmetry and weighted energy, stronger than largest-MST-edge decay. The uniform diameter result supplies a complex zero-free disk at finite total derivative price, not a global per-site analytic polydisc. Full uniform tree decay and all-order spatial rooted sum still require a true two-index tensor localization or different forest method. A precise hard-boundary obstruction to naive higher derivative commutation is given below; it is not a counterexample to all-order mixing itself.

## 1. Weighted H² Poisson estimates on the actual hard good cube

Let μ_g be the exact positive normalized clean conditional on its product rectangle Ω; write ρ=e^(−𝓥)/Z, with original scalar βH, full Pf log and Haar Jacobian included. The prior clean_box theorem proves H=Hess𝓥≥βκ_0/2, and choose κ>0 fixed so the component matrix weighted error reserve
    sup_i Σ_j |H_ij|(e^(κ d(i,j))−1)≤βκ_0/4
holds uniformly on Ω (and β≥1 large). Indices are actual three log-coordinate components anchored at coarse sites, d is anchor max-distance. The symmetric row/column bound includes the all-compact Pf derivative and local analytic scalar contributions. All constants fixed actual geometry, independent volume, even if A disconnected.

For any A∈H¹(μ_g), not necessarily a bounded smooth local function, solve the actual weak mean-zero Neumann Poisson equation Lu_A=A−E A. Existence in H¹ for A∈L² by finite rectangle Poincare as before. The even-reflection/divergence difference-quotient proof in clean_box §4 requires only A∈L² to obtain u_A∈H²; since A∈H¹ its weak derivative exists and one may differentiate reflected divergence. Use arbitrary component H¹ tests with zero trace on their own normal faces; product with reflected V_i is H¹ by same zero-trace cancellation. Thus prior vector weak equation (L+H)∇u_A=∇A and weighted energy remain valid for Sobolev A. Complex coefficients solved linearly, use Hermitian energy (or real/imag), finite exterior coefficient algebra handled via coefficientwise ℓ¹ triangle. No higher derivatives of u_A are being presumed.

For positive constant component weights w_i with ratios w_i/w_j≤e^(κd(i,j)) including reverse, write
    ||w∇A||₂²=Σ_i w_i² E|∂i A|².
Weighted weak gradient identity yields both
    ||w ∇u_A||₂ ≤ C_v β^-1 ||w∇A||₂,
    (Σ_(j,k) w_j² E|∂k∂j u_A|²)^1/2 ≤ C_h β^-1/2 ||w∇A||₂,       (1)
with C_v=4/κ_0 and C_h=2/√κ_0 (or harmless common factors for scalar real/imag). In fact weighted energy gives gradient derivative term nonnegative and βκ_0/4 times weighted first derivative square≤||w∇u_A||₂||w∇A||₂; use first estimate for second. Crucially u_A∈H² implies mixed partials symmetric in L², so EXACTLY the same second bound holds with weight on k rather than j (no extra derivative equation or hard boundary). This is the key uniform weighted propagation.

For a smooth original bounded mark B, let
    D_1(B)=sup_a ||∇B(a)||_Euclidean,
    D_2^κ(B)=max{ sup_i Σ_j e^(κd(i,j)) sup_a |∂ij B(a)|,
                   sup_j Σ_i e^(κd(i,j)) sup_a |∂ij B(a)| },
    P(B)=D_1(B)+D_2^κ(B).
All finite complete actual source-read derivatives at fixed actual support, no source endpoint-only support claim. For local source word smooth on actual compact chart these are finite; actual score marks analytic when their complete read support meets good G (with held collar receipt). Source coefficients possibly complex, define P as sum of such coefficient costs to dominate products. If source has no active coordinate dependence its gradient vanishes and cumulants with it vanish. H/seed auxiliary variables: clean scalar density independent of relevant original tags and H; for H-trivial local source payoffs one works directly on residuals, otherwise average joint required local source products as appropriate. Do NOT factorize overlapping H-projected atoms; this theorem applies to actual functions on the residual good domain, or functions obtained from whole joint averages when that reduction is lawful. No general separate projection of full charged source atoms inferred.

## 2. Exact recursive cumulant identity and H¹ closure

Let original root A∈H¹(μ_g), and original other marks B_j bounded C² on closed Ω, j=2,...,m. Define exactly
    Γ(A,B)=∇u_A·∇B.
Since u_A∈H² and ∇B bounded with bounded derivatives, this belongs to H¹, with weak product rule ∇Γ=Hess u_A ∇B+Hess B ∇u_A. It need not be bounded or strictly local; subsequent Poisson root will be Γ as a Sobolev function, other marks ALWAYS original C² B_j. In particular we never need C² of Γ or derivatives of a product of two composites.

Use small auxiliary commuting complex variables z_j, W=Σ z_j B_j. Finite total source tilt has bounded exponential near origin; actual Z(z)=E exp W is entire and nonzero in a neighborhood of 0; normalized E_z defined there. For Sobolev A, weak Neumann equation tested against e^W (bounded smooth on the cube, no need Neumann condition on test) yields exact
    E_z A−E A=Σ_j z_j E_z Γ(A,B_j).
All derivatives in z near 0 dominated by L¹ A,Γ and bounded B_j products. Differentiate once in each z_2,...,z_m at 0. By the standard finite cumulant/log generating identity (or formal squarefree extraction), for m≥2,
    κ(A,B_2,...,B_m)=Σ_(j=2)^m κ(Γ(A,B_j),(B_i)_(i≠j)),               (2)
where one-argument cumulant means expectation. In particular the final pair is simply the original Poisson covariance identity E Γ; no complex Gibbs kernel or complex integration by parts boundary assertion used. For even Grassmann coefficient payoffs the same finite identity holds coefficientwise in the commutative even algebra, by linearity, finite formal extraction and product ℓ¹.

From (1) and mixed Hessian symmetry,
    ||w Hess u_A ∇B||₂≤ D_1(B) (Σ_(k,j) w_k² E|∂kj u_A|²)^1/2
                       ≤ C_h β^-1/2 D_1(B)||w∇A||₂.
For the Hess B term, apply the pointwise Schur bound to w_i B_ij /w_j: row AND column absolute sums≤D_2^κ(B) using the allowed ratios. Thus
    ||w Hess B ∇u_A||₂≤D_2^κ(B)||w∇u_A||₂
                      ≤ C_v β^-1 D_2^κ(B)||w∇A||₂.
Combining for β≥1 gives the uniform weighted H¹ seminorm recursion
    ||w∇Γ(A,B)||₂ ≤ C_Γ β^-1/2 P(B) ||w∇A||₂.                      (3)
No loss of weight exponent, even for arbitrarily many subsequent merges; w is any one fixed admissible weight. The variance of root A itself and constants irrelevant for κ_m with m≥2. Existence Γ∈L² follows from ||∇u_A||₂ and bounded ∇B, as needed for next solve. All estimates survive coefficientwise ℓ¹ via triangle; actual products are even and norm submultiplicative.

If B has derivative support in deterministic site set S_B and w_i=e^(κ dist(i,S_0)), then d=dist(S_B,S_0) gives a stronger UNWEIGHTED extraction:
    ||∇Γ(A,B)||₂ ≤ C_Γ β^-1/2 P(B) e^(−κd)||w∇A||₂.               (4)
Indeed in the first Hess u term only column j∈S_B enters; (1) with weight on j directly pays e^-κd even while summing every k. Second Hess B term only j∈S_B and weighs ∇u_j, same. This is a simultaneous amplitude and spatial tail price in UNWEIGHTED norm. It does not assert (3) retains that extra distance factor. Final covariance also has
    |κ(A,B)|=|E∇u_A·∇B|≤C_v β^-1 D_1(B)e^(−κd)||w∇A||₂.          (5)
No support restriction on composite A in (3)–(5).

## 3. Uniform all-order factorial amplitude and diameter rate

Apply (2) recursively with one growing root, until final covariance (5). There are exactly (m−1)! ordered elimination terms (m−2 merges followed by final pair), every original mark B_j used once. At each merge use (3) with w=1 and at final use β^-1 covariance, obtaining
    |κ_m(F_1,...,F_m)| ≤ (m−1)! C^(m−1) β^(−m/2)
                          ||∇F_1||₂ ∏_(i=2)^m P(F_i).            (6)
This is genuine all-order (fixed β geometry constants independent m and volume, provided all original mark derivative invoices finite). Norm statement for even coefficient atoms by sum over coefficients. If all F_i admit P, root gradient ≤P(F_1). No all-degree assertion for physical source algebras with unbounded/unsummable derivative prices.

There is also exponential spatial **support-separation diameter** decay at uniform m-independent rate: here diameter means the maximum of the pairwise MINIMUM set distances dist(S_i,S_j), not the geometric diameter of the union of possibly large overlapping supports. Let F_1 have complete deterministic derivative support S_1, and choose any mark index j* with distance D=dist(S_1,S_j*). Fix once w_i=e^(κ dist(i,S_1)). Since root F_1 gradient supported there, initial weighted norm =||∇F_1||₂. For each ordered elimination term:
* Before mark j* is merged, apply (3) with this SAME w, preserving weighted norm at κ with no rate loss.
* If j* is merged (not last), use (4), extracting e^-κD once into the UNWEIGHTED root derivative norm. Thereafter apply (3) with w=1; the extracted amplitude factor never lost.
* If j* is last, preserve w through all other merges and use (5) to extract e^-κD at final covariance.
Every term pays the same factor. Thus
    |κ_m(F_1,...,F_m)| ≤ (m−1)! C^(m−1) β^(−m/2) e^(−κD)
                           ||∇F_1||₂ ∏_(i=2)^m P(F_i).            (7)
By cumulant symmetry choose a pair of marks attaining maximum separation of original supports as root and j*. This is all-order uniform-rate diameter decay, not the exponential of full connecting-tree length. In dimensions≥2/4 a dense cloud of many sites may have diameter much shorter than MST length. No actual full-law restoration through held skeleton inferred from clean (6),(7).

For one bounded C² local mark F repeated, its centered cumulant logarithm series converges absolutely on |z| C P(F) <√β, since (6) gives Taylor coefficients bounded by (C P(F)/√β)^m/m (adjust C). Its exponential agrees with the actual finite-volume entire centered mgf near 0, hence by holomorphic identity theorem throughout this disk. Consequently mgf has no zeros there and the actual centered log has an analytic continuation with those uniform coefficient bounds. For finite multiple marks, same absolute series works when Σ_j |z_j| C P(F_j)<√β by product bound and multinomial expansion. This is genuine complex zero-free at **finite total derivative price**, not a complex per-cell Hit polydisc for arbitrarily extensive source families. For an aggregate norm D_1 or Σ P over entire lattice, price can grow like √volume or volume; no global analytic perturbation asserted.

## 4. An actual clean three-point TREE improvement

For three original local C² marks define d_ij=dist(S_i,S_j), and let L_i=Σ_j sup|∂j F_i| and M_i=Σ_(j,k) sup|∂jk F_i| (actual finite components; source weights paid coefficientwise). Set w_j=e^(κ dist(j,S_1)) in (1), with root F_1. The two separately weighted Hessian estimates yield each mixed entry
    ||∂k∂j u_F1||₂ ≤ C_h β^-1/2 ||∇F_1||₂
                        e^(−(κ/2)[dist(j,S_1)+dist(k,S_1)]).      (8)
Indeed each entry has independently e^-κdist(j,S_1) and e^-κdist(k,S_1) by Hessian symmetry, hence their geometric mean. This includes repeated indices and uses only H² weak regularity, no higher commutation at hard wall.

By exact (2), κ_3=Cov(Γ(F1,F2),F3)+Cov(Γ(F1,F3),F2). For first term use actual entrywise harmonic covariance from clean_block, valid for Sobolev Γ by the same vector form/profile decomposition and L² derivative. Product rule derivative at k:
    ∂k Γ12=Σ_(j∈S2) [(∂k∂j u_1) ∂jF2+(∂j u_1)∂kjF2].
For the first summand insert (8) and covariance kernel β^-1 e^-κd(k,l), l∈S3. The k sum obeys
    Σ_k e^(−κd(k,l)) e^(−κ dist(k,S1)/2)
       ≤ C_geom e^(−κ dist(l,S1)/2)
by triangle and summable remaining e^-κd(k,l)/2 (fixed # components per cell, torus lifts). Choose ξ<κ/2 for any remaining reserve. Sum j,l with actual L_2,L_3 derivative envelopes: ≤C β^-3/2 ||∇F1||₂ L_2 L_3 e^-ξ(d_12+d_13). For second summand k,j∈S2, ||∂j u_1||₂≤C_v β^-1||∇F1||₂ e^-κ dist(j,S1); direct covariance kernel between S2 and S3 yields ≤C β^-2 ||∇F1||₂ M_2 L_3 e^-ξ(d_12+d_23). For Γ13 reverse roles. Thus
    |κ_3(F1,F2,F3)| ≤ C ||∇F1||₂ [
       β^-3/2 L_2 L_3 e^(−ξ(d_12+d_13))
       +β^-2(M_2 L_3 e^(−ξ(d_12+d_23))
                    +M_3 L_2 e^(−ξ(d_13+d_23)))].                (9)
These are true spanning tree distance factors (star or path); can use minimum spanning tree length T_3 because each displayed sum≥T_3. No diameter-rate/m loss here. This applies on actual truncated clean conditional with arbitrary good held collar (and arbitrary far held deep field), not to actual untruncated held-union law without further work. Derivative prices are actual local word derivatives, not a surrogate Gaussian source. Complex coefficients by ℓ¹ as earlier; if source projections overlap, use only lawful group/payoff reduction.

## 5. Exact limitation: missing full tensor-tree localization and hard-wall diagonal traces

The uniform weighted recursion (3) preserves one fixed exponent; distance extraction (4) switches to unweighted norm. To charge NEW edge at EVERY merger while retaining all previously paid spatial weights would need a genuinely two-index tensor estimate for Hess u_A, not just its separately weighted component and derivative energy. The geometric mean (8) allocates part of the exponential weight to each index; repeating this at every merge without a new tree norm shrinks the remaining weight and cannot justify a fixed all-order tree rate. More explicitly, weighted H² energy controls rows and columns separately. Those two controls alone allow an entry simultaneously at distance R in both indices to have size O(e^-κR), not O(e^-2κR). They do not force connecting-tree length. Even if root derivative price ℓ¹ in site index (rather than ℓ²), decomposing vector forcing by coordinate loses Hessian symmetry for the individually forced vector solutions; their gradient index need not be localized by component kernel alone. Hence summing ℓ¹ over both tensor indices or invoking factorial rooted all-order spatial Hit is unjustified from these estimates. For example, if one tries to sum arbitrary next mark labels with a rooted per-coordinate derivative price, the Hessian term requires summing both j,k while paying the current root weight and the marked j connection. One may split the available weight/interpolate and sum a remaining exponential reserve, but iterating at order m with reserves of order κ/m creates spatial sums of order m^4 per merge in four dimensions, not a uniform analytic constant. The fixed-root weighted Γ estimate does not supply this missing two-index sum. Diameter tails have combinatorially too many distant marks in large volumes (number within radius R grows polynomial in R per mark), so a diameter rate cannot silently be replaced by weighted tree summability at uniform analytic radius.

A naive approach differentiating the Neumann PDE to obtain a homogeneous higher-tensor boundary problem also fails. The actual scalar equation is L u=F−EF. For smooth solutions near the interior of a normal-coordinate i face (ignore corners; formal boundary derivative can be made in smooth subpatch), u_i=0, all tangential derivatives of u_i vanish there. Differentiate equation once in i and restrict to that face:
    −u_iii + V_i u_ii + Σ_(j≠i) V_ij u_j = ∂i F.
Thus the diagonal Hessian w_ii=u_ii in a second-tensor equation obeys the INHOMOGENEOUS normal trace relation
    ∂i w_ii = V_i w_ii + Σ_(j≠i) V_ij u_j − ∂iF,
not homogeneous Neumann or Dirichlet. For distinct j,k, mixed derivatives u_jk have zero trace on j- and k-normal faces by tangential differentiation, but differentiated interior tensor operator couples them to diagonal entries via Hess V, so excluding repeated indices does not close. Integration by parts in the diagonal tensor equation introduces actual Robin/forcing boundary terms, not removed by the prior H¹ test cancellation. Prior ψ gradient weak argument legitimately used zero normal trace of u_i; no corresponding zero trace for u_ii is available. This is a structural issue of hard product cubes, not a claim the actual physical higher cumulants fail.

Simple exact one-dimensional check (illustrative analytic boundary control, NOT actual gauge model): on [-a,a] with V=x²/2 and F=x, solve L u=x, Neumann u'(±a)=0. Direct ODE gives u'(x)=1−exp((x²−a²)/2), u''(x)=−x exp((x²−a²)/2), u'''(±a)=−(1+a²)≠0. Thus u'' has neither zero value at both faces nor zero normal derivative, and the displayed boundary relation holds exactly. This rules out treating every higher tensor derivative as satisfying homogeneous Neumann at repeated index even for the simplest strict convex analytic potential. It does not rule out other methods (weighted Robin correction, cluster expansion, alternative Gaussian interpolation).

**Remaining.** Actual clean all-order factorial/diameter (6),(7) and 3-tree (9) are rigorous supplier pieces. Uniform all-order spatial tree bounds compatible with physical complete support/derivative prices, static held-skeleton restoration for higher orders, actual all-grade analytical radius and original fixed-V LocalOn/C15 remain open.

## 6. Finite formal checks and independent scope review

`CleanPoissonHierarchy.lean` Lean 4.36.0/Mathlib v4.36.0, compiled exit 0, six declarations hessian_energy, two_index_geomean, gamma_gradient, amplitude_preserved, factorial_price, star_convolution; printed only propext, Classical.choice, Quot.sound, no sorryAx. These formally check weighted H² energy arithmetic, separate-index geometric mean, product gradient price, retention of one spatial extraction, factorial Taylor coefficient and star convolution. Actual weak Neumann H² and source Sobolev recursion, exact finite tilt derivatives and complex identity theorem are source-pinned written analysis, not fully formalized by these scalar reductions.

`python3 -I -B verify_clean_poisson_hierarchy.py` exact finite PASS: 25 polynomial hard-interval Neumann cumulant recursions through grade 6 (algebra control on uniform interval, not actual gauge measure), 300 weighted symmetric Hessian/product matrix controls, 2 strict-convex explicit repeated normal-wall trace checks, 5,913 ordered-elimination far-factor retention controls. No numerical claim of actual higher-order SU2 mixing.

Independent referee PASS at stated true clean-truncated scope: fixed Sobolev root/composite recursion (original C² other marks only), weighted mixed symmetry and far extraction, local finite total complex analyticity, three-point star/path convolution and repeated-index hard wall limitation. Root requested explicit clarification that diameter is maximum pairwise support separation, not union diameter, and that fixed-root weighted norm does not give arbitrary source-label spatial summation; incorporated above. No all-degree tree, actual untruncated arbitrary fixed-V or C15 closure.
