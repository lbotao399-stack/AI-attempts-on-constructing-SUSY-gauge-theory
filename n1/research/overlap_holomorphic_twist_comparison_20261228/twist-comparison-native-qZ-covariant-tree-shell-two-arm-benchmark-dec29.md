# Direct native covariant-derivative bilinear shell: two signed ordinary weak tree arms

Research-only, actual target is the original reflected chosen charge on Z_v= x_v·p_v x_v from First, at field top 4→9/2. This calculates the ordinary first-order *complete covariant derivative* benchmark in the primary native frame. It does not yet prove the selected Common marked source equals it.

## 1. Sources and normalization

Primary original:
- Physical charges overlap_physical_charges_dec25.md, Lemma1(1)–(4), raw S_mu=gamma(F)gamma_mu X, gamma(F)=sum_{a<b}F_ab gamma_a gamma_b, κ'=κ=1/pi²; raw charge algebra coefficient c0=16 and normalized free current factor s_current=sqrt(a_Q)/4. This is the same phase-removed free current in Symmetry(17); a_Q denotes the actual normalized supersymmetry algebra coefficient, not an independent fit.
- Algebra overlap_supercharge_algebra_dec25.md blob5d6e73239bb2937d3225e85794f27910c7446791, t^nu_{alpha dot alpha}=(gamma_nu C^-1)_{alpha dot alpha}; ordinary point derivative p_{alpha dot alpha} is in this frame.
- Actual old separated coefficient overlap_cubic_coefficient_dec26.md blob5ef98bbbccf89d5a6b9372edb1aeba3d74eadfd1, Theorem1 and (1)–(5), response overlap_cubic_response_dec26.md blob3a71fd8ea02fc89c7c70db7bebec124a8efd65ac, and columns overlap_cubic_columns_dec26.md blob9bff64316881f4171cb42c547ecae0c6d7ffc640. Their uniform selected-history estimate is for w3 two-spin bilinear and w7/2 current component, NOT the derivative source below. Their ordinary constant-external-spin kernel will be used at the continuum Born level, not assumed transported with this new source.
- Fields overlap_fields_all_dimensions_dec25.md blob62a24320746e84e9a011578754baed6f9886bbbd §1(4),(5): literal centered covariant differences (transport along + and - one-link path), actual gauge invariant raw stencil and flags, full own-weight reading. Native real basis T_i=-i sigma_i/2, [T_i,T_k]=epsilon_{ikl}T_l. With log links measured in epsilon=beta_q^-1/2 units, covariant continuum derivative is D_mu X=partial_mu X+epsilon[A_mu,X]; g_can=2epsilon. No independent gauge or coupling choice. The target is the literal continuum ordinary field corresponding to this raw stencil, before any additional physical finite source counterterm.

Use gamma_j=[[0,-i sigma_j],[i sigma_j,0]], gamma_4=[[0,I],[I,0]], C^-1=diag(J,-J), J_12=1, upper undotted slots 0,1 and lower dotted slots 2,3, q_- row1, x=X_dot+ slot2. The derivative direction v=t_{+ dot+}=(-i,-1,0,0) and (gamma(v))_{1,2}=-2. The raw fields are
    Z=x^a D_v x^a,
    X_3=epsilon_{abc} x^a x^b x^c.
Order precisely current first, then the two spin slots of Z, no interchange of odd factors except for explicitly accounted color signs. Extract the ordinary coefficient on X_3 with its full alternating tensor, not a phase-less exponential monomial. The conversion of the odd external Word phase to ordinary centered products must be performed consistently in an actual marked read. The present calculation is in ordinary field convention.

## 2. The hard responding spin derivative

At first order in epsilon, the ordinary connected tree for F_{a b}(z) and a responding spin slot at the origin is the primary A_ab matrix
    A_ab(z) = (1/pi² r²)(gamma_a gamma_b - n_a slash(n) gamma_b + n_b slash(n) gamma_a),
a<b, r=|z|, n=z/r. Its sign follows from the primary ordinary directed leg -M_0^-1 M_1, color ad(T_i), curl orientation and gauge covariance 4/k², as in Coefficient (3),(4). For the derivative source Z at constant external spin jets, the only responding slot is the second (differentiated) slot. If the first spin slot responds, the derivative of the other constant external spin is zero. The response on the second slot has the minus sign of epsilon_{ikl} at fixed word order as in primary (2): the current spin color i precedes the unchanged first slot color l and the changed second color k. The source derivative in y of A(z-y) contributes -partial_v A. The two minus signs cancel, so the ordinary contribution to X_3 is
    + (partial_v A_ab(z))_{2,2}
times the current matrix (gamma_a gamma_b gamma_mu)_{1,2}. The target uses the unchanged dotted+ spin in the current and in the responding slot. There is no spin multiplicity factor three here: the ordered alternating color tensor is exactly X_3, including all its permutations.

Differentiating the full radial matrix gives
    pi² r³ partial_v A_ab =
      -2(v·n)gamma_a gamma_b
      -v_a slash(n)gamma_b - n_a slash(v)gamma_b
      +v_b slash(n)gamma_a + n_b slash(v)gamma_a
      +4(v·n)(n_a slash(n)gamma_b - n_b slash(n)gamma_a).
For a compact smooth radial f with f=1 in the inner ball and zero outside, current derivative profile is ∂_mu f. With normal direction n_mu, the sphere contraction of this expression with (gamma_a gamma_b gamma_mu)_{1,2}, summed over a<b,mu, has normalized S³ average **1**. This is computed exactly using E n_i n_j=delta_ij/4 and E n_i n_j n_k n_l=(delta_ij delta_kl+delta_ik delta_jl+delta_il delta_jk)/24. All odd moments vanish. The radial integral r³ dr r^-3 f'(r)=-1, times sphere area2pi² and pi^-2, gives **-2 epsilon s_current** multiplying X_3. The checker independently expands the Clifford matrices and all angular monomials.

## 3. The explicit derivative connection arm

Z at order epsilon also contains the literal connection term
    epsilon x^l epsilon_{ikl} A_v^i x^k.
Contract the F_ab from the current with this A_v. The color tensor in the original order current spin i, unchanged slot l, final k is epsilon_{ikl}=-epsilon_{ilk}; hence the explicit color sign is minus. The free gauge covariance from Physical charges (1) is delta_ab/(pi² r²), giving
    pi² r³ <F_ab(z) A_v(0)> = -2(n_a v_b - n_b v_a).
With the exact same current gamma matrix, its normalized S³ angular contraction before the color minus is **-3**. Radial flux is -2 times this mean, followed by the color minus, and yields **-6 epsilon s_current** multiplying X_3. In particular this term cannot be omitted or absorbed by saying that the derivative is a total derivative of the two-spin scalar; Z is an intrinsic derivative in the symmetric dotted spin.

The sum is
    q_-^{ordinary} Z -> -8 epsilon s_current X_3
                      = -4 s_current g_can X_3  at first weak order.
Both arms have homogeneous degree r^-3 and are invariant under the radial shell radius. This agrees independently with the free gauge curvature flux c2=-4 from Physical charges and its classical ordinary covariant extension q A=-4 s_current gamma X modulo gauge: v contraction is -2, the odd Leibniz minus when q crosses the initial x gives the same -8 epsilon s_current. The integral of the gauge potential current alone would yield -3 rather than -4 before restoring the hard spin arm; it is not legitimate to use that bare gauge-variant flux as the physical answer.

At ordinary order epsilon the minimal crossed graph inventory is exhaustive for this constant external triple: a cubic gauge-spin-spin vertex must lose the gauge line and exactly one spin pair. A same-root internal color contraction kills the antisymmetric color tadpole; a spin pair among same dotted chirality free slots is zero. A vertex responding on the current spin or the undifferentiated first Z spin leaves the derivative on a constant external slot, zero. The nonlinear curvature term at the current has two gauge legs, whose same-root Wick contraction vanishes by color antisymmetry and whose contraction with an extra source gauge term costs higher grade. The covariant derivative's explicit connection above is the remaining first-order local source term. This is the complete ordinary **minimal tree** at constant compatible external spin tests, not an assertion about arbitrary noncanonical local counterterms in the actual selected physical source.

## 4. LLC conversion and why this lower channel is useful

If the actual native moving charge coefficient on this same full Z line in the ordinary convention could be proved to tend to the computed expression, then zeta_native/g_can→−4 s_current. Under the previously pinned coherent free field conversion Fraw=rho_F f_LLC, Xraw=rho_X barlambda_LLC, c0=rho_X/2 for p c, Q_star=−4 s_current rho_X/rho_F, with rho_F=2 in the canonical leading units, the reduced coefficient is zeta_LLC=(c0/Q_star) zeta_native. It would therefore satisfy
    zeta_LLC/g_can -> 1,
the correct formal Q0=−g delta, Q0 Z=+g X. This computation is independent of the alternative high mixed-product JX quotient calibration. The absolute alpha/g² and this tree calibration would together give the expected ratio of the two weak scales, but the selected source proof of the tree expression remains separate.

## 5. Exact lower-source binding and an analytically simpler route

This target has only a weight7/2 current, weight4 intrinsic one-derivative two-spin field, and weight9/2 triple output, rather than the weight8 joined JX receiver. There is no new high field rank to assume: First already uses the same low free quotient and its one-dimensional reduced target. On the entire flat product of low current-type F-spin and same-handed two-spin derivative inputs, a pure triple-spin recipient is impossible (no free F-spin contraction; spin pair would leave an F-spin field). In the exact selected normalizations, the complete flat same-duality current kernel times the pure derivative source even has zero shell at this top. Thus varying bounded low source/phase amplitudes by o(1) does not by itself force an o(g) per-field convergence rate for a TYPED first-positive coefficient; the full flat mixed matrix and actual quotient still need the actual same-reference grade-first response, not a projection of individual bare diagrams.

Primary raw stencil admission of the one centered derivative is literal Fields(4)-(5). Its regular first variation consists exactly of the derivative of the true measured spin end plus the gauge endpoint connection, with all true projection/frame/transport derivatives retained. At constant external spin tests the original old regular response recursion (2) can be extended at the algebra level to this derivative source by applying the derivative to the responding leg, and adding the actual path's first derivative. The ordinary source does not require unknown higher external jet moments. Fine absolute difference estimates must nevertheless be established for the actual derivative column, not inferred by post-differentiating an undifferentiated fitted coefficient. The original old coefficient Riemann-sum arithmetic illustrates why this is favorable: its old δ scale weights δ^{1/2} δ^1, kernel δ² and two position sums δ^-8 gave δ^-9/2. A weight4 derivative source replaces δ^1 by δ^0 and the derivative/connection kernel δ² by δ³; the total remains δ^-9/2. The derivative symbol remainder of order0 would give distance^-4 instead of the old order−1 distance^-3, hence still an extra δ under fixed positive scaled separation. The old terminal three-slot normalization factors are unchanged. This is arithmetic under the genuinely differentiated symbol and source bounds; the primary old theorem did not prove them for weight4.

For Common rather than older fixed ratio, use the exact standard raw roster, complete graded C restart/Gram and derivative paths, actual canonical lattice gauge and spin vertices, and regular full first-weak matrix/typed separation already derived conditionally in the dedicated branch. What remains for this precise shell is the actual one-derivative column response (including its own local inverse/source normalization and all endpoint/frame/flag effects), its true separated integrated derivative symbol and complete same-Common proper receiver and scalar/profile restoration. The shared fixed-source rate must be relative to g_can; one cannot differentiate an o(1) theorem. The local one-label B=0 tune and exact low spin projected physical target allow testing the full triple coefficient with a fixed free separated detector instead of a high weight8 source matrix, and the separated shell coefficient Ward error from First (6) is negligible relative to g_can on the original logarithmic trajectory. The crossed regular source and nonregular complements must be paid with their literal original grouped data. No claim that the older fixed-ratio pair result itself supplies the new Common physical derivative source, and no off-cap projection or gauge-fixing change.

Thus this is a concrete signed ordinary lower benchmark and a precise low-source missing analytic gate. It is not yet an actual numerical physical zeta/g theorem, no arbitrary cochain map, Q2 or score.

Checker: check_twist_comparison_native_qZ_covariant_tree_shell_dec29.py, exact SymPy arithmetic, independently prints v, gamma(v), both sphere means, raw arm factors −2 and −6 and total −8, PASS.
