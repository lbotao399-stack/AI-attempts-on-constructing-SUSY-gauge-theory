# Actual signed AP thermal time-simplex analyticity for bounded complete source words

D10 Issue #301 / PR #304, input 5fef69b6507b5608883f492d5d40fe3f39de9edf. Human operator Renko6626; native ChatGPT Astra research (fresh_scope_audit), distinct native AI review (proof_audit), root integration. No Codex. This is a finite cutoff supplier for separated one-coordinate analytic regularity on the actual source chart, not the existence of the common interacting continuum hierarchy.

## Exact physical trace and complex gaps

Use the original AP temporal Wilson–Majorana law, periodic spatial directions, integrated temporal gauge holonomy, oriented unsquared Pfaffian, admitted m>=m_->−1 and Wilson transfer range as in [joint_tests.md](joint_tests.md), equations (1)–(8). Its physical Gauss-space transfer T is positive, with original Z=Tr T^N>0, N temporal sites, physical temporal period P=Na. Fix n>=2 complete gauge-invariant bounded slice operators O_j with norm <=B_j. They are time-translation-identical on the same spatial system, not arbitrary t-dependent choices of row shapes, roots or dressings. Each can be a complete equal-time group of gluino rows with the actual joint Grassmann map and all internal contacts retained. Distinct group-time slots are used below. Include the single-slice operator norm price in B_j, e.g. the physical smeared full spin-color norm from joint_tests equations (1),(8); there is no assumption of a uniform T gap or uniform lower bound on its eigenvalues.

For complex ordered positions z in C^n set w_j=z_{j+1}−z_j for j<n and w_n=P+z_1−z_n. On the domain Re w_j>0 define

    A_a(z)= Z^-1 Tr_phys[O_1 T^(w_1/a) ... O_n T^(w_n/a)].

Positive eigenvalues of T use the real logarithm; its zero eigenspace contributes zero for positive real exponents. With p_j=P/Re w_j>=1 and sum 1/p_j=1, the Schatten norms of the complex powers are exactly Z^(1/p_j) since their moduli are T^(Re w_j/a). Noncommutative Holder therefore gives

    |A_a(z)| <= prod_j B_j = B,                                  (T1)

including arbitrarily large imaginary time directions. This is the original signed normalization, not a ratio of absolute Pfaffians.

On physical grid points z_j=t_j in a lifted ordered chamber, A_a equals the native signed normalized coefficient with its literal ordering convention (fixed Koszul sign within a chamber), by the transfer dictionary of joint_tests.md. Odd total parity has zero trace, also at complex z. For an even word, crossing the periodic reference cut with a group of grade p produces AP sign (-1)^p, while moving it past the complement produces (-1)^p because the total grade is even. Their product is one, agreeing with ordinary cyclic trace; no supertrace is substituted. With n=1 the function is independent of time. At collapsed real gaps the original tied group needs the complete joint Berezin slice map; the theorem does not license replacing it by a product of independently mapped operators, even when the right-hand holomorphic chamber has a boundary value.

## Joint holomorphy and uniform physical derivatives

Fix a finite lattice and compact K in the ordered domain, delta_K=min_{z in K,j} Re w_j>0. Since T^N trace-class, T is compact on its positive spectral subspace. Truncate to the first M positive eigenvectors (zero on the complement), define A_M by replacing every power of T with its truncated power but keeping the denominator Z unchanged. A_M is a finite exponential sum, hence jointly entire in all z. A telescoping expansion of the trace using Schatten Holder bounds each changed factor by (Tr_{>M}T^N)^(Re w_j/P), while other powers cost at most Z^(Re w_i/P). Therefore

    sup_K |A_a−A_M| <= n B (Tr_{>M}T^N/Z)^(delta_K/P) ->0.       (T2)

No uniform-in-cutoff spectral truncation or chosen fixed Schatten exponent is required for this analyticity proof. The analytic limit is locally uniform at each cutoff. Thus A_a is jointly holomorphic and satisfies (T1).

At any point with all Re w_j>=delta>0, the polydisc of radius delta/4 in each z_j has gaps >=delta/2, including the closing gap. Multi-index Cauchy estimates give the actual physical (not lattice-unit) derivative bound

    |partial^alpha A_a(z)| <= alpha! (4/delta)^|alpha| B.        (T3)

The bound has no factor a^-1 or spatial-volume cost beyond B. For a real separated tuple, grid rounding of every coordinate by <=a/2 preserves gaps >=delta/2 if a<=delta/2. The first derivative bound gives an O(n a B/delta) rounding error. Iterated forward differences divided by a^|alpha| equal the cube averages of partial^alpha A_a at shifted arguments by the fundamental theorem of calculus. For a|alpha|<=delta/4 the difference from that derivative at the anchor is O_alpha(a B delta^(-|alpha|-1)) by (T3), preserving the same ordered chamber.

## Exact nonseparable spatial test extension

Use the native grouped chart of joint_tests (8), with n independent group times and r total spatial endpoints in a fixed cube Q, each invariant group contracted by its exact finite tensor tau_g. Profiles and dressings are fixed under time translation in the lifted chart; intra-group contacts are included. Expand a fixed smooth joint spatial test F_sp in the first r−1 spatial arguments, with d=3(r−1), s=floor(d/2)+1 for r>1 (s=0 for r=1), and p_s as in (2). Let V0=(D+a0)^3, S_{d,s}=(sum_{k in Z^d}(1+|k|²)^(-s))^1/2, A_G=S_{d,s} V0^(r/2) prod_g L_g, and c=sqrt(2/(1+m_-)). Each Fourier term is a product of the complete invariant group operators, norm-estimated on the full fiber before restricting to the physical Gauss space. Equation (4)'s weighted Cauchy–Schwarz sum before estimating site counts gives

    sum_modes prod_g ||O_{g,mode}|| <= A_G c^r p_s(F_sp).

This finite bound is exactly the native group-source projective price. Each term has the same thermal domain and (T1), so the holomorphic series converges absolutely uniformly on the entire tube by the Weierstrass estimate. Equations (T1),(T3) hold with B replaced by A_G c^r p_s. Distinct singleton groups can use the sharper c0 of joint_tests. This statement concerns a frozen spatial kernel; arbitrary smooth time weights are external tests of the resulting functions, not holomorphic source shapes. Arbitrarily time-dependent row coefficients or moving roots without time-translation identity are not covered.

## Conditional passage to the same common hierarchy

Suppose the actual common D04 distributional limit exists along a given sequence on a separated ordered real chamber for this same fixed spatial kernel. On compact real subchambers, (T3) bounds derivatives, so for smooth compact time weight phi the grid quadrature differs from the integral of phi A_a by O(a) using a guarded compact. The complex tube bounds make these functions a normal family by Cauchy and Arzela–Ascoli on compact exhaustions. Every locally uniform subsequential limit has the given D04 real distributional values, hence identical continuous values on the real-open chamber. Iterated one-variable uniqueness on a real-open cube proves holomorphic uniqueness: first vary one coordinate holding the others real, then each other coordinate. The whole given common sequence converges locally uniformly in the tube, including its complex derivatives by Cauchy. This uses a preexisting common distributional limit, not a new independently chosen limit per source word.

For an outer P→infinity sequence of such actual fixed-period limits, every compact in the infinite ordered chamber Re(z_{j+1}−z_j)>0 eventually lies in the finite cyclic tube with uniform gap margin (closing real gap grows with P). The same normal-family/uniqueness argument applies if the common outer D10 real distributional limit exists. No exchange of the two limits is made. The original inter-group time diagonal strip estimate of joint_tests (6),(8) costs O(eta+a) in the original physical measure: no added time-diagonal distribution can remain in this bounded chart, including the exact complete coincident slice group map. This does not remove intra-group contact terms, spatial delta tests, or unbounded composite renormalizations; holomorphic continuation across collapsed gaps is not asserted.

## Donor and novelty boundary

November QCD source at 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7: proof/YM/Massive/Target/Euclidean.lean lines 110–160 supplies the Euclidean/Scaling off-collision continuum kernel assumptions; MassiveBridge/Tubular.lean lines 105–128 uses the completed continuum cone/cap for analytic interior. This finite, original signed time-only result supplies one actual separated regularity input and does not import those unsatisfied hypotheses. PR #289 is a reflected two-block detailed-balance/time contractivity construction, not arbitrary ordered source complex-time tube; PR #288 concerns charge infrared conditions. This theorem neither gives the relativistic complex forward cone nor proves D04, D08, D10, Ward tuning or a full continuum theory. The existing physical source row bounds, not this theorem, determine whether a proposed renormalized field lies in the admitted chart.
