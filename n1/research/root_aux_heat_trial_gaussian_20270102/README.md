# Trial-dependent auxiliary Maxwell metric: actual curvature completion and used Gaussian contour

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), PR [1639](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639), Step 05 / U05 and the paired fitted-history input. Human operator Li Botao; OpenAI Dot, 2 January 2027. Target head `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`; scientific input `efa38049a1b4191cabece8660b2b4a24063448e4`. Companion to the literal heat scalar's retained Maxwell/cubic source. Conditional linear Gaussian contour transfer, not an all-depth interacting fit or a score change.

## 1. The actual heat metric in full two-form slots

The preceding local scalar construction retains each quadratic Q_n in the sums Z_e of actual transported plaquette logarithms. At identity, Z_e's derivative is a sum, with orientation signs, of the actual linear plaquette curls along the finite rooted straightening list. Consequently its true quadratic Hessian is of the form

    K_{u,n}(p) = d1(p)^* H_{u,n}(p) d1(p),

where d1 is the midpoint-link lattice curl. H_{u,n} is a genuine two-form slot array, not an inferred inversion from K and not a different physical coupling. It consists of the exact finite root-frame Q_n coefficients distributed over the retained lifted plaquette-pair occurrences. At identity the color transport is identity; the same physical transported logarithms are used away from identity. All linear phases and two-form anchor offsets are retained.

The complete weighted coefficient majorant of H_{u,n} is bounded by C u polynomial(n)(q1/r)^n with a smaller exponential radius. Indeed an individual Q_n coefficient is at most C u (n+1)^2(q1/r)^n (take unit coordinate directions in the previous sup-norm second derivative bound). There are O((n+1)^4) read links, so at most O((n+1)^8) pairs; each pair distributes through two lists of O((n+1)^2) plaquettes. Sum over possible shell roots at distance O(n+1) from a given output anchor (at most O((n+1)^4)). All fixed path/slot moments multiply only fixed polynomial powers. The exponential shell decrease pays these costs, and reserving a fixed smaller exponential radius pays the displacement O(n+1). Thus the full H_u=sum_n H_{u,n} is analytic with weighted coefficient bounds C_j u at every fixed derivative order, with no size factor.

Use the signed-coordinate symmetry average of the actual path dictionary, and the real symmetric transpose of its quadratic arrays. Reflections, permutations and paths reverse the actual oriented two-form slots. At p=0, coordinate sign flips kill every off-diagonal two-form entry: distinct planar slots have distinct sign characters under the full signed permutation group. Permutations make all diagonal entries equal. Color invariance gives the invariant adjoint metric. Hence H_u(0)=d_u I on full two-form slots, with the same d_u as the Maxwell coefficient derived directly in link momentum. Inversion acts trivially on two-forms and reverses p; the even analytic difference obeys

    H_u(p)-d_u I=O(u |p|²).

This identifies exactly the full-slot initial metric source required by the [actual altered Maxwell full-slot and quadratic-completion donor](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/efa38049a1b4191cabece8660b2b4a24063448e4/n1/research/post100_actual_physical_source89_20261230/B1/U03-actual-altered-flat-curvature-metric-native-covariant-completion-and-jet-matching-dec30.md). The finite AP torus still has the exponentially small genuine winding difference; it remains a separate retained tail, not an exact curl of the toron mode. Rough Q_n values are needed only for retained injective read shells; longer tails are the actual ell_n shells.

Let H_h(p) be the already obtained retained hard-two full-slot gauge metric, normalized by its actual mid leading inverse coefficient beta, with H_h(0)=I and a positive uniform floor. The heat scalar enters with positive sign in the exponent, so the normalized initial metric after the Maxwell shift is

    H_new(z,p) = (z H_h(p)-H_u(p))/(z-d_u)
               = H_h(p)+(d_u H_h(p)-H_u(p))/(z-d_u).                 (1)

Here z is the actual trial mid coupling, not a bare fine coupling; the actual fine-to-mid hard-two response remains required. The numerator of the analytic correction is O(u|p|²) at small p, and O(u) on a fixed strip. For real b sufficiently greater than u, H_new is real symmetric, strictly positive on the full two-form array and H_new(0)=I. Uniform analytic strip, real metric comparison, and the O(|p|⁴) link correction follow. On a trial band |z-b|<=r_b<=b/4 with b>=4|d_u|, exact differentiation of (1) gives

    ||H_new(z)-H_new(b)||_weighted <= C (u/b)(|z-b|/b),               (2)

and the same bound times |p|² near zero. Therefore the common linear metric class has a uniform margin for actual large b and u=o(b). Together with the existing fixed initial hard-two source, these are the input estimates of the pole-free cumulative gauge quotient and full-slot altered stationary recurrence, preserving the p^4 remainder rather than identifying the whole free quadratic with a Wilson shift.

**Why freezing cannot be silently substituted for (1).** The existing complex-contour reentry proof in `post100_actual_physical_source89_20261230/B1/PR1639-actual-altered-full-metric-complex-coupling-held-contour-same-normalization-reentry-dec30.md` holds the real metric and affine mean fixed while varying its scalar multiplier. Here the metric genuinely depends on z. Treating its variation across the old radius r_b=b/(1+log b)^30 as a regular remainder would cost u t²(r_b/b). Dividing by W~S_b/b with t=S_b/sqrt(b), the cost is u S_b/(1+log b)^30, which does not generally tend to zero since S_b=exp((log log b)^2). Hence either a separately justified narrower trial band or an actual trial-dependent contour estimate is necessary.

## 2. Exact normalized complex Gaussian marginal, with moving metric

The following finite-dimensional bound changes only the Gaussian contour arithmetic. It is valid for every actual full-rank used-coordinate read A, even with unused dimension arbitrary. It does not differentiate any hard selector.

Let P0 be a real positive definite precision, C0=P0^-1, and m0 a real reference mean. On the held real affine chart consider a complex symmetric precision

    P_z = P0^(1/2)(I+E_z)P0^(1/2),   ||E_z||<=eta<=1/64,

and a complex mean m_z. Let C_z=P_z^-1. The full normalized Gaussian branch is chosen at the real reference, continued on the common small ball. In a finite-dimensional Gaussian integral analytic continuation from real positive forms proves exact normalization to one. The normalized marginal under the real full-row-rank map A has covariance A C_z A^T and mean A m_z, again by analytic continuation of the real positive Gaussian identity. This uses no extra ratio for unused dimensions; any repeated or overlapping reads must be represented by one actual independent joint coordinate roster (or a linear image of it), not multiplied as separate Gaussian densities.

For m=rank A put P_A=(A C0 A^T)^-1 and J=P_A^(1/2) A C0^(1/2), so JJ^T=I. In whitened marginal coordinates the covariance and mean displacement are

    D_z=J(I+E_z)^-1 J^T,
    h_z=P_A^(1/2) A(m_z-m0).

The Neumann bound gives ||D_z-I||<=eta/(1-eta), and ||D_z^-1-I||<=eta/(1-2eta)<=2eta. Every singular value of D_z is at least 1-eta/(1-eta); hence the determinant normalization costs at most exp(C eta m). On real whitened y=P_A^(1/2)(x-A m0), the exact marginal exponent is -(y-h_z)^T D_z^-1(y-h_z)/2, **with transpose, not adjoint**. Expand it. Relative to -||y||²/2 the real part is at most

    eta ||y||² + 2 ||y|| ||h_z|| + C ||h_z||²
          <= 3 eta ||y||² + C eta^(-1)||h_z||²

by Young's inequality, with constants enlarged. The case eta=0 means use no metric perturbation and a separate bound on the mean shift; in the application eta>0 covers both. Absorb the quadratic term into the normalized wider real Gaussian of precision (1-6 eta)I, whose normalization change incurs another factor exp(C eta m). Thus, exactly on the joint used marginal,

    |pi_z^A(y)| <= exp(C eta m + C eta^(-1)||h_z||²)
                   pi^real_(1-6 eta)(y).                             (3)

The estimate holds with constants independent of full dimension, rank m, and the particular A. The mean norm here is the actual **used marginal** norm, not a whole-system mean cost. Gaussian normalization and determinant powers are charged once per independent used roster. All actual real integration variables remain real; one need not complexify a mask or move its boundary. The broader real Gaussian must still satisfy the actual real owner margin of the used component.

For completeness, in a conditional affine Gaussian (S_z(a;v)=a^T P_z a/2-a^T b_z(v)+c_z(v)), the stationary mean is (m_z=P_z^{-1}b_z). Its exact displacement formula in the common held chart is

    m_z-m0 = P_z^-1 [(b_z-b0)-(P_z-P0)m0].                            (4)

On a fixed finite-ratio actual physical quotient chart where the real P0 has the supplied weighted inverse/precision bounds, a small analytic coefficient perturbation in the joint normalized quadratic gives the same weighted bound for (4) by its resolvent identity. This last rowwise conclusion requires those actual chart bounds and the common physical linearized coarse input; it is not inferred from a full-space operator-norm bound alone.

## 3. Actual scale prices needed by the paired fit

A common overall coupling multiplier z of the real normalized gauge/noise quadratic causes a relative precision perturbation of order eta_s=|z-b|/b. It cancels from the stationary affine mean when the whole quadratic carries that same scalar; it does not cancel the genuine H_new(z) dependence. Equation (2) gives a smaller trial-metric variation eta_m=O((u/b) eta_s). If the actual rowwise stationary chart provides the corresponding **used** whitened displacement estimate

    ||h_z|| <= C sqrt(m) eta_m S_b,

on the weak cutoff t=S_b/sqrt(b) (including its fixed geometric and window constants), then (3), with eta=C eta_s, has per-used-coordinate price

    C [eta_s + eta_m² S_b²/eta_s]
       <= C [eta_s + eta_s (u S_b/b)²].                              (5)

This tends to zero uniformly on the prescribed trial band for u=O((log b)²), because u S_b/b->0. On the band radius b/(1+log b)^30 it is O((1+log b)^(-30)); any stricter required component allowance must be checked with its actual geometric constants and delay. The first hard-two gauge pushdown has no mean shift from L_u at fixed V, since it is a spectator there. At the subsequent retained mid step the mean drift (4) must be supplied from the **modified** actual affine rows. For uniform pre-ratio and all-depth uses, the direct cumulative altered metric and its weighted inverse bounds must be applied to the analytic z-family, with actual source/geometry supports and the same physical row selectors.

In particular, (5) is not a statement about the physical mean merely because (1) holds. One still needs (i) the exact changed real component/owner law and rough rows, (ii) the actual local mean estimate including the old retained and new marked rows, (iii) uniform complex trial analyticity for the absolute generated sums, and (iv) one common fitted trajectory with terminal coupling and wave/mass choices, selected positive vacuum scalar and all normalized marked fields. The explicit used-marginal estimate (3) supplies the missing contour price once the true rowwise displacement is available. It does not replace the real component proof or show the unconditional `Compared` conclusion. No physical mass gap, no new score.

`verify.py` checks the whitened marginal formula and bound on deterministic complex symmetric finite Gaussian fixtures with arbitrary full-row-rank used maps.
