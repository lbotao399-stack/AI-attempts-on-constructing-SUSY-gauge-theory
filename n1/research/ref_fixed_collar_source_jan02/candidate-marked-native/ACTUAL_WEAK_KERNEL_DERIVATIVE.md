# The actual weak-frame branch is differentiable; normalized kernel score and its local covariance

Status mathematical source-level proof using the actual RG.Patch/Block definitions and finite analytic implicit function theorem. No native full replay, no global Ward derivative claim, no grade. This identifies a genuine smooth branch and its finite nonzero correction, not a substitution of a smoother kernel.

## Analytic actual frame minimizer on a strict weak patch

Fix the original finite Patch with n=|Points| and center c, actual SU(2) price p(g)=1-ReTr(g)/2. The frame score is exactly RG.Patch.score:

    Score(U,h)=n^-2 |Order|^-1 sum_(x,y,l) p(h_x Travel_U(x,y,l) h_y^(-1)),
    h_c=1.

All paths used by the source stay in the patch box (monotone axis route), and only finitely many positive internal links matter; inverse traversals are group inverse. Thus this is a real analytic function of finitely many SU(2) coordinates for the internal field and the n-1 independent frame entries. For U=1, every route is the identity and the order average drops out. Represent h_x as a unit quaternion, with real inner product on R^4. Then

    Score(1,h)=1-||n^-1 sum_x h_x||².

Its minimum zero is attained exactly when all unit quaternions agree (equality in the sum of squared pair distances), and the fixed center then forces every h_x=1. There is a unique global minimum on the actual compact frame fiber. In tangent coordinates h_x=exp(v_x) with v_c=0, use p(exp(tv_x)exp(-tv_y))=(t²/2)|v_x-v_y|²+O(t³), with the tangent norm normalized by fundamental SU(2) quaternion speed. The Hessian quadratic form is therefore exactly

    H(v,v)= n^-2 sum_(x,y) |v_x-v_y|²
           = (2/n) sum_(x!=c) |v_x|² - (2/n²)|sum_(x!=c)v_x|².

It is positive definite; at least the ordered pairs with c contribute (2/n²) sum |v_x|². On each of the three real tangent components, the matrix is 2/n I - 2/n² 11^T of size n-1, with eigenvalues 2/n² in the common direction and 2/n in its perpendicular complement. The actual frame has no remaining constant gauge zero mode because the center is fixed.

Apply the real analytic implicit function theorem to the finite stationarity equations for the independent h_x in a chart around this point. It gives a unique analytic critical frame h(U) for internal gauge fields in a neighborhood of 1, in a neighborhood of the all-one frame. This analytic solution is the actual global minimizer there, after possibly shrinking both neighborhoods: otherwise a sequence U→1 with a global minimizer outside the frame neighborhood would have a convergent subsequence in the compact normalized frame fiber, and continuity would give a different minimum of Score(1,·). Every global minimizer near the all-one frame is stationary and therefore must be the unique IFT solution. The native chosen selected(U) is one of these minimizers, hence exactly this analytic h(U). No uniqueness-to-smoothness shortcut: the invertible Hessian is necessary here.

For a genuinely weak original patch (not necessarily close to one before gauge transformation) use the fixed actual axial paths from the center to each vertex, with one fixed axis order l0. Define k_U(x)=Travel_U(c,x,l0) and k_U(c)=1. This is a real analytic group-valued map of the same internal links. The gauge transform U'=gauge(k_U,U) has each internal positive link equal to the concatenated center→x→y→center path transporter. The previous finite path swap comparison gives fundamental chord to 1 <=C_patch eps, with C_patch fixed for the actual box. Thus sufficiently small eps puts U' inside a compact smaller neighborhood where the above analytic minimizer is established.

Gauge covariance here is exact, not a choice of different minimizers: for any fixed patch gauge k, take

    U'=gauge(k,U),
    h'_x=k_c h_x k_x^(-1).

Then h'_c=1 and via(h',U',x,y,l)=k_c via(h,U,x,y,l) k_c^-1, by travel_gauge. Price is conjugation invariant, so the normalized frame score is preserved. The analytic unique minimizer transports back by h_x=k_c^-1 h'_x k_x. In particular with k_U(c)=1, selected(U)_x=h(U')_x k_U(x). This gives local analytic dependence in the ORIGINAL internal link coordinates, with the derivative of k_U included; there is no fixed-gauge derivative omission. On the compact set of weak patch fields whose gauge-fixed U' stay in the smaller IFT neighborhood, the first derivatives have a uniform finite bound. A physical fine link perturbation is a smooth restriction of these independent variables, even if periodic representatives or overlapping patches repeat one variable.

The original strict branch usesMin is satisfied for a sufficiently weak complete patch by the earlier actual path-residual estimates for every axis order and endpoints. Choose the weak threshold with strict margin; it remains true in an open neighborhood of that original patch. There the actual frame function equals selected(U) and frameMass is the uniform tag mass. Nothing is asserted across the usesMin surface or fallback eligibility interfaces.

## Actual bond predictor branch and derivative

For each affected coarse bond, its connectors are the exact Block.connector products of these frame entries, fine straight segment and inverse destination frame. They are analytic wherever both full frame patches have the above property. Regard connectors Y_x as unit quaternions and put s=sum_x weight(x) Y_x, the exact nonnegative normalized weights of the source. Then RG.Patch.bondCost is

    bondCost(Y,u)=1-<s,u>.

If s!=0, the unique actual best(Y) is s/||s||, by Cauchy-Schwarz on the unit sphere. The previous weak-support connector estimate gives all Y_x close to the same straight root transporter, hence s nonzero with a positive uniform margin. The minimum 1-||s|| is then sufficiently small to satisfy the source's strict usesBest threshold; this also remains true locally. The actual predictor uses best independent of its bond tag, and predictorMass is the exact uniform tag law. It is analytic, with derivatives bounded uniformly on the same strict weak compact neighborhood. This agrees with the original selected branch and does not change any tag weights or replace them by an ad hoc polar average on other profiles.

## True derivative of the normalized conditional gauge law

Fix an actual fine positive bond e and tangent direction (for the literal Ward link turn this is I pauli_a multiplying the link from the left). Let B_e be the set of coarse bonds whose connector depends on this link, i.e. the link belongs to the segment support or either of its two finite frame supports. Its size is bounded by the original finite patch/ratio geometry independently of total lattice side (periodicity can only identify copies). Require complete weak support for every affected frame/bond, with the strict margins above. The patch likelihood factors that can depend on the link all then lie in constant uniform branches. Every other likelihood factor and every other predictor is independent of e; this is true even if an unaffected remote branch is not weak. Hence along a small link turn, each actual tag's likelihood is constant (including zero masses). We differentiate the original finite tag mixture, not a newly chosen measure, and need not divide by any tag likelihood.

For fixed tag write Q_b(U) for the actual raw prediction, g_b=V_b Q_b^-1 and t=beta*kappa at the fixed actual beta and K.bind. Along this local derivative define X_b=(D Q_b)Q_b^-1 in su(2). For each affected b, Dg_b=-g_b X_b. As price(g)=1-ReTr(g)/2,

    D price(g_b)= (1/2) ReTr(g_b X_b)
                = (1/2) ReTr((g_b-1) X_b).

The second equality uses traceless tangent X_b. Consequently |D price|<=chord(g_b,1)||X_b||_op. Let K_b be the true uniform derivative bound from the finite analytic weak branch. The original product noise has log derivative (on positive noise density, not dividing by tag likelihood)

    score_e(V) = -t sum_(b in B_e) D price(g_b).

The normalized partition Z_t is independent of U. Remote factors contribute no derivative. Along this weak neighborhood, differentiation under the product Haar integral is justified by compactness and bounded finite affected derivatives for each fixed beta. Normalization yields E[score_e | tag]=0. More precisely every bond contribution is centered by its own independent normalized Haar factor, with other bonds fixed. The exact radial moment gives

    E |score_e| <= sqrt(3t) sum_(b in B_e) K_b.

This factor can grow with beta; it is not an irrelevant operator just because the expectation is centered.

For a fixed scalar/finite-dimensional coefficient f(V) independently of incoming U, with separate bond Lipschitz constants L_b, use the centering independently for each bond. Replace only its V_b by Q_b in f to subtract a function of the other bonds. Then

    |E[score_b f(V)]|
      = |E[score_b (f(V)-f(V with b reset to Q_b))]|
      <= t K_b L_b E[chord(g_b)^2] <= 3 K_b L_b.

If a bond is outside the actual f support, this covariance contribution vanishes exactly by independence and centering. Hence for a local gauge coefficient the whole derivative is bounded by 3 sum_(b in B_e intersect support(f)) K_b L_b, independent of side and no t growth. It is not assumed zero on that support. For smooth f, the same derivative has the exact alternative change-of-variables expression: hold the original independent noise g fixed and differentiate f(gQ(U)) in the moving coarse bond variables. This is the same normalized law, not a derivative of changing tag weights. For a joint f(U,V,F) there is additionally its actual explicit D_U f; the centering does not remove that term.

## Relation to actual repaired fermion and Ward sources; precise remaining interface

The actual Skye.Knit.knitD already supplies smoothness of the clipping map on the group for the selected 2d<firstRadius, not just the plateau. Forest foldAt is a finite ordered transporter and differentiable in the links it uses. The true Roof itself has hard flags; nevertheless on a strict healthy local window, Roof.lamp holds throughout a neighborhood, so its inspected links equal the raw links there. On the actual local success event with strict inequalities, all relevant repairs are identity and the actual graft is locally exactly the original fine field. This gives smooth raw-link dependence for a fixed small support ticket on that same event, not for arbitrary changed masks across interfaces.

Indeed Crown entries are sums of actual Suite tickets; Expo.variation=0 when the fine/coarse profiles agree on their support leaks. The license badge is actual line holomorphy on the open legal domain (Drapes.Open.Looks), so each finite ticket is analytic in its admitted independent complex profile variables by the usual finite-dimensional line-holomorphy theorem (with the continuous ticket supplied by Expo.connected). This does not by itself validate differentiating a composition with hard Roof at its interfaces. On a successful local strict event, one can take the derivative along the genuine smooth links/graft on that support; the variation bound controls it by C_S/e0 times the sum of actual profile/link derivative norms. Large-support tails have small absolute coefficient by the rent gap, but derivative control across hard interfaces is still separate; a small function can have a large derivative. On the complement of the weak/success event the earlier normalized physical probabilities or density weights apply to values, not automatically to derivatives or jump measures.

For the literal finite Step24 Ward variation, the score term multiplies the actual fermionic turnField on the RIGHT in its original order (same site and Pauli generator). Moving it across odd coarse/pulled marks adds the true graded sign from the existing derivation law. A raw coarse functional transported with conditional density therefore has extra covariance terms of the precise form above, plus its explicit derivative and possible branch surface contributions. The O(1) covariance bound is not evidence that those extra terms vanish, especially after the actual charge factor q and composite Z are imposed. To close a blocked physical Ward identity one must account for the repaired coefficient derivative and tail/interfaces, then match the resulting current and contact normalization on the same history. Neither the initial bare divided Ward result nor the algebraic CAR pullback proves that matching.
