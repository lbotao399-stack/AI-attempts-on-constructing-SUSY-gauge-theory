# Finite breaking detector using three actual strength species and an invariant smooth gauge weight

Status exact finite statement. This strengthens the previous arbitrary exterior Hermite detector to three of the actual target field species times an extra generally nonlocal smooth gauge weight. It is NOT an unweighted target-field Schwinger correlation, not a time-ordered continuum test, and not a proof of a physical anomaly. No native grade gate.

## Exact flat coordinate Wick coefficient

Use the same original N=2 flat AP source and alpha=0 breaking cube X as ACTUAL_FLAT_BREAKING. Let A=sum_i gamma_i T_i, with A²=-4 I, W=3+A and H²=13 I. Write E=sqrt(13). The exact flat overlap and its inverse are

    D=(E+3+A)/(2 E),
    D^(-1)= I-A/(E+3)=I-(E-3) A/4.

The true skew Gaussian action M=C D has C^-1=-C, so its normalized two-point contraction (with exp(+form M)) is -M^-1=D^-1 C. The minus is fixed by the source right Berezin identity; for a single two-component block with M_12=m, the normalized ordered lambda_1 lambda_2 expectation is 1/m, whereas (M^-1)_12=-1/m. The formula agrees with that convention. There is no external propagator or inverse chosen instead of M.

Choose precisely the ordered raw three-generator test

    p=((0,0,0,0),spin 0,color 0),
    q=((0,0,0,0),spin 2,color 1),
    r=((0,0,0,1),spin 3,color 2),
    O_raw=lambda_p lambda_q lambda_r.

Note the last spin is 3, unlike the coefficient witness in the preceding flat-breaking note. X is the actual bare breaking cubic whose color factor is the original adjoint generator epsilon: every nonzero cubic has three distinct color indices. At flat the Gaussian covariance is diagonal in color. Thus for O_raw X every internal contraction among the three external variables vanishes, and likewise among the three X variables; only cross contractions remain. With external variables first and X variables second, the six-variable Wick Pfaffian is -det of the 3x3 cross-contraction matrix (the sign is (-1)^(3*2/2)). This is the original Gaussian Pfaffian Wick rule, with no sign from reordering the original O X.

Evaluating the exact full cubic census and this exact covariance gives

    L_flat(O_raw X) / L_flat(1) = (1+i)(39-11 sqrt(13))/208 != 0.

The real factor is nonzero because 39^2 != 121*13. The exact independent direct check avoids reusing the census: for each mu,a, let i,j be the other two colors in ascending order. Use the actual spin-site pairSlope matrix M_mu from the projector calculation, with ad color factor outside. The six-variable cross determinant and form's ordered sum combine to

    sum_(mu,a) sgn(i,j,a) * ad(i pauli_a)_(i,j)
         * [Cov_row_i M_mu Cov_row_j^T]
         * [sum_s gamma_mu(0,s) Cov_row_a(x0,s)].

Here Cov is the exact spin-site D^-1 C, and the external rows are the three actual coordinates above. The overall plus results from the minus in breaking times the minus six-point cross Pfaffian; form's factor half cancels the reversed p,q term by skew symmetry. This independent symbolic direct pairSlope contraction gives exactly the same value. Both calculations retain every ordered source term and actual signs.

## Realize the raw triple as actual target strengths exactly

At N=2 the fine gauge side is 4 and fineSite(x)=2x+1 in each axis (Paper.Target / Paper.Index.node_is). Let a0=(1,1,1,1) for x0 and a1=(1,1,1,3) for the neighbor xr=(0,0,0,1). Choose these three actual literal plaquettes and target species, in this order:

    P1: anchor a0, plane (0,1), strength(0,1,spin0) at x0;
    P2: anchor a0, plane (0,2), strength(0,2,spin2) at x0;
    P3: anchor a1, plane (0,1), strength(0,1,spin3) at xr.

Let b1=(a0+e0,axis1), b2=(a0+e0,axis2), b3=(a1+e0,axis1) be their respective second positive links in the actual Paper.Step02 plaquette product. They are all distinct. P1 and P2 share possible other links, but b1 is absent from P2, and b2 absent from P1 because the axis is different; P3 lies on time-slice 3 while the first two lie on slice 1, so its chosen b3 is absent from both. The explicit modulo-4 support checker confirms that among these three changed bonds each selected plaquette contains exactly its own chosen bond.

Set the actual raw gauge field U_t to identity except U_t(b1)=arc(0,t), U_t(b2)=arc(1,t), U_t(b3)=arc(2,t) for the very same Paper.Vary.arc=cos t+i sin t sigma_a. The individual chosen plaquettes are exactly these arc matrices, not just to first order. Thus all selected strength coefficients are

    F_b(P_j,U_t)=sin t * delta_(b,j-1).

Define O(U) as the ordered product of the above three literal latticeField strength species, with no projection or extra color selection in the definition. Exactly along U_t,

    O(U_t)=(sin t)^3 O_raw.

For fixed actual beta and IsCutoff c, near flat the normalized Gaussian contraction with breaking is continuous (the free AP Pfaffian nonzero there). As t→0,

    L_(U_t)(O(U_t) X(U_t)) / [(sin t)^3 L_(U_t)(1)]
       -> (1+i)(39-11 sqrt(13))/208.

Hence this actual target-strength product has nonzero fixed-field breaking expectation at sufficiently small nonzero t. All three F fields vanish exactly at flat, as they should; this is the genuine nearby-field consequence, not a fictitious nonzero strength insertion at flat. Continuity suffices; no uncontrolled derivative of X in beta or inverse cutoff is taken.

Choose such a fixed small t. The actual Wilson weight is positive in a neighborhood of U_t because c1>0 and c smooth. The unnormalized complex amplitude berezin(gaussian(pairForm) O X) is continuous and nonzero there. A nonnegative smooth gauge bump supported within a neighborhood where its phase-rotated real part is positive yields a nonzero full gauge-integrated normalized <chi O X>. Step03 guarantees the exact original partition denominator is nonzero. The gauge bump may depend on beta,c,t and is an additional observable.

## The gauge-only bump may be chosen invariant (not local)

Here is the source covariance needed to average this detector. For a local fine gauge g, let R=Paper.rotate(g restricted to fineSite) and Theta=subst(R^T). The earlier literal covariance proof gives O(U^g)=Theta O(U) for the actual strength factors. Paper.Identities.links_gauge and Paper.Gauge.overlap_gauge/source_rotate give M(U^g)=R M(U) R^T on the regular sector; Paper.Grassmann.subst_form with R^T gives form(M(U^g))=Theta form(M(U)). Exponentiation preserves the same identity. The original Wilson density is invariant by plaquette_gauge and IsCutoff's trace-form dependence.

For linkForce in response at site x, let R_x=Ad(g(fineSite x)). A turn in direction sigma_a at the gauged link corresponds before gauging to generator g_x^(-1) sigma_a g_x=sum_b (R_x)_(a,b) sigma_b. The gauge-transformed local derivative of the same scalar density therefore obeys

    logSlope_a(U^g)=sum_b R_(a,b) logSlope_b(U).

The derivative of the pair matrix transforms with the same tangent coefficients and the outer congruence R ... R^T, by differentiating the exact pairForm covariance along this actual link path in the positive smooth regular neighborhood (the derivative is Paper.Variation.pairSlope). Thus linkForce_a(U^g)=sum_b R_(a,b) Theta linkForce_b(U). Meanwhile Theta turnField_b=sum_a R_(a,b) turnField_a, since Theta sends each gluino color column by R. The sum of ordered products in response is therefore Theta of its original sum, with no fermionic sign change (linkForce is even). Similarly gluinoShift transforms by the row R on its open color; slopeForm of the transformed skew pair matrix has the same row R and Theta on its remaining variable. The contracted product is preserved because sum_a R_(a,b) R_(a,c)=delta_bc. The original current transforms by literal strength covariance. Thus X(U^g)=Theta X(U) in the positive regular region, with the original signs and beta factors. The determinant of R^T is 1 by Paper.Gauge.rotate_det, so the Berezin density of O X is invariant, including the actual Gaussian. This is an algebraic gauge covariance proof, not a supersymmetry cancellation claim.

Average the above smooth nonnegative bump over the finite product of local SU(2) gauges:

    chi_inv(U)=integral_g chi(U^g) dHaar(g).

The group action is smooth in the ambient link coordinates, and integrating the smooth compact-parameter family preserves smoothness; chi_inv is invariant and nonnegative. The gauge-saturated support remains in the same positive regular neighborhood in orbit space because those properties are gauge invariant. Haar invariance of the original lattice gauge measure and the exact covariance just proved give identical integrals for chi_inv O X and chi O X. Hence a smooth GAUGE-INVARIANT weighted product of three actual strength species has nonzero finite normalized breaking expectation. Its weight is generally nonlocal, and two of the target insertions even share a point; it is not the target TimeOrdered smearing or unweighted Schwinger function.

This demonstrates that bare breaking is detectable even by actual target species once one allows an extra invariant gauge weight at fixed finite lattice. It does not settle whether the corresponding unweighted or renormalized physical local current/contact limit cancels, as the construction demands. That question must keep the same actual Z, Ward response and continuum sequence.
