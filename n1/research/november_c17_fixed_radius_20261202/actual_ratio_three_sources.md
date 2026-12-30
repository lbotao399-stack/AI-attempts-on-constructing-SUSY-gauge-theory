# A non-Gaussian original-source output of the actual ratio-three gauge step

C15/W4–W5 interface, main input 2bc49aaff6fcbe8e9540c05a3938772989327073. This is a one-block witness for the Wilson–Majorana regulator with the original sources and original normalized gauge kernel. It does not certify a milestone, the tuned branch, or multi-step admission. No Lean build was performed.

## 1. Exact setup and normalizer

Keep one actual centered ratio-three block (the j=1 case of cliff40/01/composed_kernel_and_gap.md, Eqs. (1), (11)–(13)), the original thermal seam of the fine torus, and the literal October smooth gauge likelihood/noise kernel K^g(U,V) for that block whenever supplied with its original Branches and BlockControl hypotheses. The results also apply literally to a nonnegative finite gauge kernel with the same root-covariance and strictly positive finite marginal; this is a sufficient hypothesis, not a substitution in the result. The exact October marginal is positive by w5_soul_step/review/october_kernel_positivity.md, Eq. (4), with its original Branches input. This note does not construct that input at any new ratio. The fine gauge density is the same bare exp(-beta S_W), with fixed finite beta, and the same original independent fine odd source rows eta (F=I).

The spin-trivial centered transport Q has norm at most 1 and fine-to-root weights 3^-2=1/9 times the prescribed average of shortest intra-cell transports. Write

    M_m(U) = D_W(m,U)+Q(U)^T Q(U),
    S_m(U) = 3I-3Q(U) M_m(U)^(-1) Q(U)^T.

For the complete source exponent after the fine Gaussian integration, this gives

    q_m = -(1/2) chi^T C_c S_m chi
          + sqrt(3) eta^T M_m^(-1) Q^T chi
          -(1/2) eta^T M_m^(-1) C_f^(-1) eta.

All Berezin orientations and both terms of the source polynomial are those in the source registry. Let f_m(U) be the oriented positive lifted Pfaffian factor, including the fixed Gaussian normalization, and put

    Z_m(V)= integral K^g(U,V) exp(-beta S_W(U)) f_m(U) dU,
    nu_m(dU)= K^g(U,V) exp(-beta S_W(U)) f_m(U) dU / Z_m(V).

This is the exact source-free *body* of the retained step, not the physical terminal partition. The pinned one-block gap guarantees invertible M_m with the charge reality and positive orientation on an interval around zero, for example |m| <= 1/1296 from the j=1 case of the conservative bound in Eqs. (17)–(18) of composed_kernel_and_gap.md. Since M_m=M_0+mI, the same real orientation continues for increasing positive m. Thus nu_m is a probability there. The conclusions never divide by Pf(C_f D_W).

## 2. The exact root-stabilizer projection

Fix one nonroot fine site x. Let g be arbitrary at x and the identity at every other fine site. The induced coarse gauge transformation is trivial. Therefore the exact K^g(U,V) is invariant under this transformation, by BlockControl on the summed likelihood/noise density (there is no claim about a frozen choice of tag). Both exp(-beta S_W) and f_m are invariant. Covariance of M_m and Q consequently transforms the x-row of M_m^(-1) Q^T by the adjoint action of g at x, with its other index unchanged. Haar averaging a vector in the real three-dimensional adjoint representation gives zero. It follows that the full integrated degree-two original-source and retained-field coefficient at x vanishes:

    [eta_x chi] log E_(nu_m) exp(q_m) = 0.

The parity of q_m ensures that this coefficient is simply the average of the mixed coefficient; no lower-order log term is being discarded.

By contrast the pointwise q_m does not vanish there. For a geometrical check with zero plaquette curvature use the already established thermal toron whose fundamental seam is i sigma_3. Its adjoint seam on the first two colors cancels the thermal sign. Choose a nonzero spin section with unit constant color norm in those colors, denoted w on coarse roots and w_tilde on fine sites, covariantly constant. Then D_W(m) w_tilde = m w_tilde, Q^T w = w_tilde/9, and Q^T Q w_tilde = w_tilde. Its pointwise mixed coefficient at x is

    sqrt(3)/(9(1+m)) w_tilde(x).

Thus even at zero plaquette curvature a raw-source comparison of the integrated coefficient with the pointwise flat quadratic coefficient has a nonzero difference. The toron is only a one-block fixture; no statement is made about forwarding it through independently integrated gauge fields.

As a sign check one may disintegrate the same flat fixture over the exact H_x Haar orbit. Choosing two independent spins, two corresponding original eta_x rows in the same color and two retained constant sections of that toron, the two surviving diagonal mixed coefficients are k R_(a1) with k=sqrt(3)/(9(1+m)) and R=Ad(g). Their means are zero, their common square has Haar moment k^2/3, and the chi^2 term is invariant along the orbit. The ordered eta_1 eta_2 theta_1 theta_2 coefficient of the log of the orbit average is -k^2/3. This last statement by itself is only a gauge-orbit calculation, not a full-law coefficient.

## 3. A nonzero quartic in the full normalized law for generic small m

The following uses all fine Haar links in the original normalized law, not a restriction near the toron or a two-point gauge mixture. At one coarse root X select x=X+e_1, a nonroot site in its centered cell. That path is the single interior edge; Q(X,x)=(1/9)P where P is its real orthogonal adjoint transport (include the prescribed thermal sign if necessary). Select a two-dimensional isotropic complex spin space for the nondegenerate skew C: choose two Hermitian-orthonormal spin columns s_1,s_2 with s_1^T C s_2=0. This is possible by choosing a linearly independent second vector in the skew annihilator of s_1 and orthogonalizing inside that annihilator. Put two retained test generators theta_i at X with spin s_i and one fixed color b. Put two original source test generators eta_i at x with dual spin rows t_i^T=overline(s_i)^T and one fixed color a. This is a linear test of the original source tensor; it does not replace the physical row dictionary or its radii.

On these four variables write

    q_m = Y(U) eta_1 eta_2 + X_0(U) theta_1 theta_2
          + sum_(i,j) eta_i N_(ij)(U) theta_j.

At degree four, direct exterior multiplication and the logarithm give the exact full-law coefficient

    C_4(m,V) = Cov_(nu_m)(Y,X_0) - E_(nu_m) det N,                 (1)

where the covariance is bilinear, not Hermitian. The otherwise present det(E N) term is exactly zero by the root-stabilizer projection. The sign of the determinant follows from the ordered monomial eta_1 eta_2 theta_1 theta_2. No gapped physical D_W inverse appears.

For a direct nonzero test send m to positive infinity *with this exact finite-lattice gauge law and all its parameters held fixed*. Since the Wilson mass-zero stencil has norm at most 12 by the link/projector triangle inequality, ||M_m-mI|| <= 13. For m >= 26,

    ||M_m^(-1)|| <= 2/m,
    ||M_m^(-1)-m^(-1)I|| <= 26/m^2.

Put d=sqrt(3)/9 and r(U)=(P^T)_(ab). The leading term of N is (d/m) r(U) I_2. Exact invariance of nu_m under the independent site gauge action gives E_(nu_m) r^2=1/3 for every admitted m, since the adjoint rotates the unit color vector P^T e_b uniformly. This requires no limit of the mass-dependent law. Each entry of N minus its leading term is bounded by 52/m^2. The zeroth-order chi term from 3I vanishes for the chosen spins, and |X_0| <= 6/m. The order m^-1 source contact Y is deterministic, with a remainder bounded by 26/m^2. Hence

    |Cov_(nu_m)(Y,X_0)| <= 312/m^3,
    |E_(nu_m) det N - 1/(81 m^2)| <= 312/m^3,
    |C_4(m,V)+1/(81 m^2)| <= 624/m^3.                             (2)

For the determinant estimate use |d r|<=1, expand the 2-by-2 determinant, and bound 104/m^3+5408/m^4 <=312/m^3 at m>=26. In particular Re C_4 <= -1/(162 m^2) at m>=102000.

This large mass is only a certificate that a finite polynomial is not zero; the physical input is not changed. In the original, unnormalized formula the fine Grassmann exponential truncates. Every coefficient after full finite gauge integration is a polynomial in m of degree at most 6|Lambda_f|, since the kernel, beta, gauge law before the fermion weight, and all source labels are independent of m. The quartic log coefficient is rational with denominator Z_m(V)^2 and numerator degree at most 12|Lambda_f|: the joint odd degree-one terms vanish, so only the unnormalized degree-four coefficient and products of two degree-two coefficients contribute. Equation (2) proves that its numerator is nonzero. Therefore at each fixed finite lattice, beta and V, all but at most 12|Lambda_f| real masses with Z_m(V) positive have this genuinely nonzero original-source quartic. This includes generic masses in every nonempty admitted small-m interval, on either side of zero. It does not assert nonvanishing at a specific tuned Ward root, a uniform quartic lower bound as the cutoff varies, or failure of a full quantified C15 estimate.

## 4. What would actually close the bilinear part of admission

There is a separate exact obstruction to using an average of pointwise transfer *derivatives*. On a straight path of charge-compatible incoming bilinears D_t=D+tR within a common accretive, oriented tube, with the same incoming scalar law and zero higher interactions, define M_t,S_t,nu_t by the same step. Then the actual integrated bilinear coefficient is B_t=E_(nu_t) S_t and

    dB_t/dt = E_(nu_t)[3Q M_t^(-1) R M_t^(-1) Q^T]
              + Cov_(nu_t)(S_t, Tr(M_t^(-1)R)/2).                (3)

The second term is the derivative of the oriented lifted Pfaffian and the exact denominator; the same identity holds entrywise for the full degree-two source matrix, with the derivative of its explicit kernel in the first term. Outside the Gaussian family the complete zero-source fluctuation and changing incoming scalar law also belong in the score, not in a free reference. For a linear matching map J of mass and wave jets and reference D_ref(w) with J D_ref(w)=w, the exact derivative of the re-fitted remainder B_t-D_ref(J B_t) is (I-D_ref'(J B_t)J) applied to the entire right side of (3). At other source degrees retain the genuine cumulants, including (1).

A sufficient quantitative next criterion is to decompose both the centered quadratic output S_t minus a deterministic coarse comparator and the score Tr(M_t^(-1)R)/2 into supported rooted atoms, and bound their connected covariance in the actual W5 norm with the same body law and original ordered coarse directions. Deterministic V-dependent centers can be subtracted before this covariance, so the term can pay a curvature/center mismatch factor if that factor survives in the rooted linked norm. The one-sided quantitative target is: for this centered score term an operator Lipschitz price epsilon_conn ||R||, jointly with a direct averaged, re-fitted pointwise contraction (kappa_L+epsilon_chart)||R|| where the sum is <1, and a separately small reference-forcing term. The complete operator equality must also retain the gauge-generated quartic and higher source coefficients, their radii and forced closures. Ordered coarse derivatives add the likelihood/noise scores and their denominator responses in the same conditional law, as in conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md. This criterion is not implied by (1)–(3), by a pointwise Schur bound, or by a finite-link density ratio.

One concrete two-point supplier to test is a product-box quotient chart of the *actual* conditional law, with potential H incorporating the Haar Jacobian, actual body and exact gauge noise. On a rectangular chart with reflecting boundary suppose Hess H >= h I and the weighted multiplication perturbation of Hess H has norm Delta_alpha < h for weights w_i=e^(alpha d(i,X)) for each gradient support X. For f,g with gradient supports X,Y one then has
    |Cov(f,g)| <= e^(-alpha d(X,Y)) ||grad f||_2 ||grad g||_2/(h-Delta_alpha).
Indeed solve L u=f-E f by the weighted Neumann generator L=-Delta+grad H dot grad, differentiate to get (L_grad+Hess H)grad u=grad f, with Dirichlet on the normal coordinate and Neumann on other facets for each gradient component. Weighted conjugation leaves L_grad invariant and changes only Hess H, so the inverse norm is <=1/(h-Delta_alpha); integrate by parts against g. Off-diagonal weighted Schur sums give an explicit bound on Delta_alpha. This is a valid conditional supplier only once the actual chart, Hessian, all tag mixture responses, all required ordered derivatives and forced sectors are verified. This note verifies none of those extra hypotheses.

## Review and scope

The exact replay is an algebra fixture for the constant channel, group second moment, contact and determinant signs, scalar numerical bounds, and degree count. The integrated coefficient proof is analytic and finite-dimensional; the replay does not construct the October Branches hypothesis or numerically integrate the SU(2) gauge law. The work does not impose a restriction, dress or remove original sources, or replace the regulator. It makes no claims about stochastic composition through independently integrated intermediate gauge links, where neither the single-block rank, thermal constant section nor covariance hypotheses may simply be imported. No official score change, no Lean claim.

### Immutable source registry

- [Pinned centered physical kernel, j=1 gap, and complete source identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md), §§2–4.
- [Pinned actual October smooth kernel positivity on the original Branches hypothesis](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w5_soul_step/review/october_kernel_positivity.md), §§1–2.
- [Pinned root-covariant gauge-step and bare Wilson–Majorana exact body/soul definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_recovery_20261125/ROUTE.md), Proposition P and its October dependencies.
- [Pinned normalized conditional gauge-score derivative formulas](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2bc49aaff6fcbe8e9540c05a3938772989327073/n1/research/october_route_20261125/w5_soul_step/conditional_measure/body_gauge/normalized_conditional_gauge_derivatives.md).


## Independent check

A separate ChatGPT saturation lane reviewed §§1–4, including covariance with the original lifted Pfaffian, summed-law root-stabilizer symmetry (not frozen tags), the mass-polynomial argument and its explicit constants, and the limited normalized Hessian criterion. The root reran the 350 exact finite checks in `node replay_actual_ratio_three.js`. No claim of a lower bound at the tuned mass or of a stochastic multistep pivot follows.
