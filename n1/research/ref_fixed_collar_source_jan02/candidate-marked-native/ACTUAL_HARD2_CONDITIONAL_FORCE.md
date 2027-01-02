# Actual hard2 marginal gauge force and first conditional marked correction

Scope: same original doubled Paper gauge Haar law and exact hard2 root-fixed conditional source of ACTUAL_HARD2_WEAK_CONDITIONAL_MEAN (blob bfd53b641447840593095923a69287cc90bde7ea, commit 6cad57fdda97ad650235b57cdb94452105d00cae). All statements on the actual initial schedule and uniformly weak retained coarse *plaquette* event, not arbitrary deeper scales, finite native Ward closure or physical mass gap. The finite dimensional stationary Hessian is the constrained gauge fluctuation Hessian. The Pfaffian and all external fermion/Z factors remain outside this conditional gauge calculation.

Source schedule pin 986dd35e0c0c930b90b0cd5886fb066ff7126be0, YM/CF/Continuum/Late.lean: AdmittedSeries.infrared_cost, flag_value. On the actual initial beta=x, t=temp(x), oneFlag=beta t^2=exp(2(loglog beta)^2), N^4 log beta/oneFlag->0; this is the stronger condition used for the actual full scalar weak-plaquette event, not merely log N=o(log beta). The latter suffices for the present uniform conditional Laplace errors. Write Vvol=N^4, tau<=4t. All terms stated beta^{-j+o(1)} are uniform over that retained event and fixed number of differentiated/source labels, with constants independent of Vvol after the displayed polynomial volume factors.

## 1. Actual local cubic expansion in Gaussian Lp, not a differentiation of o(1)

Use exactly the previous left-relative active chart a, reference B(V), stationary a_*(V), real Hessian H=E''(a*,V), inverse Sigma=H^-1, and scaled variable b=sqrt(beta)(a-a*). The Gaussian expectation G has zero mean and covariance Sigma. Uniform spectral bounds and locality are as proved before; in particular every fixed finite collection of its components has bounded moments of all fixed orders, and Sigma has absolutely summable exponential rows. Let T_ijk=third partial derivatives of E at a* in the same actual relative coordinates, and define

    T[b,b,b]=sum_ijk T_ijk b_i b_j b_k,
    t_i=sum_jk T_ijk Sigma_jk.

The tensor is the true finite Wilson action derivative: it is the sum of local face tensors, each of bounded coefficients and fixed number of incident directions. Thus for every fixed p>=1,

    ||T[b,b,b]||_Lp(G) <= C_p Vvol,
    sup_i |t_i| <= C,    sup_i |(Sigma t)_i| <= C.

These are direct triangle and Gaussian moment bounds, without assuming the different faces independent.

Use the previous strict relative core max|a|<=beta^-2/5 and exact conditional Wilson action E. Taylor at a*, to fourth-order remainder, gives

    beta(E-E_*) = (1/2)b^T H b + beta^-1/2 T[b,b,b]/6 + R4,
    ||1_core R4||_Lp(G) <= C_p Vvol/beta.

Indeed |R4| is bounded by C/beta times the sum of local face four-power polynomials in b, from the uniform fourth derivatives of the finite ordered face products. On the core cutoff and Haar are strictly positive. Extract their values at a* as part of the common scalar. Their log *differences* from a* are bounded by C tau sum_e |a_e-a*_e| + C sum_e |a_e-a*_e|^2. For the cutoff this uses its smooth trace dependence, derivative O(plaquette chord), and bounded local second derivatives; Haar log derivative is likewise O(|a*|)=O(tau), with bounded second derivative. Hence the combined log difference has restricted Gaussian Lp bound C_p Vvol(tau/sqrt(beta)+1/beta). These estimates preserve the whole product of the literal cutoff, not a new Gaussian weight.

The whole relative log difference from the centered Gaussian after the extracted constant is

    L = - beta^-1/2 T[b,b,b]/6 + R,
    ||1_core R||_Lp(G) <= beta^(-1+o(1)).

The previous strict-core sup bound is o(1), uniformly, from the complete volume error Vvol beta^-1/5. Therefore expanding the exponential on this core has an integrated first-order error

    e^L = 1-beta^-1/2 T[b,b,b]/6 + E1,
    ||1_core E1||_Lp(G) <= C_p[Vvol/beta + Vvol tau/sqrt(beta) + Vvol^2/beta]
                        = beta^(-1+o(1)).

Use |e^L-1-L|<=C|L|² for bounded L, and the L^(2p) estimate, rather than multiplying a pointwise sup error by sqrt(beta). Both the Gaussian and true conditional outside-core probabilities from the previous packet are exponentially negligible even when multiplied by any fixed beta/volume power. On the principal log chart |a|<=pi; thus any fixed-degree polynomial of local b is bounded by such a power even outside the core. The Gaussian moments on the actual shifted core differ from full Gaussian moments by exponentially small tails. The first-order normalization scalar has Gaussian cubic mean zero exactly by parity. For any fixed-degree local polynomial P of uniformly bounded Gaussian L^2 norm (or a bounded l1 sum of such polynomials), the exact conditional evaluation therefore satisfies

    E_g P = G P - (1/(6 sqrt(beta))) G[P T[b,b,b]] + O(beta^(-1+o(1))).

The error estimate follows by Cauchy-Schwarz with the full L^p bound and normalization 1+O(beta^(-1+o(1))). Here and below G is the actual N,V-dependent Gaussian at a*, not an independent physical gauge law.

Wick pairing with the exact symmetric T gives G[b_i T[b,b,b]]=3(sum_j Sigma_ij t_j). Also G[b_i b_j T[b,b,b]]=0 by odd total degree. Consequently

    E_g b = -(1/(2 sqrt(beta))) Sigma t + O(beta^(-1+o(1))),
    E_g[b_i b_j] = Sigma_ij + O(beta^(-1+o(1))),

uniformly in component indices. In particular the conditional mean is *not* exactly the zero Gaussian mean at the next order; the cubic Wilson derivative supplies the actual correction.

For any one of the literal curvature components at an odd root, write F_* for its value at the actual stationary field, F' and F'' for its actual relative a derivatives there. The local Taylor expansion and the just-proved moment identities give the same-original conditional mark

    m_p=E_g F_p
       = F_* + [ Tr(F'' Sigma) - F' Sigma t ]/(2 beta)
               + O(beta^(-3/2+o(1))).

The trace here contracts its actual local Hessian with the inverse gauge Hessian, not color trace of a plaquette; source color coordinates are preserved. All remainder terms have bounded local Gaussian moments from finite path derivatives; outside tails are already paid. The two terms are both necessary. Similarly the centered covariance of two such marks satisfies

    beta Cov_g(F_p,F_q)
       = F'_p Sigma (F'_q)^T + O(beta^(-1+o(1))).

For this sharper error, the mixed linear/quadratic product at order beta^-1/2 has zero Gaussian moment and actual moment O(beta^-1/2+o(1)); the cubic Taylor remainder and quadratic products cost O(beta^-1+o(1)), and the subtraction of the two true means has that same order. This preserves the conditional high-noise contact (the diagonal is generally nonzero) and gives the sharper remote source estimate. At V=1 the global color symmetry forces the conditional mean to vanish exactly; the two displayed correction vectors vanish by the same covariance, not an omitted scalar shift.

## 2. Exact derivative of the original marginal normalization

Let l,a denote one actual coarse link and its left Pauli direction, and partial_l differentiation of V at fixed left-relative active coordinates a. The reference lift changes exactly its eight crossing fine edges (one prescribed and seven active); all other V arguments are held fixed. Haar of the active relative coordinates is independent of V by right invariance, so there is no fixed-a Haar derivative.

Let Z_g(V) be the actual gauge conditional integral before final fermion integration, with the common constants e^{beta n_face} and c(1)^n_face (independent of V) either retained or removed. It is smooth: the original Wilson/cutoff product on the compact Haar fiber is smooth in V, and its derivative may pass under the finite integral. We never divide by a cutoff on its zero set. On the strict core the score is

    partial_l log density = -beta partial_l E + partial_l log cutoff.

On the rest of the group the derivative is the derivative of the full original product: a finite sum of local terms each bounded in absolute value by (C beta+C) exp(C Vvol) exp(-beta E), since the differentiated link affects only the bounded local set of faces and c' is bounded. The earlier genuine denominator lower relative to E_* proves its normalized integral outside the core negligible even times beta. In particular the displayed interior log score is not used outside positive support.

At the actual a*, define partial derivatives at fixed a

    g_l = partial_l E(a*,V),
    r_i = partial_l partial_{a_i} E(a*,V),
    B_ij = partial_l partial_{a_i} partial_{a_j} E(a*,V).

The vector and matrix are supported in the actual bounded local incidence set of the eight changed crossing edges. By stationarity g_l=d_l E_* (total derivative of the minimum). Their coefficients and the fixed-order Taylor remainders are uniformly bounded. Thus applying the exact moment expansion to the actual score gives

    -beta E_g partial_l E
       = -beta d_l E_* - sqrt(beta) r^T E_g b - (1/2) sum_ij B_ij E_g b_i b_j
           + O(beta^-1/2)
       = -beta d_l E_* + (1/2)r^T Sigma t - (1/2)Tr(Sigma B)
           + O(beta^(-1/2+o(1))).

The actual fixed-a cutoff log derivative inside this expectation is O(tau+beta^-1/2): trace derivative at a plaquette is O(chord) times its bounded unitary derivative, the original c is positive near that trace, and only finitely many affected faces enter. On the tail keep its undivided bound. No unwanted derivative of an externally imposed profile occurs.

Differentiate the true stationary equation to get a_*'= -Sigma r. The full total derivative of H is precisely H'=B+sum_k T_ijk a'_*k. Therefore

    Tr(Sigma H') = Tr(Sigma B) + t^T a_*'
                  = Tr(Sigma B) - t^T Sigma r,

and the derived actual marginal force is

    partial_l log Z_g(V)
       = -beta d_l E_*(V) - (1/2) Tr(H^-1 d_l H) + O(beta^(-1/2+o(1))).

This is the derivative of the actual fine gauge marginal on the same original hard2 fiber. It includes the actual stationary displacement contribution to the determinant trace. The cutoff and Haar factors have not been set to1; their derivative costs above are controlled by the genuine initial scaling. The corresponding scalar expansion is log Z_g=constant-beta E_*-(1/2)log det H+O(beta^(-1+o(1))) after removing fixed Haar/plaquette constants: the extracted log cutoff/Haar values at a* cost O(Vvol tau²), and the odd first-order Gaussian scalar vanishes. The force proof did not simply differentiate this uniform scalar o(1).

The implicit a_*' has bounded l1 norm and exponential support tail from the actual local inverse in the previous packet. Consequently the full H' has uniform summable entry norm, despite its stationary displacement dependence: the explicit B is local and the third tensor has bounded local incidence. The trace correction is local in this sense; it is not the derivative of the one-lattice bare Ward20 Wilson product in V.

## 3. Actual derivative of the conditional fine mark

For completeness the conditional mean derivative also follows with the same order of error. First put a smooth product cutoff chi(a) in the original relative chart, equal1 on max|a|<=beta^-2/5/2 and supported on max|a|<=beta^-2/5. The exact conditional mean and its fixed-a derivative change by an exponentially small tail, by the undivided derivative estimate in §2 with the smaller core threshold. Now change integration variable to u=a-a*(V) on this compact chart. The derivative of chi is kept as a separate undivided boundary term: it is bounded by C beta^(2/5)||a_*'||_1 on the transition strip and still exponentially negligible. No sharp moving integration boundary is differentiated.

At fixed u, the energy derivative minus E_*' has no linear term at all, since grad E(a*,V)=0 for every V in this open chart. Its expansion is

    D_l(E(a*+u,V)-E_*) = (1/2)u^T H' u + R'_3(u).

The coefficients of this third-order remainder have bounded l1 sum for the one distinguished coarse link, by the same local face derivatives and summable a_*'; hence beta R'_3 has Gaussian Lp size O(beta^-1/2). The explicit cutoff derivative in this shifted coordinate includes the stationary displacement, and the Haar chart density now does depend on V via a*. Both log derivatives have Lp size O(tau+beta^-1/2): each local derivative costs the relevant small chord/log coordinate, multiplied by bounded supported explicit coefficients or by the summable a_*'. This treats the relative Haar contribution exactly where it arises, while the undivided chi derivative and outside integral remain separate.

For the normalized derivative of m_p, the constant -beta E_*' cancels in the score covariance. The principal variable part of the score is -b^T H' b/2, an Lp-bounded quadratic polynomial with summable coefficients. The remainder score has Lp O(beta^-1/2+tau), on the same restricted Gaussian comparison and actual density. The actual mark F_p=F_*+F' b/sqrt(beta)+O(beta^-1 local |b|²). In the centered Gaussian the covariance of its linear part with the principal quadratic score is exactly zero by odd parity, with no independence assumption. Under the actual conditional law the first-order cubic correction bounds this covariance after the beta^-1/2 factor by beta^-1+o(1); the quadratic mark and remainder score give the same order by the fixed-degree moment and Lp estimates. Finally the direct shifted derivative of F_p has constant term d_l F_*, a local linear term of order beta^-1/2 with actual b mean O(beta^-1/2+o(1)), and a quadratic Taylor error of order beta^-1. Thus

    partial_l m_p(V) = d_l F_p(a*(V),V) + O(beta^(-1+o(1))).

All stationary field derivatives are the actual implicit ones in §2; this is the derivative of the original normalized gauge conditional mean, not the derivative of an independently normalized source or an arbitrary high-field mask. It is uniform on the stated open weak coarse event and initial rates. It provides a genuine gauge-force/contact receiver together with the high-noise covariance, but the actual mixed fermionic physical receiver must still integrate these coefficient errors with the correct original normalized Pf and external field factors.

The independent exact finite algebra checker verify_hard2_conditional_force.py exercises 48 rational positive-definite Gaussian matrices with full symmetric arbitrary cubic tensors, checks all Wick mean/second-moment signs, the full implicit Hessian trace identity, and the vanishing centered linear/quadratic Gaussian derivative covariance. No physical interacting covariance or current is independently postulated.
