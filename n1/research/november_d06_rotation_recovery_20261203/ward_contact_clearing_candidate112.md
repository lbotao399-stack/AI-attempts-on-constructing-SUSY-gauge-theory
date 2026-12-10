# R112 lead: simultaneous clearing of true local Ward contacts with transverse tensor powers

D06 Issue #300 / PR #303, original Wilson–Majorana, input 1cebf97f3930150e69e292617e18ea11b633ff0a. Root native candidate, pending independent review. Uses the actual E14 (4),(5),(23),(30) full displacement and R111's exact same-stress cell parity and band lock, not a new stress definition. This is a finite contact accounting result; neither DB/DC nonlocal breaking nor the physical reference estimate is proved.

## 1. The true contact law is a parity polynomial

On the all-AP even four-dimensional torus with identical periods, let S be the exact unchanged symmetric common-cell stress of R111 native_stress_candidate111.md (blob 4bdf72ddcc85b10cab6873270fa63bec573754a5), spectral_stress_candidate.md (9860c490d9bef8ee1f227e0c0df65e2b463c5a9b). Use full E14 covariant_translation_stress_dec09.md c0622959cf28b586e86b71bf18abdea4ca146998 @20c81a7a584bd7bbb7f075150311114b44cb6b7f, in particular complete displacement (4)–(5), not just its fermionic coefficient-independent part. Set J_nu=V_nu-L_nu as in R111. For an actual source G=S_{ab}, define the contact contribution to the real symmetric divergence by

    C_{nu;ab}(k) = - Re Odd{ h(k) D_{nu;G}(k) },
    D_{nu;G}(k) = |Lambda|^-1 sum_{xy} e^(-ik(x-y)) <delta_{nu,x} G(y)>,

so that the measured divergence s_nu(G;k) equals C_{nu;ab}(k) plus the true V,E breaking contributions. The minus sign follows from R111 Eq.(3). The source is an ordinary exact normalized expectation on the admitted strip, with actual finite-order undivided Pfaffian insertions before normalization. None of the contact kernels are guessed by subtracting the value of a Fourier Hessian.

The coefficient kernel of h D is the center-averaged displacement H delta and the original S at the *same geometric cell centers*. It has fixed finite support in the separation x-y: (4) varies only finitely many links and spin slots, and (5) differentiates every link-dependent coefficient of S. The gauge, Haar and affine fermion kernel coefficients and all derivatives here are bounded polynomially in beta, with fixed finite support/rank; using the original fixed-order signed source moment bounds (R78/R111), each contact coefficient is <=poly(beta), uniformly in N on the stipulated strip. Specifically the real spin-slot generator K={epsilon,nabla_nu^c}/2 is charge-skew and anti-Hermitian and commutes with gamma_5, so differentiating M(J) in its fermion slots yields the compatible fixed-rank commutator M([J,K]) (with the convention in the actual displacement); real link differentiation of J preserves its compatible source symmetries too. These are in the original R78 fixed-source comparison domain, not arbitrary incompatible Grassmann sources.

To check its parity, pull back the *actual derivation* (4) under coordinate reflection. For a link not reversed, F_{nu mu} acquires eta_nu eta_mu with eta_mu=+1. If the mu-link is reversed, the endpoints swap and conjugation by the inverse transporter changes the averaged tangent into the reflected -Ad(U^-1) tangent, exactly the differential of inversion, with the remaining vector sign eta_nu. Spin transport sends nabla_nu to eta_nu nabla_nu, and the scalar test is pulled back without sign. Thus reflection intertwines delta_{epsilon,nu} with eta_nu delta_{reflected epsilon,nu}, including link derivatives of source coefficients by the ordinary derivation chain rule. The site-centered H averages the full roster of 16 corners, permuted by reflection about the half-cell center. The actual S_{ab} has parity eta_a eta_b there by R111, including original Haar and both fermion terms. For the geometric pullback on the original complex Grassmann coordinates, the charge-preserving spin congruence is S_r=i gamma_5 gamma_r, not the spin similarity matrix without i. Indeed S_r^2=I, S_r^T C S_r=C (C^{-1}(gamma_5 gamma_r)^T C=gamma_5 gamma_r), and S_r^{-1} gamma_l S_r=eta_l gamma_l. Gamma_r conjugates S_r to -S_r, hence its eigenvalues +1,-1 each have multiplicity two and det S_r=1. Site relabeling and AP seam signs on each twelve-component spin/color site block also have determinant +1. Thus the oriented Pfaffian/Berezin integral of the actual all-AP action and every compatible ordered insertion is invariant under this geometric measure-preserving pullback, including before division and at vacuum zeros. This proves contact parity by a genuine even change of variables, without assuming that OS intertwines arbitrary derivations. The resulting real contact after Odd changes sign in precisely those coordinates occurring an odd number of times in the triple nu,a,b. Permutations are genuine too: a coordinate swap ij is the orthogonal reflection in the normal n=(e_i-e_j)/sqrt(2); S_n=i gamma_5 gamma(n) obeys the same charge congruence and determinant one and implements that gamma permutation. Equivalently compose proper hypercube rotations and coordinate reflections. The common cell center and same all-AP periods preserve the source roster; at k=0 the induced action includes plain permutations of the normalized polynomial coefficients below. No separate transverse Fourier symmetrization that erases a mixed tensor component is taken.

A fixed-support trigonometric polynomial with these coordinate parities is a product of sin k_l over the odd coordinates times a polynomial in the four cos k_l. This follows term by term using cos(n k)=T_n(cos k) and sin(n k)=sin k U_{n-1}(cos k), and parity projection over coordinate reflections. Since the support radius is fixed, all polynomial coefficients remain poly(beta). Define p_l=sin k_l; z=2-2cos k_i for the chosen time i, P(z)=p_i^2=z(1-z/4). The polynomial is real and finite degree (independent of N); for finite N large compared with the support no aliasing of parities occurs. The factorization does not divide by p_l at any Nyquist or zero frequency.

## 2. Exact common choice of low Ward contact tensors

Use the same A,B,C, BL/DC accounts of R111. The parts K_B,K_C of those two accounts caused solely by C_{nu;ab}, with all coefficients frozen before the Odd operation, are

    K_B = sum_(j != i) p_j C_{i;ji} - p_i C_{i;ii}
        = sum_j p_j^2 U_j(z,p) - P(z) U_0(z,p),                   (1)
    K_C = sum_(j,a,b != i) p_j p_a p_b C_{j;ab}
                     - p_i sum_(j,a != i) p_j p_a C_{a;ji}
        = V_4(z,p) - P(z) sum_j p_j^2 U'_j(z,p).                   (2)

Here C_{i;ii}=p_i U_0, C_{i;ji}=p_j U_j, C_{j;ji}=p_i U'_j are just the exact parity-polynomial factorizations. All U's are polynomials in z and transverse cosines. V_4 is a polynomial made of terms of total transverse sine degree >=4, with poly(beta)-bounded coefficients uniformly for z in [0,4]. Indeed each triple j,a,b in the first term contains one or three odd coordinates and so supplies at least one extra transverse sine; and each term a!=j in the second has three distinct odd coordinates a,j,i, giving -P(z) p_j^2 p_a^2 times a polynomial. The a=j terms have been separated in U'_j. No unknown finite difference or seagull has been hidden in V_4. The nickname p in U(z,p) includes the transverse cosines as well as the sine multipliers, not a globally invertible sine-only coordinate.

Axis exchange i<->j sends U_j into U'_j because the same original source S_{ji}=S_{ij} and the vector contact transform tensorially. More precisely the two coefficient polynomials are related by the permutation of cosines and all zero-momentum values agree. Fixed support and equal periods allow this identity at the level of the factored trigonometric polynomials; no volume-dependent fit is used. In particular R_j=U'_j-U_j has R_j(0,0)=0 (zero transverse frequencies understood), and at transverse |k_perp|<=C W,

    |R_j(0,p)| <= C W^2 poly(beta),                                (3)

since it is even separately in each transverse Fourier coordinate. We require only (3), not an equality of the two polynomials away from zero.

The following contact counterterms are a **computable finite-bin accounting**, not new physical observables:
    Q_j(z,p) = [R_j(z,p)-R_j(0,p)] / P(z),
    A_c = U_0 + sum_j p_j^2 Q_j,
    B_c = sum_j p_j^2 [U'_j - R_j(0,p)],
    C_c = V_4 - P(z) sum_j p_j^2 R_j(0,p).                         (4)

At z=0 define Q_j by analytic continuation: the numerator is divisible by z so Q_j is an ordinary polynomial in z divided by (1-z/4). We only use actual soft and hard nodes in [0,C_*] for a fixed C_*<4; this quotient has no pole there. No division by a vanishing external sine or modification at Nyquist is asserted. At all these nodes,

    B_c - P A_c = K_B,     C_c - P B_c = K_C.                      (5)

Direct substitution proves it, including the signs. B_c,C_c are finite-degree polynomials in z, while A_c is a polynomial plus one explicitly known rational term. By (3), on the *entire* reference interval z in [0,C_*] and soft transverse frequencies, uniformly
    |A_c| <= poly(beta), |B_c| <= W^2 poly(beta), |C_c| <= W^4 poly(beta).
In particular all three correctly normalized hard-reference readings are only poly(beta), not W^-2 or W^-4 artifacts of subtracting K_B/K_C separately. This would fail if the true local displacement contact were not covariant under axis exchange: R_j(0,0) could be nonzero and C_c could contain a W^2 hard contribution. No actual counterexample is asserted.

## 3. Compatibility with the native signed clock filter

Use R111's fixed hard nodes Z_l in a compact separated interval of (0,C_*], original interpolation I, and L f = f(x)-I f(x) - f(y)+I f(y), x=z(u_*), y=z(2u_*)~4x, x~W^2, k=sin u_*. Increase m, the number of hard reference nodes, once by a fixed amount so it exceeds the degrees of B_c,C_c and the polynomial part of A_c, as well as R111's slab/contact requirement; the separation constants need only be fixed independently of N. There is no growing degree or large-volume interpolation. Then L B_c=L C_c=0. Division by 1-z/4 yields

    A_c = fixed-degree polynomial(z) + gamma(p)/(4-z),

with |gamma(p)|<=W^2 poly(beta). The exact interpolation remainder of 1/(4-z) is

    1/(4-z) - I[1/(4-. )](z)
        = [prod_l(z-Z_l)] / [(4-z) prod_l(4-Z_l)].

(The numerator after multiplication by 4-z is the degree<=m polynomial vanishing at every Z_l and taking value one at z=4.) Its derivative is uniformly bounded near zero at these fixed nodes, so |L A_c| <= W^4 poly(beta). The potentially singular Nyquist endpoint is never sampled or used in the sign proof.

Apply the original clock lock to A~=A-A_c, B~=B-B_c, C~=C-C_c, **only on the used bins**. It is exact finite algebra:
- Both BL/DC defects of the shifted bins are exactly the true nonlocal E,V parts by (5), not contaminated by any original local displacement contact.
- The B,C signed bands are unchanged because the contact polynomials are killed, while f~=LA-LA_c and hence f~=f+O(W^4 poly(beta)); the raw f>=0 is still the original positive physical band supplier.
- The hard interpolation debris has to use the shifted readings as well. The contact counterterm size after the correct normalization is bounded on all these nodes; on a physical transverse profile of width W with unit integral its separate hard difference is at most O(W^2 poly(beta)), NOT automatically O(W^4). Do not discard this cost: it can be evaluated from the finite explicit coefficients or combined with the true hard debris, but cannot be claimed small at the donor budget by the O(W^4) change of f alone.

This scheme eliminates the **actual local Ward contact** from the low-node errors without losing the transverse powers in B,C or destroying the exact raw spectral signs. It is not a solution of the physical DB/DC estimate or of the full stress contact-subtraction hierarchy, because the shifted hard-node residual and V/E covariances remain. The rational piece is a finite-bin bookkeeping choice, not an entire Fourier covariance, not an altered measure, and never a nonlocal physical operator at the Nyquist point. No change to D06 score,G or original route.
