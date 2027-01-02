# Exact hard2 clover mismatch and a nontrivial same-donor current normalization condition

Scope: exact source geometry and conditional finite contact on the original literal doubled gauge law, and a conditional normalization diagnostic on the distinct original native donor. This is not the forward/clover mixed limit or a target Ward closure. Source 986dd35e0c0c930b90b0cd5886fb066ff7126be0, Paper/Functional, Target, Index, Step02, Step03 and YM/CF/Cubes/Refine. Native source pin 45ce403, n1/research/overlap_adjoint_20261205/ward20_current_and_defect.md blob b329e53892664337843c780a5750c964309e57af; overlap_supercurrent_separated_dec25.md blob c7243f773b7215c5e43a3654569860108ad099b8; overlap_short_distance_dec25.md blob d15ad761d9ce7ffdf0b246d21c0c47e56441c27b. The original Ward20 local stencil was stated with temporal AP; Conservation uses all four AP and the same local stencil. No temporal-only positivity or change of seam is imported.

## 1. Exact doubled geometry and normalization

The literal raw gauge field U is on side 2N, the fermion site x on N with z=fineSite(x)=2x+1. The literal strength uses the single positive fine unit face P_ij(z), with real coefficients b_a=tr(Pauli_a P)/(2i). The actual fermionLinks V are U(z,i) U(z+e_i,i).

In contrast the Ward20 native current is defined on a single native gauge/fermion lattice, with F_native=(1/8) sum of the four positively oriented based loops (P-P^-1) and color basis T_a=-i Pauli_a/2. Identifying the native links with V, if that is the intended bridge, makes each such native face a 2 by 2 fine square, not a literal unit face. Paper.Index.toE/ofE preserve the fundamental SU2 matrices and multiplication exactly.

Fix a positive 2 by 2 rectangle from z in the ij plane. Denote its lower faces by P00,P10,P01,P11 and A=U(z,i), B=U(z,j), A'=U(z+e_j,i). The exact ordered product is

    R_ij(z) = (Ad_A P10) P00 (Ad_(B A') P11) (Ad_B P01).

Proof: the bottom horizontal row rectangle is (Ad_A P10) P00 by cancellation of its two shared inverse vertical links. The top row is the same horizontal product at z+e_j. The bottom rectangle times the top rectangle conjugated along B cancels the two shared horizontal edges and gives the full oriented outer path. This fixes the order; it does not commute the four SU2 variables.

For each of the four clover quadrants take the corresponding positive 2 by 2 rectangle at its lower corner and conjugate to z along the chosen negative coarse steps (each two fine steps). The inverse sign for a reversed rectangle is removed by the oriented clover convention. These are exactly the four Ward20 positively oriented based loops. For the double-negative quadrant the two alternative return routes conjugate its own holonomy identically; use one fixed route for the individual four transported fine faces rather than replacing those transports arbitrarily. All identities hold across both fine and coarse wrap indices.

Put k(P)=(P-P*)/2. If every fine face chord in this fixed stencil is at most t, all four transported face factors of a rectangle have norm distance <=t from identity. Expanding the ordered product as product_{m=1}^4(1+B_m) gives

    || k(R) - sum_m k(P_m^transported) || <= 6 t^2 + 4 t^3 + t^4.

The anti-Hermitian part is linear and nonexpansive in operator norm; conjugation is unitary. Thus the actual coarse clover k-average differs from one quarter the sum of its 16 transported fine curvatures by this same bound, with no constant-curvature approximation. Subtract four times the literal fine k(P_ij(z)). Each resulting linear-looking difference Ad_T k(P(u))-k(P(z)) is exactly a path telescope: sum over steps of Ad_prefix [Ad_link k(P(next))-k(P(current))], with the chosen actual path T. It is therefore a sum of covariant first differences with fixed finite path lengths plus the above quadratic remainder. These are actual fine gauge field coefficients, not discrete derivatives of a complete gluino-site observable.

At the identity flat derivative, transports differentiated against k(P)=0 give zero; the complete constant-curvature variation therefore gives 4 times the literal unit curvature matrix. In Ward20 components k(P)=i sum_a b_a Pauli_a = sum_a(-2 b_a)T_a, so the constant linear coefficient in the **native T_a convention** is -8 times literal b_a. The native gamma(F) sums the six independent pairs (equivalently half the ordered sum); the literal J1/J2 in Step24/SmearedWard use the full ordered sum. If the actual color and field-order map identifies native X coefficients with literal lambda up to a common specified scalar, these two geometric factors must be carried along with that scalar and the actual slot normalizations. Neither a new lambda rephase nor an extra factor of two is implied by this geometric calculation; the literal paired source convention in SEAM_AND_RAW_READ is separate.

## 2. Exact weak-field counterexample to any pointwise coarse reconstruction

Change only the stored positive fine link at (z+e_i,j), with i!=j, and choose it to be a I+i b Pauli_0 where a=(m^2-1)/(m^2+1), b=2m/(m^2+1), m arbitrarily large. All other fine links are identity. Any actual two-link path of fermionLinks in direction j has every transverse coordinate odd. But z+e_i has even transverse i, so this changed link is never used by any actual fermionLinks. Thus V is identically 1, every coarse clover is zero, while P_ij(z) is the changed link itself and literal b_0=b!=0. Every fine plaquette holonomy is identity or that link/inverse; taking m large lies strictly in the actual positive cutoff neighborhood and actual regular band. This refutes any exact finite coarse-link field formula for the fine forward source, not merely the factor4 guess. It is not a claim that normalized separated comparison must fail.

## 3. Positive conditional high-noise contact on the exact original fine law

There is a stronger statement about deterministic replacement at a coincident mark. The 4N^4 actual coarse links use pairwise disjoint pairs of stored fine edges: for each direction i, precisely fine edges with all transverse coordinates odd are used, odd coordinate i being the first and even the second of the uniquely associated coarse pair. On each such pair write V=U_1 U_2 and Q=U_1, recovering U_2=Q^-1 V. Product normalized Haar is preserved by this bijection by left invariance in U_2. All other fine links remain independent normalized Haar coordinates. There are 8N^4 used stored edges out of 64N^4, hence 56N^4 unused and 4N^4 retained pair-internal Q coordinates.

In these exact coordinates the actual gauge density is still the original product of Wilson weights of all fine faces, evaluated at U=U(V,Q,unused). For fixed V define Z_g(V) as its integral over Q and unused. Both this density and its polynomial gauge-mark integrals are continuous in V (compact domain, finite products). At V=1, all fine links near identity consistent with it have strictly positive density since c(1)>0 and the cutoff is smooth; the conditional fiber normalization is positive. This is a specified continuous disintegration on the open set Z_g>0, not a choice of conditional probability at an arbitrary null point.

The fermionic matrix of Paper.Target depends only on V, so on the free AP V=1 it has the genuine nonzero free massless Pfaffian (even period, actual all-AP free overlap has no zero modes). Its positivity and normalization are those of Step03 and the direct free singular-value proof in ACTUAL_CENTERED_VACUUM_CONTACT. It does not affect this conditional gauge density. The global color SU2 rotation of all fine links preserves V=1 and the whole conditional fiber law. The literal F_p(z) real color vector therefore has conditional mean zero and conditional covariance c0 delta_ab. Indeed an invariant real vector vanishes, and the symmetric real covariance commutes with every rotation in the adjoint SO3 image and hence is a scalar times identity.

Moreover c0>0: the unused-edge witness in §2 belongs to this very fiber; sufficiently small nonzero m^{-1} keeps every face in the positive cutoff, and an open neighborhood in the product Haar fiber has |F_p|²>0 and positive density. Thus its conditional mean of squared norm is strictly positive. In the literal same field order it follows before fermion integration that

    E_g[(F_p.lambda_s)(F_p.lambda_t) | V=1]
       = c0 sum_a lambda_s^a lambda_t^a.

For same chirality at the same site, the literal ordered raw pair on the free regular index-zero V has expectation C_st delta_ab by the actual auxiliary contact rule. The normalized conditional fermion integral of the displayed product is therefore 3 c0 C_st, nonzero for the matching upper-spin pair (or matching lower-spin pair with its sign). No absolute-Pf approximation, no independent physical gauge measure and no inverse at an individual zero mode has been used. The free AP denominator at this V is nonzero and the original full denominator is unchanged.

Native coarse clover on V=1 is identically zero, so the corresponding deterministic coarse clover two-mark product is zero prior to every fermionic transformation. The discrepancy survives on an open V neighborhood: the original conditional gauge normalized coefficients and the finite overlap/Berezin coefficients are continuous at free V, with both denominators nonzero there, and the coarse clover product grows continuously from zero. The original positive physical V marginal has nonzero measure on that neighborhood. This proves an actual necessary conditional *coincident* high-noise mark covariance, even though the single conditional vector mean is zero. It does not settle separated/high-frequency renormalized differences or assert a uniform-in-N lower bound.

In particular the original fine Haar link action and its gauge derivative are not the one-lattice Ward20 Wilson product on V. Their marginal is Z_g(V) and its genuine derivative; the exact coupling of a fine literal mark to internal noise must be retained. An exact conditional scalar pressure or bilinear-only reduction cannot by itself identify this strength-current support. The already derived fixed-V protected scalar derivative/cumulant bounds on the actual hard2 chart are useful but do not supply the whole physical marked occupied normalization.

## 4. A concrete allowed-charge normalization condition on the same native donor

The original all-AP Conservation §5 Theorem 3 constructs a separated divergence-small combination by actual equations (13)–(17); the bare vector hat u from the microscopic x coordinates minus profile v is near S, while the renormalized level-zero vector u is rotated by the original ordered inverses. Do not identify those ratios. Its W tests are the actual finite-degree buffered products, joint-list elementary fields, with fixed period constants, not arbitrary local distributional collisions or an unrestricted unproved M.

The corrected reentry on the admitted same corrected analytic bank is documented in research/u1-formal-jan02 n1/research/u07_literal_observer_mass_20270102/CORRECTED-WARD-DETERMINANT.md blob 67a3b101cf4bed55df3734fdce5ff9639e733214, §§1–4, and ACTUAL-COMMON-LOW-MAP.md blob 4ec6327bf4bf84561e253903432395a9e34a0b13. The same bare physical action and selected compensated lower, true physical reference conversion, actual ordered reading inverses, common b_± and two local projected operators are used there; the missing corrected native all-depth bank remains an explicit antecedent. The corrected bare ratio alpha_eta obeys |alpha_eta|<=1/4. In native Ward20 notation

    S^eta = gamma(F) gamma_mu X,  chi_eta=gamma(F)X,
    T^eta = sum_nu F_mu,nu gamma_nu X,
    S^eta = gamma_mu chi_eta - 2 T^eta.

Define Vcur=gamma_mu chi_eta (not the gauge field V). Then the conserved combination C=S+alpha T satisfies

    C=(1-alpha/2)S+(alpha/2)Vcur,
    u S+v Vcur = [u/(1-alpha/2)] C
                    + [v-u alpha/(2-alpha)] Vcur.

This is exact on the same native microscopic field-order source with a common physical normalization (not a separate normalization for the two structures). It is the ratio of bare cutoff coefficients, not an assertion about u_infty.

Let L_N be the actual measured separated divergence paired with the native opposite-chirality chi probe of CORRECTED-WARD-DETERMINANT §3 / ACTUAL-COMMON-LOW-MAP §4, in their common selected physical units. The donor's genuine fixed-order small-window and transported 24 pair give a nonzero divergence probe for Vcur: the free coefficient +144/(pi^4 |r|^8) per chirality in the stated units is nonzero, and the corrected donor controls its error at a fixed sufficiently late small-scale test after the selected period/volume limits. Thus on the admitted same-bank selected periods this gives |L_N(Vcur)|>=c_d>0 eventually in those physical reference units. The conserved combination has |L_N(C)|<=epsilon_N with epsilon_N bounded by the genuine separated O_d(E_N exp(-c n)), log E_N=o(N^e) on the fixed-ratio plateau, after the same physical normalization; any common b_+b_- and original nonzero test conversions stripped to define reference units must be put back on both terms.

The exact identity yields

    |L_N(uS+v Vcur)| >= c_d |v-u alpha/(2-alpha)|
                        - (8/7)|u| epsilon_N .

So if the current coefficient u in those common normalized donor units grows slowly enough that |u| epsilon_N ->0, vanishing on this actual nontrivial allowed-charge probe requires v-u alpha/(2-alpha)->0. With an unstripped physical factor multiplying the probe, keep that factor on the two sides of this inequality; a ratio conclusion additionally requires the actual lower normalization. This is a concrete nontrivial Ward obstruction to guessing the mixing coefficient from a positive Gram alone, and it does not assume external Z is chiral. In particular the exact common actual read matrices C^i and U=(C^2)^-1 C^1 cannot be replaced by a convenient Gram whitening: a different U would alter the physical insertion and its derivatives. The peer's joint positive Gram and chirality calibration do not establish full finite Z off-block cancellation.

To apply this ratio condition to the original #3083 literal forward J1/J2 requires the actual same-bank bridge for the native clover and all literal marks, including the explicit area/color/field-order factors of §1, the genuine fine conditional coefficients of §3, and the actual current read rows. One cannot use the native divergence theorem directly on literal forward currents just because the overlap kernel uses V. A conceivable proof route is to put the actual difference of the 16-face curvature and four times the single face into the true raw one-slot birth (ACTUAL-MEASURED-RAW-BIRTH.md blob f0fd6e7ac9639345048b7c11209e17ccae2d4d91) and the post-birth zero-reading estimates in ACTUAL-LOW-INTERIOR-MATCH.md blob 7593a55cd99e2c0f603da409f3ba2b7852898751. The exact first curvature jet cancels the constant spin read, but the actual new high-noise source and any lower leakage in subsequent regular/forced returns must be bounded in the same selected ordered inverse and normalized mixed source. A fixed one-step O(1/L) low leakage or a bare O(t) difference does not by itself vanish over increasing depth. That missing actual estimate, including the coincident contact when such probes are required, has not been obtained here.

Independent exact replay verify_hard2_clover_bridge.py checks 216 rectangle/rebase/transport identities across actual even and odd coarse periods with fine side twice them, and 36 strict weak unused-edge mismatches. It does not simulate or assume a selected conditional interacting moment.
