# Actual Wilson mass-source slice residual, its gauge variance, and soft curvature matching

D06 Issue #300 / PR #303, original Wilson–Majorana, human Renko6626. Input `1cf60f99e9fe3575bd176d4dd0776a9a8c9b934f`. Native Dot root, native Astra fock_tangent (actual complementary Fock trace and weak-slab obstruction), source_dispersion (actual two-soft-momentum matching); distinct proof and finite review. No Codex. This isolates a genuine gauge-dependent scalar part of the mass source in the canonical positive transfer; it cannot be removed by a fiberwise Fock commutator and global centering. We prove its actual unweighted thermal variance has a polynomial-logarithmic lower bound, and separately identify the invariant leading soft-source vertex. No lower bound for the total residual on the physical middle spectrum, no D06 closure.

## 1. Exact slice mass normalization and a necessary scalar part

Same native original compatible even torus N, V=N^4, V_s=N³, beta=4log N/K, a=P/N, strict real subpole common selected strip (the estimates below are uniform there), all-AP signed normalization as in PR53@548321c0d44bf166c895ad11d69bf25978425a54, critical_mass_subpole_signed_chessboard.md blob f2f17d338387bba7ef075c905fcffe116fae9151 Eq(1)-(5). Keep one adjoint Majorana. Use actual midpoint transfer X of R89 [axial_transfer_dyadic_decay.md](axial_transfer_dyadic_decay.md), blob 96e4ef7fe389879ec7360f227d3af72d4ff88517, with no change in projection or seam.

Use pinned `n1/research/stage25_20261124/source_transfer_theorem.md` @dca73e7869c364b5a1a712f1da1ce65a6974ef6a blob 75324f1cb1179284b54652d2eb2dc8f16e2087a5 Eq(3)-(8),(19)-(25), physical coherent source factors, and owner `n1/research/openai_november_reproduction_20261201/majorana_elimination/signed_scalar_susceptibility.md` @026868f6d646f1f81d6fb867048f63acaa0fe013 blob eecb9d86fa26505c8309a86e16ac64873b96a35d Eq(3),(4), "All local scalar sources". The owner's normalized bare mass coordinates (fixed temporal hopping) are x=1+m, B=x I+W_s=(x+3)I−(1/2)sum_{j=1}^3(T_j+T_j^*), one-body dimension q=6V_s, real spatial shifts with AP signs. Onsite **additive** real f changes B to B+epsilon f (multiplying the scalar f_y on all six spin-color indices); if using the owner's logarithmic coordinate use f/x in that derivative. We normalize f(y)=cos(2pi y_1/N)/sqrt(V_s) for the witness and actual variance. This is one of the two real transverse profiles of scalar_time_moment.md Eq(1), divided by sqrt(V_s), not a different physical source.

In the native local Fock density C=v F_m (spatial gauge multiplier v), the two pairing shears and gauge multiplier are independent of onsite mass in these coordinates. Its middle positive operator G_B=det(B) Gamma(B^-1) identifies by the **fixed** complementary-basis map with the exterior representation Gamma_h(B^T) on hole modes (including every hole sector). Thus C=v S G_B S^* for an invertible mass-independent shear S. The owner exact polar X=L^*G_B L uses L=S^* v^1/2 K_beta^1/2 on neutral physical Hilbert space, with the Gauss projector understood there. At finite N, X=Tr-class positive, K_beta is injective (all Wilson character coefficients strictly positive, source_transfer_theorem Eq25); v, S, G_B and their inverses are bounded at fixed N, gauge-equivariant. K_beta^1/2 has dense range and is injective on the neutral subspace. Therefore the polar G_B^1/2 L=U X^1/2 has unitary U on that subspace (operator and adjoint both have trivial kernel), not a finite rank projection onto an ad hoc low Fock sector.

Differentiating the actual complementary exterior power at the mass base gives the exact local normalized additive insertion
```
 M_f = G_B^-1/2 (partial_f G_B) G_B^-1/2
     = dGamma_h[(B^-1/2 f B^-1/2)^T].
 A_f = X^-1/2 (partial_f X) X^-1/2 = U^* M_f U.
```
The first equality is the owner's complementary-minor derivative; the second is its polar on the support (here bounded forms extending to the Hilbert space). Spatial gauge multiplication by a scalar commutes with G_B, S and v, not in general with K_beta. There is no replacement of M_f by a naively moved occupation operator. At every held spatial gauge configuration the uniform trace over the *entire* Fock space dimension 2^q satisfies
```
 c_f(U_links) := 2^-q Tr_F M_f = (1/2) Tr_1(B^-1 f)
               = sum_y f_y g_y(U_links),
 g_y=(1/2) tr_(6 spin-color) B^-1(y,y).                  (1)
```
Each one-body diagonal index is present in exactly 2^(q−1) occupation subsets; off-diagonal insertion has zero trace. Equivalently det Gamma_h(B)=det(B)^(2^(q−1)). Thus even before the hole polar,
```
 2^-q Tr_F[C^-1/2 (partial_f C) C^-1/2] = c_f
```
by cyclicity and mass independence of v,S. For any anti-Hermitian Fock multiplication tangent D_f(U) (or any operator on the fiber), the relative commutator C^-1/2[C,D_f]C^-1/2 has zero full Fock trace. In an attempted split partial_f C=[C,D_f]+C^1/2 R_sl C^1/2, necessarily
```
 2^-q Tr_F R_sl=c_f,    ||R_sl−s I|| >= |c_f−s|
```
for every scalar global centering s (real if Hermitian). This is *full fiber* trace, not a trace in the Gauss-projected thermal state. The physical insertion exactly splits A_f=U^*(c_f I)U+U^*(M_f−c_f I)U. The first is a real gauge-only multiplication transported by the true polar; its weighted thermal mean/square are the actual original one-slice gauge moments: for any scalar g on the slice, L^*G_B^1/2 g G_B^1/2 L is the true gauge-only insertion, and U^*g U composed twice is U^*g²U. This uses unitarity just proved. It does not separate covariances of the two parts of A_f (they may cancel).

## 2. Exact loop curvature character of the trace and weak-field obstruction

Since x is in a fixed compact interval about 1, the spatial inverse has a dimension-independent positive-coefficient walk expansion:
```
 g_y = (x+3)^-1 sum_(n>=0)[2(x+3)]^-n
                  sum_(gamma:y->y, |gamma|=n) sigma_gamma Tr_Ad U_gamma ,
 rho=3/(x+3)<rho_0<1 .
```
Spin multiplicity two cancels the factor 1/2 in (1). AP signs sigma_gamma occur only for winding, so for n<N every coefficient sign is +. Absolute path sum at length n <=C rho_0^n. All uniform estimates below also hold in the AP spatial directions. Define g_flat on identity links, translation exact; infinite-constant bulk trace coincides up to O(rho_0^N). For contractible loops all traces <=3, and their exact deficit is J_p=3−Tr_Ad U_p for a plaquette. In particular
```
 g_flat−g_y >= c sum_(rooted adjacent elementary spatial plaquettes p) J_p
                     − C rho_0^N .
```
Keep at least one chosen oriented four-step rooted loop per distinct plaquette, whose coefficient is [16(x+3)^5]^-1. Conversely every nonwinding short loop of length n admits a spatial plaquette filling with at most C n² factors by coordinate step rearrangement and cancellations. The distance of the used plaquettes from y is at most Cn. For conjugated adjoint rotations, telescoping gives ||R_gamma−I||_F²<=(#factors)*sum ||R_p−I||_F²; J_gamma=||R_gamma−I||_F²/2. Using the geometric walk weights, and sending all n>=cN to the exponentially small error, gives
```
 |g_flat−g_y| <= C sum_(spatial p) exp(−c dist(y,p)) J_p + C exp(−cN).
                                                               (2)
```
This is a genuine center-blind, exponentially local gauge scalar (not the full q_r). Native R84 [center_quotient_covariant_transport.md](center_quotient_covariant_transport.md) blob cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9 §1 actual mu_r fixed-plaquette moments E I_p^k<=C_k beta^-k, with J_p=4(1-c_p²)<=8I_p, imply E|g_y−g_flat|^k<=C_k beta^-k+superpoly by weighted Jensen. This local moment does not bound the collective variance at physical momentum.

The necessary trace residual can be large *even on weak fields*. Compare identity links (c_f=0 because sum f_y=0) to the following deterministic legitimate SU(2) spatial history. Let theta=beta^-1/4 and w=ceil(beta). Direction 1 identity, direction 2 constant exp(i theta sigma_1/2), direction 3 exp(i theta b(y_1) sigma_3/2), with b=1 on the negative cosine half away from two transition strips width O(w), b=0 on the positive half away from strips, interpolate periodically with |b(y+1)−b(y)|<=C/w. One may extend identically in time with temporal links I. All link logs are O(theta); all plaquette angles are O(theta²) (constant 2–3 commutator or interface angle theta/w). For the constant rough bulk the fundamental commutator half trace is exactly 1−2 sin^4(theta/2) by quaternion multiplication; adjoint trace deficit=4[1−(1−2 sin^4(theta/2))²]>=c theta^4. A single four-step plaquette term hence lowers g_y in infinite constant rough bulk by >=c theta^4 relative to flat; every other closed walk has same sign and nonnegative deficit. In flat b=0 bulk all contractible holonomies identity even though direction 2 is constant. Exponential locality of the walk series bounds the deviation from the respective constant infinite-bulk values by C rho_0^d at distance d from a transition, plus winding error. Summed with |f|<=V_s^-1/2, this contributes O(w sqrt N) from interface strips and tails. The negative cosine half has sum |cos|>=c V_s beyond strips. Thus
```
 c_f(U_weak_slab)−c_f(I) >= c theta^4 sqrt(V_s)−C w sqrt N
                        >= c' sqrt(V_s)/beta             (3)
```
for large running N. All plaquettes are O(beta^-1/2) from I and all links small O(beta^-1/4). No large center/toron rough chart needed. Equation (1) then forbids a fiber commutator plus global identity centering with a uniformly small normalized residual: one of these two legitimate histories has ||R_sl−sI||>=c sqrt(V_s)/beta for any s (N^(3/2)/beta diverges). This is only a deterministic all-field method obstruction, not a thermal spectrum or continuum nonexistence claim.

## 3. A genuine non-negligible actual gauge scalar variance

We strengthen (3) by proving a polynomial-logarithmic lower bound under the actual strict-subpole gauge marginal, not just a rare artificial fixed history. The lift to the transported scalar identity part in A_f will follow from §1.

Use literal positive compressed original law mu_r from R78 (blob 69cec95f49d52927e6a12e564e7cd27e2de68d43), range R=Cr, d~beta³logbeta, r~beta²logbeta. For a change of a **single** fundamental link, D−D' has fixed rank (endpoint spin-color rows), ||D||,||D'|| bounded, rank(D^*D−D'^*D') at most twice. The R88 [actual_point_to_set_entropy.md](actual_point_to_set_entropy.md) blob 1bb8327d30bf2bf15093d0ae8a1da4642cb2a4e4 monotone regularized-log trace count and uniform compression bound apply without a gap, giving oscillation of F_r in that one link <=C log d+superpoly, for every fixed exterior. Hence relative to the pure Wilson one-link conditional density at that held exterior, the normalized mu_r conditional is bounded below by d^-C (absorb errors). For any scalar function H of the link and exterior, its actual conditional variance >=d^-C times its pure conditional variance, since variance=min over constant centers of the second moment. No comparison of full-volume measures.

Let n_c=ceil(beta²) and truncate each g_y walk sum at length n_c. Uniform sup |c_f−c_f^trunc|<=C sqrt(V_s) rho_0^n_c, superpoly. At a chosen spatial directed link e, derivative of order k=1,2,3 of c_f^trunc with a fixed unit group-generator is bounded by C_k/sqrt(V_s), all fields. Indeed only words that visit e matter. For length n such roots number at most C(n+1)^3, occurrences produce at most C_k n^k bounded products, and sum of geometric weights per root <=C rho_0^n. The tail beyond any fixed n_0 therefore has derivative bound C_k sum_(n>n_0)(n+1)^(3+k)rho_0^n/sqrt(V_s), which can be made an arbitrarily small fixed multiple of 1/sqrt(V_s), uniformly in cutoff and held exterior.

Choose e in a region cos(2pi y_1/N)>=1/2 at time zero, e.g. in spatial direction 2. In a fixed neighborhood of e, every root of a short walk (n<=n_0 fixed) has f>=c/sqrt(V_s) for large N. In flat gauge, under varying e by a fundamental one-parameter subgroup, its holonomy in each such loop equals exp(m_gamma t X_ad), m_gamma signed occurrence count; its trace second derivative at t=0 is −m_gamma²||X_ad||_F². All short (nonwinding) coefficients positive, and at least one four-edge loop has m_gamma=1. Thus the short-walk Hessian of c_f along that fixed generator <=−c_0/sqrt(V_s) with c_0>0 independent of n_0>=4. Choose n_0 large fixed to pay the derivative tail by c_0/4. Continuity for the finite short loops on a fixed near-identity local chart yields the same strict negative Hessian <=−c_0/(2sqrt(V_s)) in that chart (shrink threshold by fixed amount), including fixed small variations of pivot. This is a deterministic source Hessian in a specified gauge frame, not a Hessian of the measure or a flat full-volume assumption.

At each e, use a fixed simply connected 4D box containing all short-walk reads and Wilson staples around e (time-direction staple included). Let G_e be the event on **held exterior** that filling only e can make sum of fundamental plaquette deficits in the box <=epsilon_0 (fixed small threshold). Actual fixed-plaquette moments imply P_mu(G_e^c)<=C/ beta, since the actual filling is one candidate. On G_e choose such a completion and a finite rooted coordinate-tree gauge; every internal link then differs from identity by O(sqrt(epsilon_0)) from a bounded plaquette filling (fixed coordinates). This chart is used only in the conditional fiber, so no global choice or probability of a simultaneous full weak chart. When e varies hold the chosen gauge frame. Pure Wilson single-link conditional has density proportional to exp(beta Re tr(H^* u)/2), the sum of six neighboring staples H near 6I in this frame; its maximizer u_* near identity (orientation sign may be absorbed in H) and ||H||<=6. Hence u_* and u_* exp(±beta^-1/2 X) lie in the local chart, with Hessian above along the curve. The symmetric second difference gives
```
 c_f^trunc(u_+)+c_f^trunc(u_-)−2c_f^trunc(u_*) <=−c beta^-1/sqrt(V_s).
```
Thus one of u_± values differs from the center value by at least c/(beta sqrt(V_s)), without requiring the linear slope small. Uniform first derivative bound C/sqrt(V_s) shows fixed small-radius c' beta^-1 Haar caps around these two tested points still have separated values by c''/(beta sqrt(V_s)). Every point in either cap has distance O(beta^-1/2) from u_* and exponent within O(1) of maximum; normalization upper by maximum and normalized Haar cap mass >=c beta^-3 give pure probability >=c beta^-3 for each. Pair formula Var(H)=.5 E(H(U)−H(U'))² then gives pure variance >=c beta^-8/V_s. Therefore actual conditional variance at any good exterior is >=c d^-C beta^-8/V_s. Constants only depend on the native strip and finite short chart.

Choose spatial pivots on the fixed time slice, all in the positive cosine bulk with spacing >=C(R+n_c), avoiding seams with compatible periodic gaps. Elementary spacing grid gives J>=c V_s/[C(R+n_c)]³; all complete interactions of mu_r and all retained source walks read at most one selected pivot. Given all unselected links, the actual positive finite-range mu_r conditional factors over selected links independently (each factor of its log density sees at most one). Also the truncated c_f is a sum of a held constant and individual pivot functions. Thus its conditional variance is the sum of their variances. Each G_e reads only fixed local exterior (no other selected pivot); linear expectation counts good pivots, no simultaneous-good assumption. Total variance now yields
```
 Var_(mu_r)(c_f^trunc) >= c [V_s/(R+n_c)^3] d^-C beta^-8 / V_s
                       >= c beta^-C_1 .
```
Here C_1 is a finite fixed constant (absorb logbeta powers), not optimized. Transfer to full c_f costs superpoly by the uniform truncation and sup O(sqrt V_s). Bounded-moment transfer back to original normalized signed ALL-AP vacuum via R78 costs superpoly even with V_s polynomial prices. The actual one-slice gauge-only marginal functional is positive on nonnegative scalar readings by §1/positive trace, and the represented square of c_f is exact, so
```
 Var_(actual thermal X^N/Z)(U^* c_f U)
       = Var_(original signed gauge reading)(c_f) >= c beta^-C_1.    (4)
```
This rules out discarding the isolated scalar piece on the grounds of an o(a) unweighted thermal second moment (on either logarithmic calendar beta^-C_1≫a). It is **not** a lower bound for the total centered A_f or any chosen residual after combining its traceless piece/electric commutator. In particular it does not show (4) is carried by the physical middle gap ratio. Pair cancellations and source-specific spectral location remain to be controlled.

## 4. Actual two-soft-momentum mass-source vertex and smooth-history matching

This independent positive source-specific estimate is at the flat field, not a measure comparison. Use q^r=q_{r,x} of R78, real, gauge invariant, complete read Cr, all-field sup S=O(beta²). Its grouped k-direction derivatives for fixed k cost C_k S r^k (R78 grouped analytic norm, and [tag_free_scalar_loop_source.md](tag_free_scalar_loop_source.md) blob fd8aa019f493e7d961c0c9464f3b481d9f014512 §2). At flat q_r first derivative vanishes (global adjoint conjugation has no fixed vector). Center x=0; use oriented unit-link exponential coordinates on their midpoints and color generators T_a. Let H_mu,nu^(ab)(p,q) be the Hessian at identity tested against link directions T_a e_mu exp(ip·(y+mu/2)) and T_b e_nu exp(iq·(y+nu/2)). This is the analytic multilinear extension of the finite Hessian; p,q independent real continuous (not just opposite), on a contractible read box.

Global color forces delta_ab. The exact gauge invariance differentiated at flat implies lattice Ward transversality: for any infinitesimal site gauge direction eta the pure-gauge link tangent eta(y)−eta(y+mu) pairs to zero with the Hessian against any other direction (the term with first derivative is zero). Plane-wave eta at the local sites can be extended arbitrarily outside the complete box, so for continuous momenta
```
 sum_mu 2 sin(p_mu/2) H_mu,nu(p,q)=0,
 sum_nu 2 sin(q_nu/2) H_mu,nu(p,q)=0 .
```
Choosing p nonzero along each individual axis and taking limit to zero proves H(0,q)=0, similarly H(p,0)=0. Full coordinate inversion sends each link generator direction to minus itself at the inverse midpoint so H(-p,-q)=H(p,q). The (1,1) Taylor tensor is separately alternating in each link-index/momentum-index pair by the Ward equations at lowest p or q order. Every coordinate reflection (actual Pin symmetry R89) forces a plane pair coefficient to zero unless the two unordered planes coincide (an unmatched axis flips sign). Coordinate permutations equalize the six diagonal plane coefficients. Thus
```
 H_mu,nu^(ab)(p,q)
   = delta_ab kappa_r [ (p·q) delta_mu,nu − p_nu q_mu ] + E_mu,nu^(ab),
 |kappa_r| <= C S r^4,
 |E| <= C S (1+r)^6 |p||q| (|p|+|q|)^2                 (5)
```
for p,q near zero. To justify the remainder, write H by double integral of its mixed p,q derivative (H vanishes on both faces); inversion kills its first jet at (0,0), and four momentum differentiations total cost O(r^4) on the grouped O(S r²) Hessian because all read midpoints are within Cr. This proves the uniform bound for the exact finite vertex; separate scalar gauge source q_r need not be a bare plaquette.

Let e_clover,x sum over each of six unordered planes the average fundamental plaquette energy (1−half trace) of the four quadrants rooted symmetrically at x. Its leading two-soft Hessian is the same invariant F² jet with a nonzero fixed coefficient (linearized closed plaquette is the oriented lattice curl, halftrace energy quadratic). Choose the coefficient matching (5); the difference q_r−b_r e_clover has quadratic soft vertex with the degree-four remainder (5), with |b_r| polynomial in beta. This is a **matching insertion** with an explicit restored e_clover component, not dropping or modifying a physical source. For any fixed smooth continuum connection A on a guarded chart with bounded derivatives through order six, use actual path holonomies at fine scale s from x+sy to x+s(y+mu), with |s|r sufficiently small. In radial gauge at x their Lie algebra logarithms start with s² y^i F_i,mu(x)/2 (sign convention for parallel transport cancels quadratic), plus higher-order terms. The first flat q derivative vanishes, so the quartic s term is exactly the invariant curvature-squared tensor determined by (5) (linear midpoint fields are obtained by momentum differentiation at zero). Inversion makes q on this path an even function of s, so the fifth order vanishes. Differentiating the path transport ODE gives fixed j-th derivative along s bounded by C_(A,j)(1+r)^j for j<=6; composing with the grouped q derivatives gives sixth-order bound C_A S(1+r)^12. Hence on this **smooth-history class**
```
 q^r_x(U(a))=q^r(I)+c_r a^4 sum_(mu<nu) ||F_mu,nu(x)||²
                            + O_A(S(1+r)^12 a^6).
```
After engineering a^-3 the leading term is O(a polybeta), next O(a³ polybeta); in the matched clover difference the leading is removed. This does not establish that the rough quantum gauge law is uniformly smooth, does not estimate hard/soft or hard/hard vertices in the actual fluctuating measure, and does not imply the unresolved H3 covariance. It identifies the source-specific coefficient and the exact obstruction to treating the scalar as an arbitrary anisotropic quadratic soft vertex.

## 5. Remaining transfer target and scope

The actual axial spectral DD D_a in scalar_time_moment.md (blob 52c8fa82149030dbbca621587a5b483aca991637) Eq(3) and scalar_spectral_tail.md (blob 6533adfd699511f8d270b5ea3ea1d3828ce4f724) still needs source-weighted middle gap (a² static mass). For a canonical split partial_f X=[X,B_f]+X^1/2 R_f X^1/2, the exact [X,B_f] contribution relative to X^{1/2} has |A_ij|²=s|B_ij|² with s=(1−r)^2/r. A local C tangent becomes accompanied by two [K_beta^1/2,B_f] terms and its true occupancy residual; neither the diagonal/equal-Fock trace piece (1)-(4) nor its correlations with traceless pieces can be silently discarded. The unweighted lower bound (4) is not the required weighted thermal low-gap estimate, and one-axis DD recovery would itself not close all-axis H3. The soft matching (5) identifies only low-low local vertex; need actual same-law control/tensor cancellation of hard gauge fields or a weighted neutral transfer/source estimate. This is a source-specific limitation and supplier, not D06 failure, route switch or new G.

Live main 1617836c3360bdd26a4ec40f516f9c2bcb6b3332, D06 Issue #300 Renko6626 open and PR #303 no comments. Donor PR #268 08342c64ae50a1df9e0898d190ebb0d902dc4e23 adds overlap-only b02_native_flat_deep_positive_mass_interval_0242.md blob b242e7bb8af175adfca9f9ba577c101dc0c94d78: finite fixed noncommuting seam contrast survives positive native overlap mass interval via two-ended free resolvent/four-row drift; no actual Wilson or typical-field supplier. No scores, other owners, or G edits.
