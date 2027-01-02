# Exact actual retained gauge reduction to a holonomy-conditioned affine Gaussian

## Result and limits of the claim

At the original fixed ultraweak terminal family (n=CSide m B of order log^2 x, physical gauge side N=2n), the positive scalar gauge law nu=dim/angle from the actual selected GramM admits an explicit Gaussian approximation **conditional on the four original fundamental holonomies**. The affine Gaussian keeps the true holonomies, exact tree gauge, center seams, original path row coefficients and curvature offset of a typically noncommuting constant-link background. Its Hessian is coercive on the finite pivot-coordinate slice with an explicit polynomial inverse. No infrared/physical gap is assumed. This establishes a source-level same-law terminal gauge approximation with quantitative error, not yet a gauge continuum limit, a positive full fermion law, or the microscopic marked source transfer. In particular the Gaussian covariance at separated scaling points still needs to be analyzed.

Use the previous actual scalar moment proof at 5ec1a647b0e94c39bbaa6b6ccc95099bb8427d46. Let beta be the actual matched coefficient x/2<=beta<=2x, t=temp(x), and d>0 the fixed Clip.direct. All constants below depend only on original fixed setup. In this family t=x^{-1/2+o(1)}, and t divided by beta^{-1/2} grows faster than any fixed polynomial in N.

## 1. Exact background from actual root holonomies, avoiding a diagonalization loss

Let H_i be the actual fundamental root-cycle holonomies `Sods.yolk U i`, for i=0,...,3. The original `Sods.cyc_money` gives ||H_i H_j-H_j H_i|| <= 32 N^2 t on Lace. Its norm is fundamental operator norm; for SU(2), a difference of quaternion matrices has operator norm equal to the Euclidean quaternion difference, also equal to normalized Hilbert--Schmidt norm. Thus the original threshold chord has exactly this convention.

For each H_i write H_i = h_{i0}*1 + vec_i (the imaginary quaternion matrix). Choose z_i=+1 for h_{i0}>=0 and -1 otherwise, including a definite rule at equality. Let theta_i=arccos(|h_{i0}|) in [0,pi/2]. Put
    R_i = cos(theta_i/N)*1 + [sin(theta_i/N)/sin(theta_i)] z_i vec_i,
where the multiplier at theta_i=0 is understood as 1/N. Then R_i^N=z_i H_i and the multiplier lies in [0,pi/(2N)]. Consequently, since the real parts commute,
    ||R_i R_j-R_j R_i||
      <= (pi^2/(4N^2)) ||H_i H_j-H_j H_i||.
No simultaneous diagonalization or Hölder approximation is used. These are Borel functions of the actual holonomies.

Define the field V_H on the SAME physical torus by setting the positive link in direction i equal to R_i, multiplied by z_i just on the actual wrap seam where x_i=N-1. Each root cycle equals z_i R_i^N=H_i. All fundamental elementary plaquettes are exactly R_i R_j R_i^{-1}R_j^{-1} (center seam factors cancel pairwise, also on signed/inverse faces). Thus their chord is <=C t on Lace. On the good holonomy set
    G_s={H: every ||[H_i,H_j]||<=32 N^2 s},
it is <=C s. V_H is not claimed flat. This distinction is essential for central or nearly central holonomies.

## 2. Actual fixed tree, pivot Haar, and exact small coordinates

Use the original `Fixed.Pivots.Tree`, Gen and `Fixed.MatchAngle.rotateSite`. Root paths obtained by its parent recursion are positive decreasing-axis-order coordinate words: parent removes the smallest nonzero coordinate. The path to x has length <=4N and lifts to the canonical nonnegative integer coordinates. On a root axis it is exactly the straight positive path. Let A=zeroLinks(U), B_H=zeroLinks(V_H). Both have value 1 on the actual tree and exactly H_i on the four original generator edges.

The original Sods.paleB path argument applies to these exact root paths, whether or not they coincide with Sods.roller: compare
    D=(tree root path to x) ++ [positive edge in direction i],
    Z=(root cycle i of length N if the edge wraps, else []) ++
          (tree root path to x+e_i).
They have exactly the same lifted endpoint and the same positive-step multiset. Each length <=5N. A bubble permutation transforms D to Z by <=(5N)^2 adjacent interchanges, including any identical-letter swaps as zero differences. A single nontrivial swap changes one elementary face, with unitary prefix/suffix. In the tree gauge the products along D,Z are A_e, wob(H)_e. Therefore their difference has norm <=C N^2 t (same argument also follows directly from the original near_hop proof). For V_H use its actual curvature cap C t, not a flat assumption. It follows
    sup_e ||A_e-B_H,e|| <= C N^2 t.
This is a uniform statement on the literal Lace. In particular for all large x the pivot links have exact unique exponential coordinates
    A_e=B_H,e exp(a_e), |a_e|<=delta=C' N^2 t,
where a_e lies in the normalized SU(2) imaginary quaternion basis. Set a_e=0 on all tree and generator links. The four H_i are fixed; this is not a gauge copy added to the state.

By the actual `MatchAngle.anchor_mp` (a measure-preserving batch changing cotree links with original tree links retained), the transformed coordinates consist of independent product Haar tree links and cotree links. Setting the tree links to 1 is then exact for a gauge-invariant density, and the four generator coordinates H and the pivot coordinates have independent reference product Haar measure. The root-fixed inverse is explicit: reconstruct the original tree transports g(x) from its retained original tree links, set U_e=g(x)^{-1} A_e g(x+e_i). The generator H_i then really is the original root holonomy. No additional Jacobian for the gauge fixing. The original action is invariant by the same `Girt.Zero.thumb` used in shell_angle, and the threshold is gauge-invariant. Thus the positive scalar density in these coordinates has independent original tree Haar factor.

Conditional on H, B_H is fixed. Left multiplication by it preserves Haar for each pivot link. The exact exponential coordinate Haar density relative to Lebesgue measure da_e in the ball |a_e|<pi is (1/(2*pi^2))*(sin|a_e|/|a_e|)^2: the unit S^3 volume element is sin^2 r dr dOmega. The coordinate zero is smooth. All omitted boundary points have Haar measure zero. On the actual Lace chart,
    |log(product_e (sin|a_e|/|a_e|)^2)| <= C N^4 delta^2
      = x^{-1+o(1)}.
The factor (1/(2*pi^2))^{#pivots} is identical for every H, and cancels in all comparisons below. Restore the original Haar tree variable when evaluating a physical gauge-covariant or root-Haar-weighted observable.

## 3. Actual affine quadratic action uniformly accurate on Lace

Work in the above tree slice, or apply the deterministic gauge transformation undoing rotateSite(V_H) to move the background to the constant/seam V_H. This is a fixed orthogonal change of a_e at each link once H is fixed. Define A_H(a)=B_H exp(a). In each original signed channel s, let
    f_{s,p}^0=group.curvature(faceValue(pull s 0 B_H,p)),
    F_{s,p}(a)=f_{s,p}^0 + D_a[curvature(faceValue(pull s 0 A_H(a),p))]_{a=0}[a].
This is the true derivative of the entire pull/signed inverse map including its actual face orientation. Do not assume it is simply a field-independent signed permutation of the identity-channel derivative at nonzero background curvature.

For every based row slot use its actual transport path at the background pull s 0 B_H and its actual endpoint F_{s,p}; let ell^lin_{s,p}(a) be this original row coefficient sum applied to the affine F. The sum is absolutely convergent from the original exponential length budget. Define
    Q_H(a) = beta/(2*#Signed) sum_s [
                  d * sum_p ||F_{s,p}(a)||^2
                  + sum_p ||ell^lin_{s,p}(a)||^2 ].
All coefficients and the whole signed channel average are exactly the original PathData, not a separately fitted Maxwell metric. Q_H is a nonnegative affine-quadratic form.

The literal SU(2) curvature is the vector part of a unit quaternion in normalized Euclidean color coordinates. Indeed the skew part (U-U^{-1})/2 is trace-free anti-Hermitian and lies in the actual SU(2) Lie algebra, so the projection of Gauge.curvature is exact. Gauge.colorMat_norm gives the normalized Frobenius isometry. Thus if r=group.chord(U), ||curvature U||^2=r^2-r^4/4. Actual face curvature is bounded by t on Lace. The face product is a word of four unitary factors, and the normalized quaternion exponential has uniformly bounded second derivatives on the actual small chart, also after signed edge reversal. Its actual curvature differs from F by <=C delta^2. The same uniform bound holds for the actual row ell versus ell^lin: transport along any length l path changes by <=C l delta (finite unitary telescope), and the transported actual curvature is <=t. Thus the row error is bounded by sum |coeff| [C delta^2 + C l delta t] <=C' delta^2, using the actual exponential length budget. In particular ||F|| and ||ell^lin|| are O(t+delta^2), since the corresponding true curvature and true ell are O(t). On Lace all clips use their quadratic branch, all kept tests pass, and all atom masks pass globally. The original cubic/quartic/loop terms satisfy the literal oath/taxY bound. Consequently, uniformly on the exact admitted chart,
    |S(A_H(a))-Q_H(a)|
       <= C beta N^4 (t delta^2 + delta^4 + t^4) + taxY(N,beta,t,C,L)
       = x^{-1/2+o(1)}.
With the Haar Jacobian this gives a single uniform log-density error epsilon_x=x^{-1/2+o(1)} on the actual domain D_H={a: flags(t) A_H(a)=empty} in its actual small exponential chart. No extension of the original S outside that domain is needed.

## 4. Polynomial Hessian inverse on the exact pivot-coordinate slice

Fix H with background plaquette chord <=C t. For a real tangent vector v supported on pivot links, set ||v||_infty=max_e |v_e| and let D_k v be the identity-channel derivative of curvature on all physical faces. The original root paths D,Z of section 2 remain true tree paths in A_H(epsilon*v), since the tree and generator coordinates are fixed throughout. Their product difference has derivative exactly B_H,e v_e (the Z path derivative is zero). We can bound this derivative from the SAME pure-swap telescope, without differentiating an inequality that only held pointwise.

In a positive-step interchange at any intermediate word, write the local two-step product difference as (P-1) times a two-step unitary product, where P is the corresponding actual oriented plaquette. The sign and/or conjugation for reversed face can equivalently be avoided by using its literal oriented plaquette. At the background, ||P-1||<=C t. The derivative of a unitary path of length l is bounded by l ||v||_infty, by the product rule. The derivative of the entire swap difference therefore has norm <=C (max_faces||P'|| + N*t*||v||_infty) for words of length <=5N. For a literal positive face orientation, P' is bounded by C||D_k v||_infty: write P=(p0,pvec) in unit quaternion coordinates. Since ||P-1|| is small, p0>=1/2 and p0 p0'+pvec dot pvec'=0, implying ||P'||<=2|pvec'|. If the swap uses inverse or based-conjugated orientation, the additional derivative of the bounded-length local unitary transport acting on P-1 contributes at most C t||v||_infty; the actual curvature inversion/conjugation identity handles the principal derivative. This extra term is already included in the bound.

Summing <=25N^2 swaps gives for all pivot links
    ||v||_infty <= C N^2 ||D_k v||_infty
                    + C N^3 t ||v||_infty.
The second coefficient tends to zero; absorb it. This gives a genuine finite inverse estimate
    ||v||_infty <= C N^2 ||D_k v||_infty,
    ||v||_2 <= C N^4 ||D_k v||_2,
since #pivots<=4N^4. This is an anchored finite-gauge-coordinate estimate, not an assumed lower spectral gap of an overlap/gluino or physical Hamiltonian.

The identity signed channel, with its strictly positive direct d, is one of the positive summands in Q_H. Therefore its Hessian satisfies
    Hess(Q_H)[v,v] >= c beta N^{-8} ||v||_2^2.
No need for a lower bound on the other row symbols. The affine minimizer exists and is unique and Gaussian covariance eigenvalues are bounded above by C N^8/beta.

## 5. Good holonomies and full Gaussian truncation removal

Choose s=beta^{-1/2} N^3. Then s/t->0 faster than every fixed inverse polynomial in N. The actual scalar exponential moment of the preceding packet yields
    nu(max_p r_p>s)
       <= exp(C(N^4+log x) - beta*d*s^2/4) <= exp(-c N^6).
By the actual root commutator bound, nu(H notin G_s)<=this same quantity. On every H in G_s, not merely those witnessed by an existing field, the constructed V_H and B_H have curvature <=C s. They have the correct fundamental H and belong to the original Lace for sufficiently large x. These holonomy conditions are Borel.

For H in G_s, Q_H(0)<=C beta N^4 s^2 by the same row budget. At its minimizer a_* the value is no larger; the direct identity channel implies ||f0+D_k a_*||_2<= C N^2 s. Since ||f0||_2<=C N^2 s, the newly proved inverse estimate gives
    ||a_*||_infty <= C N^4 s.
This is much smaller than t. For each H in G_s the actual chart D_H contains the complete pivot ball ||a||_infty<=c0 t for a fixed sufficiently small c0: a four-link product can change by at most C||a||_infty, and B_H has curvature <=C s <<t. Tree/gen links are unchanged. Thus the full affine Gaussian with density exp(-Q_H) on all R^{3#pivots} puts all but
    C N^4 exp(-c beta*t^2/N^8)
of its mass inside D_H (use its component centered Gaussian variances and a union bound). This bound is superpolynomially small in x because beta*t^2=exp(2(log log x)^2) up to a fixed matched-factor, whereas N^8=O((log x)^16). No truncation independence or Gaussian approximation outside the physical chart asserted.

Let Z_H be the exact original fixed-H pivot integral on D_H, with the common constant Haar chart factor removed, and G_H the finite full Gaussian integral of exp(-Q_H). With eps_x above and tail eta_x, uniformly for H in G_s
    e^{-eps_x}(1-eta_x) <= Z_H/G_H <= e^{eps_x}.
This follows from the exact pointwise density comparison on D_H and the Gaussian tail only. Also, conditional original and full Gaussian pivot laws differ in total variation by O(eps_x+eta_x). It follows by ordinary normalized mixture comparison, keeping the original four-H Haar measure and original independent tree Haar, that the actual scalar nu is within
    O(eps_x+eta_x+exp(-cN^6))
in total variation of the explicit auxiliary law obtained by integrating G_H dH on **G_s only**, then sampling its affine Gaussian and the original tree Haar, and reconstructing the physical exponential link field. One can first make the comparison in the actual (H,a,tree) coordinates, then push through the common reconstruction. This does not assert that extending the Gaussian H integral to bad H is harmless. The physical density outside G_s was controlled with the actual prior; no replacement estimate for those Gaussian partition weights is used.

On Lace the physical coefficient weights of any fixed collection of canonical curvature factors are x^{o(1)} by the earlier actual weighted graph bound. On the complementary field space they are bounded by a fixed power of x times powers of N. Both the Gaussian outside-Lace probability and original bad-holonomy probability above are superpolynomial in x, so the same uniform errors permit this weighted replacement with the actual finite signed Wick mixture (the latter's actual finite-rank coefficient and pairing bounds are at most fixed polynomial in side). At such use keep the original gauge field reconstructed from (H,a,tree), original root Haar and weight and fermion selector; never evaluate the curvature weight on the bare background V_H unless deliberately extracting its affine constant part. Division by the original terminal physical denominator uses its actual polynomial-relative goodShare; this result does not establish positivity of the full signed numerator.

## 6. What remains and why the constant offset matters

The Gaussian is affine and constrained, not the unconditioned translationally invariant free Maxwell law. For example take noncommuting constant links U_1=exp(a X), U_2=exp(a Y) for orthogonal normalized Pauli generators, all others identity, with a=(beta*N^4)^(-1/4). The exact plaquette chord squared is 4 sin^4(a). Its full curvature is constant of order a^2 on the only active plane. Based transport across a path of length l differs from identity by <=l*a, so the leading original row is the actual symbol0 times this curvature with error O(a^3); the exponential row budget controls that error. The true PathData.metric_zero therefore gives direct+row quadratic equal to one half the curvature norm square per site to leading order, with only O(a^5) remainder in the squared action, including the signed average. The uniform atom/taxY errors vanish. The actual scalar action tends to 2, although the naive linearized curl about identity of this constant link field vanishes identically. This is on Lace, since its curvature is much smaller than t, and the field-specific canonically scaled constant curvature (R^2/g)*a^2 is O(R^2/N^2) and tends to zero in Yard. This is a counterexample to a uniform identity-background quadratic approximation, not a claim about its integrated probability or continuum failure.

Remaining mathematical work: analyze the affine covariance/mean with the true generator constraints and holonomy mixture, and show the appropriate separated/smeared gauge curvature scaling limits under the same actual fermion weights. The exact constant-mode decomposition above supplies a way to do it without assuming uniform ellipticity in an unconstrained gauge-field space. The microscopic marked source transfer and full original score gates remain open.

## Diagnostics and immutable source pins

verify.js checks 51,882 deterministic numerical quaternion/root/tree/path instances (not a proof or Lean receipt), including the exact root holonomy, commutator upper factor, chord/curvature identity, original descending-axis tree/generator conditions, and finite-difference comparison of the D/Z path derivative on the fixed pivot slice. The analytic proofs above do not rely on those tests.

SHA-256 of original local author overlay:
- YM/CF/Sods/Toss.lean c04e407933f5ef7e4875d8ad8a195de2153f0c1989c9a6f641164bd12a5d0055
- YM/CF/Fixed/Pivots.lean d34c1e0c61a247f32024c887777475bdec939b1d6be9c14003f035c3e9a4adee
- YM/CF/Fixed/MatchAngle.lean 14fd5d48dbaedef4fda8d4b7a04814b16552ab306e11d6b50eccf8105f925690
- YM/CF/Cubes/Refine.lean da6cbc9e3d13223efa7e4212f6b038a37d66bc6db47b8457ca328c25cb0ba2db
- YM/CF/Matter/Rep.lean 4433138827fe428d13425c301da2ff00a125324fe80f96a44be34db337882cab
- YM/Gauge/MatrixGroup.lean dfa5f7411b6482cfe2544a58677ecabf9e484b390520736ca0a18daf8dd006cb
- YM/Gauge/Colors.lean 9dd9912e7f59a397d51f1d2aa815c2cb712e867dda5eb2f959db223e10204108
- YM/Gauge/Curvature.lean 631d32b68aa692596685e10fffd9b48a6a2d4af00b5d5365f47e7aff19711874
- YM/RG/PathActions.lean 21db63532bea3b8910722447910c3084354ab9a843420b80f165d49b97dec9d7
- YM/CF/Graph/Dash.lean 398df98adc5114925b7922279f86e6a5366c8f2e5c0650389361632cf425c49f
