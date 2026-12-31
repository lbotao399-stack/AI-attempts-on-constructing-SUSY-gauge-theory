# True flat-coarse Ward fluctuation lower bound and centered Gaussian contact reference

Issue #143 / PR #208, Wilson–Majorana C15. Human operator Renko6626; ChatGPT Dot (RenkoC137), Astra research. Source pins: actual October yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464 (YM/RG/{Patch,Block}.lean, branch covariance, actual product Haar, actual pressure/Intake); W5 bare a901387556ac578738baa8c5e0c5360bcc865656, complete source norm 8014eea95b68db9e201be6f1b2e8929e86e68a15; actual Ward stage30 82be13a88f2fc0b8f30fa39f2201da0fc538b63f. Prior independently audited #09 gauge_fixed_rough_boundary.md §1, dense_rough_marginal.md §6, replica_switch_rough_path.md §2, clean_box_harmonic_transport.md §§1–3, clean_conditional_exit.md (4), ward_warm_source_obstruction.md (in current science; local prior draft). No change of physical normalization or source radii.

**Result.** On the actual bare FIRST Wilson–Majorana conditional law at exactly flat coarse target V=I, at fixed L,J,p and admitted mass, for an explicit admissible family of growing periods with N log(beta)=o(beta^(1/5)), the full normalized conditional current-current source contact does not vanish as beta→∞ at fixed positive current radii. A direct local two-shift argument proves this without global Fisher control. More strongly, the actual full conditional degree-two contact has a deterministic non-small centered Gaussian fluctuation reference with exponentially decaying endpoint kernel and a vanishing rooted endpoint error. This is an actual integrated failure of a zero-flat-reference vanishing price, not a refutation of W5's more general compensated reference or #143. No arbitrary fixed V, arbitrary large-volume rate, all-order #144, full physical W/J, or effective trajectory claim.

## 1. Full normalized law and admissible volume regime

Use the true normalized positive bare conditional law of original Wilson density times bare Pfaffian f_m times tagged noise at fixed V=I. Bare signed mass |m|≤min(1/2592,gamma), gamma=2/[L³(L²−1)], M=D_W+Q^TQ as in W5; Re M≥gamma, ||M||<10 on all compact links. Physical Ward g=2/sqrt(beta). Fix L≥3 odd, actual patch J, p>0, original branch cutoffs/receipts, a fixed allowed actual forest cell shape/local geometry and fixed level constants. Let N be number of coarse sites, n its period side (or comparable actual periods). The coordinate family is the exact original cell-root forest slice (non-tree residual links Z; tree links I), independent product probability Haar, independent original uniform tag seeds and independent rooted-H rotations as in prior quotient. V=I implies literal replica all I. H-invariant Ward sources may be evaluated on Z; no charged H averaging is lost.

Take actual beta in Intake window and a family of compatible actual periods with the nonwrapping/read lift receipts of the original geometry, and N log(beta)=o(beta^(1/5)). Such a fixed-level family satisfies all stated size inequalities by taking admissible coarse side n comparable to a sufficiently large fixed multiple of B=radiusB x~(log x)^2 and rounding upward to the permitted odd-ratio/thermal period multiples (including original schedule denominator if applicable), with fine side L*n. Equivalently choose a compatible period subsequence and delay x with B comparable to a suitably smaller multiple of n. All our analytic conditions are explicit; no assertion every originally issued arbitrary calendar realizes this density of periods or that an external schedule has been changed. Fixed stage means betaF=x+fixed(L), beta~betaF, so B polylog(beta). In this family N=O(log^8 beta). It serves as a genuine admitted-size subfamily, not a uniform claim for all volumes; if a specific separate calendar additionally requires larger n, test the displayed condition on it.

### Same-V global clean concentration from actual exit payment

Apply clean_conditional_exit.md (4) with A=all coarse primitive blocks, no held exterior, v=N, s_o=0. Its deterministic witness reconstruction is local and uniform for every original tag, so no held-only witnesses remain. This is the actual same-V normalizer, not joint coarse marginal rarity. For a small chord threshold t and trial epsilon=beta^-1/2 it gives

    P_nuV(some residual chord >t)
      <= exp[-beta c_* t² + K N + C_f N
                       +4L⁴ N (log(12pi)+(3/2)log beta)]            (1)

where c_*>0 and K,C_f fixed local geometry constants. Trial all links near I, tag seeds unrestricted, actual f ratios bounded by per-link telescoping. For any fixed sufficiently small t0 this is <=exp(-c beta) eventually in the displayed volume family. For r=beta^-2/5 and t=r/2, since log angle >r implies chord≥r/2 at small r, define Omega_r={all residual log norms≤r}; then

    P_nuV(Omega_r^c) <= exp(-c1 beta^(1/5))                         (2)

eventually, since N log beta=o(beta^(1/5)). This follows directly from (1), not an assumption of pointwise small posterior at arbitrary rough V. The constants in (1) come from bounded-size local witness read sets and per-link Pf estimate; taking A whole lattice only changes N, which is already in every entropy/energy term. All actual period lifts remain injective for the fixed-radius witnesses; torus wrapping global loops are irrelevant to local reconstruction.

## 2. Direct actual local two-shift lower bound

Pick two distinct spatial axes m,n and fine x on positive m-face of a cell, away from seams; x+n still on that face. The positive link e=(x+n,m) crosses two cells, hence is always free in the original forest; it appears exactly once, negatively, as the opposite edge of the first clover path for F_mn(x), no other clover leaf at x. Holding all other residual links fixed, that leaf is P=A Z_e^-1 B, the other three independent of e. Write P=q0 I+2 sum q_a T_a (T_a=-i sigma_a/2). The real clover color vector C=F_mn(x) is q_vec/2 plus a fixed exterior vector.

Let Omega be a fixed product small chord neighborhood from (1), with t0 chosen sufficiently small that any leaf holonomy has q0≥3/4 (all four links near I). Enlarge to a fixed small outer neighborhood strictly within the actual clean frame/predictor analytic domain of clean_box_harmonic_transport §1. At flat target and within this outer neighborhood, the actual literal usesMin and usesBest hold in every read patch; unique min/best analytic and independent of tags. Thus actual frame/predictor masses are uniform over their original finite labels, sum to one and leave exactly the original pin potential H=S_W_sumprice+p sum_b price(P_b) (where beta S_W_sumprice is original Wilson action; Ward S_W=4 S_W_sumprice). No tag prefactor or mixture approximation; noise normalizers constant in Z. On this domain, the true normalized marginal density w with respect to product Haar on residual links is proportional to exp(-beta H) f_m. The original random rooted-H rotations cancel only because scalar weights and physical currents are H-invariant.

For one fixed unit color direction Y=T_a, let S_± shift just free e by left multiplication exp(±gY), holding other Z fixed. Haar translations are exact measure-preserving maps on original residual product base. For large beta all paths S_s, |s|≤g, from Omega remain within the slightly larger analytic neighborhood; no derivative across hard branch boundaries taken. Only a fixed finite set of original scalar terms has complete possible reads intersecting e; their second derivatives on the larger compact clean patch under that geodesic are bounded by finite constants via prior min/best analytic IFT and finite supports. Thus |H''(s)|≤C_H independent of volume. Actual positive Pf has

    (log f_m)'' = (1/2) ReTr[M^-1 M'' - M^-1 M' M^-1 M'].

M',M'' along e have uniformly bounded norms and rank at fixed L (Wilson two oriented blocks and one cell Q Gram if e internal; here crossing only Wilson); with actual compact gamma gap this bounds |(log f_m)''|≤C_P independent of far exterior and volume. Therefore |(log w)''|≤C beta with C=C_H+C_P for beta≥1. This is **on the local clean paths**, not a global conditional Fisher bound. We use Haar density, no unaccounted log-Jacobian. The symmetric Taylor remainder and AM-GM give

    w(S_+Z)+w(S_-Z) >= 2 sqrt(w(S_+Z) w(S_-Z))
       >= 2 exp(-C beta g²/2) w(Z) = 2 e^(-2C) w(Z).              (3)

For curvature, shifting e right-translates P by exp(∓g B^-1 Y B). Let n' be its unit color vector and v=q0 n' ± q_vec cross n' (quaternion convention sign immaterial); ||v||≥q0≥3/4. Then the difference of each shifted C from C0 is

    C_±−C0 = [(cos(g/2)−1) q_vec ∓ sin(g/2) v]/2.

At 0<g≤1/2, sin(g/2)≥g/4 and 1−cos(g/2)≤g²/8, so each difference norm ≥ [(3/4)(g/4)−g²/8]/2 ≥g/16. Put d=1/32. If ||C0||<d g, BOTH shifted curvatures satisfy ||C_±||≥d g. This both-sign step is essential; a symmetric likelihood bound alone cannot pay a large-curvature shift of negligible density.

Let E={||C||≥d g}, S=Omega intersect E^c. Both S_±(S) subset E. Haar preservation and (3) give

    2 nu_V(E) >= integral_S [w(S_+ Z)+w(S_- Z)] dHaar
                 >=2 e^(-2C) nu_V(S).
    nu_V(E) >= e^(-2C)/(1+e^(-2C)) nu_V(Omega).                  (4)

By (1), nu_V(Omega)≥1/2 eventually. Consequently

    E_nuV ||F_mn(x)/g||² >= d² e^(-2C)/(2(1+e^(-2C))) >0.      (5)

Everything is under original full normalized law at actual V=I, not under clean restriction or a new centered measure. This proof avoids full-law Fisher. Hard fallback sectors outside Omega are paid only by (1), not differentiated. Formula (5) yields an actual integrated late-beta obstruction on this volume family.

Use the previously proved Ward spin identity: real F row of S_l/g, all four odd gauge-singlet tag components; K_J=F S F^T, S=(C_f M)^-1. Then -ReTr(K_J C_spin)≥gamma ||F||_Frob²/100 and ||F||_Frob²=(4/g²) sum_{planes,a}(F_mn^a)^2. Trace bound |Tr(K_J C_spin)|≤2 sum_{alpha<beta}|K_ab|. At fixed current radii rho_min>0, the actual normalized degree-two contact weighted norm at x is therefore ≥(rho_min² gamma/50) times the right hand side of (5). Degree-two complete conditional source log equals that of numerator (no odd term); flat deterministic source reference from literal U#=I is zero in these tags. Any proposed claim that this entire integrated coefficient is charged inside a rooted remainder tending to zero at fixed positive radii is contradicted here. A separately retained non-small fluctuation/contact reference is not contradicted. If physical radii vary and tend to zero, keep their explicit factor, no fixed constant assertion.

## 3. Constructive degree-two centered Gaussian reference in the original law

A more informative option is to compute the physical non-small term, rather than merely reject its naive price. This is an asymptotic REFERENCE for the full normalized law and does not substitute a new regulator. Set r=beta^-2/5 and use exact Omega_r in (2). On the actual forest slice use logarithm vector a=(a_e in R³) in unit quaternion convention, exp(a)=cos|a| I+2 sin|a| (a/|a|).T. Tree directions absent. Dimension D≤12 L⁴ N. All coordinates in Omega_r, including any local reads at a site, imply actual unique min/best analytic branch uniformly (as above). The exact total coarse fixed V scalar energy H(a) is a finite sum of original local Wilson/noise prices, H(0)=0, D H(0)=0. Let K=D²H(0) be ACTUAL Hessian with original L,J,p predictor, not independent-link approximation. By prior clean_box_harmonic_transport §2 flat tangent reconstruction,

    kappa I <= K <= Lambda I                                     (6)

for fixed positive kappa and finite Lambda, independent N, including whole lattice A. Lower bound there uses original C_P(v), B_b(v) and bounded witness overlap; upper follows finite second derivative sup of each actual local price in complete fixed-size support and bounded overlap. K is real symmetric, finite-range in coarse anchor distance (all actual local possible read sets), with no gauge zero modes after original H quotient and actual root constraints from pin.

Every price has uniformly bounded derivatives through third order on the fixed small analytic neighborhood, because finite local IFT patches, normalized mean and polynomial Wilson terms. Along t a in Omega_r each term Taylor error≤constant times sum local coordinate norms cubed or sup³ times fixed read dimension. O(N) actual terms and fixed complete supports give

    |H(a)−(1/2) a^T K a| <= C_3 N r³.                            (7)

No volume-global fourth derivative claim is needed. Actual f positive all compact and local one-link derivative uniform by finite rank and gamma; telescope path from I changing each residual edge with angle≤r gives |log f(a)−log f(0)|≤C_4 N r (even if total a norm large). Haar exponential chart has exact density per residual J(a_e)=(sin|a_e|/|a_e|)^2 times fixed normalization; sum log J magnitude≤C_5 N r². Keep all these actual measure factors. Original tag sum on clean branch is exactly one times original uniform-independent scalar density, as in §2; no nonlocal tag variation. No global Jacobian of arbitrary H quotient was introduced (exact product Haar).

Scale y=sqrt(beta) a, cutoff D_beta={max_e ||y_e||≤sqrt(beta) r=beta^1/10}. Let G_N denote centered Euclidean Gaussian with covariance K^-1. Deterministic Gaussian normalization constants cancel in restriction. The true normalized law conditional Omega_r, in y coordinates, differs from G_N conditional D_beta by the positive local density factor R(y), where

    |log R(y)| <= C N (beta r³+r+r²) <= C' N beta^-1/5 =:epsilon_N.   (8)

The beta^(-D/2) and product Haar normalizing constants are deterministic, as are f(0) and all pin noise constants, canceled from this conditional ratio only. Normalizing R on the same restricted Gaussian domain gives density ratio between exp(-2epsilon_N) and exp(2epsilon_N). By (6), each coordinate variance≤1/kappa; elementary Gaussian component tail and union bound yield

    G_N(D_beta^c) <= 2 D exp(-kappa beta^1/5/6).                    (9)

Our regime N log beta=o(beta^1/5) alone does not imply N beta^-1/5=o(1)? it does (divide by log beta>1); hence epsilon_N→0, and both true and Gaussian tails are exp(-c beta^1/5) up to smaller polynomial factors. This is uniform in dimension in the stated family, via trace/coordinate estimates rather than pretending the total norm of y is fixed as N grows.

Let B_x(a) denote the actual four-spin current row S_l(x) WITHOUT 1/g, using clover, all color/spin. It reads only the original radius-one finite clover and is supported as a matrix row at actual fine site x. At a=0, B_x=0. Its derivative b_x(y)=D B_x(0)[y] is an explicit finite linear combination of actual oriented clover edge tangents and gamma matrices. Define the physically scaled linear row

    F_x^lin(y)=b_x(y)/2.

Indeed physical g=2/sqrt(beta), so B_x(a)/g=(sqrt beta/2)B_x(a) and on Omega_r

    ||F_x(a)||, ||F_x^lin(y)|| <= C sqrt(beta)r = C beta^1/10,
    ||F_x(a)−F_x^lin(y)|| <= C sqrt(beta)r² = C beta^-3/10.        (10)

Actual current contact matrix between source tags at x,y (use z instead of y for site to avoid variable conflict) is K_{xz}(a)=F_x(a) S(a) F_z(a)^T with S(a) actual full compact bare inverse. Let S0=S(0). Define deterministic reference contact

    K^ref_{xz}(N) := E_{Y∼G_N} [F_x^lin(Y) S0 F_z^lin(Y)^T]
       = (1/4) sum_{i,j} B'_{x,i} S0 (B'_{z,j})^T (K^-1)_{ij}.   (11)

Here i,j are actual residual spinless gauge tangent coordinate indices; B' tensors include all physical spin/color and source normalization and actual oriented derivatives. This is a genuine fluctuating linearized reference, not plugging average U into nonlinear F. It is non-small: at x use same opposite edge e, its three quaternion color derivatives yield B' coefficient -Gamma P_{x,a}/2; each has Frobenius norm squared 1. By (6), E||F_x^lin(Y)||_Frob²≥3/(4 Lambda). The exact charge-conjugation spin contraction holds for these real linear rows; S0 has same bare gamma gap. Thus reference current-current degree-two weighted norm at x ≥3 rho_min² gamma/(800 Lambda). This independently illustrates the source contact that must be retained.

## 4. Uniform endpoint locality and vanishing error for degree two

Use actual W5 weighted bare inverse row bound (task08 (17d) or the original Neumann with finite-range grouped words). In coarse anchor metric, at fixed L there is alpha>0 for which both absolute weighted row and column sums of S(a) and M(a)^-1 are ≤C_alpha on ALL compact fields, including thermal seam and actual Q. The finite-range M difference on Omega_r has row and column norm with the same exponential weight ≤C r, since every actual Wilson/Q coefficient has bounded first derivatives on fixed local reads and each |a_e|≤r. The resolvent identity gives weighted row/column bound ≤C r for S(a)-S0. In particular block between sites x,z bounded by C e^(-alpha dist(x,z)), respectively C r e^(-alpha dist). We use actual matrix row locality here, not equating arbitrary gauge-read support with endpoints. At fixed target flat V and fixed forest geometry these are deterministic reference coefficients, so no hidden variable coarse read; no moving-V derivative estimate asserted.

The gauge Hessian K itself has actual finite range R_K and spectrum in [kappa,Lambda]. The convergent inverse series Lambda^-1 sum_{j≥0}(I-K/Lambda)^j has operator contraction q=1-kappa/Lambda<1; each j-th matrix power has propagation range≤j R_K. Thus (K^-1)_{ij}≤kappa^-1 q^(ceil(dist(i,j)/R_K)) in absolute value (trivial case q=0 or R_K=0 diagonal). Actual b_x,b_z have fixed finite supports in that metric, so reference (11) has exponential endpoint decay, even before using its S0 factor. In particular all degree-two reference entries obey |K^ref_xz|≤C e^(-alpha0 dist(x,z)) for some fixed alpha0>0 and rooted endpoint sum at exponent <alpha0 is bounded uniformly. Coarse anchor count per shell polynomial, actual fine site/spin/currents per cell finite fixed L. This is a source-pair endpoint norm, not a full chart gauge-read activity Hit at general V.

A sharper comparison uses only S0 exponential factor and bounded local Gaussian moments. From (10) and the resolvent bound, pointwise on Omega_r,

    ||K_xz(a)−F_x^lin(Y) S0 F_z^lin(Y)^T||
             <= C beta^-1/5 e^(-alpha dist(x,z)).               (12)

Indeed two row differences contribute beta^-3/10 * beta^1/10 and one inverse difference contributes r*beta^1/10*beta^1/10, all beta^-1/5. Gaussian local linear rows have uniformly bounded moments of each fixed order by (6), since their number of local coordinate slots and coefficient sup fixed independent N. The linear reference pair integrand has expected absolute norm and L² norm ≤C e^(-alpha dist) under full G_N, by Cauchy-Schwarz and local Gaussian second/fourth moments, irrespective correlation between x,z. For its expectation restricted to D_beta divide by mass→1. The normalized ratio in (8) therefore gives difference of true Omega_r expectation and restricted Gaussian expectation of this linear integrand ≤ C (e^(2epsilon_N)-1) e^(-alpha dist). Gaussian tail removal via Cauchy-Schwarz and (9) is exponentially small times e^(-alpha dist). On all compact U, the physical normalization F_x(U)=B_x(U)/g has norm ≤C/g=O(sqrt beta), uniformly all gauge/tags; full inverse block is still exponentially decaying even on rough configurations. Thus true Omega_r tail removal costs ≤C beta P(Omega_r^c) e^(-alpha dist) (plus the corresponding clean normalization adjustment), and this is also exponentially small by (2). This explicitly pays unbounded-in-beta physical current normalization, not treating it as bounded O(1).

Combining exact original normalized expectation and all tails, for sufficiently late beta in our actual volume regime,

    || E_nuV K_xz − K^ref_xz(N)|| <= C (1+N) beta^-1/5 e^(-alpha dist(x,z)).   (13)

With fixed actual original radii uniformly bounded above for finite species/site, the weighted degree-two endpoint rooted sum at any exponent alpha'<alpha is therefore ≤ C (1+N) beta^-1/5→0. This compares all current pairs at once; no volume factor from summing their pairwise errors beyond the explicit original N in epsilon_N. It does not prove shrinking desired W5 beta^-11/10 price (our bound is much weaker), gauge-read support/local coefficient dependence on moving nonflat V, higher source degrees, or arbitrary volume above polylog. One would need sharper local rather than global Gaussian comparison for those tasks. The physical current reference is genuine nonzero at flat V, and is retained exactly as the declared deterministic comparison in (13); subtracting it is not a regulator or source normalization change.

## 5. Full conditional Fisher and rough branch boundary scope

For arbitrary fixed V or compact exterior, original usesMin/usesBest use strict cutoffs, fallback selections and finite label masses. Existing source proves local clean analytic branch, but no global log-density C²/Fisher bound across selector interfaces was supplied. We do not assert global Fisher finite or infinite without explicit physical jump witness. The shift proof requires only actual clean analytic paths and the actual same-V full-law clean concentration on the explicit flat volume sequence; it bypasses derivative assumptions across every hard branch. The literal selector obstruction can be seen already at a single connector level, before asserting any physical path. In Patch.lean, write m=sum_r weight(r) q(Y_r) for unit quaternion coordinates. If m!=0, best=m/||m|| and min bondCost=1−||m||. For a fixed connector from held frames, the sum over its original predictor tags yields precisely

    usesBest true: exp[-beta p price(V best^-1)]
    usesBest false: sum_r weight(r) exp[-beta p price(V Y_r^-1)].

These agree only in special cases, not by tag normalization. For a boundary connector with 0<predictor_cut<1, ||m||=1−predictor_cut, and target V=best, the inside limit is 1, while the outside value at that connector is strictly less than 1: nonconstant positive-weight Y_r cannot all equal best. Each expression continuous within its branch. This is an algebraic connector-level jump mechanism even after summing that bond's tags, not an actual single-link physical jump proof: need a realized physical U path crossing that boundary transversely on a positive-area local set, actual frame choices/other connectors held continuous, and lack of cancellation of other summed factors. If this occurred in full conditional density, its jump would preclude a global Sobolev Fisher estimate; a lone path or isolated connector calculation alone does not establish it. No such realization claimed here.

The much weaker prior compact finite-energy lower was enough for strict finite-beta positivity, not late order one; (5) repairs that on this family. The new non-small integrated coefficient requires separate source contact compensation in a proposed vanishing remainder, and (11) is a candidate physical degree-two reference in the flat test rather than generic W5 closure. Remaining exact task #143 supplier: actual uniform relative local/conditional source contact reference at moving coarse V, sufficiently strong after compensation in original norm; full effective input and W/J sources; arbitrary volume/dense rough branches. No #144 summation theorem attempted. The same physical H-invariant result can be transported to coarse V gauge-equivalent to I by the actual root/coarse gauge covariance, choosing its gauge-aligned linearized reference; this does not include winding flat holonomy sectors.

## 6. Verification status

Lean 4.36.0 + Mathlib v4.36.0 isolated project: from lean-tools/audit, PATH=../lean-4.36.0-linux/bin:$PATH lake env lean ../../cliff40-09/FlatWardFluctuation.lean exit 0. Five declarations curvature_shift_lower, two_shift_mass, tail_reserve, normalized_density_ratio, scaled_second_lower each standard propext, Classical.choice, Quot.sound only, no sorryAx (minor unused-premise/tactic linter warnings). python3 -I -B cliff40-09/verify_flat_ward_fluctuation.py exit 0: 51 rational shift constants, 2560 exact two-shift masses, 6561 normalized density ratios, 166 finite Gaussian covariance/locality fixtures, exponent controls. Parent independently replayed all PASS. Physical clean branch, same-V tail, analytic Taylor, actual matrix covariance, and Haar shift are source-pinned written arguments; no claim entire October Lean formalization. Independent astra_referee reviewed §§1–4 end-to-end, including actual tag/geometry, two-shift lower, covariance dimension, powers, reference lower constant, inverse endpoint decay and tails; PASS in stated scope. It required both-sign low/high split, explicit schedule limitation and normalized Haar density wording (implemented). Connector-level barrier §5 is explicitly conditional on missing physical path, not a new discontinuity result. Independent AI review, not human refereeing.
