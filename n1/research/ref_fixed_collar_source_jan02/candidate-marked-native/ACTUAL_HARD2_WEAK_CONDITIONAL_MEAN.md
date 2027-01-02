# Actual hard2 conditional stationary mean and covariance on weak coarse plaquettes

Scope: the exact original Paper fine gauge law in its hard2 root-preserving Haar quotient, conditionally on an arbitrary retained V=fermionLinks with sufficiently small *coarse plaquette* sup chord. V may have large raw links or winding holonomy. A uniform stationary point and its local Hessian are constructed for this conditional scalar law. On the genuine initial schedule and actual typical weak-plaquette V event, the full fixed-degree conditional gauge source has its stationary/Gaussian comparison. This does not identify the full physical forward renormalized field, all-depth rate, or normalized marked Pf receiver; no physical mass gap or target score is claimed. Source 986dd35e0c0c930b90b0cd5886fb066ff7126be0, Paper/Functional, Target, Index, Step02, Step03; exact actual hard2 Haar quotient and local paths in ACTUAL_HARD2_CLOVER_AND_DONOR_RATIO and ACTUAL_HARD2_FLAT_CONDITIONAL_COVARIANCE.

## 1. Actual reference lift on the already fixed tree quotient

Use the same odd roots r, cells x=r+b (b_i=0,1) and ascending tree as the flat packet. The exact hard2 Haar disintegration and tree fixing apply for every V, not just V=1: tree edge links are 1, the second edge of every coarse pair is actual V, and the 45 N^4 active links have independent Haar reference coordinates. Gauge transformations used for the tree fix have value1 at all odd roots, so literal F_p at those roots is not rotated.

Define an actual reference fine field B(V) on this quotient: a stored edge (x,i) with b_i=0 stays in the cell and has value1; an edge with b_i=1 crosses to the next root cell and has value V_{r,i}, irrespective of its other three bits. This agrees with the forced second edges of all actual coarse pairs and with every tree edge. The relative active coordinate is U_e=exp(i a_e.Pauli) B_e, a LEFT relative rotation at its source, with a_e=0 on prescribed edges. Its Haar density is the same exponential-chart density as at identity by right invariance. A coarse root gauge transformation acts on B by the same coarse gauges extended constantly through each cell, and a by the adjoint of the root gauge at its source. Large root holonomy is never gauged away.

For each positive fine face at x=r+b, if b_i=b_j=1 it crosses both cell boundaries and B's ordered holonomy is exactly the coarse plaquette P^V_ij(r). If neither bit is1 all four links are 1. If exactly one is1 the two crossing parallel links are the same V, with opposite orientation, and the other two are 1, so the face is identity. The two remaining bits have four assignments. Therefore with the original Wilson energy E=sum(1-tr P/2),

    E(B)=4 E_coarse(V),
    max_fine ||P^B-1|| = max_coarse ||P^V-1|| = tau.

This is exact at wrapped indices and arbitrary noncommuting V, not a replacement coarse action.

## 2. Actual nonlinear local path comparison, including curvature of B

At an active edge e=(x,i) as in the flat packet, the monotone path A from r via the tree to x followed by e has holonomy U_e. The alternate path Bpath is the same-root tree to y or the coarse i,i path followed by the tree in the next cell; it has holonomy B_e=1 or V_{r,i}. Both paths have the same multiset of at most five positive directions. Each adjacent interchange differs by a single left/right transported local face. Ordinary telescoping thus gives, even for arbitrary V,

    ||U_e-B_e|| <= sum_local face chord(U).

Summed with the same bounded incidence as previously, E(U)>=c sum_active ||U_e-B_e||². (The weaker bound with a subtraction O(N^4 tau²) also suffices below.) In the exponential chart chord>=2|a|/pi, hence E(U)>=c' sum |a_e|². This does not assert that the active links themselves are near identity.

For a stronger comparison subtract the exact same adjacent-swap path identity evaluated at the reference B. Both path holonomies then agree (they equal B_e), so the reference difference is zero. A single exact swap difference at a stored face is T(P^±-1)S, where T is the common prefix and S contains the alternate two-link path and the common suffix. Both are unitary products of bounded length. Its subtraction from the reference identity has norm bounded by

    ||P_U-P_B|| + ||P_B-1|| (||T_U-T_B||+||S_U-S_B||).

The same bound holds when the orientation requires the inverse, by unitary norm invariance. Each transported path difference is a sum of actual relative-link chords on that local path, and prescribed edges are identical to B. Thus

    ||U_e-B_e|| <= sum_local ||P_U-P_B|| + C tau sum_local active ||U_f-B_f||.

All row/column incidence bounds of these local paths are uniform in N, and the second term is paid by the actual coarse plaquette tau, not raw-link smallness. By Cauchy-Schwarz and bounded incidence, choose a fixed small tau0 to absorb the last term after taking the l2 norm. There is then an absolute K' so that for tau<=tau0

    sum_active ||U_e-B_e||² <= K' sum_faces ||P_U-P_B||².

The independent checker below compares the exact ordered swaps at arbitrary noncommuting V and arbitrary relative U; it is not a floating point curvature approximation.

## 3. Actual stationary point and local gauge Hessian

Regard fundamental SU2 matrices as real unit quaternions a0 I+i b.Pauli, and use their Euclidean four-coordinate norm (equal to the matrix operator norm for such differences). Let L_B be the derivative at a=0 of the entire plaquette vector in these coordinates. Differentiating the last inequality gives ||v||²<=K' ||L_B v||². Each face uses at most four active edges with unitary derivative factors and each edge six faces, so ||L_B||²<=24. This is the true covariant constrained plaquette derivative, not an ordinary zero-background curl at nonflat V.

The actual energy E=1/2 sum||P-1||² has at a=0 Hessian

    H0[v,v] = ||L_B v||² + sum_p (P_p^B-1) . P''_p[v,v].

The second term is at most C tau ||v||² in magnitude: the finite local second derivatives are bounded by C times the sum of squared directions on that face, and the incidence is bounded. Thus upon fixing tau0 smaller, H0 has absolute spectral lower and upper positive bounds. Its entries on two edge/color variables vanish if those edges share no face. The gradient g0 is bounded by C tau in the maximum edge norm, as each local face residual is <=tau and the relevant first derivatives have fixed bounds.

Every third derivative of a face energy on max|a|<=r0 (fixed small r0) is uniformly bounded in its finite incident edge variables by a numerical constant, regardless of unitary B. Hence the Hessian changes from H0 in both l2 and row-sum norms by <=C max|a|, with uniform finite range. Choose r0 so it stays strictly positive. H0 inverse has uniform exponentially decaying matrix entries by the same Neumann finite-range proof as the flat packet (with the actual finite-dimensional real three-color blocks). The number of edges in distance r is polynomial uniformly on the periodic torus, so the inverse maximum-norm bound is absolute.

Write grad E(a)=g0+H0 a+R(a). On max|a|<=A tau, R has maximum-norm Lipschitz <=C A tau. Choose absolute A twice the bound on H0^-1 g0/tau, then tau0 small so the map

    a = -H0^-1 [g0+R(a)]

is a strict contraction of that closed ball, with derivative norm <=1/2. It has a unique stationary point a*(V) satisfying max|a*|<=A tau. Strict positivity of the Hessian throughout the larger convex max-norm chart gives uniqueness there as well. In particular H_*=E''(a*) is the actual stationary conditional quadratic form, still with absolute lower/upper spectral bounds and finite range. This is solely a gauge conditional Hessian, not a physical mass gap. The solution is a function of the actual retained V and Wilson energy, not a different fitted gauge action; the smooth original cutoff and Haar factors remain in the conditional law comparison below.

The solution is covariant under the actual coarse root color action by uniqueness in the invariant sup ball. On the open weak-plaquette domain its ordinary finite-dimensional derivative under a variation of one V link is obtained by differentiating the true stationary equation. B changes only the eight edges crossing that coarse side (one prescribed and seven active); these and their incident faces give a uniformly bounded local mixed derivative of E. Consequently

    D_l a* = - H_*^-1 (D_l grad_a E)(a*,V)

has exponentially decaying fine edge coefficients from that actual coarse link. The same holds for D_l F_p(U_*) after adding the explicit local derivative of the B lift and retaining the actual root coordinates. This is a stationary derivative bound on the open domain, not a derivative of a hard mask.

## 4. Exact original initial conditional law, uniformly weak V

Use the genuine initial even-period literal schedule with log N=o(log beta) and t=beta^-1/2 exp((loglog beta)^2), as in ACTUAL_CENTERED_VACUUM_CONTACT. Let tau<=4t (any fixed multiple would work) and Mvol=N^4. Then

    Mvol tau^2 = beta^(-1+o(1)),  max|a*| <= A tau = beta^(-1/2+o(1)).

The stationary energy E_*<=E(B)<=C Mvol tau^2 by strict convexity and stationarity in the same chart. Put r=beta^-2/5. The literal conditional Wilson action E(U) has the exact outside lower c r² by the path coercivity. In particular E_* is negligible relative to r²; no other distant minimum dominates. All these statements hold uniformly over V on this coarse-plaquette event, regardless of global coarse holonomy.

The actual conditional measure is product Haar on the already fixed active coordinates, weighted by exp(-beta E(U)) product c(P)/c(1) after exact constants are removed. On the full group the cutoff ratios are bounded above. For a lower bound on the same normalization restrict |a_e-a*_e|<=beta^-1/2, a subset of max|a|<=r for late beta. Taylor at the stationary a* with the actual Hessian upper bound gives E(a)-E_*<=C Mvol/beta. Every fine face in this box is close to identity by tau+C r, so the actual cutoff is positive, its ratio log relative c(1) is O((tau+Cr)^2) per face by smoothness in trace; Haar chart density near a* has uniform positive lower. The conditional denominator is therefore >=exp[-beta E_* - C Mvol(log beta+1)] (after normalized Haar constants are included).

Outside max|a|<=r, use absolute E>=c r². The normalized outside probability is at most

    exp[-c beta^(1/5)+beta E_*+C Mvol(log beta+1)].

Here beta E_*<=C Mvol beta tau²=beta^o(1), so this is negligible even times fixed powers of beta or N. The Gaussian comparison uses no assumption that coarse raw links are small. On the strict relative core, Taylor at a* gives the actual

    E=E_*+(1/2)(a-a*)^T H_* (a-a*)+O(Mvol r^3),

because each local face has uniformly bounded third derivatives; sum over the entire volume, not a single edge. Total cutoff/Haar log errors are O(Mvol (r+tau)^2). In b=sqrt(beta)(a-a*) coordinates the relative density to the full centered Gaussian of precision H_* has multiplicative log error O(Mvol beta^-1/5) on the core after one constant normalization. The Gaussian outside |a*+b/sqrt(beta)|<=r is exponentially small by its uniform inverse bound, since max|a*|=o(r). These bounds give the same uniform relative core density and total variation comparison as in the flat packet.

For every odd-root literal curvature component,
 
    sqrt(beta)(F_p(a,V)-F_p(a*,V))=L_p^* b + O(beta^-3/10),

where L_p^* is its actual derivative in the stationary relative chart (the notation star here means at a*, not an adjoint; transpose in the covariance below is ordinary real transpose). Its row has bounded finite support. Uniform Gaussian moments at every fixed degree and the actual outside exponential estimate prove

    sqrt(beta) (E_g[F_p|V]-F_p(a*,V)) = o(1),
    beta Cov_g(F_p^a,F_q^b|V)
       = [L_p^* H_*^-1 (L_q^*)^T]_(a,b)+o(1).

Both are uniform in site, color, and the stated V. In particular the second identity is centered at the actual conditional mean, not an uncentered stationary surrogate; its mean correction is the product of the first o(1) terms. For each fixed number of scaled centered marks the same proof compares ordered gauge moments to the centered Gaussian moments. Indeed the pointwise error O(beta^-3/10) in each mark multiplies only fixed Gaussian moments, the density ratio contributes O(Mvol beta^-1/5), and outside actual bounded field coefficients contribute at most a fixed beta power times the negligible outside probability. Higher conditioned centered cumulants are thus o(1) at their beta^(degree/2) scale. The covariance term has true exponential distance decay from H_* inverse, and the uniform errors are beta^(-1/5+o(1)) (or smaller), beating fixed powers of N on this initial schedule.

Under the original full literal positive *gauge-only* marginal the event max coarse chord<=4t has probability tending to1 with the earlier actual exp(-beta t²/16) tail: if every fine face has chord<t/2, each actual side2 coarse plaquette is the exact four transported tile product and has chord<=2t. This is a result about V's actual original scalar law; it is not a global raw-link chart or a signed fermionic marked measure estimate. Precisely, for any literal ordered raw polynomial O(U,lambda), the undivided expectation numerator is

    integral dV Z_g(V) Berezin[ Gaussian(CD(V)) E_g[O(U,lambda) | V] ],

where E_g acts on gauge coefficients only, with their physical order unchanged. The only final division is by the actual integrated literal partition. The conditional gauge law is defined whenever Z_g(V)>0 even at a fermion zero mode; no factor of the Pfaffian has been divided out at V. A separate actual normalized marked Pf receiver is still needed to propagate the conditional errors into physical correlations. No lower bound of an individual Pf at arbitrary weak V is assumed.

## 5. Exact constant affine curvature read of the stationary mean

At V=identity consider the genuine linear derivative of the actual map at the flat conditional stationary point. On the infinite fine lattice take a coarse affine real color potential v_i(x) (one color at a time) and define the fine linear potential on the actual fine grid

    A_i(Z) = (1/2) v_i((Z-1-e_i/2)/2),

where 1 is the all-ones vector. This is the affine extension, not a periodic gauge field. At odd root Z=2x+1 the exact two-edge sum A_i(Z)+A_i(Z+e_i)=v_i(x). The fine oriented curl is constant equal to one quarter the coarse curl. Set all fine tree links to zero in the linear gauge by choosing a root-zero scalar potential recursively along the same tree; this preserves the prescribed coarse sums and all fine curls. Subtracting the linear reference crossing lift gives a polynomial-growth function on the active coordinates.

Every constant fine curl is co-closed: in the adjoint of the oriented difference d, the incoming and outgoing constant face coefficients cancel on each stored edge. Thus the above potential is stationary for the actual constrained flat quadratic energy against every compactly supported active direction. It is the unique polynomial-growth stationary response with the prescribed affine V. Indeed the homogeneous difference satisfies Q b=0 in the active quotient. The same uniform local filling proves Q boundedly invertible on infinite l2 by testing finitely supported arrays; its kernel decays exponentially by the Neumann proof. Cut the polynomial-growth solution off at box radius R; Q of that cutoff is the finite-range commutator supported at the boundary with at most polynomial growth. Applying Q^-1 at a fixed site and sending R to infinity proves the difference vanishes. No constant-curvature periodic flux field is hidden in this argument.

The exact flat implicit derivative map D_l F_* therefore reads constant coarse curvature as 1/4 of it in fundamental Pauli units in the true infinite polynomial source. A finite periodic local affine test must be truncated on a chart away from the seams. The exponentially localized derivative implies its center output differs from this polynomial response only by the tail from the truncation/boundary, with the actual polynomial size of the test times that tail; this is not a global periodic affine field. The finite derivative on the weak coarse-plaquette domain and its actual root coordinates were justified in §3.

In particular 4 F_p(a*(V),V) minus the coarse clover curvature in the same Pauli matrix convention has zero flat constant-curvature read and zero constant. This is now the stationary component of the uniform actual conditional fine mean, not just a geometric comparison of raw plaquettes. Its true source derivative is local; high-noise covariances and nonlinear terms remain as in §4. To transfer this to physical renormalized allowed-charge current tests one still needs the actual low-read cancellation and possible lower leakage through the same full marked occupied source, including physical Z, true fermion X/lambda normalization, Ward20 color convention T_a=-i Pauli_a/2 and original current read. In particular a bare O(1/L) term at a repeated ratio, or the conditional scalar comparison alone, supplies no unrestricted all-depth normalized bound.

Independent replay verify_hard2_weak_conditional.py checks 1536 exact noncommuting block-repetition plaquette identities, 720 ordered nonflat path-swap differences, and 3750 exact affine two-edge/curvature normalization checks, using rational quaternions and finite symbolic affine coefficients. It is a check of the source geometry and reading, not a simulated nonlinear conditional law or native target proof.
