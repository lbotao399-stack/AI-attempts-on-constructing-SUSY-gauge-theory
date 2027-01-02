# Local inverse rows via the ordinary physical mass derivative

Li Botao, project owner; OpenAI Codex U07/formal lane, 2 January 2027 UTC.

This is an alternative to propagating the distinguished signed pair X in MovingObserver/tilt. The unweighted estimate below uses only the admitted pure uniform mass analytic source. The face-weighted extension is a precise sufficient source condition, **not** an assertion that the required multivariable position norm has already been supplied. No mass gap, fieldwise zero-mass division, or score change is claimed. Original main pin 45ce403: `mass_gap_d01_vanishing_sea_mass_20261229/analytic.md` blob 6479672ca8aa51fca852f510f41868e4f1c445a8; `overlap_adjoint_20261205/overlap_window_probe_dec28.md` blob 90621c1d3cae139592526bc8cb0ccfd48105dca5; `overlap_adjoint_20261205/MovingObserver/tilt.md` blob 41c95fb57c71ef04db01ec7f7464f1463e13109c. Use ACTUAL-MASS-CURRENT-CONTACT §1, ACTUAL-TILT-UNDIVIDED-SOURCE, and the strict finite ActualTiltSource receiver (no all-depth conclusion from its kernel replay).

## 1. Exact physical local derivative, one positive sea

Use the actual original half-overlap D, charge C, S=1-D and physical site-scalar multiplication M (identical across all 12 spin-color slots at a site). The original centered ket identity at zero source gives p_M=Pf(C D_M), where

    R=(1-M)^(1/2),   D_M=I-R S R.

This expression is analytic near the constant positive m<1. It has the original finite polynomial vacuum coefficient by the ordered centered ket identity; no statement of a pointwise inverse at M=0 is needed. Write F_x for the orthogonal projection onto all spin/color slots at the microscopic site x. At M=m I,

    dR[F_x]=-F_x/(2 sqrt(1-m)),
    dD_M[F_x]=(F_x S+S F_x)/2.

D_m=m+(1-m)D is invertible on the admitted support for m>0, with the actual positive oriented real Pfaffian p_m. In the differential of the Pfaffian use C^-1 C=I and cyclicity, since S and D_m commute. Thus

    partial_x p_M|m = (p_m/2) Tr(D_m^-1 dD_M[F_x])
                    = (p_m/2) Tr(F_x K_m),
    K_m=S D_m^-1.

The strict original half-overlap row identity K_m+K_m*=2m K_m K_m* gives

    partial_x Re p_M|m = (m/2) p_m sum_{i at x} ||e_i K_m||^2 .       (1)

Both Weyl pairs and all colors are included, individually nonnegative. There is **no factor 1-m** in (1): this differentiates the physical vacuum mass, not the uncentered raw field-word contact. The original gauge density and deterministic strong-face Z_D do not depend on M. Auxiliary normalized histories integrate to the original gauge marginal. Let J_D(M) be the integrated Re p_M with that density and Z_D, J_0 the unweighted integral (use the holomorphic Pf extension rather than Re for complex M; derivatives in (1) are real directions at m). Finite-size coefficient integrability and the exact polynomial give differentiation under the integral. Divide only by the one positive physical J_0(m):

    (m/2) E_m[Z_D sum_{i at x} ||e_i K_m||^2]
       = partial_x J_D(m)/J_0(m).                                (2)

For contrast the derivative of the normalized face ratio itself is (2)'s right side minus E_m Z_D times partial_x log J_0. Neither that connected derivative nor a pointwise logarithmic derivative on the massless support is substituted for (2).

## 2. Uniform mass-only source already gives the unweighted bound

At fixed physical period d and fixed terminal plateau/stop s, write lattice side n=d/a, a_j=a L^(N-j), m=a rho with original rho=L^-ceil(sqrt(ceil(N^theta))). Analytic §§2–3, on the **admitted actual common massless fit**, gives the exact uniform physical mass factorization at radius 2m,

    J_0(z)=J_0(0) exp(b(z)) F(z),   F(0)=1, b(0)=0.

Here z is mass in microscopic units (the original radius 2rho in z/a). Use absolute Taylor sum norms ||.||_{2m}; the scalar degree-one term vanishes by charge and the higher-degree per-root cost 16p h_j^2, h_j<=P_N rho a_j. With complete volume sum and the true fixed-stop evaluation,

    ||b||_{2m} <= C_d P_N rho^2 sum_j a_j^-2 <= P_N n^4 m^2,
    ||F-1||_{2m} <= P_N rho.

For a series at radius 2m the absolute derivative at m costs at most 1/m times its absolute sum, since k 2^-k<=1. Therefore |b'(m)|<=P_N n^4 m, |F'(m)|<=P_N rho/m and F(m)>=1/2 for delayed N (the real normalized value from the positive integral). Bare translation invariance of the original gauge density and uniform mass action (with its AP spin transition when translating a seam) makes all site derivatives of J_0 equal: the entire physical source transforms covariantly, not the assumed blocked coefficients. Hence

    partial_x J_0(m)/J_0(m)
       = n^-4 (b'(m)+F'(m)/F(m))
       <= P_N m + 2 P_N rho/(m n^4)
       <= P'_N m .                                               (3)

Indeed rho/(m^2 n^4)=a^2/(d^4 rho) tends to zero at fixed d. From (2), D empty, each individual row moment is at most 2P'_N. This removes a distinguished-X rooted analytic source from the **unweighted** estimate only; original uniform analytic source/compensated vacuum and actual fit hypotheses still apply. No local mass-profile estimate or nonconstant-source derivative transfer is used here.

## 3. Exactly what a face-only extension would require

For nonempty deterministic D (fixed polynomial cardinality), keep the original face subset algebra with a square-zero label at each actual positive bare face, original threshold, and original 99/100 strong deficit tilt. The face birth epsilon<=P_N exp(-c S_y^2) uses the one true E/200 reserve of Tilt §2; one root per actual face, no second independent seed price. Keep all negative tests and their actual scalar corrections.

Now treat the microscopic site masses as independent *ordinary* variables M_x. At common radius 2m take the absolute coefficient sum over **all** monomials and all original positions, preserving the actual signed coefficient within each position-labelled monomial. The genuine needed stronger source input is:

* On the same admitted selected bank, original pure mass first-degree local/root norm at level j is <= A_N m L^r, r=N-j; pure degree >=2 local/root norm is <= B_N m^2 L^(2r), including new extracted scalar terms. Both are in the multivariable absolute coefficient norm, **before** summing different positions into a constant profile. The same bounds with scale polynomial hold at hits. The actual fixed-stop residual absolute coefficient norm of F_0-1 is <=P_N rho with this position norm.
* The original complete assigned-child face linear contraction q<=L^-2/4 (including scalar emission and unchanged branch tests) holds coefficientwise on that very same norm; nonlinear rooted multilinear coefficient/arity bounds and genuine first raw-list birth are as in Tilt §3. Fixed-stop absolute evaluation uses the original complete unmarked reference, corrected masks and one physical compensated denominator.
* The exact mass-spurion symmetry on the source makes every *numerical scalar* term of odd total mass degree vanish after exact coefficient grouping, also in the presence of any neutral face subset. This uses all physical site directions of the signed original centered mass, each of charge two mod four, and the actual invariant reference. It does not declare individual raw terms zero before grouping.
* A translated copy of those exact source decompositions exists for each microscopic translation of the same bare lattice and the same fitted parameters, relabelling the actual reference kernels, rooted arrays and seam frames. The face set D is kept fixed in physical labels during each evaluation, hence its place relative to a translated array changes. This is a representation of the same physical J_D, not independent fitting.

A_N,B_N and local polynomial factors are assumed polynomial for the precise original Tilt score criterion. A weaker subexponential envelope with logarithm negligible relative to log(1/rho) gives the analogous weaker moment, not the original polynomial gate. Analytic §1 retains locations and gives ordinary Taylor arity combinatorics, but the cited first-degree Probe §2 explicitly uses the constant-profile descendant sum and its running matrix. It does **not** prove this stronger absolute position first-degree bound; cancellation between distinct microscopic positions cannot be charged to an arbitrary coefficient before that sum. In particular (3) cannot supply the missing local running bound. These stronger conditions are not asserted to hold on a completed native all-depth history.

## 4. Two-degree face-root recurrence and the necessary scalar subtraction

Under §3 let u_r^0,u_r^1,u_r^{>=2} be the summed actual face-root costs split by total mass degree, including newly extracted numerical scalar at its output, excluding it from the next input. Bare face birth has only degree zero before first send. A first actual mixed raw send separately pays its required one or two mass occurrences, with the same bounds up to fixed polynomial factors. At a local arity k nonlinear term distinguish one face-bearing input; if needed distinguish one or two more positive-mass-degree occurrences. The k^2,k^3 choices are summable against the geometric arity margin when p D<=1/2. This counts occurrences, not ordinary Taylor labels, and thus incurs no growing factorial. Root uniqueness for the linear term and the one existing face-root count in the nonlinearity stay as in Tilt. Delay so contributions linear in the distinguished entry from the other small inputs pay at most L^-2/4, making gamma=L^-2/2. The resulting estimates (P a fixed polynomial increased only finitely often) are

    u_r^0 <= P epsilon L^-2r,
    u_(r+1)^1 <= gamma u_r^1 + P u_r^0 A_N m L^r,
    u_(r+1)^(>=2) <= gamma u_r^(>=2)
       + P[u_r^0 (B_N+A_N^2) m^2 L^(2r)
            + u_r^1(A_N m L^r+u_r^1)].

Terms with several independently mass-bearing face inputs are included by distinguishing them, including u_r^1 squared; other unchosen inputs paid by the small arity sum. This gives by geometric summation

    u_r^1 <= P epsilon A_N m L^-r,
    u_r^(>=2) <= P epsilon (B_N+A_N^2) m^2 .                     (4)

The high-degree forcing is uniform in r; summing extracted terms over N stages only increases P once. In particular the entire *mass-positive numerical face scalar* has absolute norm <=P epsilon(B_N+A_N^2)m^2 since the odd numerical scalar is zero. The mass-zero numerical face scalar c_F^0 may instead have cost O(P epsilon). It would be wrong to multiply this by the pure mass residual of cost O(P rho^2) and pretend the result is O(P epsilon m^2): a^-2 is missing. Factor its exponential out exactly in the square-zero face algebra, separately from the same pure mass numerical exponent b(M).

After these extractions write the full fixed-stop coefficient array as

    F(M,zeta) = exp(c_F^0(zeta)) F_0(M) + R(M,zeta).

Every term in R contains either a mass-positive scalar from the face branch or a nonnumeric face entry remaining at s. In the first case its positive mass degree is >=2 and has (4)'s full cost. In the second case a remaining face entry of mass degree zero has cost P epsilon (a/a_s)^2, degree one P epsilon A_N m a/a_s, and degree >=2 as in (4). To get total degree >=2, combine these, respectively, with two first-degree or one higher-degree pure mass input; one first-degree pure mass input or another face degree-one; or no further positive-degree input. Because m L^(N-s)=rho a_s, all three alternatives cost at most P epsilon(B_N+A_N^2)m^2. The actual fixed-terminal volume, exponential and disjoint packing evaluation has bounded absolute unmarked factor; selecting the one, two or three designated factors in its convergent expansion has bounded derivative norm there. Remaining mass-zero face scalar exp(c_F^0) contributes only bounded factor. This proves

    ||R_{>=2}||_{2m} <= P epsilon(B_N+A_N^2)m^2,
    |partial_x R_D(m)| <= P epsilon(B_N+A_N^2)m,                 (5)

where the integrated vacuum degree-one coefficient is zero by exact charge. R_D is obtained by summing actual face-subset coefficients after multiplication. Degree-one nonnumeric entries themselves need not be zero: only the full empty read vanishes. This grouping is essential. We do not assert multiplicativity of summing square-zero coefficients; the factor exp(c_F^0) times F_0 is legitimate because F_0 contains no face variables.

## 5. Physical translation average with fixed face set

For every microscopic translation tau of the entire exact bare source representation of §3, its scalar b_tau(M)=b_0(tau^-1 M) and residual F_(0,tau)(M)=F_(0,0)(tau^-1 M). At uniform m their values are independent of tau. The mass-zero scalar face sum q_(D,tau) can depend on relative translated support; it is independent of M and |q_(D,tau)|<=exp(P epsilon). In each representation the exact physical identity is

    J_D(M)=J_0(0) exp(b_tau(M))
              [q_(D,tau) F_(0,tau)(M)+R_(D,tau)(M)].

The same formula without faces has q=1,R=0. Exact bare gauge marginal, translated seam frame and original normalized histories are used, with no refit. Differentiate at constant m; divide by J_0(m) and average the identities over all n^4 tau, **without translating the physical D**. The log-exponent contribution is exactly

    E_m Z_D * n^-4 b_uniform'(m),

bounded by P m using §2 and actual face-only absolute bound |E_m Z_D|<=P from the full degree sums. To handle the weighted F_0 derivative with variable q, a signed average is not sufficient. Instead the multivariable absolute coefficient estimate of §3 implies

    sum_x |partial_x F_(0,0)(m)| <= ||F_0-1||_{2m}/m
                                  <= P rho/m.

For each monomial of total degree k this follows by summing its nonnegative derivative powers, whose sum is k m^(k-1). Thus the absolute translation average costs at most P rho/(n^4 m)<=P' m by (3). The R derivative costs Pm directly by (5), and F_0(m)>=1/2. This proves the conditional bound

    |partial_x J_D(m)/J_0(m)| <= P_N m,
    E_m[Z_D ||e_i K_m||^2] <= P'_N

for all positions and both chiralities, using the actual local physical derivative (2). This alternative requires no independently propagated X-root, and no division of an individual gauge field by p_0. Its essential unresolved analytic supplier is the position-resolved first-degree mass running with absolute individual-position coefficients and the complete same-native-bank fixed-stop reentry. The original constant-profile product and the already strict finite algebra/geometry receivers do not imply that supplier. No closure of U07/U17 or change of score is claimed.
