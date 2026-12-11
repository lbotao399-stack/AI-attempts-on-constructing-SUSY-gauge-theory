# R137: no neutral Haar exception in the strict-pair two-placement source Gram

Original Wilson–Majorana D06; Issue #300, evidence PR #303. Human operator Renko6626. Native Dot Astra research lane r137_neutral_haar, independent AI mathematical review requested. Input 282e837a8cb7449436079424fc75413680a8ed20; frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. Same actual gauge-periodic, ordinary all-AP physical trace, strict inner subpole mass, logarithmic calendar and admissible R74 tiling as R136. No route, score, normalization, contact, or measure change.

**Result.** In the true R135 two-placement Gram, the only constituent previously requiring a *neutral* intermediate was the raw one-link Haar/temporal-trace density at the electric midpoint. Its spin-zero scalar has exactly zero strict external matrix element. Its entire remaining, untruncated part is exactly a sum of three Gram squares with site-adjoint intermediate, at either chosen endpoint of the same stored edge. Thus the R136 charged spectral cutoff (and its internally propagated comparison) covers **every nonconstant constituent** on the bounded strict physical band. In particular no separate neutral Haar low-intermediate estimate is required for *this representation*. The gradient representation does not make the instantaneous high-intermediate-energy overlap small. This supersedes neither the exact coincident source contacts nor the need to bound the original low physical diagonal.

## Actual raw symbol and positive all-spin divided difference

Native inputs: R115 electric_candidate115.md blob 7fdc2384262321fa4505acdc919eee24a08baf0c, (1),(2); R113 electric_fsum_lead113.md 1f06e6485b3afefc29c802e7df0cbbce7bb3ca5b, §§1,3; R135 physical_tangent135.md 5ce06f93e14920da28523e5bf823a72d3ac6d4fa, §§5,6; R136 charged_gram136.md e6219c249cee8ee7da9c8d82ed39b19a4d770c14, (4a),(5)–(13); R127 ward127.md b2632951aa62365ef79267b0f9095ae3464ac8be, (1),(2),(6). Use the exact original X=K^(1/2) C K^(1/2), full gauge/Fock space, and Z=Tr_phys X^N. All link operators below act on the original midpoint, **not** through conjugation by the site square root. Matched T entries, if used in the notation of the tangent, are just the R135 actual Y/sqrt(lambda) eigenbasis matching.

Put n=2j+1, R_j=j(j+1)=(n²−1)/4, u_j(s)=I_n(s)/s. Overall positive spin-dependent constants in u do not affect this argument (there is no beta-dependent normalization). The raw symbol is b_j=u_j'/u_j=2j/s+I_(n+1)(s)/I_n(s); b_0 means its actual spin-zero value I_2/I_1, not zero or an arbitrary normalization. At s>0,
```
  s² u_j''+3s u_j'−(s²+4R_j)u_j=0,
  [s³ (u_0 u_j'−u_j u_0')]'=4R_j s u_0 u_j.
```
The lower boundary term vanishes by the positive Bessel power series u_j(s)=c_j s^(2j)(1+O(s²)). Hence
```
  b_j(beta) = b_0(beta)+R_j d_j(beta),
  d_j= 4 ∫₀^beta s u_j(s) u_0(s) ds / [beta³ u_j(beta)u_0(beta)] .       (1)
```
This positive expression can also define d_0 (its value at zero spin does not affect the decomposition). Positivity of b_j−b_0 alone was already available from R115's positive Dirichlet-to-Neumann jump representation; the new use of the exact Casimir quotient is the full adjoint lifting and its charged thermal bound. No fallacious fixed-n uniform Bessel expansion.

For beta≥1, uniformly over *all* spins, 0<d_j≤C/beta². In fact u_j(s)/u_j(beta)≤1 for 0<s≤beta, by its nonnegative power series in s starting at s^(2j). The spin-zero u_0 is proportional to the Haar integral of exp(s Tr U/2), so b_0'(s) is the variance of Tr U/2 under this strictly positive one-link tilted Haar law and b_0(1)>0. For s≥1, u_0(s)/u_0(beta)≤exp(−b_0(1)(beta−s)); when s<1 use u_0(s)≤u_0(1). Thus the integral after normalizing both factors is ≤C beta, proving the bound even at beta=1. This is a scalar property of the literal Wilson electric kernel, not a comparison of different interacting ensembles.

## Actual charged gradient completion, both true endpoints

Let D^a_(e,x) be the normalized skew left generator for start x of the stored link e=(x,y), or the corresponding skew right generator when selecting its end y (a conventional overall sign on the right cancels). At either endpoint −sum_a (D^a)^2=R_e. Write S_e=sqrt(d_(j_e)(beta)), a real bounded one-link central Fourier multiplier. It commutes with those derivatives and all site gauge actions as well as K. It preserves the smooth Peter–Weyl core, and smooth functions more generally, by its bounded symbol. On that core define O_(e,x,a)=D^a_(e,x) S_e. Its formal adjoint is −S_e D^a_(e,x), also defined on smooth vectors. Conjugation of the endpoint generator by the full time-independent spatial gauge action rotates the three components by the real adjoint at precisely x, with all other sites trivial; the one-link central multiplier and the Fock identity do not change this transformation. Restricted to a neutral external vector each component therefore lands in the *full* one-site adjoint isotypic, possibly zero.

On the full smooth core at the actual midpoint, exactly,
```
 b_e = b_0 I + sum_a O_(e,x,a)^* O_(e,x,a)                              (2)
```
and the same identity at endpoint y. This follows either by (1) on each Peter–Weyl spin or by the Casimir sum, and extends as a quadratic form wherever both sides are finite. Use separately half the left-endpoint roster at x and half the right-endpoint roster at y for bar f_e=(f_x+f_y)/2, so no f-dependent vector choice:
```
 sum_e bar f_e b_e
  = b_0 (sum_e bar f_e) I
    + 1/2 sum_(e=(x,y),a) [ f_x O_(e,x,a)^* O_(e,x,a)
                             + f_y O_(e,y,a)^* O_(e,y,a) ].              (3)
```
Keep the literal −3/8 coefficient of the Haar term in R135's two-placement negative representative. For a nonnegative profile the scalar has the same sign there, before centering. For any real profile, a scalar identity has zero entries on **all strict pairs**. Per-mass centering also removes that scalar exactly. We do not assert that the whole tied block or its diagonal vanishes, or that a scalar can be discarded from a raw uncentered diagonal source. R135's paid bounded-band O(poly(beta) W⁵) replacement of cosh(h/2) by 1 remains as there; a scalar times this entry multiplier is still zero on strict pairs. Do not insert (3) into a coincident path-integral product. In particular literal same-edge same-cut b_j' collision in R115 remains as given, with the complete displaced/contact roster unchanged.

## Physical thermal price and limits

On a full spin-j block, O O^*=O^* O=−d_j (D^a)^2 is nonnegative with norm ≤d_j R_j≤C R_j/beta². This is a *full*-space estimate before projection; O^* acting on the adjoint need not land entirely in the neutral sector. On smooth input its squared norm is bounded by C beta^(−4) times the squared Casimir norm. R136 (4a) and its ensuing bound on (1+j_e)^4 give for **each** of these components and either endpoint
```
 M_neutral = sum_(i phys) lambda_i^N ||O^* O psi_i||²/Z ≤ C beta^(−2),
 M_adj     = sum_(m adj)  lambda_m^N ||O O^* chi_m||²/Z ≤ C beta^(−2) exp(−c beta²).
```
Here the neutral moment uses the same true uncharged spin-MGF without rare-sector factor. In particular (2) is not a trace swap for individual colored fields or an invocation of a fictitious normalized charged measure. The simplifications rely on the **midpoint** link multiplier, not on an uncontrolled conjugated site spin profile.

The exact same finite-bin HS/Bessel estimate, finite spectral cutoff and S4 limit as R136 §§3–4 now apply to the *nonconstant* Haar constituent via this source representation. Thus for strict 0<h≤H_ext≤H0, choose the same adjoint cutoff H_adj=H_ext−c beta²/(2N), decreasing c if needed across the fixed rosters. The corresponding squared error for the nonconstant Haar leg is ≤C beta^(−2) exp(−c beta²/2) before the bounded sigma² K_W DC price; actual normalized transverse Parseval and the fixed endpoint averaging do not introduce a volume. The full two-placement Gram can use this charged cutoff for every nonconstant term at its already recorded O(poly(beta) exp(−c beta²/2)) cost beyond the paid R135 W⁵ replacement. At fixed physical P and H_ext=CW, W~1/N, surviving intermediate eigenvalues for *every* leg including Haar obey log(lambda_m/lambda_i)≤−c' beta²/N; outside this external scaling retain the exact H_adj+1/N rather than a sign claim. No statement about a gap in neutral or adjoint spectra. The R136 quarter-circle propagation of the nonconstant Haar *in this adjoint representation* has squared cost ≤C beta^(−2) exp(−c beta²/2+N H_ext/4). It need not equal propagation of the older neutral sqrt(b_e) vector: (2) equates the unpropagated Gram only. It is the instantaneous high-energy virtual overlaps and their complete physical source cancellations that remain unproved, not an additional neutral Haar low-intermediate obligation for the present strict representation. No new milestone credit.

## Additional oriented mesoscopic bound for the unbounded midpoint sources

The independent root R137 interpolation in charged_mesoscopic137.md §§1–6 gives polynomial attenuation of each charged constituent for t=A N/beta on a fixed-P band h≤CW (A sufficiently large for a prescribed power), physical internal time A P/beta tending to zero. This still is not t=0. Here is a further actual Wilson-specific extension of that note's stronger *bounded-operator* oriented estimate (3) to both unbounded original **midpoint** rosters, the present endpoint gradient of Haar and R135's P=D_left+D_right on X. This argument does not import a local exponential spin MGF on the relative T site.

Fix constants B,D>0, set H≤B beta²/N and 0≤t≤N/2. A cutoff only of the two *internal operators*, not of the measure, yields the full untruncated result
```
 sum_(strict 0<h≤H) p_i |G_t(O; j,i)|²
 ≤ C_(B,D) poly(beta) exp(−2c beta² t/N + t H) + C_(B,D) exp(−D beta²).  (4)
```
All eigenvectors and transfer powers in G_t are original. For sqrt(d)D on one link or P on its at most two incident links, take the *joint* projection E requiring j_e≤J=K beta² on every involved edge. Both left/right generators commute with every such Casimir cutoff. E is invariant under site gauge transformations and preserves the smooth full-space core. With O_l=O E, O_h=O(1−E), their sum is the original O and both are adjoint-equivariant from neutral states. O_l is bounded by C_K poly(beta), e.g. O(J) for the two-link sum; no assertion about the full O operator norm. Since the operators here are skew (with central real dressing in the Haar case), on each joint spin block the operator norms of either O^*O or O O^* are ≤C (1+max_e j_e)², uniformly for beta≥1, with the high products zero off the union max_e j_e>J. This handles cross terms of the two-link P in the full fourth moment without requiring joint spin-tail independence.

For any one edge e, use the actual R136 (3) at **fixed s=1**, before the specialization to s=beta^(-1/2). The physical or one-site adjoint trace of M_(j_e)(1)/Z is ≤C exp(C beta) (physical projector/character has bounded dimension and the true kernel ratio is ≤exp[beta(cosh(1/2)−1)]). The nontrivial charge can in fact retain the winding factor exp(−c beta²) up to that exponential cost by R74 as in R136 (4a), but it is not required for the far tail. M_j(1)≥(1/4) exp(j/2) suffices. For s_max=max_e j_e and s_max>J,
```
 (1+s_max)^4 ≤ C exp(−J/4) sum_e exp(j_e/2).
```
This is scalar domination on the true joint spin decomposition (commuting one-link Casimirs), so in either genuine thermal trace both fourth moments of O_h are ≤C exp(C beta−K beta²/4); one can obtain ≤C_D' exp(−D' beta²) for any fixed D' by choosing K. The fourth moments of O_l remain ≤poly(beta) by fixed-spin moments, and the constants are uniform in spatial volume at fixed B,D.

For precision the propagated mixed entry of two legs A,B is (lambda_i lambda_j)^(-t/2) <A psi_j, L_c^t B psi_i>. Use the symmetric rectangular S4 factor for each separately, C_t(A)=L_c^(t/2) A L_n^(N/4−t/2), first on the same finite spectral cuts. The root interpolation bound gives ||C_t(A)||_4^4/Z≤M_n(A)^(1−2t/N) M_c(A)^(2t/N), including endpoints. Schatten Holder bounds ||C_t(A)^* C_t(B)||_HS²/Z by the geometric mean of these two right sides. Finite cut convergence/Fatou as in root §§2,5 gives this upper bound on the sum of the squared mixed entries weighted by sqrt(p_i p_j); the physical strict p_i price costs at most exp(NH/2) on the specified band. Expand G_t(O) into the four mixed low/high terms. For each term with at least one high factor this proves a squared bound ≤poly(beta) exp(−D' beta²/2+NH/2), arbitrarily smaller than exp(−D beta²) by fixing D'>2D+B+2. The low/low term, now bounded, obeys root's oriented (3) with the original charged partition ≤C exp(−c beta²)Z, not the spin-cut partition, and ||O_l||^4≤poly(beta). The squared triangle bound proves (4). This also clarifies why no cutoff of the transfer, no commuting of E with X, and no assertion of orthogonality of propagated high/low legs is legitimate or needed. Actual R127 bounded-band sigma² K_W thermal pricing and spatial Parseval carry over unchanged. This local spin clipping argument alone does not cover a_P^* on T. The bound does not suppress t=0; the original equal-clock combination remains outstanding.

### Relative-site completion by the exact matched one-step shift (independent AI referee)

The distinct R137 Haar reviewer identified the missing direct bridge for the remaining unbounded genuine relative-site leg. Let a_P^* eta_i=−Y P psi_i/sqrt(lambda_i) on the actual matched full smooth eigenbases (R135 (18) and §6). In the one-site adjoint sector, Y intertwines X_c=Y^*Y and T_c=YY^*; in particular Y^* T_c^t Y=X_c^(t+1) on this sector for all t≥0 by full spectral calculus. Therefore the two literal *internally propagated* Gram entries have the exact identity
```
 G_t^T(a_P^*;j,i)=G_(t+1)^X(P;j,i).                                      (5)
```
The two minus signs cancel, the external factor gains precisely (lambda_i lambda_j)^(-1/2), and each eigenbasis is used at its own placement. For t≤N/2−1 apply (4) to t+1 with the same strict band; the extra factor exp(−2c beta²/N+H) is bounded on H≤B beta²/N because beta²/N→0. For N/2−1<t≤N/2, cofinally t≥N/4, so root asymmetric §5 already has orientation exponent k(t)=t for the actual T leg plus its genuine R136 fourth moments. This covers **every nonconstant original R135 Gram constituent** with (4) in the specified external band, without inventing exponential moments in the site representation. At t=0, (5) identifies one site term with a *one-step* midpoint propagation, not a mesoscopic t=A N/beta term, and yields no missing suppression by itself. The Haar constant, sharp coincident contacts, and instantaneous virtual debt stay exactly as above.

## Verification scope

Direct author command from root: `cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean -t0 -DwarningAsError=true /absolute/path/to/HaarAdjoint137.lean` (using absolute binary directory in actual run); `python3 -I -B r137_research/verify_haar_adjoint137.py`. Six strict finite declarations certify the radial ODE first-jet Wronskian coefficient, division factors, noncommutative endpoint square and elementary prices; regularity, analytic integration, infinite transfer and Schatten limits are arguments in the cited notes, not a claimed end-to-end Lean proof. First attempted derivative import was unavailable in the local mathlib cache, so the file proves the exact jet identity using the installed ring library. One line-break syntax error in the squared-domination tactic was corrected. Final strict replay exited zero, standard axioms only (no sorryAx). The exact Python checks validate five immutable source hashes, 476 integrated true Bessel series coefficients and 476 radial ODE coefficients, actual spin blocks/rotations, signed two-endpoint Gram identities, strict/propagated negative controls, the joint high-spin support, mixed rectangular S4 factors and the exact one-step intertwining in finite fixtures; these are not numerical Wilson thermal spectra.
