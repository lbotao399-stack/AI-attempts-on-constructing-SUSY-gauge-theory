# Extensive actual scalar-source exponential moments and entropy control of the sparse observation bracket

D06 Issue #300 / PR #303, original Wilson–Majorana, human operator Renko6626. Input PR #303 `738e7df313682576a0f5b696ec0b7abd6177bc3a`. Native Dot root, native Astra mgf_native and orbit_entropy research; independent mathematical and finite algebra review. No Codex. We prove a uniform small-amplitude extensive MGF for the original all-field positive lift at common subpole masses, and also directly for the actual compressed positive law, without dividing an inhomogeneous signed Pfaffian. This pays an information budget polynomially large in the physical cutoff, rather than the small/global-exponential likelihood budget of R86. The remaining neutral middle is open. No critical-mass tuning or full D06.

## 1. Source and calendar; one common mass for all extensive profiles

Write V=N^4, beta=4 log N/K, a=P/N, fixed K>0 and admissible even tiling by L^4-site boxes, sqrt(beta)<=L<=2 sqrt(beta), N/L even; native strict subpole strip. On the R75 joint sequence a=(36*3^n)^-1, N=36*3^(2n), P=3^n the tiling is available, since consecutive admissible divisors of the form 3^j or 2*3^j have ratio at most 2 (N/L even). Fixed physical P also allowed on the native cofinal calendars.

Use the **actual original** all-AP signed Z_A(m), native PR53 @548321c0d44bf166c895ad11d69bf25978425a54, `n1/research/october_ym_majorana_20261124/wilson/signed_window/`:
- critical_mass_subpole_signed_chessboard.md, blob f2f17d338387bba7ef075c905fcffe116fae9151, (1)-(5), common gauge good event, same local mark A, H and positive comparison, all seams;
- critical_mass_all_ap_reflection.md blob be98d82487246de323997d672db2f502a037ea08, "Many marked boxes of independent local types": exact four-axis signed chessboard before Berezin integration, arbitrary even internal source, including scalar mass shifts;
- critical_mass_disseminated_lift_cost.md blob ffb2a3058fedb6f32a9c6a7df92ea0aa52f112bb, (1)-(3), absolute extensive numerator cost on fully disseminated marked event, every real site mass shift O(1/beta), multiplier exp(o(V)). Its proof uses clipping at fixed r, absolute source expansion and signed thermal pressure, so uniform over site profiles with that bound. This is not an inhomogeneous signed normalization assertion.

For fixed 0<b1<b2<b_pole put I=[-b2/beta,-b1/beta], choose larger I'=[-b'_2/beta,-b'_1/beta] with margins strict, b'_1<b1<b2<b'_2<b_pole. Set p(m)=V^-1 log Z_A(m), q_A=p', g(m)=Hhat_A(0;m)>=0. [mass_selected_variance.md](mass_selected_variance.md), blob 6e375e82bda22bd6461ccc709a09c4aae4006424, (1),(2) established on any such homogeneous strict interval
```
 q'_A=g-q_A/(1+m), |q_A|<=C, int_(I') g <= C beta^-1/16.
```
For each finite N, g is continuous; extend it by zero outside I'. Define A_m=sup_(rho>0) (2rho)^-1 int_(m-rho)^(m+rho) g(s)ds. For all m in I and |v|<=kappa/beta with fixed kappa small so that segment stays in I', the integral Taylor formula (in either direction) gives
```
 |p(m+v)-p(m)-q_A(m)v| <= C(1+A_m) v^2.                (1)
```
Indeed |q'_A|<=g+C, integrate with |v| times the integral over the centered interval. By the one-dimensional weak (1,1) maximal inequality, |{m in I:A_m>u}|<=C u^-1 int_I' g. For completeness on compact subsets of a level set select a finite interval cover witnessing averages >u, successively choose a longest remaining interval and discard intersecting ones; the threefold enlargements of the disjoint selected intervals cover, and their total lengths cost <=3 int g/u. Inner regularity finishes the bound. Hence a common m_N in a positive fraction (>half with large C) of I satisfies A_m<=C beta^15/16, and by continuity g(m)<=A_m. This is a **refined common selection** in the original strict strip, simultaneously for all profiles below; it does not assert a prior arbitrarily fixed mass has the maximal bound or that m_N is the Ward mass.

We also need mass-average rather than just selection. The frozen-lift H2 decomposition and scalar bound |q_H,x|<=C beta, loop row (3),(4) of mass_selected_variance and error O(V beta² exp(-c beta²)) imply 0<=g<=C V beta² everywhere on I'. Thus A_m<=C V beta². Integrating the weak-type tail for the uniform mass in I and using log V=K beta yields
```
 E_I A_m <= C beta^(15/16) [1+log(C V beta^2/beta^(15/16))]
           = O(beta^(31/16))=O(beta²).                  (2)
```
In particular B_m=C(beta²+1+A_m) is O(beta²) at the refined selected mass and in mass average. The per-mass covariance Fourier bound M_m in mass_selected_variance (5) has average M=O(beta^15/16). We will always average estimates for individual masses, not condition a mass-mixture.

## 2. Actual positive extensive partition upper bound from two chessboards

Use a fixed native tiling, its field-dependent but source-independent marked-box indicator, diagonal A=c1 P_mark/beta, H=(I+lambda A)^-1 A as in PR53 (2),(3). Let h=(h_x) be **any deterministic real site profile**, |h|_infty<=kappa/beta. In this section freeze A,H, determinant prefactor, and base mass m. Define the unnormalized positive-lift weight with perturbation
```
 w_l(h,U)=e^(-beta E) det(I+lambda A)^1/2 Pf(C(D_m+H+diag h)),
 Z_l(h)=int w_l(h,U).
```
The base lift is positive and uniformly gapped ||(D_m+H)^-1||<=C beta by native identity (D'+A)R=(I+lambda A)(D+H). Taking kappa small, Neumann along v h, v in [0,1], preserves the gap and orientation. The onsite perturbation is real Majorana-compatible. No derivative of an alarm or its boundary.

Use the exact PR53 polynomial identity before integration at the original uniform base m:
```
 w_l(h) integrates as Z_A(m) < prod_B exp(sum_(x in B) h_x M_x)
                                       (1+Y_1(B)-Y_0(B)) >_A .
```
Here M_x literal original scalar Berezin insertion for the additive mass, Y_0 is the native indicator and Y_1 the same indicator times its local lift mass exponential and determinant prefactor. Expand one of the three types in each box. Apply the actual multi-box reflection inequality to these even internal insertions, not to absolute fieldwise densities after integrating Grassmann. Every scalar M_x is invariant under physical reflection with the coordinate reflected, so the real profile changes only by permutation, and no crossing link is read by the site source.

For an unmarked box factor E_B=exp(sum h_x M_x), its full disseminated torus is a pattern with each site value h_x repeated V/L^4 times. The fully disseminated expectation is nonnegative by the box reflection construction. Apply a **second** single-site chessboard (all N even, arbitrary site scalar insertion) to this signed pattern. Homogeneous Z_A(m+h_x)>0 by native (1), and (1) here yields, upon taking the native box root:
```
 (Z_A(D E_B)/Z_A(m))^(L^4/V)
 <= prod_(x in B) (Z_A(m+h_x)/Z_A(m))^(1/V)
 <= W_B:=exp[q_A sum_(x in B) h_x + C(1+A_m) sum_(x in B) h_x^2].
```
This only bounds the unmarked signed numerator, not an inhomogeneous positive Pfaffian ratio.

For either marked type E_B Y_i(B), i=0,1, its full dissemination requires every native box marked. The pure event probability is <=exp(-cV) by PR53 and its referenced quenched chessboard. These fully disseminated Pfaffians are the original real site mass profile bounded in sup by C/beta (Y1 also adds its fixed O(1/beta) native onsite lift); positive determinant factors have product <=exp(C V/beta). The pinned critical_mass_disseminated_lift_cost.md (1)-(3) explicitly bounds the **absolute** numerator on this same event, including every site-scalar perturbation of sup C/beta and the allowed prefactors, by Z_A(m) exp(-c'V) for large N, uniformly. In particular: in its Eq (3) expand all 6V orthogonal onsite unit-row charge pairs; the bound only uses the maximum pair coefficient, not constancy within a box; single-site shifts and the original box shift may be combined. This is precisely the arbitrary h profile here. The all-event rate and denominator are those at the uniform original m. No appeal to sign positivity of arbitrary profile signed vacuum, nor to a tilted measure or the separate angular retained-zero transfer. After the outer box root both types have absolute cost <=v_0=exp(-c'L^4).

Taking absolute values of expanded **expectations** and summing gives
```
 Z_l(h)/Z_A(m) <= prod_B (W_B+2 v_0)
 <= exp[q_A sum_x h_x + C(1+A_m) sum_x h_x² + exp(-c'' beta²)].   (3)
```
Because |q_A|<=C and the quadratic upper bound nonnegative, W_B>=exp(-C kappa L^4/beta), so the total relative marked excess is <=C(V/L^4) exp(-c'L^4+C kappa L^4/beta)=exp(-c'' beta²) after reducing c'', since L^4>=beta² and V=exp(K beta). Positivity and Z_l(0)/Z_A(m)>=1 follow from original Eq (3) domination and (5) gives near equality. Every constant and error here is uniform over profiles (including profiles later chosen as a function of a posterior), not assumed for an inhomogeneous signed denominator.

## 3. Uniform MGF for the original positive lift

Let mu_l be the actual positive normalized w_l(0) gauge law at this fixed tag, q_l,x=1/2 tr [(D_m+H)^-1]_(xx), real and gauge invariant. Along h with H held fixed, Pfaffian logarithmic first derivative is sum h_x q_l,x; second derivative at v is -1/2 Tr(G_v diag h G_v diag h). Because ||G_v||<=C beta and ||diag h||_HS²=12 sum h_x², absolute trace <=C beta² sum h_x²; this follows from |Tr X²|<=||X||_HS², not from positive curvature of log Pf. Taylor yields fieldwise
```
 exp(sum h_x q_l,x) <= [w_l(h)/w_l(0)] exp(C beta² sum h_x²).
```
The scalar first raw source comparison is exactly the fixed-lift H2 of [frozen_loop_rotation.md](frozen_loop_rotation.md), blob 06d8a735bbd780b549ecd5c4fdcc40b661dc0585. On no-mark event equal; original off-event absolute first cofactor and lift off-event mark cost C beta exp(-c beta²) (PR53 (1),(3),(5)); means differ uniformly in x from signed q_A(m) by this amount. Multiply by sum |h_x|<=V kappa/beta: center discrepancy still exp(-c beta²) after reducing c. Combine (3) and the base normalization:
```
 log E_l exp[sum_x h_x(q_l,x-E_l q_l,x)]
   <= B_m sum_x h_x² + eps_N,
 B_m=C(beta²+1+A_m), eps_N<=C exp(-c beta²),
 ||h||_infty<=kappa/beta.                                  (4)
```
This is a genuine extensive positive-measure source MGF, at **all** deterministic profiles of small per-site amplitude, with a nonextensive intercept. It does not follow from a finite set of source derivatives and no exponential observable has been compared using total variation.

## 4. Also a direct compressed-law MGF, with an O(d) quadratic bound

For a direct positive-law bound with no TV floor on rare events, use actual R78 [compressed_gibbs_heatbath.md](compressed_gibbs_heatbath.md) blob 69cec95f49d52927e6a12e564e7cd27e2de68d43:
```
 D_v=D_m+diag v, Q_v=D_v^*D_v, B_D>sup||D_m|| fixed margin,
 L_d(x)=log B_D²−sum_(j=1)^d (1−x/B_D²)^j/j,
 F_d(v)=1/4 Tr L_d(Q_v), F_r(v)=range-r compressed Chebyshev log trace,
 d~beta³ log beta, r~beta² log beta,
 mu_r ∝ exp(-beta E+F_r(0)), q_r,x=partial_(v_x) F_r(0).
```
All real profiles of sup kappa/beta stay within the fixed norm margin, and these polynomials are exact seam-independent (no word winds). Prove pointwise domination at nonzero v rather than compare exponentially large readings by TV. With R_v=I+lambda D_v,
```
 D_v R_v^-1 - D_m R_0^-1 = R_v^-1 diag v R_0^-1.
```
Uniform bounded inverses and small kappa preserve Re D'_v + A/2>=c/(2beta) in PR53 (2). The same bordered-comass inequality of (3) there, applied to this Majorana-compatible real diagonal perturbation and the same A, yields u_*^k F_k(D_v)<=det(I+lambda A)^1/2 Pf C(D_v+H), u_*=c'/beta. This algebra needs just the contact/accretivity inequality, fixed A, and positive orientation of R_v and D_v+H along the continuous real path; all were checked above. Since the complementary comass is product of largest 6V-k paired singular values, max_k u_*^k F_k=prod_j max(s_j(D_v),u_*). The uncompressed L_d obeys everywhere L_d(x)<=log max(x,u_*²)+C beta² exp(-c d/beta²): use the uniform tail for x>=u_*² and monotonicity below it. Compression error is uniform (R78 bound C V H_d exp(-r²/d)). Thus
```
 exp(-beta E+F_r(v)) <= exp(eps'_N) w_l(v,U),
 eps'_N=O(exp(-c beta log beta)).
```
The perturbed source exponent is compared pointwise on every field, including singular original D_v. At base mu_r normalizing partition Z_r(0)/Z_A(m)=1+superpoly by R78. The R78 first source comparison, or equality up to polynomial approximation on the common good event and native first cofactor off it, gives |E_r q_r,x-q_A|=superpoly uniformly in x. All superpolynomial quantities absorb V, any fixed powers of N and beta.

We sharpen the deterministic Hessian from a generic Chebyshev Markov estimate to O(d). In a real direction h let H_h=diag h, Q'=D_v^*H_h+H_h^* D_v, Q''=2 H_h^*H_h. Write g_d=L_d':
```
 0<=g_d(x)=B_D^-2 sum_(n<d)(1−x/B_D²)^n <=min(d/B_D²,1/x),
 |g'_d(x)|<=min(d²/B_D⁴,1/x²)
```
for x in [0,B_D²], with the polynomial endpoint at zero. The first is the finite geometric sum, second finite derivative dominated by both d² and the infinite derivative sum. For 0<=x<=y<=B_D²,
```
 (x+y)|g_d^[1](x,y)| <= C d/B_D².                         (5)
```
If y>=2x, y>x, use (x+y)/(y-x)<=3, monotone 0<=g<=d/B_D²; else x>0 and use (x+y)<=3x and sup derivative <=min(d²/B_D⁴,1/x²), then x min(d²/B_D⁴,1/x²)<=d/B_D². For x=y use g', including x=y=0 where product zero.

Diagonalize Q_v. Since D_v is square even if singular, extend its polar partial isometry to a unitary U_0 (nullity equals cokernel dimension), D_v=U_0 sqrt Q_v. Put A_h=U_0^* H_h in this eigenbasis. Then Q'_(ij)=sqrt(x_i) A_h,ij+sqrt(x_j) conjugate(A_h,ji). The exact polynomial trace derivative (expand monomials; matrix derivative of g has entries g^[1](x_i,x_j)Q'_ij, valid at repetition by polynomial identity) yields
```
 partial_h² Tr L_d(Q_v)
  = Tr g_d(Q_v) Q'' + sum_(ij) g_d^[1](x_i,x_j) |Q'_ij|² .
```
By (5) and Cauchy |Q'_ij|²<=(x_i+x_j)(|A_h,ij|²+|A_h,ji|²), both terms bounded in absolute value by C d ||H_h||_HS². No operator inverse, commutation, gap, or fieldwise Pfaffian assumption. For compression, restrict F_r-F_d to the real line v+t h/||h||_infty (if h=0 trivial). A fixed small interval |t|<=c stays in norm margin even when h tiny; this is a polynomial of degree <=2d with sup<=C V H_d exp(-r²/d). Twice real polynomial Markov at interior point gives derivative difference O(d⁴ V H_d exp(-r²/d))||h||_infty²=superpoly ||h||_2² (even after V), so |partial_h² F_r(v)|<=C d sum h_x². Consequently use Taylor, (3) and base center to obtain the **direct** MGF
```
 log E_r exp[sum h_x(q_r,x-E_r q_r,x)]
 <= B'_m sum h_x² + eps'_N,    B'_m=C(d+1+A_m),         (6)
 ||h||_infty<=kappa/beta.
```
This holds on the literal original finite-range positive representative, no TV comparison of exponential moments. B'_m=O(beta³ log beta) both at the refined selected mass and in mass average by (2). The lift coefficient beta² is sharper; we use it below after transferring only bounded projections.

## 5. Entropic source means and actual rare events

For either positive law, q its source vector, B=B_m or B'_m and intercept eps as appropriate, the probability variational inequality gives
```
 E_nu[h·(q-E_mu q)] <= D(nu||mu)+log E_mu exp[h·(q-E_mu q)]
```
for nu absolutely continuous (Jensen applied to density ratio, extend if entropy infinite). Let Delta=E_nu q-E_mu q, choose the deterministic h=Delta/(2B). This is admissible uniformly for every nu: sup |q_l,x|<=C beta, B_m>=C beta² with arbitrarily large fixed coefficient; for q_r,x R78 sup O(sqrt(d)) (or beta²), B'_m>=C d and d~beta³ log beta, hence ||h||infty<=kappa/beta. Substitution gives
```
 ||E_nu q-E_mu q||_2² <= 4 B [D(nu||mu)+eps].           (7)
```
For an actual gauge-measurable event A with p=mu(A)>0, nu=mu(.|A) has entropy log(1/p). The exact identity p Delta=Cov_mu(q,1_A) now yields
```
 sum_x |Cov_mu(q_x,1_A)|² <=4 B p² [log(1/p)+eps].     (8)
```
For the compressed positive mu_r this is a true arbitrary-p bound, no TV floor, including very rare events; for the native fixed-tag lift sharper B. For polynomial rare p (e.g. exp(-k beta)) the sharper lift covariances also transfer to mu_r with absolute superpolynomial error (all bounded marks). This improves the generic covariance-CS price O(M p) in squared source norm by one power of the rare probability up to polylogs. It does not supply spatial decay for events with p of order one, and no conditioning a signed probability.

A genuinely signed bounded rare nuisance has the same improved price. If a real gauge mark b satisfies |b|<=L_0 1_A, 0<p=mu(A)<=1/2, decompose b=b_+-b_-. For nonzero m_±=E b_± use nu_±=(b_±/m_±)mu; its entropy is <=log(L_0/m_±). Apply (7) to the two covariances m_± Delta_±, and use m_±<=L_0 p and monotonicity of x sqrt(log(1/x)+eps) for 0<x<=1/2. This gives
```
 ||Cov_mu(q,b)||_2 <= C L_0 sqrt(B) p sqrt(log(2/p)+eps).
```
For the translation-invariant actual compressed law, a translated family b_h and physical relative test psi_bar have Cov(q_0,b_h)=Cov(q_{-h},b_0). The sampled compact test has l2 norm <=C_F a^-2, so a one-sided mixed physical error is bounded by
```
 |a^-2 sum_h Cov(q_0,b_h) psi_bar(ah)|
 <= C_F a^-4 L_0 sqrt(B'_m) p sqrt(log(2/p)+eps'_N).
```
For polynomial-beta L_0 and an actual rarity p<=poly(beta) exp(-k beta), this is paid at fixed P for K<k, and jointly for K<2k (strict margin); e.g. the R84 hard plaquette event k=1.716328125 qualifies for K=1. This is an actual mixed source/rare mark bound, not a b-b covariance theorem or a centered all-field q-q decay estimate. It uses the direct MGF, not a transfer of rare event probabilities by TV.

## 6. Actual orbit-channel entropy is only O(s t⁴) even for large s t⁴

Use R86 [sparse_orbit_localization.md](sparse_orbit_localization.md) blob b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a. Choose a deterministic observed set S of s links, J_e(t)=t U_e+W_e(t) quaternion noisy channel at t<=c numerical. Product reference lambda_t is independent Haar-noisy output. Let R_U(J) be the density relative to lambda^S after uniformly independently gauging a fixed hidden U, and R=E_mu R_U. This reference can be used for mu_l (fixed tiling still gauge invariant) or mu_r. Both gauge law and q are invariant, so output has density R and the orbit-averaged posterior
```
 nu_J(dU)=R_U(J) mu(dU)/R(J)
```
has exactly the same conditional q mean as the actual posterior (integrate site gauges in numerator and denominator). We make no claim the two posteriors coincide on nongauge-invariant observables. The average entropy equals I=E_mu int R_U log(R_U/R) d lambda^S. It is bounded by
```
 I = E_mu int R_U log R_U - int R log R
   <= E_mu log int R_U² <= C s t^4.                     (9)
```
Here int R log R>=0, Jensen under probability R_U lambda^S, and **uniform** orbit second moment from R85/R86, with no small z condition. For clarity expand R_U as product of centered edge factors k-1, gauge leaves cancel, distinct subsets orthogonal in lambda^S. Each leafless subset has squared norm <=(Ct)^|S'|; every connected leafless component has >=4 edges on the simple N>4 nearest-neighbor graph, rooted count <=s C^j. Product over components bounded by exp(sum connected weights) <=exp(C s t^4) for t small fixed, even z=s t^4≫1. This is the only use of gauge orbit information. Combining (7),(9) on the actual positive fixed-lift law gives the trace rather than operator bound
```
 sum_x Var_l(E_t q_l,x) <=4 B_m(C s t^4+eps_N).        (10)
```
Use (6) instead for literal mu_r if a direct weaker coefficient suffices.

For the sharper lift price on mu_r, transfer only the bounded conditional projections. Uniform in mass/tag, native and R78 positive laws differ by superpoly TV, and on common no-mark event q_r and q_l differ superpoly by the actual polynomial source comparison, with polynomial sup elsewhere. Hence for any observation kernel of fixed hidden U, joint law comparison tested against bounded functions of J and one bounded source mark costs superpoly (Markov kernels contract TV). For a bounded real f, E[(E[f|J])²]=sup_{|g(J)|<=||f||infty} E[2 f g-g²], uniquely maximized by conditional mean up to null sets. Use a common polynomial sup for both marks, compare both expectations uniformly in g; subtract E[f]² likewise. Summing over V sites preserves superpolynomial error, also after any fixed polynomial normalization. Thus (10) transfers to mu_r with coefficient B_m=O(beta²) at selected m and averaged, intercept superpoly, without transferring the exponential tilt by TV. The comparison is uniform in t and S, and does not require fixed tiling translation invariance.

## 7. Physical early-sector extension, including separated insertions

The actual R86 thick sparse collar S and thin core H are defined by ell=floor(T/beta^A), T=a^-1/2 beta^(-15/64-eta) and fixed A>1; R=Cr complete reads and w=O(R log N), s~Vw/ell, grid averaged over translations/proper hypercube. Conditional interior residual and all terminal estimates of R86 continue to hold literally for mu_r (complete action retained). For each t the grid-averaged early kernel K_t(x,y)=Cov(E_t q_r,x,E_t q_r,y) is translation invariant PSD<=C. Its unnormalized Fourier eigenvalues sum to the site trace V K_t(0)=sum_x Var(E_t q_r,x) averaged over grids. No extra V factor in (10). R86 physical angular price uses normalized Fourier test sup <=C_F a^-4/V=C_F/P^4. For the whole interval [0,t] the martingale kernel is this K_t exactly, hence
```
 |a^-2 sum_h K_t(0,h) psi_bar(ah)|
 <= C_F a^-2 P^-4 beta² s t^4 + superpoly.              (11)
```
All constants uniform on the actual common selected mass or after mass averaging as in (2). Choose any fixed 0<epsilon<2 and
```
 t_ent=(a^(2+epsilon) P^4/(beta² s))^(1/4).
```
This lies in t<=c for large N on both calendars, and all early angular cost is O_F(a^epsilon) (superpoly errors pay polynomial P). At joint P~a^-1, s~a^-15/2 polylog, z_ent=s t_ent^4~a^(-2+epsilon)/beta², **polynomially large**; t_ent~a^(11/8+epsilon/4) times logarithms. This goes well beyond R86's t~a² (for delta=1/2) and even beyond an exponential likelihood/bad denominator argument limited to z=O(log(1/a)). At fixed P s~a^-7/2 polylog, z small and the exponent is also 11/8+epsilon/4; do not claim the same dramatic improvement over R86 fixed-volume bound. Observation time is auxiliary, not physical transfer energy.

Thus original H3 two-mass physical angular pairing on joint sequence, after the actual contacts and cubature, equals the middle sparse kernel pairing over [t_ent,t_+] plus
```
 O_F(a² beta⁸ + beta^-4eta + beta^(-4eta-4A) + a^epsilon) + superpoly.
```
Near terminal and interior residual paid by R86; t_+ still poly(beta) by its core conditional comparison. At fixed P the analogous t_ent statement holds. No bound yet for the middle neutral response.

If the relative test psi_bar is supported at distance >=delta_phys>0 from physical zero (fixed disjoint/guarded separated insertions), there is a sharper **noncoincident** variant: take ell=floor(a^-1/beta^A); w≪ell. The conditional residual is compactly supported at fine d<=C ell and hence is exactly outside the test support for large N. The late core walks at all contributing d>=delta_phys/a have D>=c beta^A, superpoly with same poly(beta) t_+. Thus no near Taylor price is needed; s/V=O(a poly(beta))=O(a polylog(1/a)). Joint s~a^-7 polylog, t_ent~a^(5/4+epsilon/4) times logarithms, and physical early (11) still holds. This applies only to tests vanishing in a fixed physical neighborhood of the diagonal, not the arbitrary supports of D06 acceptance.

## 8. Scope and donor boundary

The proof uses real extensive profiles of per-site size O(beta^-1), native original strict subpole signed normalization at the uniform base, actual fixed positive lift, and exact compressed positive local representative. It establishes neither a sharp physical mass normalization nor arbitrary complex/Grassmann/tuned sources, nor concentration of the physical a^-3 hierarchy at macroscopic scales. Entropic trace is a quantitative low-noise extension; the genuine intermediate-time source covariance is not estimated. The full D10 hierarchy, translations, Spin(4) and source mixing stay open. No scientific score, G-register, other-owner or other-route edit.

Live source: main 1617836c3360bdd26a4ec40f516f9c2bcb6b3332, existing D06 Issue #300 Renko6626 and PR #303 no comments. Donor PR #268 at 0f52be149599fa41959d854a2aa99f0b2e0d409d adds overlap-only b02_native_sharp_guard_compensator_2342.md blob dcf2952853f5e843b943772ce9145b0b8d7c372f: overlap sharp guard Schur compensators freeze actual host exterior blocks, true mixed guard tail still required; no Wilson–Majorana supplier. We did not import the alternate angular retained-zero mass profile theorem or a donor overlap mass law.
