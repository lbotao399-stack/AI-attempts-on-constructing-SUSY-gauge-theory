# R134 — gap-matched smooth scalar compression of the actual original law; terminal observation at C beta

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Operator Renko6626; native OpenAI Dot Astra collective-response lane, root suggested the angular smoothing that preserves the existing read range. Input `263cdb18d963d7c885aa9789471cc038b4e68388`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Same even all-AP original signed strict inner subpole, beta=4 log N/K (active calendar K=1), fixed or joint a=P/N, selected one mass or individually centered mass average. No Codex, no route, score, G, tuned trajectory or D06 completion.

**New result.** The original monotone Taylor compression uses the cutoff B/sqrt(d)≪c/beta to obtain a superpolynomial tail on the native good event. Its overly small regularizing spectral scale is unnecessary. Construct another explicit positive compact finite-read polynomial with the **same** normalized original scalar covariance up to superpolynomial errors, good-band logarithm to the required precision, and smoothing scale **the actual native gap** u=c_*/beta. Its complete read radius remains O(beta² log beta); no hard field gate or tag is introduced in its density. It has actual absolute all-field simultaneous gauge Hessian O(beta). The entire terminal auxiliary noisy-observation H3 angular sector consequently begins at T=C beta, down from R133 C beta (1+log beta)², with **any required fixed polynomial error price** by choosing C large enough once for that price. No estimate yet for the central response below C beta, and no lower-bound claim on collective strip variance. The comparison of the original Taylor representative's terminal sector is an endpoint covariance comparison, not a claim of pointwise absolute conditional-response equivalence.

## 1. Actual pinned inputs and required clipping scale

- R78 `compressed_gibbs_heatbath.md` `69cec95f49d52927e6a12e564e7cd27e2de68d43` §§1–2: complete unlifted normalized signed comparison, positive finite Taylor compression and physical scalar mass mark.
- Native PR53 @`548321c0d44bf166c895ad11d69bf25978425a54`, `n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md` blob `f2f17d338387bba7ef075c905fcffe116fae9151` (1)–(5), as used in R78. At base mass the native good event G has positive original Pfaffian p>0 and every singular value of D at least u_0=c_0/beta. The original signed denominator Z_A>0; the weighted clipped comass M=prod_(j=1)^(6V) max(s_j,u_0), counting paired singular values once, obeys ∫_(G^c) e^(-beta E_W) M ≤ Z_A exp(-c beta²).
- R87 `actual_scalar_source_entropy.md` `ef917c7b875f30f4472b435d31505faea48424c1` §§2,4,6: same actual positive lift, clipping domination for arbitrary small real profile, base normalization, and bounded-projection comparison by supremum over bounded functions. The R87 native perturbed comass threshold u_*=c'/beta need not equal u_0. Fix u=c_*/beta smaller than u_0,u_*; no use of a negative/unproved gap outside G.
- R129 `root_score129.md` `52d5817e9d57e2a55b3b2a624fe75e8d13f90136`, `form_score129.md` `7f630b3ed6b99ca34f00316c66350e5af64b871c` §§1–2, all-field native Wilson form/heat bounds.
- R133 `observation_hessian133.md` `3d25529a605e121e014d93266f109938d5c48ca5` §§1,3–5, reviewed at `observation_hessian_review133.md` `1076a7df40f08dd34033e45dd55a41426332c449` (true quaternion posterior, absolute Hessian suffices for weighted cap Neumann estimate, no graph-degree price).
- R85 `actual_noise_localization.md` `5bfded6d3b6d93a0eddba199b4398323e53ac015` (1), exact stochastic-localization martingale and covariance bracket. These are same original Wilson ingredients, not the donor overlap path.

As usual V=N⁴, H=gamma5 D=H*, H²=D*D; for an admitted small real onsite profile v, H(v)=gamma5(D+diag v). Take fixed B>sup||D+diag v|| with slack; the quadratic norm margin and pairing on the base law are the native ones above. Cofinal beta gives 0<u<B/4.

## 2. Construct the sharper finite-range log on the angle before taking Chebyshev coefficients

Write theta(s)=arccos(s/B) for 0≤s≤B. Set theta_a=theta(2u/3), theta_b=theta(u/3), so that 0<theta_a<theta_b<pi/2, and
     
    theta_b-theta_a ≥ u/(3B),
    theta_a-theta(3u/4), theta(u/4)-theta_b ≥ u/(12B).

These follow by integrating |theta'(s)|≥1/B; the margins are not assumed equal. Define the decreasing real Lipschitz ramp chi_0=1 below theta_a, linear from 1 to 0 on [theta_a,theta_b], and 0 above theta_b. Let n=ceil(beta log(2+beta)), delta=u/(24B), b=delta/n. Let chi_n be chi_0 convolved in the real **angle** with n independent uniform probability densities of support [-b,b].

Each convolution sends a bounded C^j function to C^(j+1) (differentiate the integral at its two endpoints). For 0≤j≤n, differentiation on j different box kernels gives

    0≤chi_n≤1, chi_n decreasing,
    ||chi_n'||∞ ≤ 3B/u,
    ||chi_n^(j)||∞ ≤ b^-j (j≥1).

Indeed the difference operator T_b f=(f(.+b)-f(.-b))/(2b) has sup operator norm 1/b; averaging preserves the Lipschitz constant of chi_0. All convolution arguments differ by at most delta. The margins above guarantee chi_n=1 on [0,theta(3u/4)], chi_n=0 on [theta(u/4),pi/2].

Define G(theta) on 0≤theta≤pi/2 by
    
    G(theta)=log B²−2∫_0^theta chi_n(v) tan(v) dv.

Take the integrand exactly zero in the plateau near pi/2, avoiding any pole. Extend G evenly in theta and with period pi: it is constant near pi/2, and near 0 equals the even smooth log(B² cos²(theta)), so the extension is C^(n+1) with all needed derivatives matching. The even scalar function ell(s)=G(arccos(s/B)) on [-B,B] satisfies

    ell(s)=log(s²) for |s|≥3u/4,
    ell(s) constant for |s|≤u/4,
    ell(s)≤log max(s²,u²).                                          (1)

The last inequality uses monotonicity in |s| below u and equality at u, not a comparison to log(s²) at zero. Its sup is O(1+|log u|): the integral has no support after theta(u/4), and 0≤chi_n≤1.

We approximate ell by one genuine polynomial of degree O(beta² log beta). On the nonzero support of the integrand and its derivatives the distance to the pole of tan is at least c u/B. By a complex disk of radius c' u/B with fixed smaller c', the j-th derivative of tan is bounded by j!(C/u)^(j+1) for j≤n (fixed B). This also follows from the product derivative formula for sin/cos on such disks. On the zero-support plateau all derivatives of the integrand vanish, including at the matching endpoint by continuity. Leibniz with the box derivative bound gives

    ||G^(n)||∞ ≤ (C n/u)^n.

There is no additional factorial from composing with the angle; this is the reason to smooth in theta, not s². For real even periodic G define c_k=(2pi)^-1 ∫_(-pi)^pi G(theta)e^(-ik theta) dtheta (c_-k=c_k real, c_k=0 for odd k). Integration by parts n times has no boundary terms, hence |c_k|≤(Cn/(u|k|))^n for k≠0. Set

    r'=ceil(L n/u),
    P(s)=c_0+2 sum_(k=1)^r' c_k T_k(s/B),

where L>2C is fixed and T_k(cos theta)=cos(k theta) is the usual first-kind Chebyshev polynomial. The scalar Chebyshev series agrees uniformly with ell by absolute convergence and uniqueness of Fourier coefficients of the continuous periodic function G. For each fixed j=0,1,2, the elementary iterated polynomial Markov bound ||[T_k(s/B)]^(j)||∞≤C_j k^(2j) (including endpoints) yields

    ||P^(j)−ell^(j)||_(∞,[-B,B])
      ≤ C_j (Cn/u)^n sum_(k>r') k^(2j−n)
      ≤ C_j (r')^(2j+1) (C/L)^n
      ≤ exp(−c beta log beta).                                        (2)

Uniform summability of derivative series justifies successive derivatives of the limit (including both endpoints by one-sided continuity). In particular P is even and real, r'=O(beta² log beta). Constants can depend on fixed slack and inner subpole margins; nothing depends on N or the compact field.

## 3. Native scalar law and source comparison, without conditioning a signed law

Use a second, genuine positive, ungated compact representative on the original stored links

    Ftilde(U)=(1/4)Tr P(H(U)),
    mu_tilde(dU)=Ztilde^-1 exp(-beta E_W(U)+Ftilde(U)) dHaar(U).

Here H is the literal original unlifted Hermitian Wilson operator, not the positive-lift Hessian. A site-diagonal trace decomposition gives complete real original hopping-word reads of radius at most r'+O(1), no winding for all late lattices. P is even, so conjugation and the possible pseudoscalar sign of gamma5 under improper reflection preserve its trace and scalar derivatives. Thus all proper hypercubic symmetries, translations and the all-AP seam storage used in R78/R85 are preserved. The scalar source is the literal additive real mass derivative

    qtilde_x = partial_(v_x) Ftilde(U,v)|_0
             = (1/4) Tr P'(H) gamma5 E_x E_x* .

The local read of this derivative is at most O(r') by the closed-word trace and marked site. Site derivatives or link gradients of fixed order have polynomial-beta absolute bounds: use the rank-12 trace derivative and the scalar spectral polynomial sup; along any single stored real link geodesic the local trace derivative is a trigonometric polynomial with degree at most C r', so Bernstein bounds its derivatives, and sum over the polynomial-many links in its support. In particular qtilde_x is polynomially bounded, also shown more sharply below. No exponential-volume sup is introduced for local marks.

Let epsilon_N=exp(-c beta log beta) denote an error after absorbing any fixed polynomial powers of V,beta,N into reduced constant c. On G, (1),(2) and paired singular values imply

    exp Ftilde = p exp(O(V epsilon_N)),
    qtilde_x = (1/2) tr(D^-1)_(xx) + O(epsilon_N).

Here H^-1 gamma5=D^-1, the derivative of trace polynomial at any eigenvalue is valid, rank(E_xE_x*)=12, and no derivative of the event or inverse off G is used. For every field,

    exp Ftilde ≤ exp(3V epsilon_N) prod_(j=1)^(6V) max(s_j,u)
               ≤ exp(3V epsilon_N) M,

by (1),(2) and paired singularity, since (1/4) log det H² gives one logarithm per pair. This is an all-field positive bound, also at singular D. The native bad comass cost in §1 controls both |p| and the new weight there after original signed normalization. Consequently Ztilde/Z_A=1+O(epsilon_N) and the normalized new law differs from the original signed normalized gauge functional in total variation by O(epsilon_N). This only uses positive original denominator. The old R78 representative mu_r has the same normalized comparison. On G both raw mass marks agree with the displayed native inverse, and off G each is polynomially bounded while **both** positive law probabilities of G^c are superpoly. It follows means and fixed joint products of these two scalar mark families agree under their respective positive laws up to O(epsilon_N) uniformly in a fixed roster of site labels. In particular the physical scalar qpoly covariance of R78/R96, with same original signed normalization and paid contacts, agrees per pair to that precision. We did not need to transfer unbounded exponential tests by TV, or compare a new inhomogeneous signed normalization. Keep all original tuned/odd/contact gaps outside this scalar comparison.

## 4. Native all-field Hessian on the true new action

Set w(s)=(|s|+u)^-1 and f(s)=ell'(s)/2. On s>0,

    f(s)=chi_n(theta(s))/s.

It is zero near the origin, equals 1/s for s≥3u/4, extends oddly. On the only transition, sin theta≥1/2, |d chi_n(theta(s))/ds|≤6/u, u/4≤s≤3u/4. Thus |f(s)|≤C w(s) and |f'(s)|≤Cw(s)² uniformly incl. repetitions and zero. For s,t of one sign the divided difference integrates the derivative and the averaged (|s|+u)^-2 is exactly w(s)w(t). For opposite signs with |s|+|t|≥u, the sum of endpoint bounds divided by |s|+|t| is at most C w(s)w(t) because (|s|+|t|+2u)/(|s|+|t|)≤3. For |s|+|t|<u the derivative sup C/u² suffices. Write f_P=P'/2; (2), including second derivative bound, adds at most O(epsilon_N) to these divided differences by the mean value estimate. Since w(s)w(t)≥(B+u)^-2, same fixed-constant bounds hold for f_P.

Use R129 actual form A=W+beta^-1 from the native covariant Laplacian, M_v≥-C/beta on permitted small real profiles and K*=-K in D=K+W+M_v. For P_sigma=1_[-sigma,sigma](H), true low-singular spectral bound

    ||A^(1/2) P_sigma||² ≤ sigma+C/beta

follows by taking real parts of the native D-quadratic form on that subspace, not global Loewner comparison. Dyadically splitting |H|≤u, 2^j u<|H|≤2^(j+1)u gives

    ||A^(1/2) w(H) A^(1/2)|| ≤ C(1+log(1/u)+1/(beta u))
                              ≤ C(1+log beta).                     (3)

The log term pays O(1) per band, 1/(beta u) term is geometric; actual regularizing scale u, not much smaller B/sqrt(d), is critical. R129 genuine unitary covariant heat walk diagonal comparisons imply for all fields

    Tr(E_x* A^-1 E_x)≤C,    Tr(E_x* A^-2 E_x)≤C(1+log beta).

For latter the Fourier zero mode is at most C beta²/N⁴ and dyadic fine-momentum estimate integrates k³(k²+beta^-1)^-2, giving four-dimensional logarithm. Not a many-body gap. Together with (3), Tr E_x* w(H) E_x≤C(1+log beta), hence |qtilde_x|≤C(1+log beta) by local rank and trace duality.

Let J=H', D_2=H'' along any simultaneous real product link geodesic U_e(s)=exp(s a_e)U_e; S=sum_e|a_e|². Both selfadjoint. R133 §1 actual finite Wilson nearest-neighbor spin/adjoint two-jet estimate retains all cross derivatives in the polynomial trace:

    J² ≤ C diag_x(sum_(e incident x)|a_e|²)⊗I,
    D_2=sum_e D_(2,e),
    supp(D_(2,e))⊆{two endpoints}, ||D_(2,e)||≤C|a_e|².

By true trace-polynomial derivative in H-eigenbasis,

    |Ftilde''|≤C Tr(w J w J)+C |Tr(f_P(H) D_2)|.

Use R133 symmetric weighted trace AMGM for first term:

    Tr(w J w J)
      ≤ ||A^(1/2) w A^(1/2)||² ||A^-1/2 J A^-1/2||_HS²
      ≤ C(1+log beta)² Tr(A^-2 J²).

Last trace at most C(1+log beta) S by actual local heat diagonal and incidence bound, no factor V. Second term at most C(1+log beta)S by local diagonal w bound and support of each D_(2,e). Cross terms in trace derivative are not discarded. Original Wilson gauge action Hessian bounded absolutely by C beta S by fixed incidence. Thus on **every** real compact unlifted history

    |Hess(-beta E_W+Ftilde)[a,a]|
        ≤ C[beta+(1+log beta)³] S ≤ C' beta S.                      (4)

Same holds after freezing any stored variables (product totally geodesic coordinate submanifold). This is absolute operator bound, not uniformly convex prior. One-link prior oscillation O(beta): native fixed-rank endpoint first derivative of Ftilde O(log beta), Wilson part O(beta). R132 conditional uncolored Fisher and coherent-shift estimates apply to this same new representative with coefficient C beta and coherent radius c/beta at q~beta. No physical lower response fraction follows.

## 5. Genuine terminal sector at C beta on the new representative; transfer of its signed angular pairing

Use R85 exact full **fundamental** quaternion observation for new hidden law J_e(t)=t Z_e+W_e(t), Z_e=U_e in S³. Independent Gaussian observation likelihood gives literal posterior density proportional to exp(-beta E_W+Ftilde+sum J_e·Z_e) on original fundamental product, not adjoint quotient and not signed density. Measurement time is not physical transfer energy. On good J all |J_e|≥t/2, failing with probability ≤CV exp(-ct). As R133, restrict true posterior to product caps of fixed small radius r_0, e.g. 1/8, about J_e/|J_e|. Every exterior has one-link prior log oscillation C beta by §4, so for t≥C_0 beta, comparison of cap complement to r_0/2 inner cap bounds conditional probability of failing one cap by C exp(-c't). A union bound gives true posterior TV to cap law ≤CV exp(-c't).

The covariant negative log Hess on caps is -Hess L+diag_e(|J_e|cos theta_e), L=-beta E_W+Ftilde. By (4) it dominates ct I for t≥C_0 beta after increasing C_0. Cap domain is product of convex sphere caps with nonnegative face second fundamental form as in R133. Prior Hess block between edges vanishes when fine separation exceeds C r'. Apply R133 weighted Neumann estimate (§4, including fixed-cut unweighted tensor core justification on product corners): graph-distance layers M=exp(alpha d_G(e,S)) are product parallel, for graph-neighbor Hess blocks a one-layer offdiag conjugation costs (exp(alpha)-1+1-exp(-alpha)) C' beta, with no graph-degree factor. Thus on cap posterior for two bounded smooth local marks F,G,

    |Cov(F,G)| ≤ (C/t) exp(-alpha d_G(A_F,A_G)) ||grad F||_2 ||grad G||_2.

This estimate does not require monotonicity of Taylor polynomial, only genuine complete read radius and absolute operator Hess; both checked above. Restore actual posterior via TV (bounded marks) as in R133. For local F=qtilde_x and G a component of Z_e the actual read sizes/sup/gradient bounds are poly(beta), §3. Split product of locality exponentials across x,y as in R133: d_G(A_x,e)+d_G(A_y,e)≥d_G(A_x,A_y), and sum_e exp(-alpha d_G(A_x,e)/2) costs at most C|A_x|(1+r')⁴ by fine ball counting, without V. Integrate t^-2 for t≥T=C_0 beta, and bad observation/cap probabilities with all link sums. Denoting new bracket B_t(x,e)=Cov_(t,J)(qtilde_x,Z_e), this yields

    E∫_T^∞ sum_e |B_t(x,e)| |B_t(y,e)| dt
      ≤ poly(beta)[T^-1 exp(-c d(x,y)/r') + V³ exp(-c'T)].           (5)

All constants have fixed positive slack as C_0 increases. First term in H3 angular sum uses original jets-zero-through-three psi_bar:

    a^-2 sum_h |psi_bar(ah)| exp(-c|h|/r') ≤ C a²(1+r')⁸.

Uniform bad term with T=C_0 beta is **not** automatically superpoly at a fixed C_0: after physical sum crude price at most poly(beta) N^18 exp(-c'C_0 beta), using a^-1≤CN. With beta=4 log N/K, for any specified fixed p>0 choose C_0 once sufficiently large that 4c'C_0/K>18+p+1. This gives O(N^-p) after absorbing logarithms, on both allowed calendars. Terminal H3 sector on new representative is paid O_F(a² poly(beta))+O(N^-p) already at a constant multiple of beta.

Independent native clipped-review lane sharpened the signed terminal bound further: on the new law the signed endpoint bracket is precisely E Cov_(pi_T)(qtilde_x,qtilde_y) by conditional total covariance and the same innovation identity. Apply the single weighted cap estimate directly at time T to the two physical scalar marks, instead of integrating the absolute product. This gives the sharper signed bound poly(beta)[T^-1 exp(-c d(x,y)/r') + V exp(-c'T)] for the new terminal covariance. There is no link sum or integration in its bad term. In the physical H3 signed angular pairing the corresponding N-power is at most N^10, not N^18. The latter remains valid for the stronger **absolute integrated** statement (5). A second convenient derivative verification, also from the independent reviewer, is to use the same trace Hessian in a joint mass-and-link direction J=gamma5 diag h+H'_a. The quadratic-form bound J²≤2(gamma5 diag h)²+2(H'_a)² and H'' only for gauge links give the whole joint Hessian O(beta)(||h||²+||a||²), in fact O(log³ beta) for the fermion part. Polarize at h=e_x, ||a||=1 to bound ||grad_U qtilde_x||<=poly(beta), dimension free. This confirms the source-gradient price without relying on the finite polynomial frequency count. 

It remains to justify why this pays the **actual R78 scalar bracket**, not just different finite model. Keep original physical covariance price a^-2 sum_h C(h) psi_bar(ah). For same observation time T and either positive representative, innovation identity R85 gives exactly

    C_[T,∞)(x,y) = Cov(q_x,q_y) - Cov(E_T q_x,E_T q_y).

Joint law comparison after fixed observation kernel costs at most original TV discrepancy; kernel same Gaussian experiment in both. For real Q=q_x±q_y and corresponding Qtilde=qtilde_x±qtilde_y, choose common polynomial sup M. Exact variational identity

    E[(E[Q|J(T)])²] = sup_(k measurable, |k(J)|≤M) E[2 Q k(J)−k(J)²]

uses common test class for both joint laws; each tested expectation differs by a superpoly amount uniformly in k by §3 true good-event mark comparison and poly sup plus base-law TV. Subtract squared means and polarize to compare endpoint covariance matrices per pair. Supremum argument requires no posterior lower density, no unbounded function test and no transfer of whole random B vectors. Result uniform in T, including growing chosen T=C_0 beta; summing all h with any fixed original power price preserves superpoly. Thus **signed angular pairing of original R78 terminal bracket** also paid at this endpoint. This is not an assertion of (5) for absolute bracket of old monotone compression. If using new observation law for full decomposition, remaining interval is its actual middle, and R87 early trace bound transfers for bounded conditional projections as above (or directly by fixed lift entropy). We did not claim sparse-collar cap bound when many links unobserved.

All estimates uniform at admitted masses before linear per-mass averaging. No new tuned-mass/source hierarchy result, physical transfer gap, source-facing strip innovation lower, or G-register change. Original middle 0<t<C_0 beta still contains the low-information interval linked to actual interacting neutral qpoly response. New density could be useful for further posterior methods since removes artificial Hessian price without enlarging read range, but actual intermediate source covariance estimate is unpaid.

**Verification scope.** Exact rational angular-ramp convolution, finite scalar clipping/derivative and bounded projection algebra checks in `verify_collective134.py`. Trigonometric differentiation/periodic matching, spectral calculus and true continuum conditional-covariance transfer above are analytic derivations, separately reviewed. Finite Lean helpers in `Collective134.lean` prove the endpoint-margin arithmetic, opposite-sign divided-difference guard, and bounded-supremum transfer; no claim of end-to-end formalized native Wilson analysis.

**Native execution receipt.** `python -I -B r134_research/verify_collective134.py` exited 0: eight authentic Git blob pins (seven original scoped inputs and literal historical PR53 native gap/comass source), 200 exact endpoint-margin fixtures, 2988 exact box-ramp derivative identities and inequalities, 49923 rational scalar divided-difference guards (including zero, repeated spectra, opposite signs), 1428 Chebyshev endpoint/derivative guards, 2304 finite bounded-projection tests, and 128 conditional endpoint covariance identities. The scalar rational cutoff fixture is an algebraic guard, not a numerical evaluation of the transcendental actual angled clip. Lean 4.36/mathlib `cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean -t0 -DwarningAsError=true ../../r134_research/Collective134.lean` exited 0; all four declarations use only standard propext, Classical.choice and Quot.sound, no sorryAx. Initial unavailable Mathlib.Data.Real.Basic import and a strict linter for a redundant tactic corrected, then full strict replay. The analytic proof of the gap-matched log, all-field Hessian, and signed endpoint transfer has separately attributed AI mathematical review (not external human refereeing).
