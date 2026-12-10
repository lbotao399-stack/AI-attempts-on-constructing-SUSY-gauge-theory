# R135: fourth replica gauge-orbit likelihood and activation of the direct small-response source entropy branch

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only; operator Renko6626, native Dot Astra source-response lane, no Codex. Input `ddd667919c9a2d205a71f77ab8ef883f2dd2ddf3`; frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Same strict common inner subpole beta=4 log N (or fixed K in the R87 observation argument), selected common mass first, even all-AP. This is a quantitative **small-total-information** improvement of the actual projected scalar response, not a bound on the relative propagated two-collar score, the full middle bracket or D06.

Pinned inputs: R85 `actual_noise_localization.md` `5bfded6d3b6d93a0eddba199b4398323e53ac015`, R86 `sparse_orbit_localization.md` `b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a`, R87 `actual_scalar_source_entropy.md` `ef917c7b875f30f4472b435d31505faea48424c1` §§5–7 (true orbit channel, comparison of bounded conditional variances, sparse collar physical test). R84 `center_quotient_covariant_transport.md` `cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9` §1, R134 `observation134.md` `85075931978ed840c8ded1a6905d6971b9dc17e0` §§1–5, actual curvature-squared orbit information. R134 `collective134.md` `97ad7d945335f44be0571344c4142ff9559f9e96` §§1–3 (new gap-matched positive representative and actual scalar comparison), R134 `clip_entropy134.md` `910b34a068585baa255d1135b4571d86ac7204f4` §§1–3, (6)–(7) (all-field bounded q_c, direct cap and selected B0=O(beta^(1/3))).

## 1. R86 fourth centered moment of the literal gauge-averaged observation likelihood, replayed for the new application

Novelty boundary: R86 `sparse_orbit_localization.md` §2 and Eq. (6) already establish this uniform fourth (indeed every fixed even) centered-likelihood moment. We expand and check the four-replica argument at the actual R134 law/observation to make the needed application explicit. The **new** result starts with the small-response entropy activation in §2; it is not a claim to discover the fourth-moment estimate again.

Let S be any deterministic subset of stored fundamental links with cardinality s>0 on the cofinal simple periodic fine lattice N>4; V=N^4. The actual observation is J_e=t U_e+sqrt(t) G_e in quaternion R^4. The single-edge reference lambda_t is the law of J for independent uniform Haar U_e. Its radial marginal R=|J_e| is the literal noncentral Gaussian radius, independent of the direction of the unit drift; direction conditional on R is uniform Haar on S^3. With product reference lambda_t^S, the density of the gauge-averaged observation conditional on fixed hidden gauge orbit [U] is

    R_U(J) = int_(site gauges g) product_(e=(x,y) in S) [1+delta_e(J_e,g_x U_e g_y^-1)] dg,
    delta_e = exp(R_e theta_e dot u)/M(R_e) - 1,
    M(R) = int_Haar exp(R theta dot u) dtheta.

R is normalized exactly and strictly positive for every finite real J. The centered factor has zero Haar average in either u or theta at fixed radius. For all R≥0, M(R)≥1 by Jensen and |exp(R theta dot u)-1|≤R exp R. The same bound applies to |M(R)-1|, giving |delta_e|≤2R exp R. Under the reference radius R≤t+sqrt(t)|G|, Gaussian integrability yields

    E_R sup_(theta,u) |delta(R,theta,u)|^k ≤ C_k t^(k/2),  k=2,3,4, 0<t≤t0≤1.         (1)

Indeed divide R by sqrt(t), bound it by 1+|G|, and use exp(kR)≤exp(k(1+|G|)). These are **untruncated independent radii**, not a read restricted to an all-good event. The constants depend only on four real dimensions and k.

Expand R_U−1 into all nonempty edge subsets A⊆S, integrating the product of their delta factors over the site gauges. Any A with a degree-one vertex vanishes identically by its independent Haar gauge integral. Every surviving A has no leaves and every connected component of A has at least four distinct edges (girth 4 lower bound, no loops/parallel edges on cofinal N>4). We never assume tree independence of nontrivial components that meet at their vertices.

For the fourth power expand four labeled nonempty leafless subsets A_1,A_2,A_3,A_4, using four independent copies of site gauges. Conditional on all radii, J directions are independent under lambda_t^S. If an edge belongs to just one subset, integrating its direction gives zero, by its zero Haar mean for fixed gauges. For any surviving labeled tuple, let B=union of the four sets and k_e=#{i:e∈A_i}∈{2,3,4}. Conditional on all hidden gauges, bound the integrand absolutely by product over e∈B of products of sup |delta|^k_e. Independent radii and (1) thus pay

    C^m t^(sum_e k_e / 2),       m=|B|,                         (2)

with C independent of U,N,S (all gauge integrals have mass one). There is no requirement that the four replicas be independent after integrating the output; repeated edges use the *same* R and its kth moment, not a kth power of a first moment.

The union graph has no leaf, since every edge is in a leafless copy. Every connected component therefore has at least four edges. A connected edge set of m edges through a given anchor edge has at most C_1^m possibilities: a depth-first doubled spanning-tree walk of length O(m) in the bounded-degree line graph encodes a connected vertex set in that graph. The cardinality of the observation roster anchors it by s, with no unobserved volume factor. Each occupied edge has eleven possible replica bit masks of size 2,3,4. The count of connected *labeled* union components with m edges is thus ≤s C_2^m. When several components are present, absolute weights factor by components (or are bounded by the product), omitting the disjoint-vertex and nonempty-per-label constraints only for an upper bound. This does not assert any hidden field mixing.

Write z=s t^4. If the union has exactly one component, each of the four subsets is nonempty and leafless, hence sum_e k_e=sum_i |A_i|≥16. The exponent in (2) is at least max{8,m}. Summing the connected count costs ≤C s t^8: the finitely many m=4,…,8 terms cost t^8, the m≥9 sum is bounded by the positive geometric tail for t0 small enough. If the union has at least two components, use t^(sum k_e/2)≤t^m; the sum of single labeled component majorants is A≤C s t^4. Count unordered collections by overcounting ordered tuples with replacement and dividing by k! (each genuine collection of distinct components has k! orderings). The total k≥2 costs ≤exp(A)−1−A≤C' z² when z≤1. Combining bounds and taking absolute majorants **only after the exact singleton/leaf cancellations**, the true nonnegative fourth centered moment obeys

    int |R_U−1|^4 dlambda_t^S ≤ C [z²+s t^8] ≤ C' z²    (s≥1, 0<z≤1, 0<t≤t0).    (3)

This is uniform over every actual compact SU(2) field, including highly curved ones. The fourth centered moment is much stronger in the small-z range than an uncentered bound int R_U^4≤exp(Cz) (which would not give the needed tail). The proof does not divide by a rare global likelihood, nor apply the R134 Mayer log expansion outside its stated small-radius region. It does not use curvature for (3); the extra curvature powers enter below through the **separate** first information moment. The case s=0 is exactly R_U=1.

## 2. Pay the rare saturated entropy branches with the fourth moment, not a uniform posterior bound

Now use the true positive new gap-matched scalar representative μ_c of R134 at a selected mass. The joint hidden/output experiment first gauge-averages the hidden U before observing, as in R134. Gauge invariance of μ_c and q_c implies the same joint law of all gauge-invariant marks q_c,x with the output J as in the original quaternion channel. Conditional hidden posterior of the averaged experiment at J has density R_U(J)/r(J) relative to μ_c where r(J)=E_c R_U(J). This posterior is for the original orbit channel, not a replacement by a signed measure nor a posterior of the ungated raw-frame observation interpreted as orbit likelihood.

Let X(J)=E_c |R_U(J)-1|². Jensen and (3) give ∫ X² dλ≤C z². Let Δ_x(J)=E_c[q_c,x|J]−E_c q_c,x; by the literal covariance identity and R134 uniform |q_c,x|≤M (M fixed),

    |r−1|≤sqrt(X),   |Δ_x|≤2M sqrt(X)/r   for every x.                       (4)

Write D_J=D(μ_c(dU|J)||μ_c) (finite at finite J). A useful exact cancellation avoids any small denominator:

    r D_J = E_c[R_U log R_U] − r log r
          ≤ E_c[R_U(R_U−1)] − (r−1) = X.                       (5)

Here log u≤u−1 and r log r≥r−1. This is an upper bound for the **posterior entropy times the actual output density** and holds also at arbitrarily small r. One may average D_J under r λ, not under λ without the factor. In particular for any c>0,

    E_J[D_J 1_(X>c)] ≤ ∫ X 1_(X>c) dλ ≤ (1/c) ∫ X² dλ ≤ C z²/c.              (6)

Choose B*=C_* beta^(1/3) large enough that it bounds the actual selected mass B0_m in R134 clip_entropy134 (6) on the same selected set; its constant can depend on the fixed strip/selection. Enlarge the coarse dual coefficient to Bglob=C beta, which is admitted by the all-field O(1) mark bound. Take c_beta=κ0 (B*/beta)^2 with fixed κ0>0 small enough (depends on M and the true admitted mass-profile radius κ/beta). For beta sufficiently large c_beta<1/4. On X≤c_beta, r≥1/2 and (4) gives |Δ_x|≤2 B* κ/beta **simultaneously for every x**, by the choice of κ0. Thus the unconstrained optimizer h_x=Δ_x/(2B*) is in the actual entire profile cube of R134. The direct entropy dual there pays

    Σ_x |Δ_x|² ≤ 4B* (D_J+eps_sp)  on X≤c_beta;
    Σ_x |Δ_x|² ≤ 4Bglob(D_J+eps_sp)  always.                        (7)

The superpoly intercept stays superpoly after these polynomial multipliers. Combine the good contribution bounded using the full mutual information, and the bad contribution by (6),(7). Use R134 curvature-squared information I([U];J)=E_J D_J≤C z/beta² for t≤c'/log beta. This input also holds directly for μ_c: the R134 orbit argument uses only actual gauge invariance, fixed-plaquette second moments E(1−tr U_p/2)^2≤C beta^-2, and independent actual channel radii; the moment transfers from μ_r to μ_c by the bounded good comparison in R134 collective134 §3. No likelihood moments or unbounded extensive MGF have been transferred by TV; (3) uniform U and (7) are direct in μ_c. We obtain the actual selected scalar projected variance trace

    Σ_x Var_c(E_c[q_c,x|J_S(t)]) = E_J Σ_x |Δ_x|²
       ≤ C [ beta^(-5/3) z  +  beta^(7/3) z² ] + eps_sp,
       z=s t^4≤1, t≤min(t0,c'/log beta).                              (8)

At z≤C beta^-4 the second term is at most the first, so (8) is <=C beta^-5/3 z+sp, compared with the prior selected beta^-1 z in R134. Here use the actual selected pressure coefficient, not a fictitious per-mass uniformly bounded maximal pressure. For arbitrary separately averaged masses the R134 global coefficient averaged as O(beta^(4/3)) still applies; (8) is not claimed for that experiment. Formula (8) uses the same q projection at finite N with entire source profile (no symbol-level perturbation or fitted linear covariance). It does not bound the middle where z can be large, nor show little conditional response at each physical collar layer.

## 3. Effect on the actual physical fixed-volume early observation endpoint

R87 §6 bounded projection variational identity and R134 collective134 §3/5 transfer the actual bounded joint conditional projection variance between new μ_c and old μ_r. q marks agree to superpoly on the original no-mark good set, both priors' bad probabilities pay every fixed polynomial, and both marks are polynomially bounded. Apply the common observation kernel and use sup over bounded functions of J with a common bound; sum the finitely many V diagonal terms at superpoly cost. This transfers the variance trace (8) rather than the posterior likelihood law or entropy inequalities. For the actual R86/R87 sparse collar translate and proper-hypercube average, averaging preserves the trace bound. R87 §7 gives its physical angular test weight C_F a^-2 P^-4 with no additional volume multiplier. For fixed physical P>0, choose

    t_new = (a^(2+epsilon) P^4 beta^(5/3) / s)^(1/4),   0<epsilon<2.

Then z=a^(2+epsilon)P^4 beta^(5/3)≪beta^-4 and lies in t≤c'/log beta. The early-sector physical angular cost is O_F(a^epsilon)+sp. Relative to selected R134 t_ent=(a^(2+epsilon)P^4 beta/s)^(1/4), this expands the actually paid fixed-volume endpoint by beta^(1/6), preserving the physical a-power. The same arithmetic allows sufficiently slowly growing P if a^(2+epsilon)P^4 beta^(17/3) stays bounded, but not the native joint P~a^-1 calendar at those eps. In particular when s t^4 grows polynomially, no activated quadratic branch or fourth-moment gain is asserted. Terminal, later spectra, actual relative collective variance fraction, physical low tangent, full D10 and D06 are unchanged.

**Remaining mechanism.** A further all-volume improvement would need genuine local/posterior source MGF control after sequential conditioning, not merely the fact that each observation has weak local likelihood and the initial μ_c admits the direct source cube. In the source-facing B→C prediction no generic conditional gap turns (8) into a positive lower fraction of the collective energy. We do not reinterpret (8) as a mixing claim or as a G obstruction. Exact finite checker and strict finite Lean helpers accompanying the analytic proof verify replica cardinality/edge cancellation and posterior entropy-tail algebra only.

**Author execution receipt.** On native Dot cloud cwd, `python -I -B r135_research/verify_source_response135.py` passed seven authentic input pins, 20 actual periodic leafless subsets, 729 single-component and 63 multi-component fourth-replica label configurations plus 140 exact singleton-output cancellations, all 256 rational degree-four Haar sphere moment tensors, 128 unit quaternion cycle prefixes, exact two-disjoint-cycle polynomial fourth moment, and 1,536 rational finite posterior/denominator/rare-tail guards. The linear-centered Haar diagnostic is not a proof of Gaussian likelihood analytic moments. `cd lean-tools/audit; PATH=../lean-4.36.0-linux/bin:$PATH lake env lean -t0 -DwarningAsError=true ../../r135_research/SourceResponse135.lean` exited 0: six declarations (four-replica incidence, singleton cancellation, denominator-free entropy envelope, good density, small branch, rare tail), standard axioms propext/Classical.choice/Quot.sound or subsets, no sorryAx. Fixed initial unused binders and explicitly established nonnegativity of 2r−1 before strict replay. Analytic graph counting and actual entropy/source transfer are independently reviewed and not claimed formally verified.
