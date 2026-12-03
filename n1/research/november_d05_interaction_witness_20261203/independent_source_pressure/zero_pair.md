# A logarithmically divergent second moment for the centered separated mass response

Issue #299, Wilson–Majorana D05. Human operator Renko6626. OpenAI Codex, independent signed-source lane. Frozen scientific input `496b64b7c802cf87e13431a8b22630ea45a352a2`. The additional input from PR #268 is the regular Pfaffian crossing at `3d1c398d20b9810b6d383487f8667ed4f06bb4bb`.

## Claim and source convention

Fix the physical four-torus of side \(L\), \(a=L/N\), \(N=3t\ge36\), \(-1/2592\le m<0\), and finite \(\beta>0\). Gauge links and spatial spinors are periodic and temporal spinors antiperiodic. Use the original complete adjoint Wilson operator, its canonical oriented real Pfaffian \(p(U)=\operatorname{Pf}(CD_m(U))/\operatorname{Pf}(C)\), and product Haar. Set \(w=e^{-\beta E_W}\), \(Z=\int wp>0\), \(Z_{\rm abs}=\int w|p|\). Keep two nonzero nonnegative smooth tests \(f,g\) with compact supports a fixed positive physical distance apart. Choose \(N\) large enough that both tests have positive samples and the clover links, including a one-link collar, remain disjoint from the mass support. Such \(N\) exist along every sufficiently fine refinement by multiples of three. Below \(f_x,g_x\) denote the samples with any fixed positive quadrature factors. A further finite nonzero real normalization of either mark at each cutoff preserves the divergence.

Let \(\Pi_f=\sum_x f_x\Pi_x\) with the whole spin–color identity at each site. The mass source shifts \(D_m\mapsto D_m+u\Pi_f\). Thus differentiation inserts \(-\sum_x f_x\lambda_x^TC\lambda_x/2\) in \(e^{-S_f}\). Put \(b_f(U)=\partial_u p(D_m+u\Pi_f)|_{0}\). It is an undivided polynomial, including at zeros. For the gauge mark take \(Q=\sum_x g_x |F_{12}(x)|^2\) with all four clover leaves and \(|F|^2=-2\operatorname{tr}(F^2)\). The same theorem holds for \(Q=\sum_x g_x(1-\operatorname{tr}_{\bf2}U_{12}(x)/2)\). Give the gauge mark the positive exponential tilt \(e^{sQ}\). Then with \(q=Z^{-1}\int wpQ\), \(r=Z^{-1}\int wb_f\), the exact connected response is

\[
\partial_s\partial_u \log\!\int w e^{sQ}p(D_m+u\Pi_f)\big|_0
 =Z^{-1}\int w(Q-q)(b_f-rp).
\tag{1}
\]

All cutoff parameters, support weights, test normalizations and operators are held fixed in these partial derivatives. There is one mass insertion, and \(\partial_u Q=0\), so there is no mixed differentiation contact in (1). The two identity subtractions are explicit. Local derivative counterterms supported on the intersection of the two source supports vanish. This statement treats the specified mass and clover marks. Any further operator mixing in a different renormalization prescription requires its own source insertions. [Full mass source, lines 69–111](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L69-L111) and [original Wilson and clover convention](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md#L25-L60).

**Finite-cutoff obstruction.** For the auxiliary positive *absolute-Pfaffian* probability \(d\mu_{\rm abs}=w|p|dU/Z_{\rm abs}\), define the divided estimator off \(p=0\) by

\[
Y=(Q-q)(b_f/p-r).
\]

Then \(\int|Y|\,d\mu_{\rm abs}<\infty\), but \(\int_{\{p>0\}}|Y|^2 d\mu_{\rm abs}=\int_{\{p<0\}}|Y|^2 d\mu_{\rm abs}=+\infty\). In each sign sector \(\mu_{\rm abs}(|Y|>H,\ \pm p>0)\ge c_{N,m,\beta,f,g} H^{-2}\) for sufficiently large \(H\). The constants can depend on every displayed parameter. The sign factor and finite ratio \(Z_{\rm abs}/Z\) needed to represent (1) leave this divergence in place. The centered undivided integrand in (1) is continuous and bounded on the compact link space at each cutoff.

## The mass residue at the actual crossing

PR #268 constructs at the specified \(N,m\) a regular Pfaffian zero, \(dp\ne0\), with a two-dimensional complex kernel of \(A=CD_m\). We use its two modified spatial-3 layers at times 0,1. A kernel section \(u\) is spatially constant up to its fixed color vector and a unit temporal phase. At each time its phase-removed spin direction tends to \((1,\sigma)/\sqrt 2\) for one chosen branch \(\sigma=\pm1\) as the nonzero splitting parameter \(\eta\to0\). On that charge block \(\gamma_5=-\sigma_1\). The limit follows on **all** time slices for each fixed finite \(N\), since there are finitely many period steps, all approaching the identity. Consequently, choose \(\eta\) small enough that every site's chiral density has the same strictly nonzero sign. With \(u\) normalized one can enforce \(-\sigma u(x)^\dagger\gamma_5u(x)>1/(2N^4)\) at every site by continuity from its limit \(1/N^4\). No choice uniform in \(N\) is used. [Regular crossing, lines 30–58, blob `0f8bef2d2474c041f275ba415891fac5cad49fce`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3d1c398d20b9810b6d383487f8667ed4f06bb4bb/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L30-L58).

The restriction of the marked skew matrix \(C\Pi_f\) to the kernel is nondegenerate. Indeed take \(v^T=u^\dagger\gamma_5 C^{-1}\). The relation \(D_m^\dagger=\gamma_5D_m\gamma_5\) yields \(v^T A=0\), so skew symmetry gives \(Av=0\). Also

\[
 v^T C\Pi_f u=u^\dagger\gamma_5\Pi_f u,\qquad
 |u^\dagger\gamma_5\Pi_f u|>\frac{\sum_x f_x}{2N^4}>0.
\]

The skew pairing makes \(u,v\) independent. In a basis starting with these two vectors, the remaining skew block of \(A\) is nonsingular. The linear coefficient of the Pfaffian in the direction \(C\Pi_f\) is the marked kernel pairing times the complementary Pfaffian, up to the fixed nonzero basis and orientation factor. Thus \(b_f\ne0\) at this crossing. This is a statement about the complete insertion, with neither a normalizer nor an inverse at the singular background. It also identifies why sign-changing or pseudoscalar profiles would need a separate residue check.

## A magnetic insertion with a nonzero centered residue

On this crossing the two spatial-1,2 links are homogeneous SU(2) lifts about orthogonal axes at angle \(\theta\), with \(1-\cos\theta=-m+\delta(\eta)\) and \(\delta(\eta)\to0\). Choose \(\eta\) sufficiently small that \(0<2\theta<\pi/2\). The spatial-3 modifications preserve the 12 clover. Each 12 face has \(\operatorname{tr}_{\bf2}(U_p)/2=1-2\sin^4(\theta/2)\in(0,1)\). All four oriented imaginary leaf vectors are nonzero cyclic conjugates of the same commutator vector. Conjugating by one step of the four-edge cycle rotates the vector by angle at most \(\theta\), and any two corners are connected by at most two such steps. Their pairwise dot products are strictly positive. [Wilson plaquette price, lines 7–14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3d1c398d20b9810b6d383487f8667ed4f06bb4bb/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L7-L14) and [cyclic clover corners, lines 64–75](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3d1c398d20b9810b6d383487f8667ed4f06bb4bb/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L64-L75).

At a site with \(g_x>0\) flip the central sign of its outgoing direction-1 link. This diffeomorphism preserves every adjoint Wilson matrix throughout a neighborhood and preserves \(p,dp\) up to pullback, and \(b_f\) exactly. It changes the two adjacent 12 plaquettes and at most two of the four leaves at any one clover. With \(S_-\) the sum of flipped leaf vectors and \(S_+\) the sum of unflipped ones, the difference in the squared vector-sum is \(-4 S_+\cdot S_-<0\) on each affected clover. Multiplication by the fixed clover normalization keeps this sign. At the chosen center exactly two leaves flip. Every affected summand in \(Q\) has the same weak sign and one has a strict change. For the alternative plaquette-energy mark, each of the two face changes is \(+2\operatorname{tr}_{\bf2}U_{12}/2>0\) before weighting, and the chosen base has positive weight. The two lifts therefore have different \(Q\). This argument uses their open neighborhoods in Haar integration, with the actual Wilson weight at each lift. It does not presume equal Wilson action. For any fixed centering constant \(q\) at least one lift has \(Q-q\ne0\). At that zero the complete connected numerator \((Q-q)(b_f-rp)\ne0\).

## Two sign sectors and the finite signed mean

In a product neighborhood of the selected lift, use the real normal coordinate \(v=p(U)\) and tangential coordinates \(y\). Shrink it to a compact box \([-h,h]\times B\) with \(B\) of positive tangential volume. For some \(j_0,n_0>0\), the Haar Jacobian times \(w/Z_{\rm abs}\) is at least \(j_0\) and the modulus of \((Q-q)(b_f-rp)\) is at least \(n_0\) throughout this box. Integration of \(|Y|^2\) costs at least \(j_0|B|n_0^2\int_0^h dv/v\) separately on either side. Taking \(0<\pm v<n_0/H\) gives \(c=j_0|B|n_0^2/2\) in the one-sided probability lower bound once \(H>n_0/h\). Within this regular chart the absolute moment of order \(s\) is locally finite for \(s<2\); at \(s=2\) the divergence is logarithmic. Globally the first absolute moment is bounded by \(Z_{\rm abs}^{-1}\int w|(Q-q)(b_f-rp)|\), finite by compactness. The physical response integrates the latter numerator with its sign, against \(w/Z\) as in (1). The tail estimate on rare neighborhoods establishes no signed lower bound for that integral.

## The undivided mass response projected onto one measured gauge slice

There is an actual positive-measure replacement for the divergent norm above. Fix any observation time \(t\). Let \(\mu_t\) be the **original physical** probability on gauge-invariant spatial link data of that slice. It is positive by the ordinary thermal trace. For a spacetime site \(y\) let \(b_y=\partial_{m_y}p\), \(r_y=Z^{-1}\int w b_y\), and push the centered **undivided** signed measure \(w(b_y-r_y p)dU/Z\) forward onto this slice's gauge-invariant Borel sigma algebra. For every \(m>-1\) in the domain of the canonical transfer, any coupling and every temporal separation, this pushforward has a real density \(h_{y,t}\) with

\[
 \int h_{y,t}\,d\mu_t=0,\qquad
 \|h_{y,t}\|_{L^2(\mu_t)}\le\sqrt{r_y(c-r_y)}\le\frac{3}{1+m},
 \qquad c=\frac{6}{1+m}.
 \tag{2}
\]

The projection means integration over all unobserved variables with the original signed numerator. It differs from computing a configuration's divided source under \(\mu_{\rm abs}\). [Original full local-mass splice and its operator order](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L184-L206).

For the proof use the measurement-side transfer \(S=MKM\), \(M=(vF_m^{\rm can})^{1/2}\), on the physical Gauss space, with \(\rho=S^N/Z\). The spatial gauge multiplication \(G\) commutes pointwise with \(M\). The mass insertion at \(y\) has the bounded representative \(X_y=(F_m^{\rm can})^{-1/2}(\partial_{m_y}F_m^{\rm can})(F_m^{\rm can})^{-1/2}\), \(0\le X_y\le cI\), and \(MX_yM=v\partial_{m_y}F_m^{\rm can}\). These expressions can equivalently be obtained on a dense subspace from the order bound and extended. Multiplication by a gauge-invariant \(G\) commutes with \(X_y\) at the insertion cut. If \(G\) is bounded and real, cyclicity and the original source map give the centered pushforward pairing

\[
 L(G)=\operatorname{Tr}\big[(X_y-r_y)\rho^\alpha(G-\mu_t G)\rho^{1-\alpha}\big],
 \qquad \alpha=\frac{(t-y_0)\bmod N}{N}.
\]

Reversing the cyclic ordering replaces \(\alpha\) by \(1-\alpha\); either orientation gives the same bound. At coincident times this is the exact product \(X_yG\), since the two primitive source factors are \(F_{m_y+u}^{\rm can}e^{sG}\) with mass-independent \(G\). There is no same-source mass Hessian here. For self-adjoint \(B\), the thermal quadratic form \(\sum_{ij}p_i^{1-\alpha}p_j^\alpha|B_{ij}|^2\), in a spectral basis of \(\rho\), is bounded by \(\operatorname{Tr}\rho B^2\). Weighted arithmetic–geometric mean bounds the weight by \((1-\alpha)p_i+\alpha p_j\), and Hermiticity equates the two resulting sums. The endpoint case follows directly. Cauchy–Schwarz in this form and \(X_y^2\le cX_y\) give

\[
 |L(G)|\le\sqrt{r_y(c-r_y)}\,\|G-\mu_t G\|_{L^2(\mu_t)}.
\]

The functional is real on real tests by its undivided Haar formula. The real Riesz representation theorem now gives (2), including the indicator-function identities that identify the pushed measure. The real density extends the identical constant to complex tests by ordinary complex \(L^2\) Cauchy–Schwarz. In particular for every gauge-invariant bin \(B\), its centered signed mass response has absolute value at most \(\sqrt{r_y(c-r_y)\mu_t(B)(1-\mu_t(B))}\). The equal- and antipodal-cut dominance results already give stronger estimates on the cuts they cover. Here the observation time can be arbitrary, including unequal thermal arcs, and the tested quantity can be any gauge-invariant function measurable on that single cut. [Ordered thermal inequality](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_signed_two_time_mass_insertions.md#L7-L27), [antipodal adjoint measure](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_antipodal_adjoint_marginal.md) and [companion thermal magnetic bound](thermal_bound.md).

For a four-dimensional smearing \(f\), the density for each observation slice is \(h_{f,t}=\sum_y f_y h_{y,t}\). With a spacetime clover test written \(Q=\sum_t Q_t\), the exact response is \(\sum_t\int h_{f,t}(Q_t-\mu_t Q_t)d\mu_t\). The triangle estimate costs \(\sum_y|f_y|\sqrt{r_y(c-r_y)}\) per observation cut. For a dimension-three scalar with the engineering smearing \(f_y=a^4a^{-3} f(ay)\), \(\sum_y |f_y|\) grows as \(a^{-3}\int |f|\) at fixed physical volume, before any multiplicative renormalization. Slice projection gives finite, regulator-uniform control per **bare site**, and exact identities for the smeared response. Constructive physical control requires cancellation or other estimates across these sites and observation cuts, as well as a fixed signed projection onto the prescribed gauge test.

## Scope and overlap

PR #268 already proves simple poles and infinite second moments for its two-history projected **Ward** estimators using this crossing. Its Chebyshev theorem also gives a super-polynomially accurate local gauge representative for the mass insertion on eligible strict-subpole tilings with \(-b/\beta\le m\le0\), \(b<b_{\rm pole}\), \(\beta=4\log N/K\). That theorem controls an **integrated undivided error**, which is compatible with the infinite divided second moment proved here. The additional step above is to prove a single-history residue for **each** nonnegative sampled physical mass test and its **centered, separated** magnetic clover or plaquette. It costs no conditional inverse at a zero. This excludes a positive \(L^2(\mu_{\rm abs})\) proof for the explicitly divided estimator even before removal of the cutoff. It leaves open the normalized undivided lower bound on the actual admissible interacting hierarchy. [Prior Ward poles](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3d1c398d20b9810b6d383487f8667ed4f06bb4bb/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md#L75-L81), [prior local gauge representative](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f9682fffec94120e872d8a8b2dae412216f7f7ec/n1/research/openai_november_reproduction_20261201/majorana_elimination/even_gauge_representatives.md#L5-L29) and [frozen D05 gate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/milestones/catalog.md#L4670-L4691).

Fermionic estimator divergences near measure zeros are known in lattice field theory. Yunus and Detmold discuss the general mechanism and establish divergent variances for other operators and models. Here the crossing, mass-profile residue and center-sensitive magnetic source are tied to the original four-dimensional Wilson–Majorana action. [Yunus & Detmold, Phys. Rev. D 106, 094506 (2022)](https://doi.org/10.1103/PhysRevD.106.094506).

## Checks run

`python3 -I -B check_zero_pair.py` passed with 72 rational enclosures for the unnormalized chiral densities on two period roots at \(N=36\), six changed clovers after a center flip in a fixed 12-plane, 22 exact dyadic sign-shell checks, and a two-bin Riesz-density check at all five separations of a noncommuting rational transfer fixture. The spin enclosure uses a crossing bracket at \(m=-1/3000\). The quaternion test is a separate rational check of the clover calculation. In the scientific checkout, `git show 3d1c398d20b9810b6d383487f8667ed4f06bb4bb:n1/research/openai_november_reproduction_20261201/majorana_elimination/check_negative_mass_zero_pair.py | python3 -I -B -` also passed for \(N=36,39,45,48\). The continuum estimate and the general finite-dimensional proof above were not checked by Lean.
