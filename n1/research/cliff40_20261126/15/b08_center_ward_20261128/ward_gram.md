# Unrestricted Ward fluctuations throughout the physical mass cap

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3. Input `c2f7e8fbb042fa86a9847c7ebb9c4adfdcbb6798`. Use $3\mid N$, $N\ge36$, $V=N^4$, $t=N/3$, $\beta=4\log N$, and every real $|m|\le1/2592$. Let $\overline P,\overline{\widehat\delta}$ denote the complete raw two-history numerator and determinant integrands, averaged over any deterministic fine source-origin distribution in each history. Let $\Pi$ be the product of the two original oriented vacuum Pfaffians. All three include their physical mass dependence. Write $w\,dH$ for the unnormalized product Wilson density against product probability Haar.

For every real unit vector $v$ in four dimensions put $X=v_1\overline P+v_2\overline{\widehat\delta}+v_3\Pi+v_4$. For $j=1,2$ there is an absolute $C$ such that
$$
\left|\log\int |X|^j w\,dH +9V\log\beta\right|\le CV .
$$
In particular the smallest and largest eigenvalues of the unnormalized second-moment matrix obey these same logarithmic bounds. The direction may depend on $m,N$ and the origin distributions. The integration is over every link in both histories.

### Two static fields that separate the numerator from the determinant

Choose $p=2\pi/3$ and $\varepsilon=2^{-24}N^{-3}$. On the first field let $U_0(x_3)=\exp[-i\sigma_3\phi(x_3)]$ with $\phi(0)=0$ and $\phi(j+1)-\phi(j)=\arcsin[\varepsilon\sin(pj)]$. The three successive increments sum to zero. On the second field add $U_2(x_1)=\exp[-i\sigma_3\phi(x_1)]$. Every remaining link is the identity. The electric $03$ clover and the optional magnetic $12$ clover lie in neutral color three. Their spatial mean squares are $s\varepsilon^2$ with $s=1+\cos p=1/2$. The two clovers have disjoint Fourier supports, so their mixed contractions vanish after full spatial averaging. The neutral gluino has the free thermal inverse.

In this spatial mode let $a=2+m-\cos p$, $c=(a^2+1+\sin^2p)/(2a)$, and $q=(c+\sqrt{c^2-1})^{-1}$. The antiperiodic scalar Green function at time separation $u$ is
$$
J_u=\frac{q(q^u-q^{N-u})}{a(1-q^2)(1+q^N)}.
$$
Indeed it inverts the cyclic second difference with diagonal $2ac$, neighbor coefficient $-a$ and a negative temporal seam. The even-in-spatial-momentum spin projections are $aJ_u-J_{u+1}$ and $aJ_u-J_{u-1}$. Set $h=J_{t+1}-J_{t-1}$, $M=-4s(c^2-1)J_t$, and $L=2s(a-c)h$. In units of $\varepsilon^2$ the centered mixing row is $(-M,L)$. With both planes the supercurrent is $(2M,0)$. With only the electric plane it equals the negative mixing row, and the mass row is $(4s(a-c)J_t,2sh)$. Thus the two-history reduced rows at equal reference fields give
$$
P_{\rm both}/\varepsilon^4=-2ML,\qquad
P_{\rm electric}=0,\qquad
\widehat\delta_{\rm electric}/\varepsilon^4
=8s^2 J_t h\big[(a-c)^2-(c^2-1)\big]
=-8s^2\sin^2 p\,J_t h .
$$
Here and only in these witness formulas the two equal vacua have been divided out. [Spin traces and thermal inverse replay](physical_period/check_ward_gram.py) · [Mode derivation](reviews/heavy_orbit_transversality.md)

Throughout the cap $2<a<3$, $7/5<c<2$, $a-c>1/3$ and $1/4<q<1/2$. In particular $J_t\ge4^{-t}/48$ and $|h|=(q^t+q^{N-t})/[a(1+q^N)]\ge4^{-t}/6$. Both $|P_{\rm both}|$ and $|\widehat\delta_{\rm electric}|$ exceed $2^{-9}\varepsilon^4 16^{-t}$.

The energy of either witness is at most $2V\varepsilon^2$. For each free spatial momentum $k$, put $a_k=1+m+\sum_i(1-\cos k_i)$, where $i$ runs over the three axes. The squared free singular values at antiperiodic time momentum $k_0$ are
$$
(a_k-1)^2+\sum_i\sin^2 k_i+2a_k(1-\cos k_0)
\ge4(1-1/2592)/N^2 .
$$
Their product over $k_0$ is $2a_k^N(\cosh(N\omega_k)+1)$ with $2a_k\cosh\omega_k=a_k^2+1+\sum_i\sin^2 k_i$. The adjoint color and spin multiplicities give the flat Pfaffian lower bound $(1-1/2592)^{3V}$. Each static phase has size below $2\varepsilon$; the two perturbed hopping directions cost at most $8\varepsilon$ in operator norm. All singular values keep at least three quarters of their flat values. This gives the raw Pfaffian bound $(3/4)^{6V}(1-1/2592)^{3V}$ on each witness.

### Vacuum subtraction and the constant direction

Take two more witnesses with every clover zero. The first has identity links, the second is flat with temporal holonomy $i\sigma_3$. The latter changes two adjoint colors from antiperiodic to periodic time frequencies. Each affected spatial-mode product gains the factor $(\cosh(N\omega_k)-1)/(\cosh(N\omega_k)+1)\le1$. At zero spatial momentum $\omega_0=|\log(1+m)|$. The difference of the two **squared** Pfaffians is at least
$$
\Pi_{\rm flat}\,\frac{2}{1+\cosh(N|\log(1+m)|)}
\ge \Pi_{\rm flat}e^{-N|\log(1+m)|}.
$$
This includes the exact toron zero at $m=0$.

Evaluate $(\overline P,\overline{\widehat\delta},\Pi,1)$ at the two static and two flat pairs, first with complete spacetime averages. The determinant of these four rows has magnitude $|P_{\rm both}\widehat\delta_{\rm electric}|$ times their two raw vacuum products times $|\Pi_{\rm flat}-\Pi_{\rm toron}|$. The lower bounds above put it above $e^{-CV}$. Every entry is bounded by $e^{CV}$ by the complementary-Pfaffian bound. The least singular value is consequently at least $e^{-CV}$. For arbitrary origin distributions average each witness field over its own additional uniform spacetime shift. The mean of its row is exactly the complete-orbit row since the two extra shifts are independent and the thermal seam is carried with each source. For each direction $v$, some actual pair of shifts therefore has $|X|\ge e^{-CV}$ at the same action price.

### Haar integration and the two physical histories

Each component of $X$ has one-link trigonometric degree at most six. Gauge-fix the two spanning trees at this translated witness and apply the weighted one-link point-evaluation inequality on the remaining $6V+2$ links. The product lower bound is $e^{-CV}[C(6+8\beta)^{3/2}]^{-(6V+2)}$. For the upper bound use the pointwise $e^{CV}$ bound and integrate $6(N-1)N^3$ open temporal plaquettes across the two histories. Each independent one-plaquette mass is at most $C\beta^{-3/2}$. The same open-chain estimate applies to $\int w\,dH$. Cauchy–Schwarz now gives $\int X^2 w\,dH\ge(\int|X|w\,dH)^2/\int w\,dH$, proving both moment inequalities. [One-link and partition bounds](absolute_weight.md) · [Independent scope review](reviews/ward_gram.md)

For example, let $b$ be any real mass-mixing coefficient and take $d=\int(\overline P-b\overline{\widehat\delta})w\,dH/\int\Pi w\,dH$. The denominator is the square of the positive original signed thermal partition. Then $Y=\overline P-b\overline{\widehat\delta}-d\Pi$ has zero integral and
$$
\int Y_+w\,dH=\int Y_-w\,dH=\tfrac12\int|Y|w\,dH
\ge\tfrac12\sqrt{1+b^2+d^2}\,\exp[-9V\log\beta-CV].
$$
This is an unrestricted fluctuation bound after subtracting the actual physical mean. The sign of that mean remains the B08 endpoint question.

At the positive reference mass $a=1/2592$, let $\Pi_a$ be the product of the two positive Pfaffians and write $d\nu_a=\Pi_a w\,dH/Z_N(a)^2$ for the actual Wilson–Majorana sampling law. Strict accretivity and the full norm bound give $a^{12V}\le\Pi_a\le13^{12V}$. If $Z_g$ denotes the single-history pure Wilson partition, then $a^{12V}\le Z_N(a)^2/Z_g^2\le13^{12V}$. The explicit pure Wilson first-moment lower bound from the review is $2^{-406V}$ on every unit direction. Thus the very same centered residual, reweighted by the original sample vacuum, has zero mean and satisfies
$$
\operatorname{Var}_{\nu_a}(Y/\Pi_a)
=\frac{1}{Z_N(a)^2}\int\frac{Y^2}{\Pi_a}w\,dH
\ge 2^{-812V}13^{-24V}(1+b^2+d^2).
$$
This holds uniformly across the target mass cap with precisely the sampling law used in the [two-history estimator](physical_sampling.md).

For the recovered October word measurements, evaluate each likelihood at the same translate as its row, also for the vacuum and constant controls. Divide by the product of the fair word probabilities. The [terminal noise bound](averaged_sign_parts.md) with the frequency stated there gives pointwise relative error at most $2\epsilon_N+\epsilon_N^2$ on each translated term. The integrated first-moment error is at most this factor times $e^{CV}\int w\,dH$ uniformly over unit directions. Relative to the proved lower bound it tends to zero because $\epsilon_N\le2^{-8V\lceil\log_2\beta\rceil}$. The second moment follows by the same uniform upper bound and Cauchy–Schwarz. Increasing the base mask order by $60V$ suffices already at every admitted period, by the explicit constants in the independent review.

For the **original point-source measurement** one may also fix arbitrary values of terminal October links. Let the two histories specify $K_1,K_2$ links, with final noise stiffness $z$. The recovered positive normalized transition gives an exact density in each history between $e^{-K_i z}/Z(z)^{K_i}$ and $e^{K_i z}/Z(z)^{K_i}$ at every input, also when all terminal links are specified. Thus the posterior positive-reference law divided by $\nu_a$ has density at least $\exp[-2z(K_1+K_2)]$. For every choice of the intercept one can apply this inequality before minimizing the second moment. The posterior variance of each unit linear combination of $\overline P/\Pi_a,\overline{\widehat\delta}/\Pi_a$ therefore has lower bound
$$
e^{-2z(K_1+K_2)}2^{-812V}13^{-24V}.
$$
Indeed subtracting any intercept $d$ amounts to subtracting $d\Pi_a$ in the raw numerator. At target mass different from $a$, the three-feature estimate above contains $\Pi_m$ instead of $\Pi_a$. For this intercept replace the vacuum witness column by $\Pi_a$: the two flat-field difference bounds hold at $a$, and none of the other two columns changes. The same four-row estimates and constants apply. The positive reference posterior serves to sample the original signed target marks at any cap mass. [October likelihood bounds](physical_period/physical_orbit_measure.md) · [Recovered October comparison module](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/october/OctoberOutputComparison.lean)

[OctoberWardVariance.lean](physical_period/OctoberWardVariance.lean) proves the second-moment comparison for a pair of independent October likelihoods on a positive reference measure, including any fixed intercept in the residual. The clean and release library replays produced identical objects for both the imported output comparison and the new theorem. [Toolchain, direct input digests and axioms](physical_period/ward_variance_receipt.json)
