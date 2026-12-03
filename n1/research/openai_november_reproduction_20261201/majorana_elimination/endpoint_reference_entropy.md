# The absolute endpoint vacuum and two-row cofactor through first curvature order

Li Botao, human operator. OpenAI Codex researcher `scope_review`, calculation for [Wilson–Majorana B08][issue], input [7edf8320][input]. On the original thermal lattice take $N=3t\ge36$, $V=N^4$, $\beta=4\log N$ and $m=-d$ with $0<d_0\le d\le1/2592$. Use the oriented physical Pfaffian $p$, its curvature-only regular reference $p_*$ and the largest absolute complementary two-row cofactor $F_1$ in their original charge normalization. Write $Z_{\rm abs},Z_*,Z_{F_1}$ for their integrals with weights $|p|,|p_*|,F_1$ against the Wilson density. Denote the corresponding probabilities by $\nu_{\rm abs},\nu_*,\nu_{F_1}$ and the pure Wilson probability by $\mu$. Uniformly on this fixed negative mass interval,
$$
 0\le\log(Z_*/Z_{\rm abs})=o(V/\beta),\qquad
 |\log(Z_{F_1}/Z_{\rm abs})|=o(V/\beta),\qquad
 \sup_{\nu\in\{\nu_{\rm abs},\nu_*,\nu_{F_1}\}}H(\nu\mid\mu)=o(V/\beta).
 \tag{1}
$$
Here $H$ is relative entropy. The first bound improves the order $O(V/\beta)$ in the [simultaneous admissibility estimate][admissible].

## The four positive laws

Write $q_P=\operatorname{tr}_{\bf2}U_P/2$ for the fundamental plaquette half-trace and $E=\sum_{P\;\mathrm{plaquettes}}(1-q_P)$. The logarithm $L_*$ of the regular Pfaffian in [the local logarithm calculation][regular] has site traces $L_x$. Let $\ell_x=\operatorname{Re}(L_x(U)-L_x(I))$ and $\ell=\sum_{x\;\mathrm{sites}}\ell_x=\log(|p_*|/p_m(I))$, where the flat thermal Pfaffian $p_m(I)$ is positive. On every field,
$$
 |\ell|\le C_{d_0}(E+Ve^{-a_{d_0}N}),\qquad
 |p|\le |p_*|,\qquad |p|/9\le F_1\le |p_*|/g .
 \tag{2}
$$
The last upper bound is the [complementary singular-product inequality][clip] at the regular floor $g\ge c d_0$. The lower bound uses the norm bound of nine on the physical Wilson matrix. All cofactor inequalities extend across physical zeros.

Use the event $\mathcal A_\rho$ that every fundamental plaquette chord is at most a sufficiently small fixed $\rho=\rho(d_0)>0$. On it $|p|=|p_*|$. Write $\mu_{\mathcal A}$ for the conditional pure law. The [periodic box estimate (2)][admissible] gives $-\log\mu(\mathcal A_\rho)\le C V e^{-c\beta}$. The integral lower bound there gives
$$
 Z_{\rm abs}\ge p_m(I)Z_{\rm g}e^{-C_{d_0}V/\beta},
 \qquad Z_{F_1}\ge Z_{\rm abs}/9 ,
$$
where $Z_{\rm g}$ is the pure partition. For each of the three weights in (1), (2) now bounds its normalized $\exp(\beta E/4)$ moment by a constant times
$$
 e^{C V/\beta+CVe^{-aN}} Z_{\rm g}(3\beta/4-C)/Z_{\rm g}(\beta)
 \le e^{C' V}
$$
by the [pure stiffness comparison][pure]. Hence its mean energy is at most $C V/\beta$. Taking the expectation of the log density relative to $\mu$ in (2) gives $H(\nu\mid\mu)/V\le C/\beta$. The fourth law $\mu_{\mathcal A}$ has entropy $-\log\mu(\mathcal A_\rho)$. Each law is translation invariant. A time translation carries the spin seam by unitary conjugation and preserves the singular values and the translated diagonal traces.

## One common rooted curvature law

For the pure measure the [four-dimensional spacetime source bound][spacetime] applies to every bounded Lipschitz test of finitely many $\sqrt\beta$-scaled plaquette imaginary vectors transported along fixed lattice paths to one root. For the sum of its translates, the limiting upper log moment per site is at most the source parameter times the three-color Maxwell mean plus a constant times its square. Apply the entropy inequality to both signs, first at fixed parameter and then tending to zero. Since the four relative entropies divided by $V$ tend to zero, all four joint laws converge to the same rooted Maxwell law. Root averaging of a test over color rotations preserves its expectation. This argument uses the pure pressure inequality in that source, which has no mass parameter.

For one orientation put $Y_P=\beta(1-q_P)$. For any subset of $k$ of these faces the pure expectation of $\exp[(3/8)\sum_P Y_P]$ is at most $(8/5)^{3k/2}$ by rotating an axis of the orientation to time in the [pure temporal transfer estimate (3)–(4)][tilt]. On $Y_P>u$ one has $e^{Y_P/8}-1\le e^{-u/4}e^{3Y_P/8}$. Expand the product on all $V$ faces of this orientation, then use entropy and translation to obtain for each of the four laws $\nu$
$$
 \mathbb E_\nu[Y_P\mathbf1_{Y_P>u}]
 \le 8\left[H(\nu\mid\mu)/V+(8/5)^{3/2}e^{-u/4}\right].
 \tag{3}
$$
This proves asymptotic uniform integrability for every fixed face and every fixed finite sum of such variables.

## The local second variation

For each site $x$ use the coordinate-ordered paths of the [local logarithm proof][regular], and take $X_e$ to be the shortest adjoint rotation logarithm of the framed link $e$. Its bounded length on the cut locus suffices. At graph distance $r\le N/8$ from $x$, the framed link is a product of conjugates of at most $C(r+1)$ plaquettes or inverses. Telescoping, squaring, and taking the expectation gives $\beta\mathbb E_\nu\|X_e\|^2\le C(r+1)^2$ by (3) and the adjoint chord bound. At larger distances use the bounded diameter.

Truncate to links within distance $R$ of $x$ in this gauge, setting the others to identity. At flat links the first derivative of $L_x$ is zero by constant color conjugation. Its two-link derivatives in unit directions have absolute bound $C e^{-a(\mathrm{dist}(x,e)+\mathrm{dist}(x,f))}$ throughout the simultaneous rotations. Integrate the first derivative in the discarded link variables and bound it by integrating the second derivatives from the flat field. Each term contains $\|X_e\|\|X_f\|$ and at least one of $e,f$ outside $R$. Cauchy–Schwarz and the previous second moments give a mean truncation error for $\beta\ell_x$ at most $C e^{-a'R}+C\beta e^{-a'N}$, after decreasing the rate to sum the polynomial shell sizes. This argument bounds the effect of the exterior on the Hessian as well as on the field.

At fixed $R$, the vectors $\sqrt\beta X_e$ have the same joint weak limit under all four laws. Indeed the based plaquette products for these finitely many links use fixed paths. With probability tending to one their constituent fundamental plaquettes lie near identity by (3). At that point the rotation logarithm of each product is smooth, and its derivative is the sum of the oriented, root-transported plaquette tangents with the derivative of the actual adjoint representation. Taylor expansion of this finite product and tightness give the linear Maxwell limit. The squares of these rescaled logarithms are uniformly integrable by their finite-face chord bounds and (3). All their quadratic moments therefore have the same limits.

With only the fixed patch links switched on, Taylor-expand $\operatorname{Re}L_x$ at identity to order two in these rotation coordinates. The Hessian used in every law is the same bounded matrix at that period and mass. The Taylor remainder multiplied by $\beta$ tends to zero in mean: on bounded $\sqrt\beta X_e$ it is $O_R(\beta^{-1/2})$. Here third derivatives in the fixed patch are uniformly bounded by differentiating the two gapped-resolvent integrals for $L_x$ once more. Each fixed-order derivative of the smooth mask and the finite stencil has uniform operator norm, each inverse has norm bounded in terms of $d_0$, and the diagonal trace has fixed dimension. Outside that bounded set the second derivative bound dominates the rescaled remainder by a constant times the sum of the rescaled squared lengths, whose tails vanish by uniform integrability. Thus quadratic expectations computed with the common bounded Hessian differ by $o(1)$, even along varying masses in the interval. Take $N\to\infty$ and then $R\to\infty$ to obtain
$$
 \sup_{d_0\le d\le1/2592}
 \beta\,\big|\mathbb E_\nu\ell_x-\mathbb E_{\mu_{\mathcal A}}\ell_x\big|
 \longrightarrow0
 \quad (\nu=\nu_{\rm abs},\nu_*,\nu_{F_1}).
 \tag{4}
$$

Conditional Jensen in $\mathcal A_\rho$ bounds $\log[Z_{\rm abs}/(p_m(I)Z_{\rm g})]$ below by $\log\mu(\mathcal A_\rho)+\mathbb E_{\mu_{\mathcal A}}\ell$. The same lower bound minus $\log9$ holds for $Z_{F_1}$. For each of the three weights its log partition relative to $p_m(I)Z_{\rm g}$ **plus** $H(\nu\mid\mu)$ equals its expected log weight relative to $p_m(I)$. By (2) the latter is at most $\mathbb E_\nu\ell+C_{d_0}$. Translation invariance and (4) prove every claim in (1).

## Endpoint cofactor and marked rows

In (3) take $u$ equal to a fixed positive multiple of $\beta$. For each fixed $h>0$ and each of the three probabilities in (1),
$$
 \Pr_\nu(1-q_P\ge h)=o(\beta^{-2}).
$$
For equality at the threshold apply (3) at $u=h\beta/2$. Every active site of the regular mask, in its support $S$, requires such a face within a fixed distance. The regular-law tail [equation (2)][regular] above $K_{B,d_0}V/\beta^2$ is at most $e^{-BV/\beta}$ for every fixed $B>0$ with the indicated choice of $K_{B,d_0}$. Both other laws inherit it with an $e^{o(V/\beta)}$ factor by (1)–(2). Below that threshold bound the $p$th power of $\beta^2|S|/V$ by $K_{B,d_0}^{p-1}$ times its first power. Its mean tends to zero. Consequently $\||S|/V\|_{L^p(\nu)}=o(\beta^{-2})$ for all fixed $1\le p<\infty$.

At the three physical lags $t,t\pm1$, the [undivided two-source estimate (3)–(5)][regular] now gives $o(\beta^{-2})$ for the $L^p(\nu_*)$ norm of each complete, origin-averaged bare Ward reading divided by $|p_*|$. Each ordered numerator or denominator estimator on two independent regular histories has $L^p$ norm $o(\beta^{-4})$ and variance $o(\beta^{-8})$. Its signed mean still uses the original cofactor orientation. The [center-copy coupling][center] gives $\mathbb E_{\nu_{F_1}}|\operatorname{Cov}(z_P,z_Q\mid\operatorname{Ad}U)|=o(\beta^{-2})$ at this endpoint: a disagreement on $P$ puts at least one of the two lifts at nonpositive physical half-trace.

At $m=-1/2592$ the [strict normalization lower bound][cost] gives $\log(Z_*/Z_{\rm abs})\ge cN^{4-3/2^{34}}$. Equation (1) is compatible with this cost. The signed-to-absolute vacuum ratio and the sign of the integrated numerator at this endpoint require further estimates.

Independent internal OpenAI Codex review by the parent researcher checked the common rooted curvature law, the uniform-integrability estimate, the gapped local Hessian, conditional Jensen, the cofactor normalization and the distinction between the reference and signed partitions.

The [finite replay](check_endpoint_reference_entropy.py) checks 144 rooted adjoint derivatives under noncommuting, varying transports and 243 exact entropy identities with signed and singular vacuum fixtures.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7edf83203d21f2ba98f3566d86c5d56dca80c5e4
[admissible]: admissible_absolute_pressure.md
[regular]: regular_reference_ward_moments.md
[clip]: tilted_clipped_endpoint.md
[center]: separated_center_ward_covariance.md
[cost]: curvature_reference_normalization_cost.md
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[spacetime]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
