# The terminal fermion action at prescribed October output links

Issue 149, Wilson–Majorana B08. Li Botao, human operator. Calculation by OpenAI Codex on input 5fa9c151c661ca413c816a2f6d820f2992510ed6. Take the thermal Wilson law and the centered October ratio-three blocks of the [all-depth clamped forest theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/all_depth_clamped_forest.md). Keep its fixed patch, viable cutoffs, stiffness ratios, and optional fine clover-slice pins. Write $N$ for the fine side, $\beta$ for the fine Wilson stiffness, with $\beta/\log N$ tending to a finite positive constant, and $m$ for the real bare mass in $[-12/(25\beta),0]$. The product of $k$ blocking factors is $L=3^k\mid N$. Use the deep range $k\ge K$ of that theorem. At the last gauge step observe any $s$ distinct directed positive links, of stiffness $z$, and prescribe **every one of their values**. All unobserved gauge variables are integrated. Conditioning on inverse links is equivalent after inversion.

## Signed division at fixed output

Given the history through the penultimate field and the last site and predictor tags, each observed bond has density proportional to $\exp(z\operatorname{Re}\operatorname{tr}_{\mathbf2}(V_e P_e^{-1})/2)$ against Haar, where $V_e$ is its prescribed value and $P_e$ its prediction. All last predictions use the original shared site tags. The common one-bond normalizer is independent of $P_e$ by Haar invariance. Integrating the unobserved bonds gives one. Averaging the observed product over tags gives a positive likelihood between two constants whose ratio is $e^{2zs}$, uniformly in the prescribed values and the history. The last fermion block and its source coefficients depend only on the preceding gauge fields. Thus this same likelihood multiplies every undivided terminal coefficient. [October block and density](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean) · [Exact terminal-link observation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/center_lifts.md)

On the common clean event $G$ of the deep forest proof, the original fine Wilson matrix has $\operatorname{Re}D_W(m)\succeq h'I$ with $h'=((1-\theta)u-12/25)/\beta>0$, for the fixed angular parameters in that proof. The clamped scalar $P$ is positive there. Include the complete kernel contact determinant $\det(c_L)^{1/2}$ in the positive base measure $d\nu$, as in the [undivided terminal coefficient](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/funded_terminal_precision.md). Write $F_r$ for the comass of the undivided clamped coefficient of $2r$ unit fine source rows in the same normalization, so $F_0=|P|$. For each fixed nonnegative integer $r$ the original estimates give
$$
 \int_{G^c} F_r\,d\nu
 \le (C_r\beta)^r C_r e^{-c_r\beta^2} Z_{\rm cl},
 \qquad Z_{\rm cl}=\int P\,d\nu>0 .
$$
Write $a$ for the observed-link likelihood. Since $\int_G P\,d\nu\ge (1-C_0 e^{-c_0\beta^2})Z_{\rm cl}$, division by the **positive** integral $\int_G aP\,d\nu$ gives
$$
 \frac{\int_{G^c}a F_r\,d\nu}{\int_G aP\,d\nu}
 \le \frac{(C_r\beta)^r C_r e^{-c_r\beta^2+2zs}}{1-C_0 e^{-c_0\beta^2}} .
 \tag{1}
$$
In particular for $zs=o(\beta^2)$ the signed observed body $\int aP\,d\nu$ is positive at all prescribed values for sufficiently large $N$. At bounded $z/\beta$ the entire outgoing gauge configuration can be prescribed whenever $(N/L)^4=o(\beta)$, since it has $4(N/L)^4$ links. These are pointwise densities with respect to the product Haar measure on observed bonds. The [Lean bound](../../october/OctoberObservedLinks.lean) checks the selected product and the shared-tag sum using the original October definitions.

## Quadratic coefficient

Let $Q_L$ be the composed spin-trivial fermion average, of norm at most one. The terminal contact $c_L$ satisfies $I/3\preceq c_L\preceq (1-L^{-1})I/2$ by iteration of the exact contact recursion. Both $c_L$ and its inverse act separately on each terminal site. On $G$ the history precision $G_L^{-1}$ is the inverse of $c_L+L^{-1}Q_LD_W(m)^{-1}Q_L^\dagger$. This covariance has Hermitian part at least $I/3$, hence $\|G_L^{-1}\|\le3$. The exact elimination formula gives
$$
 \|G_L^{-1}-c_L^{-1}\|\le\frac{9}{Lh'},\qquad
 \operatorname{Re}G_L^{-1}\succeq
 \left(\frac{1-L^{-1}}2+\frac1{Lh'}\right)^{-1}I .
 \tag{2}
$$
For the second inequality the fine/terminal joint form is at least $h'\|x\|^2+\|c_L^{-1/2}(y-L^{-1/2}Q_L x)\|^2$. The triangle inequality and weighted Cauchy–Schwarz bound $\|y\|^2$ by this form times $(1-L^{-1})/2+1/(Lh')$. Substitute the actual nonselfadjoint Schur solution for $x$. For the first inequality the fine matrix in the elimination is $A=D_W(m)+L^{-1}Q_L^\dagger c_L^{-1}Q_L$, with $\|A^{-1}\|\le1/h'$ on $G$.

Write $\langle G_L^{-1}\rangle_a$ for the charge-normalized Hessian of the negative logarithm of the observed terminal Grassmann density at zero. Odd coefficients vanish. Its numerator is the integral of the polynomial first cofactor in the linked elimination formula. Its operator norm on $G^c$ before integration is bounded by $3F_0+9F_1/L$, also at a zero of $P$. The denominator is the signed observed body above. By (1)–(2), for $L\ge\beta$ and $zs=o(\beta^2)$ there exists $c>0$ independent of the observed values such that
$$
 \operatorname{Re}\langle G_L^{-1}\rangle_a\succeq
 \left[\left(\frac{1-L^{-1}}2+\frac1{Lh'}\right)^{-1}
              -C e^{-c\beta^2}\right]I .
 \tag{3}
$$
Its operator-norm distance from the **positive clean mean** $\int_G aP c_L^{-1}\,d\nu/\int_G aP\,d\nu$ is at most $9/(Lh')+C e^{-c\beta^2}$. In particular if $L/\beta\to\infty$ the lower bound in (3) tends to two. The covariance after averaging and inversion would define a different matrix.

## Terminal rows at distinct sites

For $2p$ ordered unit terminal test vectors, each supported at one terminal site, let $o$ be the number of sites with odd occupancy in the list. It is even. Expand the original composed fermion kernel before integrating fine fermions. Choose the $2r$ terminal vectors acting through the linear fine source. Each such vector has fine norm at most $3/\sqrt L$. The remaining $2(p-r)$ vectors contract in the contact $C_c c_L^{-1}$, where $C_c$ is the original unitary terminal charge form. Their Pfaffian is bounded by $3^{p-r}$ by the Gram determinant bound, including for nonorthogonal unit vectors. Site diagonality forces this contact Pfaffian to vanish unless at least one source vector has been selected from each odd-occupancy site. Thus $2r\ge o$. This is an identity of undivided coefficients on singular and regular histories. On $G$ the fine Wick bound is $F_r\le P(h')^{-r}$. Applying (1) on its complement gives for fixed $p$, uniformly at all prescribed output values, the following bound on the absolute $2p$-coefficient normalized by the observed clamped body:
$$
 C_p \sum_{\substack{o/2\le r\le p\\\mathrm{fine\ source\ pairs}}}
 {2p\choose 2r}\,3^{p-r}\left(\frac{C_p\beta}{L}\right)^r
 \le C'_p\left(\frac{\beta}{L}\right)^{o/2}
 \qquad(L\ge\beta).
 \tag{4}
$$
At $o=0$ the $r=0$ term is the signed mean of the original sitewise contact Pfaffian. Its difference from the positive clean mean is $O_p(e^{-c_p\beta^2})$. All terms with $r\ge1$ together have modulus at most $C_p\beta/L$. At $o=2p$ (one row per distinct site), all $p$ pairs must enter the fine source. These estimates retain the intermediate gauge history, all shared tags, the original contact and the clamped signed scalar. The physical B08 Ward test still requires terminal Berezin integration, the original current insertions and signs for the two integrated endpoint products.

## Every outgoing gauge field at growing depth

Localizing the change of measure removes the restriction on the **total** number of observed links. For a fixed sufficiently large constant $A$, the signed clamped body is positive on every outgoing gauge configuration whenever $L\ge A\beta^{1/4}$. Equations (3) and (4) then hold at every outgoing configuration in their range $L\ge\beta$. No upper bound on $N/L$ is used.

Use the positive adaptive measure of the [clamped forest comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/all_depth_clamped_forest.md). It adds the source's positive mass on each bad fine rectangle. The fine rectangle side lengths are between $B$ and $2B$, with $B$ proportional to $\sqrt\beta$, and $v$ is its number of sites. The proof bounds its flag probability, conditional on the fixed sampling uniforms and all exterior fine links, by $e^{-s_0v}$ with a fixed $s_0>0$, uniformly throughout the deep range. This is the conditional estimate **before** the union over rectangles. It includes the clamped determinant and penalty, the prescribed fine pins, and the restoration of the deleted terminal cells. [Uniform exterior-fiber estimate and its iteration](funded_forced_forest_review.md) · [Pinned angular comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/conditional_angular_forest.md)

Realize each original site's tag with one independent uniform shared by all its incident bonds. Use the conditional predictor weights and one independent uniform on each bond. All earlier centered noise variables can be fixed as in the forest comparison. At the final step fix the tag uniforms and use the density at the observed outputs in place of drawing their noises. The unobserved final noises integrate to one. This gives the original observed law after integration over these uniforms.

For the fixed patch radius $R$, varying the internal links of a fine rectangle can change, at the next level, only bonds with origins in a rectangular region of side at most one third of the current side plus $C_R$. Indeed any patch reaching a changed link must have its anchored fine center within a fixed distance; the two endpoint patches and the connector add a bounded distance. The use of the same site tag at several bonds is included in this enlargement. Iterating gives at most $2B/L+3C_R/2$ plus a fixed endpoint rounding in each projected coordinate. Winding on a small outgoing torus can only reduce the number of distinct affected bonds. Hence at most
$$
 C'_R\big[(B/L)^4+1\big]
$$
observed output factors can vary on this exterior fiber, even when every output link has been prescribed. All other factors are constant throughout that fiber. A varying factor has upper-to-lower ratio at most $e^{2z}$, uniformly in the fixed observed value. This argument uses a ratio of positive weights at fixed tag uniforms, before integrating them. It requires no gauge invariance or smoothness of a prescribed-output likelihood.

Tilting the positive adaptive measure by the likelihood therefore bounds the conditional flag probability by
$$
 \exp\{-s_0 v+2z C'_R[(B/L)^4+1]\}\le e^{-s_0 v/2}.
 \tag{5}
$$
Indeed $v\ge B^4\ge c\beta^2$ and $z\le C\beta$, so the loss per fine site is at most $C''_R(\beta/L^4+1/\beta)$. Fix $A$ so $C''_R/A^4<s_0/4$ and then take $\beta$ sufficiently large. Disjoint rectangle flags depend only on fine links in their respective interiors. Applying (5) successively gives the product bound for every specified collection of flags, in the same tilted adaptive law. The source proof removes the adaptive masses by an undivided Berezin expansion. Each marked site costs at most $(1+C/\beta)^6$ for its six charge pairs, including in mixed source minors. This pointwise algebra is unaffected by the gauge likelihood. Since the number of rectangles is at most $N^4$, their nonempty contribution is bounded by $C e^{-c'\beta^2}$ after reducing $c'>0$. The factor for $2r$ additional unit fine rows is $(C_r\beta)^r$. On the empty-flag event the adaptive and physical clamped scalars coincide and are positive. Dividing first by the tilted adaptive partition thus gives the clean-positive denominator and the exceptional estimates of (1), with $C_r e^{-c'_r\beta^2}$ in place of its exponentially tilted probability factor, uniformly over every full output and every allowed fine pin. On $G$ the original positive bounds (2) apply without any change. For $A\beta^{1/4}\le L<\beta$ the error term in (3) is bounded by $C(1+\beta/L)e^{-c'\beta^2}$ and its positive main term is of order $L/\beta$. At $L\ge\beta$ the error is at most $C e^{-c''\beta^2}$.

The same pointwise observation result holds for the original **fine Pfaffian sign** when every outgoing fermion is integrated. In this case the unit terminal Berezin integrals remove every extra fermion kernel; the base density is just Wilson times the original oriented fine Pfaffian and the normalized October gauge history. Apply (5) to the [bare pinned adaptive forest](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/conditional_angular_forest.md). Its fine flag and local conditional estimate are the same; there is no terminal contact determinant in this application. On $G$, $\operatorname{Re}D_W(m)\succeq h'I$ and continuation from positive mass fixes the fine Pfaffian sign. On $G^c$ its absolute mass relative to the signed observed vacuum is at most $C e^{-c\beta^2}$. Hence, uniformly in the full prescribed output, its probability of a negative fine Pfaffian under the observed absolute-Pfaffian law is at most $C e^{-c\beta^2}$. By the triangle inequality the signed-normalized exceptional integral for $2r$ unit fine rows is at most $(C_r\beta)^r C_r e^{-c_r\beta^2}$, including saturated rows. The mass variable here ranges over the running test interval. Locating the fitted physical mass inside it is an additional B08 requirement.

For observations on a fixed number of coordinate sublattices of dimension $d$, only $C_R[(B/L)^d+1]$ observed bonds meet the affected region of one rectangle. A fixed number of neighboring translates, including all links in the clovers on a prescribed time slice, changes only the constant. The loss per fine site in (5) is at most
$$
 C_R\left(\frac{\beta^{d/2-1}}{L^d}+\frac1\beta\right) .
$$
Thus any number of links on a full outgoing time slice may be prescribed for $L\ge A\beta^{1/6}$. On coordinate two-planes it suffices that $L\ge A$, with $A$ fixed, and on coordinate lines every depth in the deep forest range qualifies eventually. These conditions use the local number of observed links and impose no bound on the total area or length. Uniform signed positivity allows disintegration over functions of these observed links, including their plaquettes, at almost every induced value. For two independently sampled Ward histories the exceptional mass of their union is bounded by the sum of the two exceptional integrals times the other history's unrestricted comass, in the respective observed signed units.

The separated physical Ward rows admit a stronger estimate through singular fine Pfaffians. With no fine links fixed, put $L/\beta^{1/4}\to\infty$ and $t=N/3$. At the negative running endpoint, the limsup of $\beta/N$ times the logarithm of each absolute undivided row integral in its own observed signed-vacuum units is at most $-29/300$. At the positive endpoint it is at most $-5/12$. The two independent fitted products have the corresponding upper exponents $-29/150$ and $-5/6$. With every temporal fine link pinned, reserving the temporal lines for the sphere integral gives $u=647/1000$. The negative-endpoint upper rates are then $-167/3000$ per row and $-167/1500$ per two-history product. [Exact spatial-link curvature and return counts](check_pinned_time_stars.py) The tilted bordered determinant proof retains its exponential moment on the observed auxiliary law by (5). These are absolute rates. An endpoint sign requires a relative estimate of the ordered electric and magnetic contributions. [Physical rows, seam and pins](observed_terminal_forest_review.md) · [Terminal coefficient and saturation review](observed_terminal_precision_review.md) · [Lean replay on the original kernel](../../october/october_observed_links_replay.json)
