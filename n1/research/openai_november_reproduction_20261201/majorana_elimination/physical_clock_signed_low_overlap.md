# Signed low-pair overlap at the original Ward time

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107][issue], input [1a8b459f][input]. For the complete spatially summed clovers at $t=N/3$, shrinking windows of the **original Wilson singular values** reproduce both integrated Ward determinants to exponentially small error relative to the physical current Wronskian. In each temporal spin a single low singular pair has a quantitative two-end overlap with the complete mass spinor on a set of positive physical probability.

Use $g^2=4/\beta$, $\beta=4\log N$ and the physical antiperiodic time seam. Take $-b/\beta\le m\le C_0/\beta$ on the original bare mass cap, with fixed $0<b<77/100$ and $C_0>0$. Every admitted period is included by [the all-degree angular normalization](all_period_clipped_normalization.md). A larger positive range for the matrix estimates is derived below. All original normalized readings use the true signed vacuum. The November [marked Schur identity][qcd] retains the ordered sources, and the [normalized chiral comparison][su5] specifies the normalization of the reading. We compare against this regulator's actual current form.

## Relative resolution of the two independent histories

Use the $R=2\lfloor c_*\beta^{1/64}/2\rfloor$ of the [full spatial propagation estimate (2)](full_spatial_physical_clock.md). It is an auxiliary shorter separation in that proof. The observable here is always at the three physical clocks $t,t\pm1$. Let $\mathcal W$ be the [original four-dimensional current Wronskian matrix][wr] on the tensor product of the two electric–magnetic planes, and let $W$ be its quadratic form on $(1,1)\otimes(1,1)$. Its four tensor terms are products of independently integrated temporal-spin Grams and their centered differences. In true vacuum units it satisfies
$$
 \lambda_{\min}(\mathcal W)\ge c g^4 R^{-17}e^{-64(t-R)/R}.           \tag{1}
$$
In this note write $P$ and $\widehat\delta$ for the two original determinants **divided by $Z_m^2$**, so their quotient is the original Ward mass. In each row of both histories keep precisely the residual $r_J(AA^\dagger)\mathbf1_{AA^\dagger\le\Lambda^2}$ of [the fieldwise split (1)](fixed_negative_clover_bulk.md), with $A=CD_m$, $J=\lfloor(t-1)/2\rfloor$ and $\Lambda=4096/R<9$ eventually. Denote the resulting quantities by superscript “low”. For the matrix use its Hermitian part after the substitutions. Its scalar $W^{\rm low}$ is the same quadratic-form evaluation. Each retained cofactor has its native sign also at a zero.

Every discarded integrated row costs at most $C\Lambda^{-1}e^{-2J\Lambda/9}Z_{\rm abs}/Z_m$. This used only the norm bound $9$, the separated sheets and the exact high-pair factor $|p|/\sigma$, hence also holds on the present mass interval. Here $p$ is the oriented Wilson–Majorana Pfaffian divided by the charge Pfaffian. The [angular clipping comparison](all_period_clipped_normalization.md) gives $1\le Z_{\rm abs}/Z_m\le1+C_b e^{-c_b\beta^2}$ on all admitted periods, and $Z_{\rm abs}=Z_m$ at positive mass. The full integrated rows are at most polynomial in $N$ by the original transfer source bounds (also for the centered differences). Telescoping the two factors of each independent product, and using $2J\ge N/4$, gives
$$
 \|\mathcal W^{\rm low}-\mathcal W\|
 + |P^{\rm low}-P|+|\widehat\delta^{\rm low}-\widehat\delta|
 \le N^{C}e^{-(4096/36)N/R}.                                          \tag{2}
$$
Hermitian symmetrization contracts the operator norm of the difference from the original Hermitian matrix. All the lower bounds use the same signed denominator $Z_m^2$. Since $\log N=o(N/R)$, (1)–(2) give
$$
 (1-e^{-90N/R})\mathcal W\preceq\mathcal W^{\rm low}
 \preceq(1+e^{-90N/R})\mathcal W
$$
eventually: $4096/36-64/3=832/9>90$. In particular $W^{\rm low}>0$ and
$$
 \left|\frac{P}{W}-\frac{P^{\rm low}}{W^{\rm low}}\right|
 +\left|\frac{\widehat\delta}{W}
             -\frac{\widehat\delta^{\rm low}}{W^{\rm low}}\right|
 \le e^{-70 N/R}.                                                       \tag{3}
$$
The second denominator in the subtraction costs at most two inverse factors of (1), since $P^{\rm low},\widehat\delta^{\rm low}$ have polynomial bounds. The exponent margin is $4096/36-128/3=640/9>70$.

A consequence for the actual physical mass condition is uniform over all masses here satisfying $|\widehat\delta^{\rm low}|\ge e^{-30N/R} W^{\rm low}$. Equation (2) then implies $|\widehat\delta|\ge|\widehat\delta^{\rm low}|/2$ eventually and
$$
 N\left|\frac{P}{\widehat\delta}-
          \frac{P^{\rm low}}{\widehat\delta^{\rm low}}\right|
 \le e^{-10 N/R}.                                                        \tag{4}
$$
Indeed $4096/36-2(64/3+30)=100/9>10$ absorbs the factor $N$ and all other polynomial factors. Thus a regular sequence of the retained physical columns satisfying this margin and vanishing $N$-scaled mass gives a regular sequence of the original columns. Neither the margin nor such a tuned sequence is a hypothesis of (1)–(3); their joint occurrence in (4) still requires proof.

The positive-mass range of (1)–(4) in fact includes $0\le mR^3\le M$ for every fixed $M$, taking $c_*$ sufficiently small depending on $M$. Use the [spin-resolved spectral density (2)](full_ward_breaking_spectrum.md), with $\lambda$ denoting the signed spin label times $mR^3$. Its free Laplace matrix at lag $sR$ in the plane $(\chi^E+\chi^B,R^2(\chi^E-\chi^B))$, in the normalization of that reference, has entries
$$
 A_\lambda(s)=
 \begin{pmatrix}
 s^{-4} & (2s^6)^{-1}-\lambda/(3s^3)\\
 (2s^6)^{-1}-\lambda/(3s^3)&35/(64s^8)-\lambda/(5s^5)+\lambda^2/(6s^2)
 \end{pmatrix}.
$$
These follow by integrating the three entries of the density against $e^{-sy}$. Its free derivation and integrable bounds in that proof are uniform on compact $\lambda$ intervals. For $A_\lambda(1)$, $A_\lambda(1)/16-A_\lambda(8)$ and $1024 A_\lambda(1)-A_\lambda(1/2)$ the leading scalar entries are $1,255/4096,1008$. Their determinants are quadratics in $\lambda$ with positive leading coefficients and respective discriminants $-347/7200$, $-75118949495/576460752303423488$ and $-701950255104/25$. Thus the three forms have a uniform strictly positive lower bound on each compact $\lambda$ interval. The actual signed plane error on the dilated scale costs $C R^8\beta^{-1/8}$ by [the full spatial comparison (3)](full_spatial_ward_mass.md), including at these three lags. Taking $c_*$ small preserves the strict inequalities. The source-plane argument that proved (1), restricting both forward bands to $[1/(8R),32/R]$ in opposite spin orientations, now proves the same (1) throughout this larger mass domain. Equations (2)–(4) follow with the same exponents.

At the separate fixed positive endpoint $m=1/2592$ let $M=\log(1+m)$. Use the threshold $\Lambda=64M$, between $m$ and 9. The [endpoint estimate][wr] gives $N^{-1}\log\lambda_{\min}\mathcal W\to-2M/3$. Here $2J/N\to1/3$, so the entry-error upper exponential rate per $N$ in (2) is $-64M/27$. Dividing by two copies of the scalar Wronskian costs $4M/3$ in this rate. The two normalized differences on the left of (3) therefore have combined upper rate at most $-28M/27$ at this actual endpoint, where the signed and absolute measures agree. This gives the size of the high-spectrum correction without assigning the retained mixed determinant a sign.

## Coherent overlap in each temporal spin

Let $p_\pm(t)=(c_2(t)\pm c_1(t))/2$ be the true mass-spinor readings, with $c_2,c_1$ the temporal-gamma and scalar traces in the original normalization. With $\Gamma=\beta^{-1/32}+\max(m,0)$ their [physical-clock lower bound (1)](full_spatial_physical_clock.md) is
$$
 p_\pm(t)\ge c_b g^2\Gamma^4e^{-C_b N\Gamma}.
$$
Use the smaller threshold $\Lambda=K_b\Gamma$ in these same two readings, with any fixed $K_b>36C_b$ and all sufficiently large $N$. The high error divided by this lower bound tends to zero. Thus $\operatorname{Re}p_\pm^{\rm low}(t)\ge p_\pm(t)/2$: this is a lower bound on the **oriented integrated cofactor**. The separate signs $\pm$ here label temporal spin.

Take $H_a=\prod_j\max(a,\sigma_j)$ at $a=\max(c_b'/\beta,m)$ as in [the all-period angular comparison](all_period_clipped_normalization.md). Use its positive normalized law $\nu_{\rm clip}$. In units of this weight the modulus of the complementary product of any one pair is at most $a^{-1}\le C_b\beta$, including at a zero. For $m\ge c_b'/\beta$ this is the physical vacuum $|p|=p$ and its original probability. In these units the signed low mean divided by the chosen positive partition has real part at least $p_\pm(t)/3$ for sufficiently large $N$.

For a skew singular pair let $P_j$ be its rank-two orthogonal projector in the left singular basis of $AA^\dagger$. For one contraction with source columns $u,v$ in $u^T\mathscr C v$, the modulus of its pair contribution is bounded by its complementary product times $\|P_ju\|\,\|P_jv\|$. This follows from the unitary skew congruence giving $\mathscr C=\bar U(\bigoplus_j \zeta w_j I_{\rm skew}^{-1})U^\dagger$ with $w_j=\prod_{i\ne j}\sigma_i$. On the low interval $0\le r_J\le1$. The sum of the projection products is at most $\|u\|\|v\|$ by Cauchy–Schwarz. Each full bare sheet has bounded norm because of its $N^{-3/2}$ spatial factor. The spin trace is a fixed finite sum; origin averaging has total weight one. Thus each low estimator has absolute value at most $C_b\beta$ fieldwise in the chosen units.

In both positive laws $E\le C_1 V/\beta$ except for probability $e^{-cV}$, where $V=N^4$ and $E$ is the fundamental Wilson plaquette energy. Take $C_1$ large: Markov at half stiffness costs at most $e^{CV}$ from the pure ratio, the pointwise exponential upper bound on the weight and $Z_m\ge e^{-CV}Z_{\rm g}$. Keep the clipping threshold fixed in halving the stiffness. Thus the removed contribution to the mean is negligible compared with $p_\pm(t)$. On the remaining fields the [uniform edge count (1)](wilson_spectral_edge_count.md) gives at most $C_b V\Gamma^4$ pairs below $K_b\Gamma$: put $w=(K_b\Gamma)^2-m^2$, so $w\sqrt\beta\to\infty$ and $w\le C_b\Gamma^2$. If for every such pair and every original row contraction and origin the product $\|P_ju\|\,\|P_jv\|$ were smaller than $c_b p_\pm(t)/(\beta V\Gamma^4)$, the resulting low reading would be at most $p_\pm(t)/12$ in modulus. On the event where the real reading exceeds $p_\pm(t)/6$ this is impossible. The remaining mean and the fieldwise bound prove
$$
 \Pr\left(\exists\,j,u,v\colon
   \sigma_j\le K_b\Gamma,\quad
   \|P_ju\|\,\|P_jv\|\ge\frac{c_b p_\pm(t)}{\beta V\Gamma^4},\quad
   E\le C_1V/\beta\right)
 \ge\frac{c_b p_\pm(t)}{\beta}.                                       \tag{5}
$$
The two rows in this event are the ends of the *same* contraction, separated by $N/3$, on the *same* pair. At degeneracy the argument holds for any fixed measurable orthogonal skew-pair decomposition. The probability is for each temporal spin separately. Choose $c_b'\le1$. In particular (5) holds directly in physical probability at $m=1/\beta$.

## The physical probability at zero mass

A restriction on the number of angularly marked sites gives a stronger true-law version at $m=0$, throughout $0\le m\le C_0/\beta$, and slightly below zero. Keep the marked-site count $v$ and auxiliary Pfaffian from the [all-period proof](all_period_clipped_normalization.md). The original joint box bound gives $\mathbb E_{\rm aux}e^{c v}\le2$ eventually for small fixed $c>0$. Indeed expand the product over boxes. Each marked subset costs $e^{-c_1\sum |B|}$ for its joint event, and the individual box volumes $|B|$ are at least $c_2\beta^2$. Thus $\sum_B e^{-(c_1-c)|B|}=o(1)$. The all-degree estimate bounds $H_a/p_{\rm aux}$ by $e^{C_b(77/100)v/\beta}$ for the fixed threshold $a=c_b'/\beta$; when $m>a$, the inequality at this threshold still holds. The undivided low reading outside $v\le L$, in $Z_m$ units, consequently costs at most $C_b\beta e^{-cL/2}$. Take $L=K N\Gamma$ with $K$ sufficiently large, so this costs $o(p_\pm(t))$. Keep also $E\le C_1 V/\beta$ by the preceding half-stiffness bound.

Let $W$ in this paragraph denote the **covariant Wilson half-Laplacian**. Its quadratic form dominates $(77/100)(I-P)/\beta$ for the marked-site projection $P$, by dropping the bonds that join distinct angular boxes. If its lowest eigenvalue $e$ is at most $(77/200)/\beta$, the normalized lowest mode has at least half of its squared norm on the marked sites. The [covariant heat bound][heat] gives $\operatorname{Tr}(P\mathbf1_{W\le e}P)\le C v(e^2+N^{-4})$, by scalar periodic heat domination at time $(e+N^{-2})^{-1}$. Since $L=o(V)$, it follows that on the retained event
$$
 W\succeq c_b\min(\beta^{-1},L^{-1/2})I.
$$
For $m\ge -c_b\min(\beta^{-1},L^{-1/2})/2$, the real part of $D_m$ now dominates $W/2$ and has floor $m+c_b\min(\beta^{-1},L^{-1/2})>0$. Continuing the mass upward proves positive Pfaffian orientation there. The vacuum-divided low estimator is bounded by a constant times the reciprocal floor. Restoring the absolute probability changes its integral by $Z_m/Z_{\rm abs}=1+O(e^{-c\beta^2})$. Its retained oriented mean is at least a fixed multiple of $p_\pm(t)$ even at $m=0$.

On these fields let $n(y)$ count singular pairs of $D_m$ at most $y$. In its right low space $\langle W\rangle\le 2\|D_m\psi\|\le2y$ for each unit vector $\psi$. The min–max principle and heat domination give $n(y)\le CV(y+N^{-2})^2$. All nonempty levels exceed $c_b\min(\beta^{-1},L^{-1/2})/2\gg N^{-2}$. Also [the curvature counting bound][heat] gives $n(y)\le C(1+Vy^4+E)$. Integrate $n(y)/y^2$ from zero to $K_b\Gamma$, adding the upper endpoint $n(K_b\Gamma)/(K_b\Gamma)$. Below $\beta^{-1/2}$ use the first bound, above it use the second, with $E\le C_1V/\beta$. The sum of inverse singular values in the retained window is at most $C_b V(\Gamma^3+\beta^{-1/2})\le C_b V\Gamma^3$. Hence at some contraction and origin a single singular pair satisfies
$$
 \|P_j u\|\,\|P_j v\|\ge \frac{c_b p_\pm(t)}{V\Gamma^3},\qquad
 \sigma_j\le K_b\Gamma
$$
with probability at least $c_b p_\pm(t)[m+c_b\min(\beta^{-1},L^{-1/2})]$ in the **original absolute physical law** (with the floor constant chosen as above). Indeed if every product were smaller, the inverse sum bounds the full retained reading by $p_\pm/12$. Its fieldwise bound and positive mean again force the stated probability. Here the letter $v$ inside $P_jv$ is the original source column. All fields in this event have positive Pfaffian. At $m=0$ the physical law itself is nonnegative. This lower bound is on the same singular pair seen by the two untruncated physical sheets.

## The whole negative running interval

For every fixed $0<z<1/4$ the [sparse-link repair and physical inverse moment (4)](angular_physical_inverse_moments.md) give
$$
 \nu_{\rm abs}(D)\ge
 (1+C_{b,z}e^{-c_{b,z}\beta^2})^{-1/z}
 \nu_{\rm clip}(D)^{1+1/z}.                                             \tag{6}
$$
This places the very same two-end event of (5) in the original absolute measure throughout $-b/\beta\le m\le C_0/\beta$ with probability at least $c_{b,z}(c_b p_\pm(t)/\beta)^{1+1/z}$. Its lower logarithmic rate on the $N\Gamma$ scale is finite. No probability is assigned to an oriented Pfaffian weight of changing sign. The oriented integrated lower for $\operatorname{Re}p_\pm^{\rm low}$ is in the original signed vacuum.

At the separate fixed negative endpoint $m=-1/2592$, the [one-link Haar negative moment for $p$][inverse] still gives finite $(1+z)$ moments of the actual two-history vacuum-divided Ward estimators, also after low projection, at each fixed cutoff. Indeed the raw one-history cofactor norm is at most $9^{6V-1}$; the bare row norms are bounded and the product probability restores one $|p|$ per history. The [double-zero proof](physical_clock_center_low_pairs.md) gives infinite second moments there. A Wronskian-relative one-sided sign margin at that endpoint is still open.

[Exact replay](check_physical_clock_signed_low_overlap.py). Distinct OpenAI Codex AI review and contributions by `transfer_review` on the matrix exponent, oriented overlap, Weyl count, probability threshold and change of measure.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1a8b459f2fc4bb3701dfcdaadb4ed8400d3a0323
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77
[wr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#L3-L27
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a8b459f2fc4bb3701dfcdaadb4ed8400d3a0323/n1/research/wilson_spin_winding/README.md#5-the-two-ends-of-the-small-singular-value-integral

[heat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1a8b459f2fc4bb3701dfcdaadb4ed8400d3a0323/n1/research/wilson_spin_winding/count_review.md
