# Both temporal spin projections of the full electric and magnetic source matrix

Issue 149, original Wilson–Majorana B08.3, input `804ab6ceaaaacd03b8ef34f9f285792db770425d`. Human operator Li Botao. Independent calculation by OpenAI Codex. Take the original zero-spatial-momentum electric and magnetic clovers at $t=N/3$, on the compatible even fine tori of the [strict-subpole theorem][subpole], with $3\mid N$, $g^2=K/\log N$, $\beta=4/g^2$, $K>0$ fixed. Let $0<b<b_{\rm pole}$ be fixed, with the [one-loop bare displacement](../physical_period/one_loop_mass.md) in stiffness units. All limits below are uniform in $-b/\beta\le m\le0$.

Project the original external coherent spin at each end with $(I+\sigma\gamma_0)/2$, $\sigma\in\{-1,1\}$. Write $G_\sigma(t)$ for the two-by-two reflected Gram matrix of the original electric and magnetic rows in this projection, with the bare clovers, spatial normalization, seam and physical signed partition of the [original current Gram](../electric_magnetic_gram.md). Its quadratic form at source vector $(1,1)$ is $(c_2(t)+\sigma c_1(t))/2$ in the corresponding spin labeling. Write $\partial_0^c f(t)=[f(t+1)-f(t-1)]/2$. For every fixed integer $j\ge0$, in both spin projections,

$$
 \lim_{N\to\infty}\frac1N\log\lambda_{\min}((\partial_0^c)^{2j}G_\sigma(N/3))=0 .                   \tag{1}
$$

Let $P$ and $\widehat\delta$ denote the **undivided** original numerator and determinant. In $P/Z_N^2$ and $\widehat\delta/Z_N^2$ each of the two independent histories supplies one row normalized by the physical vacuum $Z_N$. Put $\lambda=\min_\sigma\lambda_{\min}(G_\sigma(t))$ for the smaller of the two physical floors. In every row discard transitions with absolute log transfer-eigenvalue ratio greater than a fixed $a>0$, keeping both orientations and all spin, momentum and energy degeneracies among the retained transitions. Apply this cutoff separately in the two histories. Then

$$
 \limsup_{N\to\infty}\frac1N\log\sup_m
 \frac{|P-P_{\le a}|+|\widehat\delta-\widehat\delta_{\le a}|}{(Z_N\lambda)^2}
 \le-a/3 .                                                        \tag{2}
$$

One may take a common sequence of cutoffs $a_N\downarrow0$ with $Na_N/\log N\to\infty$ and upper relative rate $-1/3$ in units of $Na_N$. The choice has no explicit convergence speed. The signed products within this narrowing band still require evaluation.

## A two-shell calculation in each projected spin space

In the free infinite lattice take spatial photon momentum $s\hat3$, transverse polarization $\hat2$, opposite gluino momentum and $0<s<\pi$. Use the Hermitian Euclidean $\gamma_\mu$ and the [Wilson pole projector and plaquette residues][spin]. For $r=\sin s$, $e=\sinh E_{\rm g}$ and $h=\sinh E_{\rm f}$, the positive gluon and fermion pole energies have the exact values

$$
 u=1-\cos s,\qquad e^2=2u+u^2,\qquad h^2=\frac{2u+3u^2}{(1+u)^2},
 \qquad w=1+u-\cosh E_{\rm f}=\frac{u^2}{1+u} .
$$

The two spin columns before projection are $-e\gamma_0\gamma_2$ and $ir\gamma_3\gamma_2$. On a vector $v$ in the range of the positive-time Wilson projector, $(w\gamma_0-ir\gamma_0\gamma_3)v=hv$. The two columns there act by $e\gamma_2\gamma_0v$ and $\gamma_2(h\gamma_0-w)v$. Projecting the output with $\Pi_\sigma=(I+\sigma\gamma_0)/2$ gives the columns $-\sigma e\Pi_\sigma\gamma_2v$ and $-(\sigma h+w)\Pi_\sigma\gamma_2v$. The trace over the two Wilson spin states of the squared norm of $\Pi_\sigma\gamma_2v$ is $1-\sigma w/h>0$ because $h^2-w^2=r^2$. The ratio of the two columns equals

$$
 \frac{h+\sigma w}{e}
 =\frac{1}{1+u}\sqrt{\frac{2+3u}{2+u}}+
   \frac{\sigma u^{3/2}}{(1+u)\sqrt{2+u}} .
$$

Its continuous extension at $u=0$ has right derivative $-1/2$ for either spin label. Its derivative for $u>0$ converges to this same value. Thus for every $a>0$ one can take two distinct small $s$ such that the two column ratios differ in each of the two spin projections and their energies $E_{\rm g}+E_{\rm f}$ lie strictly between $0$ and $a$. Continuity of the transverse photon residue and Wilson spin projector gives open momentum neighborhoods of positive measure around both points. Their combined projected two-by-two Gram is strictly positive definite for each $\sigma$, by the distinct real column ratios at their centers. The opposing spatial momenta still come from a single three-dimensional integration. Shrink the neighborhoods inside $d_a<E_{\rm g}+E_{\rm f}<a$ for some $d_a>0$. [Exact spin and shell replay](check_projected_thresholds.py)

## Passing the band to the physical measure

Both [full unfiltered spin readouts][full] and [every pair with a magnetic end][magnetic] converge at each fixed disjoint gap in the divided-clover units. The electric–electric pair is obtained by expanding the full–full pair and subtracting the three pairs with magnetic ends. The mixed orderings are covered with the reflected coherent spin labels at their actual cuts. Thus each matrix $G_\sigma(l)/g^2$ converges at every fixed disjoint integer $l$ to its corresponding massless Wilson–Maxwell matrix. Both orientations at a fixed such $l$ and at the reflected $N-l$ have a common upper bound by the [full thermal quadratic estimates][thermal]. This holds for arbitrary complex source vectors by the reflected Cauchy–Schwarz inequality.

Choose a fixed disjoint gap $l$. At that gap and in divided-clover units the exact positive matrix-valued transition measure has Laplace moments $G_\sigma(l+j)/g^2$ with multiplier $\exp(-jE)$, where $E$ is the signed log transfer-eigenvalue ratio oriented so that advancing the sink by $j$ multiplies by this factor. To place its moments on a fixed compact interval send each energy to $z=\exp[-\max(E,0)]$. For $j\ge1$ fixed the change from the true moment has norm at most

$$
 C\sup_{v\ge0}(e^{jv}-1)e^{-(N-2l)v}
 \le \frac{Cj}{\exp(1)(N-2l-j)} .
$$

This uses the opposite-orientation bound at $N-l$ for each quadratic form. The moment at $j=0$ is unchanged. Polynomial approximation on $[0,1]$ and the mass bound now give convergence against continuous functions of $z$ to the actual positive free spectral measure at gap $l$. In the free theory all surviving energies are nonnegative. Use a nonnegative continuous bump bounded by one, supported strictly inside $d_a<E<a$, equal to one on the two smaller compact momentum patches of the preceding calculation (choose the bump equal to one on their compact energy images). The resulting physical matrix is at least a fixed positive multiple of the identity at $l$ for all sufficiently large compatible $N$, in both spin projections and throughout the strict mass interval. Uniformity follows by applying the fixed-gap theorem to any violating mass sequence. For $t\ge l$ its contribution to the bare matrix with $2j$ centered differences dominates

$$
 g^2 c_a(\sinh d_a)^{2j}e^{-a(t-l)} I_2 .
$$

All omitted transitions have nonnegative weights for this even difference. Its upper bound at $t=N/3$ follows from the fixed $2j+1$ time translates and the two short-gap thermal bounds. Letting $a\downarrow0$ after the physical limit proves (1).

For (2), truncation at $|E|>a$ in a row evaluated at $t,t-1$ or $t+1$ costs at most $Cg^2\exp[-a(t-l-1)]$ for $E>0$ and $Cg^2\exp[-a(N-l-t-1)]$ for $E<0$, by comparison to the same two endpoints. Cauchy–Schwarz bounds the absolute mixed matrix-element sums, including both spin readouts and every term of $S_0,T_0$, by the corresponding positive endpoint squares. Each full or retained row is $O(g^2)$ there. Telescope the original two independent products once in each factor, then use (1) at $j=0$. For the shrinking cutoff take $a=1/k$ successively, increasing the period thresholds until the left logarithm divided by $Na$ is at most $-1/3+1/k$ and $Na/\log N\ge k$. Equal transfer eigenvalues are always retained. This argument estimates the signed sums after an energy restriction without assigning signs to their low-energy coefficients.

## Accuracy of the original October terminal restoration

Under the additional prefix hypotheses of the [strict-pole terminal restoration](../physical_period/terminal_restoration.md#restoration-up-to-every-fixed-strict-margin-below-the-one-loop-coefficient) let $L$ be the block product, $t_0=c_b/\beta$ the transformed bare accretivity floor, and $\rho=6/(Lt_0+6)$. On unmarked histories the terminal trace error is bounded by $n\rho^{q+1}/[(q+1)(1-\rho)]$ with terminal half-dimension $n\le6N^4$, and the inverse error by $t_0^{-1}\rho^q/(1-\rho)$. On marked histories retain the source's exact finite compensating insertion, including the terms at singular fine matrices. For each fixed $a>0$ use

$$
 q=\left\lceil (1+6/(Lt_0))[aN+10\log N]\right\rceil .
$$

The inequality $-\log\rho\ge1-\rho$ gives $\rho^q\le e^{-aN}N^{-10}$. The logarithmic losses from $1/(1-\rho)$ and $t_0^{-1}$ and the finite translated row factors in the original restoration bound give $o(e^{-aN})$ for the vacuum and the six physical row errors in the signed units of that calculation. For the measured spatial average and full sink sum the row-norm factors cancel; a direct point-source bound would cost a further fixed power, removable by increasing the coefficient of $\log N$. Taylor expansion of the small log error and telescoping of the two independent products are valid since the unmarked vacuum relative mass is bounded. By (1), dividing the two-product errors by $(Z_N\lambda)^2$ still gives logarithmic upper rate $-a$ at speed $N$. Both this gauge integral and the separate spectral reduction retain the complete original low-energy sign problem. Taking the unit outgoing mark in the October kernel preserves the original fine integrals.

[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_ward_sheet.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/reflected_physical_ward_gram.md
[full]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_true_unfiltered_ward_time.md
[magnetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_signed_ward_magnetic_time.md
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_full_current_spatial_profile.md
