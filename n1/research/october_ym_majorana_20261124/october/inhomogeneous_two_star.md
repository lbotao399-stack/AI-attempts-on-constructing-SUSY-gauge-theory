# Two-sided plaquette stiffnesses at the negative running Ward mass

Issue 149, October blocking of the Wilson–Majorana vacuum. Li Botao and OpenAI Codex. At the original running mass $m=-12/(25\beta)$, allow any deterministic array of Wilson plaquette stiffnesses
$$
 \gamma\beta\le b_P\le B\beta,\qquad 0<\gamma\le B<77/48 .
$$
Here $\beta=4\log N/K_0$ with fixed $K_0>0$. On all sufficiently large periods $3\mid N$, the [absolute and signed bare partition comparison (1)](inhomogeneous_angular_frame_tails.md) holds uniformly in this array and the real spin seams. The absolute undivided fine two-row integral with unit external vectors at temporal distance $t'$, in units of its own signed partition, is at most $C\beta e^{-\alpha t'}$, where one may take
$$
 \alpha=\log(1+c/\beta),\qquad 0<c<\frac{77}{100B}-\frac{12}{25}.
$$

Use $B\beta$ for the stiffness in the [reweighted angular stars][stars], and set the Neumann threshold to $d=77/(100B\beta)$. In the radial integral of a light target link, every moving fundamental Wilson plaquette contributes an additive log weight $b_P\operatorname{Re}(e^{v\theta X/2}W)$, up to a constant. Here $W$ is its initial unit quaternion, $X$ its transported imaginary unit generator, $\theta$ the radial angle and $v$ the signed speed. This identity follows for a central face by conjugating through the central target and each adjacent arm. On each other moving face either a single link is rotated or the two arms at one vertex rotate about the same generator. The [incidence enumeration][review] counts all 72 faces, including every helper's five exterior faces. Term by term the log contribution has second derivative at least $-b_Pv^2/4\ge -B\beta v^2/4$. The remaining angular tests have their original strengths with $B\beta$ as scale. Their individual lower Hessian bounds are unchanged in those units. Consequently the three four-axis costs, in the order in which the light orientations are removed, remain bounded by
$$
 C_0=96346/21875,\qquad C_1=7196/1875,\qquad C_2=108611/37500.
$$
Each conditional radial test at tilt one costs at most $C_j/(C_j+8)+o(1)$ as $B\beta\to\infty$. The forced fermion factor has the same local heat bound because $-mB\beta=12B/25<77/100$. The line-forest Haar integral, tangent determinant and return-word calculation use the same unweighted cheap-box event. In the expensive-box cap estimate use $(B\beta,\gamma/B)$ in place of $(\beta,\gamma)$ in the [inhomogeneous proof](inhomogeneous_angular_frame_tails.md). The [exact four-axis check][check] has strict margin $1/1000$. Adaptive removal therefore has the uniform marked-volume bound and seam comparison (1) with constants depending on $B,\gamma,K_0$. The clean accretivity floor is $(77/(100B)-12/25)/\beta$. In the [bordered cofactor estimate][border] choose fixed positive $\theta,\eta$ so that $(1-\theta)77/(100B)-\eta>12/25+c$. Tilting by the displayed $\alpha$ leaves the positive floor $\eta/\beta$. The same estimate applies to the undivided coefficient at every bare zero.

In particular, all cost-decreasing masks used in (2)–(4) of the [October component tail](inhomogeneous_angular_frame_tails.md) have $B=1$. Its original two-history error, including all orientations and all component sizes, obeys
$$
 \frac{|P-P_{<k}|+|\widehat\delta-\widehat\delta_{<k}|}{Z_m^2}
 \le \operatorname{poly}(N,\beta)
      (1+c/\beta)^{-2N/3}e^{-c'\beta k},\qquad 0<c<29/100 .
$$
The constant $c'>0$ is the mask tail coefficient from that proof and can depend on the fixed cutoffs. The signed electric and magnetic products inside the retained event still require comparison.

[stars]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[review]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/reweighted_angular_stars_scope.md
[check]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/check_reweighted_stars.py
[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
