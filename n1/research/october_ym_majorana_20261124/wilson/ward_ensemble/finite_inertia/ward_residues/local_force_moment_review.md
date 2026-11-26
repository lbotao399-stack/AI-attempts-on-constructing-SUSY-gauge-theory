# Independent AI review of the normalized local fermion force

OpenAI Codex, Wilson review agent. Fix one fine link and a left fundamental unit-quaternion axis. Write $X$ for its unit angular derivative, $P$ for the real charge-normalized bare Pfaffian, and $w=e^{-\beta S_W}$, $\beta\ge0$. On the nonsingular locus the local force is $F=XP/P=X\log|P|$. Its absolute value equals that of $XP/|P|$. Values assigned at nulls have no effect in the $w|P|$ law.

### The polynomial estimate on an angular cell

Along each circle coset, $P(\theta)$ has fundamental Fourier powers between $-4$ and $4$, by the rank-four positive and negative adjoint hopping coefficients in the bare determinant. On a cell $[\theta_0,\theta_0+\ell]$ with $0<\ell\le1$, put $b=\tan(\ell/2)$ and $x=\tan((\theta-\theta_0)/2)/b$. Then $R(x)=(1+b^2x^2)^4P(\theta)$ has degree $d\le8$, and where nonzero
$$
F=\frac{1+b^2x^2}{2b}\operatorname{Re}\frac{R'}R-4bx.
$$
For $R=a\prod_{j=1}^d(x-z_j)$ write $b_j=\max(|z_j|,|1-z_j|)$ and $B=|a|\prod_j b_j$. The normalized distance $|x-z_j|/b_j$ is at least its value for $z_j$ replaced by its real part, by squaring both sides and using $|x-\operatorname{Re}z_j|\le\max(|\operatorname{Re}z_j|,|1-\operatorname{Re}z_j|)$. For a real root outside $[0,1]$ the mean log normalized distance is at least $-1$. For a root $a_0\in[1/2,1]$ it is $-1+t\log t/(1+t)$, $t=(1-a_0)/a_0$; reflection handles the other half. The minimum is $\log\eta$, where $\eta e^\eta=e^{-1}$. Jensen therefore gives $\int_0^1|R|\,dx\ge B\eta^d\ge B4^{-d}$. This also proves the proposed weaker bound $B(4e)^{-d}$.

For $1\le p<2$, $b_j\ge1/2$ and $|R(x)|\le B|x-z_j|/b_j$. The integral of $|x-z_j|^{1-p}$ on the unit interval is at most $2^{p-1}/(2-p)$, attained for a real root at its midpoint. Consequently
$$
\int_0^1|R'/R|^p|R|\,dx\le\frac{2^p d^p}{2-p}B .
$$
Constant nonzero restrictions have zero polynomial derivative. Identically zero circles have zero conditional target mass. The cell Jacobian gives the positive density $2b\,w|R|(1+b^2x^2)^{-5}dx$. Taking $\ell=2\pi/\lceil2\pi(1+6\beta)\rceil$ makes the within-cell Wilson oscillation at most $e$. This verifies the initial $C_p(1+6\beta)^p$ bound uniformly in all fine exteriors, masses and volumes.

### The sharper square-root scale and tail

On a given orbit the actual Wilson weight is a positive constant times $e^{T\cos t}$ after centering its staple phase, with $0\le T\le6\beta$, $-\pi\le t\le\pi$. A nonzero Laurent restriction can be written $P=e^{-ikt}a\prod_{j=1}^d(e^{it}-z_j)$ with $d\le8$. Set $h=(1+T)^{-1/2}$ and $D_j=|1-z_j|+h$. In $[-h,h]$, if $|1-z_j|\ge2h$, the corresponding distance is at least $D_j/3$. Otherwise use
$$
|e^{it}-z_j|\ge(1+|z_j|)|\sin((t-\arg z_j)/2)|.
$$
Removing for each root the arc where the sine is below $h/(2\pi d)$ excludes at most $4\arcsin(h/(2\pi d))\le h/d$ per root. A set of length at least $h$ remains with every distance at least $D_j/(6\pi d)$. Any phase suffices for a zero root. Since $Th^2\le1$, the normalizing integral, using unnormalized angular length, is at least
$$
e^{T-1/2}h |a|(6\pi d)^{-d}\prod_jD_j .
$$
The normalization convention for angular length cancels in expectations.

On the full circle $|e^{it}-z_j|\le D_j(1+|t|/h)$, and $e^{T\cos t}\le e^{T+2}\exp[-2(t/h)^2/\pi^2]$. The real logarithmic derivative of the monomial $e^{-ikt}$ is zero. Hence if $|F|>y$, some root satisfies $|e^{it}-z_j|<d/y$. Its sublevel arc has length at most $2\pi d/y$ for $y\ge d$ by the preceding sine bound. In the numerator keep that one factor unexpanded and bound all others by their $D_i(1+|t|/h)$. The polynomial in $|t|/h$ is absorbed by the Gaussian majorant uniformly in $T$. The marked numerator is at most $C_d e^T |a|(\prod_i D_i)/(D_j y^2)$ for this root. Division by the lower normalization, $D_j\ge h$, summation over $d\le8$, and the trivial probability bound supply
$$
\Pr_{w|P|}(|F|>y\mid\mathrm{exterior,orbit})
\le\min\{1,C(1+T)y^{-2}\},
\qquad
\mathbb E_{w|P|}(|F|^p\mid\mathrm{exterior,orbit})
\le\frac{2}{2-p}[C(1+T)]^{p/2}
$$
for $0<p<2$. Disintegrating Haar into the orbit and its coset gives the same bounds with $T$ replaced by $6\beta$ for a single conditioned link and after fine-field integration. The alternative direct $L^p$ argument uses the worst length-$h$ integral of $|e^{it}-z_j|^{1-p}$, at most $(2\pi)^{p-1}h^{2-p}/(2-p)$; summing Gaussian shells gives the same power of $h$.

### Pushforwards and the second moment

For a composition $K$ of normalized positive October gauge transitions use the coarse measure with density $K(w|P|)/\int w|P|$. The output ratio $K(wXP)/K(w|P|)$ is the conditional expectation of $XP/|P|$ in the joint positive law. For $1\le p<2$, Jensen transfers the same integrated $L^p$ bound without a factor depending on depth or stiffness. This ratio is a pushed fine-force mark; identifying it with a derivative of a coarse action requires a separate identity. At any prescribed output of a finite positive-noise kernel, elementary two-sided likelihood bounds also preserve integrability of the original fine force; that pointwise comparison may cost its stiffness- and edge-dependent likelihood ratio.

At each of the two certified finite bare masses $-3/4,-7/8$, the [single-link transverse-zero argument][pole] furnishes a field and left axis with $P=0$ and $XP\ne0$. In a product-coordinate neighborhood use $P$ as one coordinate, restrict the others to a compact subpatch, and bound $|XP|$ and the Wilson–Haar volume density below by positive constants. The normalized absolute measure of $|F|>y$ is then bounded below by $c y^{-2}$ for large $y$ by integrating $|P|\,dP$ on $0<|P|<c'/y$. Thus every moment of order at least two diverges for that fine generator. The conclusion also holds for the original fine observable at a fixed finite strictly positive-likelihood output. Conditional expectation can remove a singularity, so this argument does not show that the pushed ratio has divergent variance.

### The bare mass interval at logarithmic running

On the cubic thermal $N^4$ torus take $\beta=4\log N/K$ with fixed $K>0$, and $m\ge-b_0/\beta$ with $0\le b_0<2/x_{56}$. Here $x_{56}>2$ solves $\log(x_{56}/56^{1/6})=1-1/x_{56}$. Choose $b_0<u<2/x_{56}$, then $0<\theta<1$ with $(1-\theta)u>b_0$. For the disjoint open Neumann rectangles of the forest estimate, let $G$ be the event that the least eigenvalue of every internal Wilson half-Laplacian exceeds $u/\beta$. Their four side lengths lie between $B=\lfloor c_*\sqrt{\beta/u}\rfloor$ and $2B$, where the fixed geometric constant is chosen for this strict margin. [Forest construction and bare specialization][forest] · [Improved endpoint][endpoint]

Let $P_{\rm aux}$ be the positive oriented Pfaffian with $u/\beta$ added to the local mass on every bad rectangle. Use the positive probability proportional to $wP_{\rm aux}$ with all terminal factors absent. The conditional bad-box estimate and the absolute difference estimate from removal of the auxiliary shifts give, for positive margin-dependent constants,
$$
\Pr_{\rm aux}(G^c)\le N^4e^{-cB^4},\qquad
\mathbb E_{\rm aux}|P/P_{\rm aux}-1|\le\delta,\qquad
\delta\le C e^{-c'\beta^2}.
$$
For the original $w|P|$ probability this implies
$$
\varepsilon=\Pr_{w|P|}(G^c)
=\frac{\mathbb E_{\rm aux}[|P/P_{\rm aux}|\mathbf1_{G^c}]}
       {\mathbb E_{\rm aux}|P/P_{\rm aux}|}
\le\frac{N^4e^{-cB^4}+\delta}{1-\delta}\le C'e^{-c''\beta^2}
$$
for all sufficiently large $N$. This comparison uses the bare auxiliary ratio itself. [Conditional flag and absolute difference estimates][transfer]

Write $W=\operatorname{Re}D_W(0)$. Dropping the nonnegative crossing-bond energies gives $W\ge(u/\beta)I$ on $G$. Thus
$$
\operatorname{Re}D_W(m)\ge\theta W+hI,\qquad
h=((1-\theta)u-b_0)/\beta>0.
$$
For the projection $P_x$ onto one fine site, periodic scalar heat domination gives $\|P_x(\theta W+hI)^{-1}P_x\|\le C_\theta+1/(N^4h)$. Conjugating $D_W(m)$ by $(\theta W+hI)^{-1/2}$ gives an operator whose Hermitian part is at least $I$. Its inverse is a contraction. Hence for any sites $x,y$ the norm of $P_xD_W(m)^{-1}P_y$ is at most the geometric mean of the two diagonal compression bounds. The two endpoint blocks are the only ones in the one-link derivative, so $|F|=|\tfrac12\operatorname{tr}(D_W(m)^{-1}XD_W(m))|\le C_{b_0}$ on $G$. [Singleton heat bound and endpoint trace][singleton]

Integration of $\min\{\varepsilon,C(1+6\beta)y^{-2}\}$ gives for every $0<p<2$
$$
\mathbb E_{w|P|}[|F|^p\mathbf1_{G^c}]
\le\frac{2}{2-p}[C(1+6\beta)]^{p/2}\varepsilon^{1-p/2}.
$$
Together with the good-event bound this is uniform in the cutoff, the link and its unit axis. A direct proof on the smaller interval $m\ge-c_*/[2(1+\beta)]$ uses the original bare-law event $W\ge c_*I/(1+\beta)$ and its probability of failure $\le N^4 4^{-\lfloor\sqrt{1+\beta}\rfloor^4/81}$. On this event $W+mI\ge W/4+c_*I/[4(1+\beta)]$, so the same endpoint and moment estimates apply. Here $c_*$ is the curvature constant of that separate test. [Direct bare curvature estimate][curvature]

[pole]: ward_resultant_scope_review.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md#L3-L9
[endpoint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/correlated_forest_mass.md#L54-L62
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md#L17-L27
[singleton]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/signed_window/local_pfaffian_force.md#L7-L30
[curvature]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/af6a85e1abe05757bd7cc1b6e8fb47a56a08d193/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/bare_wilson_plaquette_gap.md#L42-L57
