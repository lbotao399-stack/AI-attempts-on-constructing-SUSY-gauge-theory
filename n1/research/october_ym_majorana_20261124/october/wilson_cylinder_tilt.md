# Local density insertions on one October Wilson family

At coupling $\beta$ write $\mu$ for the submitted normalized Wilson law on a finite torus. For a real continuous gauge-invariant function $w>0$ of finitely many links, $Z_w=\int w\,d\mu>0$. The measure $d\nu=w\,d\mu/Z_w$ has mass one, is invariant under every site gauge transformation, and gives
$$
\int F\,d\nu=\frac{\int Fw\,d\mu}{Z_w}
$$
for every bounded measurable complex probe $F$. Compactness supplies integrability. Gauge invariance follows by applying the Wilson change of variables to $w\,\mathbf 1_A$ for each Borel set $A$. [Wilson probability and moments](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Wilson/Law.lean#L87-L113) · [Site gauge transformations](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Wilson/Symmetry.lean#L97-L99)

**Separated registered insertions.** For the submitted family $C$, let $F$ and $H$ be the cutoff products of its registered insertions, smeared against compact smooth separated tests $t$ and $s$ with the original mesh and four-volume factors. Assume that for every configuration in the product of the two test supports, all coordinates of the concatenation are distinct. Under the linear identification by concatenation, $u(x,y)=t(x)s(y)$ is then a smooth compactly supported separated test. At every cutoff, expanding the two finite sums gives the exact equality of gauge functions
$$
 F H=\text{the smeared concatenated word with test }u .
$$
Let $S(t),S(s),S(u)$ denote the original hierarchy pairings with these words. Suppose $|H(U)|\le q<1$ uniformly in cutoff, period and field. At finite cutoff $|1+\mu H|\ge1-q$. The bound survives both ordinary limits. For real $H$ the density $1+H$ is positive. For complex $H$ the same quotient identity holds as a complex expectation. On the original common extraction,
$$
 \frac{\mu[F(1+H)]}{1+\mu H}
 =\frac{\mu F+\mu(FH)}{1+\mu H}
 \longrightarrow
 \frac{S(t)+S(u)}{1+S(s)} .
$$
At each period containing all three test supports the first limit is along the specified mesh sequence. The second is along the specified volume sequence. For the public full-mesh witness the first limit uses every cutoff. The same renormalized probe $F$ appears throughout, and no uniform sup-norm hypothesis on $F$ enters. Application to an additional fermionic density requires identification of both its single and joint Wilson rows; boundedness and gauge invariance alone supply the finite integral. [Ordered inputs](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Extraction/Limits.lean#L23-L38) · [Public full-mesh bridge](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/WilsonBridge.lean#L56-L67) · [Lean proof](WilsonCylinderTilt.lean)

**An actual adjoint Majorana source.** Fix a positive bare mass $m$, and mark one elementary plaquette $P$ of the pure $SU(2)$ family. Write $h=(4+m)^{-1}$ and $\lambda=h^4/2$. Each of the eight based oriented four-hop traversals has spin trace $-1/2$ in projector normalization. The factor $-h^4/(2\cdot4)$ in the log Pfaffian therefore supplies $+\lambda\operatorname{tr}_{\mathrm{adj}}U_P$. Subtract its value at identity. In the original fundamental coordinates $U_P=cI-i\sigma_j v^j$ one has $c=\operatorname{tr}_{\mathbf2}U_P/2$, $|v|^2=1-c^2$, and
$$
 w=\exp[\lambda(\operatorname{tr}_{\mathrm{adj}}U_P-3)]
   =\exp(-4\lambda|v|^2),\qquad
 e^{-4\lambda}\le Z_w\le1 .
$$
This marks the exact one-plaquette four-hop term. The full dynamical Pfaffian contains all plaquettes and higher hopping powers. [Four-hop coefficient](../wilson/signed_window/positive_sea_vacuum_coefficient.md)

Let the Wilson stiffness $\beta$ tend to infinity with lattice side $N\ge 2\lceil(\log\beta)^2\rceil$ eventually, as on the selected trajectory at fixed positive physical period. The rooted Maxwell law gives three independent Gaussian components of $\sqrt\beta v$, each of variance $1/2$. Thus $X_\beta=\beta|v|^2$ converges in distribution to $X$ with density $x^{1/2}e^{-x}/\Gamma(3/2)$ on $x>0$. The dominating variable $2\beta(1-c)$ has the same limiting distribution because $c\to1$ in probability and $2\beta(1-c)=2X_\beta/(1+c)$ whenever $c\ne-1$. Its mean tends to $3/2=\mathbb E X$ by the separate plaquette-energy theorem. Hence $2\beta(1-c)$, and therefore $X_\beta$, are uniformly integrable. [Wilson single-plaquette mean and Maxwell limit](selected_lattice_curvature.md)

With $y=4\lambda|v|^2$, the factor $(1-e^{-y})/y$, continuously extended to $y=0$, is bounded by one and converges to one in probability. Uniform integrability yields
$$
 \int\left|\beta(1-w)-4\lambda X_\beta\right|d\mu\longrightarrow0,
 \qquad \beta(1-Z_w)\longrightarrow6\lambda .
$$
Define total variation distance by $d_{\rm TV}(\nu,\mu)=\sup_A|\nu(A)-\mu(A)|$. Since $d\nu/d\mu=w/Z_w$,
$$
 \beta d_{\rm TV}(\nu,\mu)
 =\frac{\mathbb E_\mu|\beta(1-w)-\mathbb E_\mu[\beta(1-w)]|}{2Z_w}
 \longrightarrow 2\lambda\,\mathbb E|X-3/2|.
$$
For $a=3/2$, integration of $-(x^ae^{-x})'=(x-a)x^{a-1}e^{-x}$ gives
$$
 \mathbb E|X-a|
 =\frac{2}{\Gamma(a)}\int_a^\infty(x-a)x^{a-1}e^{-x}\,dx
 =\frac{2a^ae^{-a}}{\Gamma(a)},\qquad
 \boxed{\displaystyle
 \lim_{\beta\to\infty}\beta d_{\rm TV}(\nu,\mu)
 =\frac{6\sqrt6}{\sqrt\pi}e^{-3/2}\lambda .}
$$
The finite maximizing event $\{w\ge Z_w\}$ is itself a gauge-invariant one-plaquette event. For every gauge probe $|F|\le M$, even if its support grows with the lattice, $|\nu F-\mu F|\le2M\,d_{\rm TV}(\nu,\mu)$. A renormalized probe with a growing norm needs a joint bound or the separated registered-word identity above. [Replay receipt](wilson_cylinder_tilt_replay.json)

The four Lean declarations cover the measure change, the product and moment identities, and the ordered quotient limit. OpenAI Codex independently checked the total-variation coefficient from the separately derived mean defect and one-plaquette covariance.
