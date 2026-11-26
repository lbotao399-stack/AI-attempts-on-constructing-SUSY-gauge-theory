# Bare Wilson logarithms on the annulus, the cube and the finite torus

Fix a simple gauge group $G$, a color $b$, and a bare jar $H$ with $H.\mathrm{grey}$ and $H.\mathrm{fees}(\sigma,M)$, $\sigma>0$. At external momentum $te_0$ with mark $(\mathrm{coord}(1),b)$, the source takes the second derivative at $t=0$. The Taylor coefficient supplies $1/2$, the vector determinant supplies another $1/2$, and the ghost determinant supplies $-1$. Each differentiated trace is its tadpole minus its bubble. Thus the four weights, in the order vector tadpole, ghost tadpole, ghost bubble, vector bubble, are $1/4,-1/2,1/2,-1/4$. The zero additional jar used in the regulated calculation gives precisely $H$. [Original weights](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L154-L183) · [Regulated identity](OctoberBareVectorLogarithm.lean)

For $r=|k|>0$, put $\omega=k/r$ and take the normalized angular mean on $S^3$. The homogeneous ghost and vector traces before differentiation are

$$
\frac{4G.\mathrm{casimir}\,k_1^2}{r^2(r^2+2k_0t+t^2)},
\qquad
\frac{G.\mathrm{casimir}(16k_1^2+8t^2)}{r^2(r^2+2k_0t+t^2)}.
$$

Since $\langle\omega_1^2\rangle=1/4$ and $\langle\omega_1^2\omega_0^2\rangle=1/24$, the angular means of their second derivatives, multiplied by $r^4$, are

$$
8G.\mathrm{casimir}\left(-\frac14+\frac4{24}\right)=-\frac23G.\mathrm{casimir},
\qquad
4\left(-\frac23G.\mathrm{casimir}\right)+16G.\mathrm{casimir}
=\frac{40}3G.\mathrm{casimir}.
$$

The annulus $\mu<r\le1$ contributes $2\pi^2(2\pi)^{-4}\log(\mu^{-1})$. For the regulated traces the ghost comparison has bounded integrated error, both tadpole integrals are bounded in norm, and subtraction from the bounded-error total gives the vector limit. For real parts integrated with $d^4k/(2\pi)^4$ and divided by $\log(\mu^{-1})$, the limits are as follows. [Original bubble traces](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L89-L98) · [Regulated ghost](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ce5a5ee00c80213c8413cef8c1f12d0ac217eab4/n1/research/october_ym_majorana_20261124/october/OctoberGhostContinuum.lean#L195-L247) · [Tadpoles](OctoberBareTadpoleShell.lean) · [Regulated vector](OctoberBareVectorLogarithm.lean)

| Regulated channel | Raw second derivative | Determinant weighted |
|---|---:|---:|
| Vector tadpole | $0$ | $0$ |
| Ghost tadpole | $0$ | $0$ |
| Ghost bubble | $-G.\mathrm{casimir}/(12\pi^2)$ | $-G.\mathrm{casimir}/(24\pi^2)$ |
| Vector bubble | $5G.\mathrm{casimir}/(3\pi^2)$ | $-10G.\mathrm{casimir}/(24\pi^2)$ |

The weighted total is $-11G.\mathrm{casimir}/(24\pi^2)=-G.\mathrm{slopeConstant}$. [Original normalization](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/Colors.lean#L184)

On the source cube $(-\pi,\pi]^4$, apply `getReals` to the identity family on `Hstar`, which includes all admissible $(k,\mu)$ at once. `Looms` gives the scale $r+\mu$. For each bubble, `Fleet.bubbleControl` bounds the jet norm by $A/(r+\mu)^4$ with $A$ independent of $k,\mu$. For each tadpole, `Fleet.focus_bill` applied to the upper-jet half of `Fleet.bubbleHV` gives the same bound. For fixed $\mu>0$ the real-section propagator denominators are nonzero and the vertices are real analytic, so the differentiated traces are continuous and integrable on the cube. The normalized integral of the bound over the omitted inner ball is

$$
\frac{A}{8\pi^2}\int_0^\mu\frac{r^3}{(r+\mu)^4}\,dr
=\frac{A}{8\pi^2}\left(\log 2-\frac23\right).
$$

On the cube outside the unit ball the normalized bound is at most $A(1-1/(32\pi^2))/(1+\mu)^4$. Dividing both bounds by $\log(\mu^{-1})$ proves the same four cube coefficients. [Uniform index family](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L266-L285) · [Individual bounds](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Propagators.lean#L443-L465) · [Core integral](OctoberAbsoluteIntegral.lean)

At fixed torus side $n$, the ghost bubble instead has zero logarithmic coefficient. Its exact trace contains $\sin^2 k_1$, so at $k=0$ it vanishes for every $t$ and every $\mu>0$. At each other grid momentum, the source symbol $\mathrm{stone}(k)=4\sum_{\substack{i\in\{0,1,2,3\}\\\mathrm{lattice\ axes}}}\sin^2(k_i/2)$ is positive. The rational trace is then analytic near $(\mu,t)=(0,0)$, since every denominator there is a power of $\mathrm{stone}(k)$. Every second derivative has a finite limit, as does the finite average. Its division by $\log(\mu^{-1})$ tends to zero. With $n\to\infty$ first at fixed $\mu>0$, each smooth periodic jet has convergent grid averages. Along a joint sequence one needs the sampling error divided by $\log(\mu^{-1})$ to vanish. A measurement using the three external lattice modes additionally involves an external finite difference. The existing finite measured bound $B+D/(n^2\mu^8)$ applies to the combined determinant. [Exact ghost trace](OctoberBareGhostBubble.lean) · [Grid quadrature](OctoberMomentumQuadrature.lean) · [Finite measured bound](OctoberRegulatedGrid.lean)
