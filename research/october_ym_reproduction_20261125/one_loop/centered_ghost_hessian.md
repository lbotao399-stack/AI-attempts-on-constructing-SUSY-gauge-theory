# The October ghost determinant Hessian on complex momentum neighborhoods

Issue #112, pure Wilson starting record. October input `b379615f559643d30b49fb2e05e1efb83d755fc8`, project input `71cd7db9fc694328af4f9e0ac95140ae4d45a878`. Human operator Li Botao. Derivation and Lean implementation by OpenAI Codex.

Let $F_{ij}(p,q)$ be the October ghost log-determinant integrand `(coring G μ).figure i j p q` with its two insertion labels $i,j$. The source subtracts this trace from one half of the gauge trace. For real internal momentum $x$, let $h(x)^2=\mathrm{pebWeight}(x,\mu)=\mu^2+\mathrm{shadeK}(x)^2$, with $0<\mu\le1$. Fix the gauge group, the strip width and price for the metric, its strictly positive lower bound, and $R,K$ with $K\ge0$. For every admitted metric and real $\|x\|_2\le R$, $\|s\|_2\le K\mu$, the function $F_{ij}$ is jointly holomorphic and satisfies
$$
 |F_{ij}(p,q)|\le C/h(x)^2,\qquad
 \|p-s\|_\infty<d h(x),\qquad \|q-x\|_\infty<d h(x).
$$
The constants precede the choice of metric record, $\mu,x,s$. The complex momentum norm is the maximum modulus of the four coordinates. $R=2\pi$ covers October's centered real momentum cube. [Formal polydisc theorem](OctoberMarkedRegulator.lean)

## The two inverse matrices

At a real center $x$ the positive scalar denominator is $\mathrm{soda}(\mu,x)=h(x)^2$. For $\|z-x\|_\infty\le h(x)/64$ both lattice gradients have norm at most $2h(x)$. The source's bound on their variations gives
$$
 |\mathrm{stone}(z)-\mathrm{stone}(x)|
 \le 12h(x)\|z-x\|_\infty\le 3h(x)^2/16,
 \qquad |\mathrm{soda}(\mu,z)|\ge h(x)^2/2.
$$
The curvature metric between two lattice curls, the gradient term and the ninth-power regulator consequently bound the norm of each full matrix by a fixed multiple of $h(x)^2$ on a ball of radius $r h(x)$. Here $r=\min(1/64,\sigma/8)$ for metric strip width $\sigma$. The real lower singular value of each matrix is at least $e h(x)^2$, where $e=\min(\varepsilon,1)/2^{10}$ and $\varepsilon$ is the metric floor. October's matrix Cauchy estimate on the ball bounds the variation by $e h(x)^2/2$ on a smaller fixed fraction of it. Each inverse then costs at most $2/(e h(x)^2)$ and is holomorphic there. The original thin-strip identities identify the two continued inverses with the physical propagators as germs at $x$. [October real coercivity](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L249) · [Regulated matrices, germ identities and all-order propagator derivatives](OctoberCenteredTabs.lean)

## Both insertions in the ghost trace

The source's two endpoint phases in the first bare ghost vertex cancel to give
$$
 \big(e^{-i(k+p)_\nu}-e^{ik_\nu}\big)\,\mathrm{tintX}(b,u,v).
$$
Here $\nu$ is the direction of the marked link and $b,u,v$ are the three source color basis labels. The second bare vertex is entire. On a fixed window of lifted momenta, compactness gives a common norm bound for all its labels. Call the first- and second-vertex bounds $B,D$, respectively, and let $I$ bound the inverse scalar denominator at every routed endpoint. The zero-, one- and two-insertion regulator norms are bounded by
$$
 \mu^{20}I^9,\qquad 9\mu^{20}I^{10}B,\qquad
 \mu^{20}\big(9I^{10}D+90I^{11}B^2\big).
$$
There are nine choices for a direct second insertion. Two first insertions in the same inverse give $2\cdot9$ orders, and insertions in distinct inverses give $9\cdot8$ orders. All intermediate momenta are retained in the matrix products. For two opposite external insertions they are $q,q+p,q-p$. The corresponding real centers $x,x+s,x-s$ have weights between $h(x)/(1+K)$ and $(1+K)h(x)$ by the Lipschitz estimate. With $I\le C/h(x)^2$, $B\le C h(x)$ and $\mu\le h(x)$, the three bounds above give $C\mu^2,C h(x),C$. [October regulator](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Lattice.lean#L324) · [Original ordered product](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Loops/Syntax.lean#L202) · [Marked regulator and endpoint bounds](OctoberMarkedRegulator.lean)

The direct trace contains a second insertion and one inverse at $q$. The ordered subtraction contains two first insertions and two inverses, at $q$ and $q+p$. Both terms cost $C/h(x)^2$. The three inner scalar denominators are nonzero. The two outer ghost matrices are invertible and equal the scalar reference formula at these complex points. Applying the inverse differentiation rule to the source's actual ordered products proves joint holomorphy. [Local holomorphy of the physical film](OctoberFilmRegular.lean)

## Integrated fourth derivative

Shrink $d$ by a factor of two. For complex directions $u,v$ with $\|u\|_\infty,\|v\|_\infty\le1$ and any integer $m\ge0$, Cauchy's formula gives
$$
 \left|\left.\frac{d^m}{dt^m}F_{ij}(s+tu,x+tv)\right|_{t=0}\right|
 \le \frac{m!C}{d^m h(x)^{m+2}} .
$$
For fixed directions and fixed $s,\mu$, this derivative is continuous in real $x$ by local joint holomorphy. The centered cube is bounded and the radius is positive at each center. Integrating the $m=4$ bound against October's normalized momentum measure gives
$$
 \int_{(-\pi,\pi]^4}
 \left|\left.\frac{d^4}{dt^4}F_{ij}(s+tu,x+tv)\right|_{t=0}\right|
 \frac{d^4x}{(2\pi)^4}
 \le \frac{24 C}{d^4}\frac{\pi^2}{512\mu^2}
 =\frac{3\pi^2 C}{64 d^4\mu^2}.
$$
Lean checks the physical directional estimate and the normalized radial integral. The last display combines them by integration of the pointwise bound. The gauge determinant still needs the corresponding enlarged-domain estimates for its bare marked vertices to finish the formal proof for the sum. [Physical derivatives](OctoberMarkedRegulator.lean) · [Radial bounds](OctoberRadialWeights.lean)

**Independent check.** OpenAI Codex, separate mathematical reviewer, 25 November 2026. The reviewer checked the real coercivity normalization, the three routed centers, the real-to-complex norm comparison, the coefficients $9$ and $90$, and the status of the original physical matrix outside its initial strip. The review identified joint holomorphy as a separate requirement for the Cauchy step. The reviewer then checked the local film theorem’s hypotheses, the factor-of-two radius reduction, and the integrated fourth-derivative coefficient. [Replay receipt](replay.json)
