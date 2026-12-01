# Removing the infrared regulator in October's one-loop response


## First derivative of the limiting response

For an arbitrary real $p$, take $m$ to be the minimum of the three positive weights $h(q)$ and $h(q\pm p)$ at regulator $y$. Complex displacements of size $d m$ are allowed at every routed endpoint by the real-centered inverse comparison. At endpoints of weights $a,b$ the bare first vertex on these discs still costs $C(a+b)$, since each endpoint displacement is at most a constant times $d\min(a,b)$. The three regulator estimates and the ordered trace bound then give $|F_y|\le C/m^2$. Cauchy bounds each third external coordinate derivative by $C/m^5$. The integral of $m^{-5}$ is bounded by the sum of the three translated integrals, each bounded by
$$
 \frac{2\pi^2}{(2\pi)^4}\int_0^\infty
 \frac{r^3\,dr}{(y^2+4r^2/\pi^2)^{5/2}}=\frac{\pi^2}{192 y}.
$$
Consequently $\|\partial_{p_\mu}^3 H_y\|_\infty\le C/y$ for each coordinate.

On a coordinate line apply the centered first difference of spacing $y$ to $H_y-H_{y/2}$. The difference quotient costs at most $\|H_y-H_{y/2}\|_\infty/y\le C y$. Taylor's remainder costs at most $y^2\|\partial_{p_\mu}^3(H_y-H_{y/2})\|_\infty/6\le C y$. Both regulators belong to the common bare record, at block sides $L$ and $2L$. Summing along $2^jL$ gives uniform convergence of each first derivative with tail at most $C\sum_{j\ge0\,(\mathrm{dyadic\ scales})}y/2^j=2C y$. Integrating along each coordinate line identifies the limit with the derivative of $H_0$. Thus $H_0$ is continuously differentiable on the real momentum torus and $\|\nabla H_y-\nabla H_0\|_\infty\le C y$. For the axial diagonal component $H_{y,ii}'(0)=0$ by evenness. Taylor's formula for $H_{y,ii}'$ gives a remainder bounded by $C t^2/y$. Choosing $L=\lfloor1/|t|\rfloor$ again yields
$$
 \left|\frac{1}{t}\frac{d}{dt}\operatorname{Re}H_{0,ii}(t e_0)
       +\frac{22}{3\pi^2}\log\frac{1}{|t|}\right|\le C .
$$


## The plaquette coefficient forced by the measured response

For color $b$ and momentum $k=t e_0$, the forward lattice curl sends the transverse unit link in direction $1$ to $(e^{it}-1)e_{01}$ in the ordered plaquette basis. The two curls have opposite momenta. For any real absolutely summable curvature kernel $V_L$ representing the measured response, its Fourier transform therefore satisfies
$$
 H_{y,ii}(t e_0)=2(2-2\cos t)\,\widehat V_{L,01,01}^{bb}(t e_0).
$$
The factor two converts the quadratic action coefficient to the Hessian. Absolute summability makes the transform continuous at zero, and $(2-2\cos t)/t^2\to1$. Taking real parts and the axial Taylor coefficient gives the exact sum and its cost:
$$
 \sum_{\substack{x\in\mathbb Z^4\\\mathrm{plaquette\ displacements}}}
 V_{L,01,01}^{bb}(x)=\frac{\alpha_b(L)}2,\qquad
 \sum_{\substack{x\in\mathbb Z^4\\\mathrm{plaquette\ displacements}}}
 |V_{L,01,01}^{bb}(x)|\ge\frac{11}{6\pi^2}\log L-\frac D2 .
$$
The axial projection fixes this sum for every two-curl lift of the same Hessian. At $y=0$ an absolutely summable plaquette kernel would have bounded Fourier transform, hence bounded $H_{0,ii}(t e_0)/t^2$ near zero. The measured nonzero logarithm rules out such a lift. [Exact finite-regulator curl representation](OctoberHessianWard.lean) · [Source two-leg reconstruction](wilson_curvature_response.md)

Fix the pure $SU(2)$ Wilson starting record and one color direction of unit norm in the October metric. Both momenta below are real angles on the fine lattice torus. Let $H_y(p)$ be the internally averaged, volume-normalized determinant Hessian at regulator $y=1/L$, where $L$ is the positive integer block side. The bare gauge and ghost operators give a continuous matrix $H_0$ satisfying
$$
 \sup_{p\in(-\pi,\pi]^4}\|H_y(p)-H_0(p)\|\le C y^2 .
$$
For the diagonal link and color label $i$ transverse to the axial momentum $t e_0$, there is a constant $C'$ such that
$$
 \left|\frac{\operatorname{Re}H_{0,ii}(t e_0)}{t^2}
       +\frac{11}{3\pi^2}\log\frac{1}{|t|}\right|\le C',
 \qquad 0<|t|\le1/2 .
$$
This is the infrared limit of the quadratic response on the infinite fine lattice at one loop. [Physical supplier](OctoberHessianGrid.lean) · [October normalization](OctoberSU2Slope.lean) · [Independent source review](massless_limit_review.md)

## Common bare vertices

The theorem `common_bare_hessian_supplier` selects the bare vertex records before $L$. In the source, `vintageWilson` supplies the Wilson vertices and `saunter` supplies the correction for the fixed path and period sequence. Their sum yields the same three symbols for zero, one and two insertions at every $L$. Choosing the Wilson starting path and the sequence enumerating all positive torus sides identifies the physical Hessian at each side. The explicit rational regulator and the resulting inverses carry the $L$ dependence. [Original supplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/FullPlanned.lean#L17)

Write $s(k)=\mathrm{shadeK}(k)$ for the Euclidean length of the four forward differences at real momentum $k$. The regulated tab differs from its bare tab by the identity times
$$
 y^2\left(\frac{y^2}{s(k)^2+y^2}\right)^9 .
$$
Its least singular value is at least $c(s(k)^2+y^2)$, with one $c>0$. Passing to the limit on each vector gives a bare least singular value at least $c\,s(k)^2$. Form the bare joint trace $F_0(p,q)$ from the original ordered products using the bare inverses and vertices. Assign zero at exceptional internal momenta when defining the normalized Haar integral $H_0$. The bare first vertex with incoming line $q$ and outgoing line $q+p$ costs at most $C(s(q)+s(q+p))$ by centering its two real endpoints and using the fixed-strip first-derivative bound. The bare second vertex is bounded. The integral defining $H_0$ uses infinite-volume real loop momentum. A massless determinant on a finite torus would require a treatment of its zero mode. For each entry, the trace estimate gives
$$
 |F_0(p,q)|+|F_y(p,q)|\le C\big(s(q)^{-2}+s(q+p)^{-2}\big)
$$
almost everywhere, uniformly in $y$ and $p$. [Real floors](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L249) · [Vertex and trace bounds](uniform_hessian_locality.md)

## Uniform removal estimate

Put $\rho=\min(s(q),s(q+p),s(q-p))$. On $\rho>y$ the resolvent identity at an endpoint $k$ bounds the change of its inverse by
$$
 \frac{C}{s(k)^4}\frac{y^{20}}{(s(k)^2+y^2)^9}
 \le \frac{C}{s(k)^2}\left(\frac y\rho\right)^{20}.
$$
For endpoint weights $a,b\ge\rho$, the regulator's one-insertion vertex costs at most $C(a+b)(y/\rho)^4$. For opposite external momenta its two-insertion terms cost at most
$$
 C\,\frac{y^4}{a^4},\qquad
 C\,\frac{y^4(a+b)^2}{a^4b^2},\qquad
 C\,\frac{y^6(a+b)^2}{a^4b^4}.
$$
Each costs at most a constant times $(y/\rho)^4$ by $(a+b)^2\le2(a^2+b^2)$ and $y/\rho<1$. The bounded intact factors and the insertion multiplicities are absorbed in the constant. Telescope each trace product in the original matrix order, changing one inverse or one vertex at a time. Every replacement contributes at least four powers of $y/\rho$ relative to its vertex or inverse bound. Hence
$$
 |F_y-F_0|\le C (y/\rho)^4\big(s(q)^{-2}+s(q+p)^{-2}\big)
 \le 2C y^4/\rho^6 .
$$
On $\rho>y$, bound $\rho^{-6}$ by the sum of the three translated inverse sixth powers. Each is bounded there by $8(s(k)^2+y^2)^{-3}$. The normalized torus integral of each regularized weight is at most $\pi^2/(512y^2)$, giving $C y^2$ on the far region. [Rational vertex factors](averaged_strip_review.md) · [Kernel-checked sixth moment](OctoberRadialWeights.lean)

The set $\rho\le y$ is the union of three translates of $s\le y$. On centered representatives $s(k)\ge 2|k|/\pi$, so its normalized volume is at most $C y^4$. For any set $E$ of this volume and any translation of $s$, split the integral of $s^{-2}$ on $E$ at $s=y$. The part above $y$ is at most $y^{-2}|E|$. The part below $y$ is at most $C\int_0^{\pi y/2}r\,dr$. This proves the uniform $C y^2$ bound on the near region and completes the estimate. The finite-mass Hessians are continuous. Their uniform limit is $H_0$ and retains their two gauge Ward identities, exchange and global color symmetry. In particular $H_0(0)=0$.

## External-momentum logarithm

The averaged diagonal response is even on the real axis by exchange of the two physical Hessian slots. The local polydisc estimate at real loop momentum and the normalized sixth inverse moment give
$$
 \sup_{|s|\le y}\left|\frac{d^4}{ds^4}H_{y,ii}(s e_0)\right|\le C/y^2 .
$$
On this external interval the two real endpoint weights differ by at most $y$, so the same polydiscs used in the equal-side proof apply. At fixed $L$ the source identifies half the real second axial derivative with $\alpha_b(L)$. Since $H_y(0)=0$, the centered Taylor formula gives
$$
 \left|\frac{\operatorname{Re}H_{y,ii}(t e_0)}{t^2}-\alpha_b(L)\right|
 \le \frac{C t^2}{24y^2}\qquad(0<|t|\le y).
$$
Take $L=\lfloor1/|t|\rfloor$ for $0<|t|\le1/2$. Then $1/2\le L|t|\le1$. The uniform removal estimate divided by $t^2$ costs at most $4C$, and $|\log L-\log(1/|t|)|\le\log2$. Substitution into the October estimate $|\alpha_b(L)+(11/(3\pi^2))\log L|\le D$ proves the stated external-momentum law. The real transverse axial response has first derivative zero at the origin and no finite second derivative there. [Taylor normalization and signed coefficient](finite_hessian_recovery.md) · [Local analytic bound](uniform_hessian_locality.md)
