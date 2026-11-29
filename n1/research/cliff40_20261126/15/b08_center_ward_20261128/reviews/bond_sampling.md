# Independent mixture replay and one-bond absolute-Pfaffian sampling

Human operator Li Botao. Independent AI reviewer OpenAI Codex, scope_review, 29 November 2026 in Los Angeles. Original Wilson–Majorana B08.3, issue 149. I reviewed the [two-atom interval replay](../physical_period/replay_periods.py) and the [signed one-bond Pfaffian polynomial](../physical_period/conditional_review.md). The half-staple rejection calculation below is my contribution.

**Two atoms.** I independently decoded the eight [archived interval records](../physical_period/validation.rows.gz), verified the CRC32 values, read their hexadecimal floating-point endpoints as exact dyadic rationals and formed interval products with all four endpoint combinations. Let $r\ge0$ denote the effective hot-to-cold atom-weight ratio. At each endpoint $m=\pm1/2592$, take a row on the mixture as the cold row plus $r$ times the hot row, divided by $1+r$. Thus the physical numerator is $s_2\tau_1-s_1\tau_2$ and the denominator is $c_1\tau_2-c_2\tau_1$, each with common divisor $(1+r)^2$ when formed from the unnormalized mixed rows. The classified signs for the individual ordered pairs agree with the supplied replay.

At $N=36$ the numerator polynomial before division has strictly positive constant and strictly negative quadratic coefficient. It has exactly one simple positive real root, since its leading and constant coefficients have opposite signs. Direct interval evaluation of the mixed rows gives these rational brackets:

| Mass | Strict bracket for the positive root in $r$ |
|---|---|
| $-1/2592$ | $(1349/1000,1449/1000)$ |
| $+1/2592$ | $(1355/1000,1439/1000)$ |

On the entire interval $[4/3,3/2]$ the normalized mixture denominator exceeds $79/10^{15}$ at both masses. I verified this at each end by dyadic interval arithmetic. Subtract $79(1+r)^2/10^{15}$ before dividing: the resulting actual polynomial has strictly negative quadratic coefficient, so its minimum on that interval is attained at an end. At $N=39$ the lower bounds on the constant, half the mixed coefficient, and quadratic coefficient of the unnormalized numerator each exceed $35/(4\cdot10^{15})$ at both masses, hence so does the normalized numerator for all $r\ge0$. These improve the thresholds in the current replay. Running `python3 -B physical_period/replay_periods.py` under the packet confirms its four original mixture certificates. These roots vary the atom weights. The two intervals overlap and no root on the mass axis follows. For a prescribed bare discrete gauge measure the effective weights additionally incorporate each atom's Wilson weight and its mass-dependent Pfaffian.

**Positive conditional inversion.** At a nonsingular anchor write $p(q)$ for the oriented Pfaffian at replacement quaternion $q$ divided by its anchor value. A single fundamental bond has a centrally even Pfaffian of degree at most four on the unit three-sphere. With the remaining links fixed, right translation to the staple frame reduces the pure Wilson density to $e^{z w}$ against Haar, with $z=\beta|\mathrm{staple}|$ and $w$ the real quaternion part. This translation is linear in quaternion coordinates and preserves the degree. Choose any frame at zero staple. A nonnegative dynamical factor $g(q)$ can be integrated and sampled by three successive one-variable conditional distribution functions. Use $q=(\cos\theta,\sin\theta\,n)$ in the staple frame, with $n$ a unit vector, $t=n_3$ its vertical coordinate and $\phi$ its azimuth. Their Haar factors are proportional to $\sin^2\theta\,d\theta,dt,d\phi$. Then:

1. Integrate $g$ over the two axis angles. Its axis mean is polynomial in $w$, since only even total vector powers survive. The first marginal is proportional to $e^{z\cos\theta}\sin^2\theta$ times this polynomial at $\cos\theta$. Its cumulative distribution is an integral of finitely many $e^{z\cos\theta}\cos(j\theta)$ terms, including the endpoint normalization.
2. At the drawn $\theta$, integrate over $\phi$. The remaining factor is polynomial in $t$: terms of odd transverse degree average to zero, and the even powers supply $(1-t^2)^j$. The second cumulative distribution follows by polynomial integration.
3. At the drawn $\theta,t$, the last factor is a nonnegative trigonometric polynomial in $\phi$. Integrate its Fourier terms, with the linear term from the constant coefficient, and invert its cumulative distribution.

Three independent uniforms and monotone inverse distribution functions give exactly the conditional probability law. Zero-normalization intermediate fibers have probability zero. Positive mass permits $g=p$, whose positivity follows from accretivity. Inverse distribution functions here refer to mathematical real draws; finite precision root-finding requires its own numerical error control.

**A direct rejection draw for a changing sign.** The absolute-Pfaffian law instead has factor $|p|$. The following construction applies uniformly to any real nonzero polynomial $p$ of spherical degree at most $d$, in particular $d=4$. Propose a pure Wilson quaternion with staple concentration $z/2$. The remaining unnormalized likelihood to be bounded is $e^{-z(1-w)/2}|p(q)|$, with the physical staple translation understood. No integration or sign decomposition of $|p|$ is required.

Let $\lambda=\sqrt{1+z}$ and introduce the scaled stereographic coordinate $y\in\mathbb R^3$ about the staple direction. Write $R=|y|$, so that

$$
 w=\frac{1-R^2/\lambda^2}{1+R^2/\lambda^2},\qquad
 \operatorname{Im}q=\frac{2y/\lambda}{1+R^2/\lambda^2}.
$$

Multiplying $p(q)$ by $(1+R^2/\lambda^2)^d$ gives an ordinary polynomial $S(y)$ of degree at most $2d$. It can be obtained by substitution in any polynomial representative or by finite interpolation of the reduced bond formula. Let $b_j$ be the sum of the absolute values of its monomial coefficients of total degree $j$. For $v=R^2/(\lambda^2+R^2)$, an envelope for the remaining likelihood is

$$
 H=\sum_{\substack{j=0,\ldots,2d\\\mathrm{polynomial\ degrees}}}
 b_j\lambda^j \max_{0\le v\le1}
       v^{j/2}(1-v)^{d-j/2} e^{-zv}.
$$

The endpoint powers use continuous limits. For $j=0$ the maximum occurs at zero. For $j>0$ it occurs at $v=j/[d+z+\sqrt{(d+z)^2-2jz}]$, including the boundary case $j=2d$. Indeed the logarithmic derivative vanishes at $zv^2-(d+z)v+j/2=0$ or the maximum occurs at the indicated endpoint. Reject or accept the proposal with probability $e^{-z(1-w)/2}|p(q)|/H$. The accepted density is exactly proportional to $e^{-z(1-w)}|p(q)|$. Sampling the half-staple pure proposal uses the [existing quaternion law](absolute_weight.md); for concentration below one standard Haar rejection has probability at least $e^{-2}$, including zero staple.

The expected number of proposals has an upper bound depending only on $d$. To check this let $b=\sum b_j$. Uniformly in $z$, $H\le C_d b$: for $z\le1$ use $\lambda^{2d}\le2^d$. For $z\ge1$ and $R\le\lambda$, $e^{-z(1-w)/2}\le e^{-R^2/4}$, controlling $\max(1,R^{2d})$. At $R\ge\lambda$, each radial factor is at most $(1+z)^d e^{-z/2}$, also bounded in $z$. In the unit $y$ ball the original tilted Haar measure before normalization has density bounded below by $c\lambda^{-3}$, since its Haar Jacobian is a fixed constant times $\lambda^{-3}(1+R^2/\lambda^2)^{-3}$ and $z(1-w)\le2$. The polynomial denominator costs at most $2^d$ there. Finite-dimensional norm equivalence on real polynomials of degree at most $2d$ gives $\int_{|y|\le1}|S(y)|\,dy\ge c_d b$: the integral is continuous in coefficients and has a positive minimum on the compact unit coefficient sphere. Consequently the absolute target mass is at least $c'_d\lambda^{-3} b$. The half-staple proposal mass before normalization is at most $C\lambda^{-3}$ by $1-\cos\theta\ge2\theta^2/\pi^2$ and $\sin^2\theta\le\theta^2$ on $[0,\pi]$. Their ratio divided by $H$ gives a positive lower acceptance bound independent of the cutoff, staple strength, mass and exterior. The proof controls proposal counts in exact arithmetic. Near a poorly conditioned anchor, reliable evaluation of $p$ remains a numerical issue.

There is also a positive-polynomial alternative. For normalized pure staple expectation $\mathbb E_z$, compute $c=(\mathbb E_z p^2)^{1/2}>0$ by the existing degree-eight cubature, since $p^2$ is nonnegative. Propose an equal mixture of the pure staple and its $p^2$ tilt using the cumulative distributions above, and accept with probability $2c|p|/(p^2+c^2)$. The accepted law is again the desired absolute law. Its average acceptance is $\mathbb E_z|p|/c$. Indeed $\int e^{-z(1-w)}p^2\,dH_{\rm Haar}\le C_d b^2\lambda^{-3}$: apply the preceding pointwise envelope with half the exponent again and integrate the remaining Gaussian factor, or split $R\le\lambda$ and $R>\lambda$ as above with doubled degree. The pure staple mass is bounded above and below by fixed positive multiples of $\lambda^{-3}$, while the absolute mass is at least $c'_d b\lambda^{-3}$. Hence this alternative also has acceptance bounded below solely in terms of the degree.

For the eight recorded bond exteriors I evaluated the signed moments $\mathbb E_z p$ and $\mathbb E_z p^2$ by the existing degree-eight quadrature. The computed values of $|\mathbb E_z p|/(\mathbb E_z p^2)^{1/2}$ all lie between $0.99999558$ and $0.99999699$. This expression is an analytical lower bound on the squared-proposal acceptance by the triangle inequality. These values use the recorded floating-point bond solves and quadrature; they are numerical diagnostics for those eight fibers.

At positive bare mass the physical Pfaffian is fieldwise positive. For a globally sign-changing mass the absolute law is sampled and the oriented Pfaffian sign must still enter the physical expectation. A fiber with identically zero Pfaffian has zero absolute-target marginal. Exact drawing at one bond preserves the corresponding finite lattice law in a Gibbs sweep; no uniform mixing time or equilibrium of an existing chain follows. Additional Map 1.5.0 credit is zero.

## Exact local conditional draw

The coordinating author proposed determining the rejection envelope from approximations at a fixed interpolation grid and resolving each final decision adaptively. I checked this extension to the [local ratio estimate](local_metropolis.md). On every certified starting field with $\operatorname{Re}D\ge hI$, $0<h\le1$, that estimate supplies a real approximation $p_J(q)$ to the signed anchor-normalized ratio at every replacement $q$, with common absolute error $E_J\le2000h^{-4}e^{-2hJ/M}$ and $M=8+1/2592$. The error uses only a gap at the **starting** field. Computing the required compressed covariance costs $O(J^5)$ operations locally in four dimensions; after this calculation it can be reused for arbitrarily many fixed-size bond evaluations.

Recall the exact total coefficient norm $b$ of the degree-$2d$ stereographic polynomial. Since $p(\mathrm{old})=1$,

$$
 1\le b\sup_{R\ge0}\frac{\max(1,R^{2d})}{(1+R^2/\lambda^2)^d}
 \le b\lambda^{2d},\qquad b\ge(1+z)^{-d}.
$$

The bound includes an old link at the omitted stereographic pole by continuity. Use a fixed grid of $2d+1$ distinct nodes in $[-1,1]$ for each of the three $y$ coordinates. Multiply each approximate evaluation by $(1+|y|^2/\lambda^2)^d\le4^d$. Tensor-product interpolation is a fixed linear map in finite dimension. Discard estimated coefficients with total degree exceeding $2d$, since their exact values vanish. Thus the estimated coefficient vector differs in its sum of absolute errors from the exact one by at most $C_d E_J$, with a fixed computable $C_d$ from the inverse Vandermonde matrix. This uses polynomiality of the *exact* ratio; the approximation need only have the stated pointwise error. Let $\widetilde b$ be the sum of the retained approximate coefficient magnitudes.

Choose a first dyadic degree $J_0$ such that $C_d E_{J_0}\le(1+z)^{-d}/4$ and $2hJ_0/M\ge1$. It suffices to take $J_0=O_d(h^{-1}\log[(2+1/h)(2+z)])$. In the earlier half-staple formula use the fixed envelope $H=C_d^{\rm rad}(\widetilde b+C_d E_{J_0})$, with $C_d^{\rm rad}$ a degree-only upper bound for every radial factor. It may be enlarged to at least one. Then

$$
 C_d^{\rm rad} b\le H\le\tfrac32 C_d^{\rm rad}b .
$$

Thus it bounds the exact acceptance numerator everywhere, and the proof using the unit $y$ ball still gives mean acceptance at least a fixed positive degree-dependent constant. Each attempt draws a fresh half-staple proposal and one fresh acceptance uniform. Hold the proposal and uniform fixed through all refinements. At degree $J$ the interval for the acceptance threshold has length at most $2E_J/H$, since the residual exponential factor is at most one and absolute value is 1-Lipschitz. Clip to $[0,1]$. The chance of reaching the next stage, conditional on the proposal and starting field before revealing the uniform, is at most

$$
 \min(1,2E_J/H)\le\min(1,C'_d(1+z)^d h^{-4}e^{-2hJ/M}).
$$

Choose the first degree against the explicit exponential upper bound, enlarging it by a fixed factor as needed. At successive doublings $J=2^jJ_0$ the last bound is then at most $2^{-2^j}$. Constants and the finitely many first stages can be absorbed by the choice of $J_0$. The expected work per attempt is $O_d(J_0^5)$ by summing these bounds against $(2^{j+1}J_0)^5$. The uncertainty tends to zero, so the decision agrees almost surely with rejection using the exact ratio. For the cost of retries, fix the exterior, anchor and computed envelope. Before each trial its random inputs are independent of all previous failed trials. Consequently expected total trial work equals expected single-trial work divided by its acceptance probability, even when the amount of work on a trial is correlated with its outcome. The initial interpolation shares the same $O_d(J_0^5)$ bound.

For every exterior of positive absolute mass and any nonsingular anchor in that fiber, the output density after acceptance is proportional to the Wilson weight times the *absolute* Pfaffian. The scalar anchor Pfaffian cancels under normalization. A true Gibbs update thus has the same conditional output law for all such anchors. No candidate inversion is needed, including at a singular replacement where the target density is zero. If the decision also needs the orientation of an accepted replacement, continue with the signed ratio interval: its lower modulus certifies acceptance only after that interval excludes zero.

**Stationary costs.** On a bad starting field compute the full inverse once, costing $O(V^3)$ in exact arithmetic. The compressed bond matrix then gives exact polynomial coefficients at fixed $d$ and the half-staple draw takes $O_d(1)$ further expected operations. Under the stationary absolute measure nonsingular anchors have probability one. The [cached spatial test and stationary exceptional bound](local_metropolis.md) apply to these Gibbs transitions because each conditional draw preserves that same measure. With exceptional probability at most $N^{-p}$ at each of the $4V$ sequential substeps, the total expected fallback cost is $O(V^4N^{-p})=O(V)$ for $p\ge12$. The stationarity of the individual steps suffices. In the shrinking window $h\ge cD^{-7/6}$, $D=18\beta+24$, the good-start Gibbs cost per sweep is $O(V(\log N)^{35/6}(\log\log N)^5)$ since $z\le6\beta$. In a fixed strict window $h\ge c/\beta$ the exponent $35/6$ is replaced by $5$.

At fixed positive bare mass in the stated cap, $h=m$ holds at every starting and every replacement field. The eight-dimensional rank bound and $\|D'-D\|\le2$ give $|p|\le(1+2/h)^4$; applying the same determinant bound in reverse gives $|p|\ge(1+2/h)^{-4}$. Use the *original* pure Wilson conditional as proposal and $(1+2/h)^4$ as constant envelope. Its acceptance is at least $(1+2/h)^{-8}$ independently of the staple strength. The same adaptive comparison with that known envelope costs $O_h(1)$ per attempted proposal. The pure Wilson sampler also has bounded expected cost uniformly in its concentration. This gives an exact Gibbs sweep in $O_h(V)$ expected arithmetic without a stationarity assumption at positive mass. These operation counts assume exact real arithmetic, interval bounds for the truncation and exact random draws. They concern sweeps of the Markov chain, with no consequent bound on the time needed to reach equilibrium.
