# Selected links under the original interacting law

Use the [undivided determinant comparison](determinant.md), including its notation. In this note $I$ is a deterministic nonempty set of $k$ links with **at most one on any elementary plaquette**. They need not be separated by a growing distance. For example choose one direction and one parity of the sum of the transverse coordinates of the starting site. Even sides ensure the two parallel edges of every incident face have opposite parity.

Write $(y,u)$ for the exterior and selected links. Conditional on $y$, let $G_y$ be the pure gauge law of $u$, with the original smooth collar. Write $\mathcal K$ for the operation of keeping $y$ and taking a fresh draw from $G_y$. It is defined arbitrarily on empty fibers. Set
$$
 a'_i=a_i+(1-a_i)h_i,\qquad M=\log(Z_{a'}/Z_a)\ge0,
$$
where $0\le a_i<1$ and $h$ is the fixed taper of [§4](determinant.md#4-individual-displaced-links-including-the-tails). All estimates here are finite-volume inequalities at the actual value of $M$. An upper bound for $M$ can be substituted everywhere. The [analytic specialization](pressure.md) has further hypotheses.

## 1. A flat coordinate integral for the actual collar

Use the SU(2) angle in the unit sphere $S^3$. Put
$$
 \alpha=2\arcsin(1/480),\qquad c=\cos(2\alpha),\qquad
 \kappa=c(\beta+57600).
$$
The bump $f$ is positive on the open ball of radius $\alpha$ and the convolution $w$ on the one of radius $2\alpha$. For the latter statement, the triangle inequality is necessary and a neighborhood of the midpoint suffices. The [earlier curvature proof, §2](../overlap_adjoint_20261205/original_collar_one_link_connected.md) gives the lower bound $57597$ on the spherical Hessian of $-\log w$. We give a direct angular proof of $57600c=57598+1/115200$ to specify the constant used here.

Haar is uniform probability on $S^3$ since unit quaternion multiplication is orthogonal. By the rotational invariance of the integral of the two radial bumps, place their centers at the angles $\pm\theta/2$ of a common plane. A point of integration is
$$
 (R\cos t,R\sin t,z_1,z_2),\qquad R=\sqrt{1-|z|^2}.
$$
The $t$ derivative is orthogonal to the $z$ derivatives and has length $R$. The $z$ metric has determinant $1/R^2$. Thus the normalized volume is exactly $dt\,d^2z/(2\pi^2)$. The relevant arcs do not wrap. Define $F(s,z)$ by
$$
 p=R\cos s,\qquad \delta=1-115200(1-p),\qquad F=e^{-1/\delta}
$$
where $|s|<\alpha,\ |z|<\sin\alpha,\ \delta>0$, and zero elsewhere. For $|\theta|<2\alpha$,
$$
 w(\theta)=\frac1{2\pi^2}\int_{\mathbb R^3}
                 F(t+\theta/2,z)F(t-\theta/2,z)\,dt\,d^2z.          \tag{1}
$$
In this flat chart $p\ge1/2$ throughout the cylinder. For direction $(v,\zeta)$ put $T=\tan s$ and $b=z\cdot\zeta/R^2$. Direct differentiation gives
$$
 -d^2p=p[(1-T^2)v^2+(b-Tv)^2+|\zeta|^2/R^2].
$$
Hence $p$ is concave there and the open support is convex. Also $p^2(1+T^2)\le1$. On the support,
$$
 p\delta^2\le p(4p-3)\le2p^2-1\le p^2(1-T^2).
$$
Indeed $\delta^2\le\delta\le4p-3$, and the middle inequality uses $1/2\le p\le1$. It follows that
$$
 d^2(1/\delta)
 =115200\,(-d^2p)/\delta^2+2(115200)^2(dp)^2/\delta^3
 \ge115200\,v^2 .
$$
Thus $F(s,z)e^{57600s^2}$ is log concave with its zero extension. Multiplying the integrand of (1) by $e^{28800\theta^2}$ gives the product of two such functions composed with linear maps and $e^{-115200t^2}$. The joint function is nonnegative, log concave, integrable and compactly supported. [Prékopa (1973), Theorem 6, p. 342](https://rutcor.rutgers.edu/Prekopa/pdf/SCIENT2.pdf) gives log concavity of its $\theta$ marginal. Hence the even potential $-\log w$ has radial second derivative at least $57600$ throughout its open support. The other spherical eigenvalue is $(-\log w)'\cot\theta\ge57600\,\theta\cot\theta\ge57600c$, with its continuous value at zero. The Wilson term $-\beta\cos\theta$ contributes $\beta\cos\theta$ to every eigenvalue. This proves the bound $\kappa$ on the full one-face potential for $\beta\ge0$.

The [angular algebra](WardTaperCollar.lean) checks the quadratic lower bound and constant. The chart, differentiation and marginal theorem are written arguments.

## 2. A contraction in each fiber

In each incident face cyclically permute factors in the trace and invert the product if needed. The normalized trace is $\langle u_e,s_{ej}(y)\rangle$ with $s_{ej}$ a unit quaternion made from the three other links. There are six such terms per selected link. The exterior includes all these other links, even when two selected links share a vertex. Thus $G_y$ is a product. Each factor is supported on the intersection of six open balls of radius $2\alpha$. This is a geodesically convex set since $2\alpha<\pi/2$. Its negative log density relative to Haar has Hessian at least $6\kappa$. On each nonempty fiber it has a unique minimum $q_e(y)$ in the interior. Existence follows from continuity on the compact sphere of the original weight, positive somewhere and zero at the boundary. The set of feasible exteriors is open. The maximizer is continuous there by uniqueness and compactness, hence measurable after assigning a fixed fallback elsewhere.

Put $\theta_e=d_{S^3}(u_e,q_e)$, $\Theta=\sum_e\theta_e^2$. Replace each $u_e$ by the point at fraction $0<t_e\le1$ from $q_e$ to $u_e$ on the short geodesic, leaving $y$ unchanged. Call the result $T U$. The map is injective in the fiber and remains inside it. Strong convexity implies
$$
 \log\frac{g(TU)}{g(U)}
     \ge 3\kappa\sum_e(1-t_e^2)\theta_e^2,\qquad
 \|u_e-(T U)_e\|_{\rm op}\le(1-t_e)\theta_e.                     \tag{2}
$$
In fact the derivative of the potential along each unit speed ray is at least $6\kappa r$ at distance $r$ from its mode. The chord is $2\sin((1-t_e)\theta_e/2)$. The polar volume element $\sin^2r\,dr\,d\Omega$ gives a Haar Jacobian
$$
 \prod_e t_e\left(\frac{\sin(t_e\theta_e)}{\sin\theta_e}\right)^2
 \ \ge\ \prod_e t_e^3
$$
by sine concavity, with the limiting value at zero. [Jacobian](WardTaperJacobian.lean) checks the sine and product inequalities. Fubini applies to the fixed-exterior changes. No derivative of $q_e$ in $y$ is used. Extend $T$ by the identity off $g>0$, where the pulled-back full density is zero. It is integrable since the density is continuous on a compact space. Its integral against original Haar is bounded by $Z_{a'}\prod_e t_e^{-3}$, including the restriction to the image.

Combining (2) with [determinant (6)](determinant.md) and integrating now proves
$$
 \boxed{
 \mathbb E_{\pi_a}\exp\!\left\{\sum_e
 \left[3\kappa(1-t_e^2)-C_2(1-t_e)^2/b_e^2\right]\theta_e^2\right\}
 \le \exp\!\left(M+C_2\sum_e b_e^2\right)\prod_e t_e^{-3}.
 }                                                                  \tag{3}
$$
[Moment](WardTaperMoment.lean) and [Contraction](WardTaperContraction.lean) prove the normalized implication for the actual density given the map bounds and finite kernel majorant. With just $G_y$, no determinant is needed and the $M,C_2$ terms disappear. In particular, uniformly on every nonempty exterior,
$$
       \mathbb E_{G_y}e^{s\Theta}\le
       (1-s/(3\kappa))^{-3k/2}\quad(0\le s<3\kappa),\qquad
       \mathbb E_{G_y}\Theta\le k/(2\kappa).                         \tag{4}
$$
Use $t_e^2=1-s/(3\kappa)$ and the right derivative at zero. This estimate is centered at the actual gauge mode even in a thin intersection of the balls.


## 3. Resampling and the conditioning on all other links

Take common $b_e=b$. Let $\rho$ be the law of an oriented pair $U=(y,u),V=(y,v)$, with $U\sim\pi_a$ and $v$ drawn from $G_y$ independently of $u$ conditional on $y$. For the proof use the finite unnormalized measure
$$
 dQ= \left[\int g(y,w)\,dw\right]dy\,G_y(du)G_y(dv).
$$
It is symmetric, and either marginal is the unnormalized gauge measure. Thus $d\rho=p_a(U)dQ/Z_a$. Write $\rho^\top$ for its swap. With $K$ from determinant (6), write $\overline K=\mathbb E_\rho K$. By the triangle inequality,
$$
 K\le C_2 k b^2+ 2C_2 b^{-2}(\Theta(U)+\Theta(V)).
$$
If $\kappa b^2\ge C_2$, (3) at $t=1/2$ bounds the exponential moment at $2\kappa$ since $9\kappa/4-C_2/(4b^2)\ge2\kappa$. Jensen and (4) yield
$$
 \overline K\le C_2 k b^2+
 \frac{C_2}{\kappa b^2}(M+C_2kb^2+3k\log2+k).                      \tag{5}
$$

Use total variation in the convention $\sup_S|P(S)-Q(S)|$. For a test $0\le F(U,V)\le1$, (6) and monotonicity give
$$
 (p_a(U)-p_a(V))F\le K p_a(U)+p_{a'}(V)-p_a(V).
$$
Indeed $p_{a'}(V)\ge e^{-K}p_a(U)\ge(1-K)p_a(U)$ and the right side is nonnegative. Integrate and also use $1-F$. This proves
$$
 \boxed{\|\pi_a-\pi_a\mathcal K\|_{\rm TV}
 \ \le\ \|\rho-\rho^\top\|_{\rm TV}\ \le\ \overline K +e^M-1.}      \tag{6}
$$
The first distance equals the $\pi_a$-exterior average of the distance between the actual conditional distribution and $G_y$, by the conditional density formula. [Exchange](WardTaperExchange.lean) and [Resample](WardTaperResample.lean) verify the finite comparison and integration for the given marginal data. This averages over the interacting exteriors. It allows arbitrary bounded tests depending on all of $y$ and makes no uniform claim for every $y$.

There is a corresponding bound for relative entropy, linear in $M$. On $Q$ put $p=p_a(U)/Z_a$, $q=p_{a'}(V)/Z_{a'}$ and $r(y)=\int p(y,w)\,G_y(dw)$. These are probability densities. We have $p\le e^{M+K}q$ and $p>0$ implies $r>0$ almost everywhere. Since $u,v$ are independent under the conditional $Q$,
$$
 \int p\,\frac q r\,dQ
   =\int_{\{r>0\}} q\,dQ\le1,
$$
using zero when $r=0$. The elementary logarithm inequalities give
$$
       p-r\le p\log(p/r)\le Kp+(M-1)p+p(q/r).
$$
Both majorants are integrable, and the middle term is zero at $p=0$. Hence [Entropy](WardTaperEntropy.lean) and [Conditional](WardTaperConditional.lean) give
$$
 \boxed{D_{\rm KL}(\pi_a\Vert\pi_a\mathcal K)
    =\mathbb E_{\pi_a(dy)}D_{\rm KL}(\pi_a(du\mid y)\Vert G_y)
    \le M+\overline K.}                                             \tag{7}
$$
The equality follows by cancellation of the common exterior marginal. In particular, if $G_y=\prod_e G_{y,e}$ the sum of the averaged **one-coordinate marginal** divergences at this same exterior is bounded by (7). Subtract that sum to get the nonnegative divergence to the product of the interacting conditional marginals. This latter consequence does not condition each coordinate on the other selected links.

## 4. An exponential comparison for rare events

Take $r>0$ with $2C_2 r/b^2\le2\kappa$ and $\kappa b^2\ge C_2$. Define
$$
 B=C_2(r+1)kb^2+3k\log2+\tfrac32 k\log3.
$$
From (3) and then (4) on the fresh draw,
$$
                  \mathbb E_\rho e^{rK}\le e^{B+M}.
$$
Let $\rho'_{\rm rev}$ be the law with density $p_{a'}(V)/Z_{a'}$ on $Q$. For **any** event $S$ of the pair with $\rho'_{\rm rev}(S)\le e^{-D}$,
$$
 \boxed{\rho(S)\le\exp\!\left(M+\frac{B-rD}{r+1}\right).}            \tag{8}
$$
In particular for $S$ depending on $U$ only, it suffices that $G_y(S_y)\le e^{-D}$ for all feasible exteriors. The weaker averaged hypothesis with exterior sampled at $a'$ also works. The proof avoids any division by $p_a$. For real $l$, apply $r+1\le r e^{l-K}+e^{r(K-l)}$ and (6) of the determinant note. After integration,
$$
 (r+1)\rho(S)\le e^M(r e^{l-D}+e^{B-rl}).
$$
Take $l=(B+D)/(r+1)$. See [Rarity](WardTaperRarity.lean) and [RareTest](WardTaperRareTest.lean). The $M$ term is paid only once. All these estimates use a fixed choice of links. A union of events with different choices must be summed or otherwise separately controlled.

One consequence concerns displacements of a group of links. Suppose $M=o(k)$, $b\to0$ and $\kappa b^2\to\infty$. For each fixed $\lambda>0$, take $t=(1+\lambda)^{-1/2}$ in (3). The coefficient of $\Theta$ is positive for large cutoff, so Markov's inequality gives
$$
 \pi_a\{3\kappa\Theta\ge\tfrac32(1+\lambda)k\}
 \le \exp\{-\tfrac32 k[\lambda-\log(1+\lambda)]+o(k)\}.              \tag{9}
$$
For (8) one may take $r=\kappa b^2/C_2$. This gives the exponent $-(1-o(1))D+o(k)$. These are upper bounds and do not assert a matching lower tail, independence of the selected fermion weights or generation of a specific competitor from a low mode.
