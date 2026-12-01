# Independent review of the October coarse gauge-orbit comparison

Issue 85. OpenAI Codex, independent calculation for Li Botao. Fix the whole fine field $U$. Select a set $D$ of distinct positive directed coarse bonds, use reversed or repeated occurrences as functions of these same bond variables, and integrate all other outputs. Sample the physical site and bond tags with the [original conditional likelihood][block]. Independently sample one common roll offset $u$ from the published weight. Let $P_e$ be the actual tagged prediction and $Q_e(u)$ its connector at that offset.

**One-link divergence.** For unit quaternions $v,p$, the density of the normalized output centered at $p$ is $\exp(z\,v\cdot p)/Z(z)$ with respect to probability Haar. Here $z$ is the noise stiffness and $Z(z)=2I_1(z)/z$ for $z>0$, $Z(0)=1$. The common factor $\exp(-z)$ in the original price form cancels from the density. Its first moment is $\lambda(z)p$, where $\lambda(z)=I_2(z)/I_1(z)$ for $z>0$ and $\lambda(0)=0$. Consequently the one-edge Kullback–Leibler divergence in either direction is
$$
 z(p-q)\cdot\lambda(z)p=z\lambda(z)\,\mathrm{price}(pq^{-1}),
 \qquad \mathrm{price}(pq^{-1})=1-p\cdot q .
$$
The reverse computation exchanges $p,q$. Both densities are strictly positive at all finite stiffnesses. [Original one-link Bessel multipliers][bessel]

Conditional on the tags and $u$, each channel has a product of these translated densities. Add the directed divergences over $D$, then integrate with the identical latent law in both channels. The conditional expectation of $\mathrm{price}(P_e Q_e(u)^{-1})$ given the site frames is $1-|\bar Q_e|$ on the best branch and $1-|\bar Q_e|^2$ on the sampled branch, where $\bar Q_e$ is the connector mean under the roll law. This uses independence of the auxiliary $u$ from the actual bond tag. Eliminating the hidden variables and then taking the coarse gauge orbit are both measurable pushforwards. Thus both directed KL divergences of the orbit laws are at most
$$
 z\lambda(z)\sum_{e\in D\;\mathrm{coarse\ bonds}}
       \mathbb E_{\mathrm{frames}}(1-|\bar Q_e|^2).                       \tag{1}
$$
The smaller branch-specific expectations also suffice. Their estimates in terms of the actual endpoint frame prices, strips and fine curvature are fieldwise in $U$. [Connector variance estimate](connector_frame_curvature.md) · [Exact roll weights](connector_frame_curvature_review.md)

**Law of the second orbit.** For a coarse vertex $x$, evaluate its one shared frame at the common offset $u$, obtaining $h_x(u)$. The comparison center at $e=(x,i)$ is
$$
 Q_e(u)=h_x(u)\,P_i(Lx+u)\,h_{x+e_i}(u)^{-1},
$$
where $P_i(Lx+u)$ is the unframed positive straight $L$-link transport at that offset. Conditional on the tags and $u$, the inverse vertex gauge change removes both endpoint frames from the centers. It conjugates each left noise by the inverse source frame. These deterministic conjugations preserve the independent central noise laws and product Haar. The second orbit law is therefore exactly the roll-weighted mixture of independently noisy straight bonds on the translated coarse lattices. The same argument covers periodic wrapping and self-loops. Separate auxiliary offsets per bond would fail to give this common vertex transformation.

One may also optimize (1) on the orbit. For fixed latent variables let $S$ be the minimum, over all coarse vertex gauges, of the sum of prices between $P_e$ and the correspondingly transformed $Q_e(u)$. Each comparison product with transformed centers has the same orbit distribution. Minimize its conditional KL upper bound before integrating the common latent law. This gives $z\lambda(z)\mathbb E S$, which is at most (1). The minimum is measurable since a countable dense subset of the compact gauge group gives the same infimum of continuous functions. A chosen spanning forest can be matched successively from its roots. In particular if $D$ itself is a forest the quotient has a single point and both divergences vanish.

**Hellinger and Rényi estimates.** For $d_e=\mathrm{price}(P_e Q_e(u)^{-1})$ and any $\alpha>0$, integrating the conditional one-edge densities to powers $\alpha,1-\alpha$ gives
$$
 M_\alpha(d_e)=\frac{Z\!\left(z\sqrt{1-2\alpha(1-\alpha)d_e}\right)}{Z(z)}.
$$
This follows from the norm of $\alpha P_e+(1-\alpha)Q_e(u)$ in the quaternion embedding. It is symmetric in the two centers. For $0<\alpha<1$, Hölder on the fibers of a pushforward increases the power integral, so the final orbit power integral in either direction is at least $\mathbb E\prod_e M_\alpha(d_e)$. For $\alpha>1$ convexity of the likelihood-ratio power reverses the inequality. These statements include eliminating the latent variables. At $\alpha=1/2$ the integral is the Hellinger affinity.

To bound the integral by an ordinary mean curvature, the normalized Haar integral has positive series
$$
 Z(z\sqrt t)=\sum_{k\ge0\;\mathrm{series\ orders}}
              \frac{(z^2t/4)^k}{k!(k+1)!}.
$$
For $t>0$, its log derivative is $(z^2/4)\mathbb E[1/(k+2)]$ under probabilities proportional to these terms. Differentiation of this expectation gives its covariance with $k$ divided by $t$, which is nonpositive. Thus $\log Z(z\sqrt t)$ is concave, including the endpoint by continuity, and its derivative at $t=1$ is $z\lambda(z)/2$. For $0<\alpha<1$ use its chord between $t=(2\alpha-1)^2$ and $t=1$, sum over the edges and apply Jensen to the exponential. For either directed orbit Rényi divergence, defined by log power integral divided by $\alpha-1$, this gives
$$
 D_\alpha\le
 \frac{\log[Z(z)/Z(|2\alpha-1|z)]}{2(1-\alpha)}\,\mathbb E S .            \tag{2}
$$
Here the gauge-minimized cost can be used by applying the conditional inequality on each orbit before mixing. For $\alpha>1$ the tangent at $t=1$ gives the alternative upper bound
$$
 D_\alpha\le(\alpha-1)^{-1}
   \log\mathbb E\exp[\alpha(\alpha-1)z\lambda(z)S].
$$
This involves an exponential moment. Equation (2) uses just a first moment, bounded by the sum in (1).

For the squared Hellinger distance normalized as one minus affinity, the positive series itself is convex in $t$. Its tangent at $t=1$ yields $1-M_{1/2}(d)\le z\lambda(z)d/4$. Using $1-\prod_e M_e\le\sum_e(1-M_e)$ for affinities in $[0,1]$, and also using (2) at $\alpha=1/2$, gives
$$
 H^2\le\min\{z\lambda(z)\mathbb E S/4,\ 1-Z(z)^{-\mathbb E S/2}\}.
$$

**Two physical histories.** For the original fine two-history Ward polynomial $F$, let its absolute mass be the integral of $|F|$ against the two original positive fine gauge measures before division. If this mass is positive, use it to normalize a positive probability on the pair of fine histories. For each pair, sample independent actual or comparison transitions on the two histories, using a new common offset within each comparison history. The conditional product KL bounds add. If a test $\phi$ has $|\phi|\le1$ and depends on the two outputs only through their individual coarse orbits at each fixed fine pair, Pinsker followed by Cauchy–Schwarz bounds the change of its signed $F$-integral divided by the absolute mass by
$$
 \sqrt{2\,
 \mathbb E_{|F|}\!\left[
 z_1\lambda(z_1)\mathbb E(S_1\mid U_1)
 +z_2\lambda(z_2)\mathbb E(S_2\mid U_2)\right]} .
$$
Here $z_1,z_2$ are the noise stiffnesses of the two independent histories. For indicator tests the displayed bound can be divided by two. A zero absolute mass gives zero signed integrals directly. In signed-vacuum units the bound is multiplied by the same absolute mass divided by the physical vacuum normalization. The hypothesis on $\phi$ matters for mixed fine/coarse observables: the gauge removal above acts on coarse outputs at a fixed fine input. These estimates apply to integrated output events and bounded observables. A pointwise conditional density at a prescribed output or a nonzero sign margin requires further input.

As arithmetic checks, Haar class-angle integration at four stiffnesses reproduced $Z(z)$, and direct evaluation checked the one-edge affinity and derivative inequalities at 140 choices of stiffness, quaternion separation and Rényi order.

[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L74
[bessel]: ../wilson/averaged_gap/terminal_cycle_sources.md
