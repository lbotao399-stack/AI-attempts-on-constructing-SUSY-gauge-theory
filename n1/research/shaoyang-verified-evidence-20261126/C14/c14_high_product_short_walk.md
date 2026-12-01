# C14: deterministic high-product attenuation from short Wilson walks

Fixed original compact Wilson–Majorana lattice, each period at least four, original thermal signs, $0<\delta\le1/2592$. This strengthens a bound on the high product in the [original joint weighted tail](c14_joint_weighted_tail_supplier.md), not the physical continuum source estimate.

Write $n=12V$, $D(m)=(4+m)I-H$ where $H$ is the sum of the four spin-paired directional transports $R_\mu=P_{\mu,-}T_\mu+P_{\mu,+}T_\mu^*$, and $K=4I-(H+H^*)/2$. Each $R_\mu$ is unitary because its two spin projections commute with the shifts. Uniformly $0\le K\le8I$. The exact original weighted trace moments are
$$
 \operatorname{Tr}K=4n,\qquad
 \operatorname{Tr}\bigl(K D(m)^*D(m)\bigr)
    =n\bigl[4(4+m)^2+4(4+m)+16\bigr].
$$
Indeed one- and three-hop diagonal traces vanish because there is no closed one- or three-step path on these tori. In the two-hop product the only closed terms are same-axis backtracks. In $H^2$ the opposite spin projectors annihilate each such term, whereas $\operatorname{Tr}H^*H=4n$ by the four $R_\mu^*R_\mu$. Signed seam factors cancel on backtracks. The three-hop argument is why periods three are excluded. These are exact all-configuration invariants, independent of plaquette action.

Interpolate $G_\theta=(1-\theta)D(+\delta)^*D(+\delta)+\theta D(-\delta)^*D(-\delta)=G_+-4\delta\theta K$. Ordered increasing eigenvalues are $\lambda_j(\theta)$. For $\theta<1$ they are positive. At regular points choose a spectral projector $P_\theta$ onto the largest $n-4$ eigenvalues, handling ties by diagonalizing the perturbation in the degenerate eigenspace. The eigenvalue sum of logs is locally absolutely continuous and
$$
 -\frac{d}{d\theta}\sum_{j=5}^{n}\log\lambda_j(\theta)
 =4\delta \operatorname{Tr}(P_\theta K G_\theta^{-1})
 \ \ge\
 4\delta\,\frac{(4n-32)^2}
 {n[4(4+\delta)^2+4(4+\delta)+16]}.
$$
For this inequality $\operatorname{Tr}(P_\theta K)\ge4n-32$ since the removed subspace has rank four. By weighted Cauchy–Schwarz in a Gram eigenbasis, the inverse-weight trace is at least $(\operatorname{Tr}P_\theta K)^2/\operatorname{Tr}(P_\theta K G_\theta)$. The latter denominator is at most $\operatorname{Tr}(K G_\theta)$ because all summands in that eigenbasis are nonnegative. The uniform bound follows by affine interpolation of the exact trace moments at the two endpoint masses.

Since the high Pfaffian ratio is the **fourth root** of the Gram eigenvalue product ratio, integration, followed by continuity at $\theta=1$, proves
$$
 R_>(U)\le e^{-\delta L_{N,\delta}},\qquad
 L_{N,\delta}:=\frac{(4n-32)^2}{n[4(4+\delta)^2+4(4+\delta)+16]} .
$$
The estimate includes fields with a singular negative-mass endpoint, and in particular the negative sector. It uses neither a sign replacement nor an unweighted spectral probability. At small $\delta$ and large $V$, $L_{N,\delta}/V\to2$.

## Remaining volume loss on the original contour

For any measurable event $E$ including an optional sign and low-spectrum cut,
$$
 \frac{\int wP_+R_>\mathbf1_E\,dU}{Z_-}
 \le \exp\!\left[12V\operatorname{artanh}\delta-\delta L_{N,\delta}\right]\mu_+(E).
$$
This combines the high-product bound with the verified physical finite transfer mass comparison. It reduces the leading pressure coefficient from $12V\delta$ to roughly $10V\delta$, not to order one. Thus at a hypothetical $\delta\asymp1/\log N$ the residual upper factor is still extensive. To improve this with local Wilson action, a sufficient exact target is the **conditional Laplace transform** of the actual accumulated guard
$$
 X_>(U)=\int_0^1\operatorname{Tr}(P_\theta K G_\theta^{-1})\,d\theta,
 \qquad
 W_N(u)=\frac{Z_+}{Z_-}\,
   \mathbb E_{\mu_+}\!\left[\mathbf1_{E_-\cap\{s\le u\}}
      e^{-\delta X_>}\right],
$$
with $e^{-\infty}=0$ if applicable. The equality holds by the same eigenvalue-flow identity at regular points and continuity. A Wilson curvature or action expectation alone does not bound this conditional Laplace transform when the event and small spectrum are correlated. No cutoff-usable cancellation or source closure follows.

Run: python3 -I -B c14_high_product_short_walk_fixture.py. This checks the exact closed-walk geometry of the physical lattice rather than a surrogate ensemble; it does not sample a physical configuration.
