# Volume dependence of the independent temporal-plaquette sampler

Issue 149, Wilson–Majorana B08.3. Human operator Li Botao. Calculation by OpenAI Codex at input `0c20079c30889bc885ecaeba71b2394334a5f2c0`. For each physical endpoint, either complete Ward kernel and either sign, let $X_\pm$ be the one-pair observation of the [temporal proposal](absolute_weight.md). Write $V=N^4$, where the period $N$ is divisible by three, and $\beta=4\log N$. There are fixed $0<c<C$ such that at all sufficiently large admitted periods
$$
 e^{cV}\le \frac{\operatorname{Var}(X_\pm)}{(\mathbb E X_\pm)^2}\le e^{CV}.
$$
The same bounds hold for the variance of $X_+-X_-$ divided by $(\mathbb E|X_+-X_-|)^2$. All expectations in these statements are under the two independent proposal histories.

**Spatial plaquette law.** In the first history fix the temporal links. Transport the spatial links to temporal gauge on the open time interval through slice $N-1$. Each spatial link now evolves by independent left multiplication with a conjugate of the sampled temporal plaquette. The plaquette law is central, hence each increment retains its original law even conditional on the fixed temporal links. After $k$ steps the four bonds of a spatial square have independent increments, each with the $k$-fold convolution of this law. Holding the previous spatial slice fixed, inversion preserves this central law. Moving fixed link factors past the increments conjugates them, preserving independence and law. Equivalently the law of the product of independent links is their convolution, and central convolution factors commute with all point masses. The new spatial plaquette law is therefore a translate of the $4k$-fold convolution. Squares with disjoint bonds are conditionally independent.

**Uniform small-ball bound.** For any fixed $H>0$ there exists a fixed integer $k$ such that at large $\beta$, every translate of this $4k$-fold law gives the set $1-w_p\le H/\beta$ probability at most $1/16$. In the unit-quaternion geodesic distance this set is a ball of radius at most $\pi\sqrt{H/(2\beta)}$, since $1-\cos\theta\ge2\theta^2/\pi^2$ on $[0,\pi]$. If two independent draws lie in any translate of this ball, their relative product lies within twice that radius of the identity. The latter product has the central $8k$-fold law.

For one increment the gamma rejection construction gives $\beta(1-w_p)$ converging in law to a rate-one gamma variable of shape $3/2$, because its acceptance probability tends to one. Its uniform independent quaternion axis and $\theta/\sqrt{2(1-\cos\theta)}\to1$ show that $\sqrt\beta$ times its logarithm converges to a standard three-dimensional normal. For the fixed $8k$ independent factors the differential of group multiplication at their identities adds the logarithms. The quadratic Taylor remainder multiplied by $\sqrt\beta$ tends to zero in probability, by tightness of the rescaled factors. The rescaled logarithm of their product thus converges to the normal with covariance $8k$ times the identity. Its probability inside radius $\pi\sqrt{2H}$ is at most
$$
 \frac{4\pi}{3}(\pi\sqrt{2H})^3(16\pi k)^{-3/2}.
$$
Choose $k$ so this is strictly below $1/256$. The Gaussian sphere boundary has zero mass. Taking the square root of the two-draw probability bound proves the uniform assertion.

**Rare action range.** Write $S$ for the sum of $1-w_p$ over the plaquettes of both histories. Choose the action-window constant $C_0$ from the [sign-part tilt estimate](reviews/absolute_weight.md), so each sign part gives $S\le C_0V/\beta$ probability at least $1-e^{-V}$. In the first history take spatial $12$-squares based on even first and second coordinates $0,2,\ldots,2\lfloor N/2\rfloor-2$, at every third coordinate. At each time there are $N\lfloor N/2\rfloor^2\ge N^3/9$ disjoint squares. On times $k,\ldots,N-1$ they give at least $V/18$ observations for $N\ge 2k$. Set $H=72C_0$. On the indicated action event at most $V/72$ observations have $1-w_p>H/\beta$. Some time residue modulo $k$ therefore has at least half its selected squares inside the small ball.

For $N\ge4k$ each residue contains at least $L\ge V/(18k)$ squares, where $L$ is the count in that residue. For any prescribed subset, condition layer by layer on the preceding slice in the same residue, starting $k$ steps before its first examined slice. Conditional independence within each layer and the uniform bound give probability at most $(1/16)^j$ that all $j$ prescribed squares are in the ball. Summing over subsets of size at least $L/2$ costs at most $2^L(1/16)^{L/2}=2^{-L}$. The independent proposal thus satisfies
$$
 \Pr(S\le C_0V/\beta)\le k\,2^{-V/(18k)}.
$$

**Second moment.** On this event the proposal expectation of $X_\pm$ times its indicator is at least $(1-e^{-V})\mathbb E X_\pm$, by exact reweighting. Cauchy–Schwarz gives
$$
 \frac{\mathbb E X_\pm^2}{(\mathbb E X_\pm)^2}
 \ge (1-e^{-V})^2\,2^{V/(18k)}/k .
$$
Subtract one for the relative variance. The normalized absolute kernel is a mixture of the two sign laws and obeys the same event bound. Its square equals the signed kernel's square, and the absolute signed mean is at most the absolute first moment. This proves the signed lower bound in the stated units. The matching exponential upper bounds follow from the [one-pair bounds](reviews/absolute_weight.md). Independence divides each variance by the sample count when estimating by the arithmetic mean. The cost bounds concern this proposal and estimator. The original endpoint signs remain open.

[Distinct AI review and a chord-distance proof](reviews/proposal_cost.md)
