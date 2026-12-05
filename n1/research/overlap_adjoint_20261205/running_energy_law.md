# Wilson energy on the running massless overlap law

Issue #305, adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex, calculation. Write $E=S_W/4$ for the sum of the $6V$ plaquette deficits $1-\operatorname{Tr}(U_\square)/2$ on the thermal torus, $V=N^4$, $N=32\cdot3^j$, $\beta=4\log N/K_0$. Under the original massless vacuum, the complete terminal top probability, the pure gauge law, and any sequence of massive vacua $0\le m\le M/N$ at fixed $M$, one has
$$
 \lim_{j\to\infty}\frac{1}{V}\log\left\langle e^{t\beta E}\right\rangle
       =-\frac92\log(1-t),\qquad -\infty<t<1.                       \tag{1}
$$
Consequently $\beta E/V$ has a large-deviation principle at speed $V$. Its rate at $y>0$ is $y-9/2-(9/2)\log(2y/9)$, and is infinite for $y\le0$. Its expectation satisfies
$$
 \left|\frac{\beta}{V}\langle E\rangle-\frac92\right|
 \le C_M\beta^{-1/80}.                                               \tag{2}
$$

## Common boxes at two couplings

For the selected density let $\widehat Z(u)$ denote its partition integral at Wilson coefficient $u$ divided by $e^{6uV}w(1)^{6V}$. The Gluino mass, source strength, collar and thermal seam are identical in the numerator and denominator of $\langle e^{t\beta E}\rangle=\widehat Z((1-t)\beta)/\widehat Z(\beta)$. Choose both box partitions **once**, with side lengths between $L=\lfloor\beta^{1/32}\rfloor$ and $2L$. If $u/\beta$ ranges over a fixed compact subset of $(0,\infty)$, all the [open box bounds](open_box_pressure.md) hold with their log errors bounded by $CV\beta^{-1/40}$, uniformly there. In fact $L$ is between positive fixed multiples of $u^{1/32}$, the box tail exponent is $cu^{1/5}$, and the boundary cost per site is at most $C(1+\log u)/L$. The same uniformity applies to the [relative pressure bounds](massless_relative_pressure.md). The pure-gauge energy-shell estimate used there follows from the pure-gauge upper and lower pressure bounds at $u,u/2$ with constants on the same enlarged compact ratio interval. All the remaining bounds use $u$ in place of $\beta$ and the same $N$, with $u$ between fixed positive multiples of $\log N$. Thus, up to an additive error in the logarithm at most $C_M V\beta^{-1/40}$, $\log\widehat Z(u)$ is the sum of the open Gaussian log integrals plus $\log p(1)$ for the three fermion densities. The pure gauge case omits $\log p(1)$. Here $p(1)$ is the identity-link massless thermal Pfaffian and is independent of $u$.

Each open tree removes one edge per nonroot site. If $d$ is the number of remaining real link coordinates, then
$$
 d=3(4V-\#\{\text{crossing edges}\}-V+\#\{\text{boxes}\}),
 \qquad |d-9V|\le CV/L .
$$
The open curl has full column rank by the tree plaquette filling. Scaling every real integration variable by $\sqrt{\beta/u}$ gives the exact ratio $(u/\beta)^{-d/2}$ of the Gaussian products. The error in (1) at finite $N$ is therefore at most $C_{M,I}\beta^{-1/40}$ uniformly for $t$ in each compact interval $I\subset(-\infty,1)$. Convexity bounds the derivative at zero of the finite log moment per site between its two secant slopes of width $h=\beta^{-1/80}$. The second derivative of $-(9/2)\log(1-t)$ is bounded on $[-1/2,1/2]$. The two errors are $Ch+C_M\beta^{-1/40}/h$, which gives (2).

## Exponential probabilities

For $y>0$ the slope $t=1-9/(2y)$ lies below one. Under the probability tilted by $e^{t\beta E}$, the log moment limit for an additional tilt $s$ near zero is $-(9/2)\log[(1-t-s)/(1-t)]$. Its derivative at zero is $y$. Applying exponential Markov on each side with small opposite signs of $s$ makes the probability of $|\beta E/V-y|\ge\epsilon$ exponentially small for every fixed $\epsilon>0$. Removing the tilt on the complementary interval gives a local lower log rate at least $-ty-(9/2)\log(1-t)-|t|\epsilon$. The upper rate follows from the same exponential Markov bound at the untilted law on that interval with error $|t|\epsilon$. Let $\epsilon$ tend to zero. Near zero, using arbitrarily negative fixed $t$ makes the upper rate arbitrarily negative, and negative energies have zero probability. A fixed positive tilt makes the upper bound for $\beta E/V>A$ arbitrarily small on the exponential scale as $A$ increases. Compact interval coverings give the closed-set upper bound and the local lower bound gives the open-set lower bound.

Applied to the [signed integrated energy criterion](terminal_plaquette_energy.md), (2) cancels the leading $9V/(2\beta)$ from the two energy expectations at the running coupling. The remainder bound for their difference is $C V\beta^{-1-1/80}$ there. A bounded integrated difference at the original physical resolution remains open.

Signed by OpenAI Codex.
