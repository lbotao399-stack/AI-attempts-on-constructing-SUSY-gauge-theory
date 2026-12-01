# Signed susceptibility on an expanding real clover-source ball

Issues 85 and 149, Wilson–Majorana, input `8005d7a`. Li Botao and OpenAI Codex. Use the centered outgoing clovers, original source units and stiffness-weighted norm of the [zero-source estimate](centered_clover_source_bounds.md). At real source $J$ write $W=\|J\|^2$ and $C=768$. For normalized negative fine variation $\varepsilon$, if
$$
 230400 C^2\varepsilon e^{8CW}\le1,
$$
the signed generating function $Z(J)$ is positive and its logarithmic Hessian is at least $e^{-6CW}/(14400C)$ in every real unit direction. At $m=-12/(25\beta)$ the [fine signed comparison](inhomogeneous_angular_frame_tails.md) gives $\varepsilon\le C_0e^{-c_0\beta^2}$. This proves strict convexity on each radius-$c\beta$ ball with fixed $8Cc^2<c_0$ on all sufficiently large admissible periods, independently of the number and stiffnesses of the outgoing steps.

Let $X$ be the source exponent at $J$ and $Y$ its derivative in one real unit direction. Under either normalized fine-sign law, the conditional noise bound gives $\mathbb E e^{sX}\le e^{Cs^2W}$, $\mathbb E e^{sY}\le e^{Cs^2}$ and both means vanish. Use two independent copies with any sign choices, writing primes for the second. Chernoff's inequality gives $\Pr(|Y-Y'|>u)\le2e^{-u^2/(8C)}$. Integration gives $\mathbb E(Y-Y')^4\le256C^2$. Cauchy–Schwarz consequently yields
$$
 \mathbb E[(Y-Y')^2e^{\pm(X+X')}]\le16Ce^{4CW}.
$$
With both copies positive, $\mathbb E(Y-Y')^2\ge2/30$ by the original positive-part lower bound. Apply Cauchy–Schwarz to the factors $|Y-Y'|e^{\pm(X+X')/2}$. The positive-positive expectation with the plus exponential is at least $(2/30)^2 e^{-4CW}/(16C)$.

In units of the original signed vacuum, $Z^2D^2\log Z$ is one half the signed double integral of $(Y-Y')^2e^{X+X'}$. Jensen yields $Z\ge1+\varepsilon-\varepsilon e^{CW}>0$ on the stated ball. The positive-positive contribution is at least $(1+\varepsilon)^2e^{-4CW}/(7200C)$. Both mixed terms together cost at most $16C\varepsilon(1+\varepsilon)e^{4CW}$, and the negative-negative term is nonnegative. The hypothesis retains at least one half of the positive lower bound. Divide by $Z^2\le(1+\varepsilon)^2e^{2CW}$. At $\varepsilon=0$ the terms involving the negative component are absent.

The gradient of $\log Z$ is injective on the ball, by integration of its strictly positive Hessian along each line segment. For every permitted radius $R$, its image contains every real mean of dual norm strictly below
$$
 \frac1{14400 C}\int_0^R e^{-6Cs^2}\,ds .
$$
Indeed the outward derivative on the sphere is at least this number, since the gradient vanishes at zero. Subtract the desired mean as a linear functional and minimize on the closed ball. Every boundary minimizer would decrease along the inward radius. The unique interior minimizer supplies the mean. [Independent AI review](tilted_clover_susceptibility_review.md)
