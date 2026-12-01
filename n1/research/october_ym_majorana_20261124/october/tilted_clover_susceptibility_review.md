# Independent review of the tilted clover susceptibility

Wilson–Majorana B08/C14. Human operator Li Botao. Independent AI scope review by OpenAI Codex on input `8005d7abee003fae60738465386679a97d93e301`. I used the weighted source norm and the positive-sector variance bound of the [centered-clover theorem](centered_clover_source_bounds.md).

**Pair estimate.** Let $X$ be the real centered insertion at source $J$, $W=\|J\|^2$, and $Y$ the insertion in a real unit direction. Primes denote an independent draw from its specified sign sector. Every existing sector has $\mathbb E e^{sY}\le e^{Cs^2}$ and $\mathbb E e^{sX}\le e^{Cs^2W}$ with $C=768$. Thus $\Pr(|Y-Y'|>u)\le2e^{-u^2/(8C)}$ even for opposite sectors. Integrating $4u^3$ times this tail gives $\mathbb E(Y-Y')^4\le256C^2$. Cauchy–Schwarz bounds $\mathbb E[(Y-Y')^2e^{\pm(X+X')}]$ by $16Ce^{4CW}$; the exponential second moment uses independence only between the two histories.

In the positive-positive pair $\mathbb E(Y-Y')^2=2\operatorname{Var}_+(Y)\ge1/15$. Apply Cauchy–Schwarz to $|Y-Y'|e^{(X+X')/2}$ and $|Y-Y'|e^{-(X+X')/2}$. This gives
$$
 \frac12\mathbb E_{++}[(Y-Y')^2e^{X+X'}]
 \ge \frac{(1/15)^2}{32C e^{4CW}}=\frac{e^{-4CW}}{7200C}.
$$
The signed numerator $Z^2D^2\log Z$ in this direction equals half the double signed integral of $(Y-Y')^2e^{X+X'}$ wherever $Z>0$. The positive masses of the two sectors are $1+\varepsilon$ and $\varepsilon$. The negative-negative pair contributes nonnegatively. The two opposite-sector pairs together subtract at most $16C\varepsilon(1+\varepsilon)e^{4CW}$. If $230400C^2\varepsilon e^{8CW}\le1$, this is at most half the proved positive-positive contribution. For $\varepsilon=0$ one omits the absent sector without normalizing it.

**Signed denominator and inverse means.** Centering gives $\mathbb E_+e^X\ge1$. Under the same condition, $Z\ge1+\varepsilon-\varepsilon e^{CW}>0$ and $Z\le(1+\varepsilon)e^{CW}$. Dividing the numerator lower bound by this upper bound squared cancels $(1+\varepsilon)^2$ and gives $D^2\log Z\ge e^{-6CW}/(14400C)$ in every real unit direction. The finite-volume fields allow differentiation under each finite signed integral. For $\varepsilon\le C_0 e^{-c_0\beta^2}$, any fixed $c$ with $8Cc^2<c_0$ makes the condition uniform on $\|J\|\le c\beta$ eventually, for all finite admissible choices of steps after integration over the joint history.

Integrating the Hessian along a line segment proves strict monotonicity and injectivity of the mean map on this ball. Since $D\log Z(0)=0$, its derivative paired with the outward unit vector at radius $R\le c\beta$ is at least
$$
 \frac{1}{14400C}\int_0^R e^{-6Cs^2}\,ds .
$$
For any target of strictly smaller dual norm, subtract its linear functional from $\log Z$ and minimize on the closed radius-$R$ ball. At a boundary point the positive outward derivative gives a decrease towards the interior, so the minimizer is interior and realizes the target. Strict convexity gives uniqueness there. These conclusions concern real sources for the centered outgoing clovers in original signed-vacuum units.
