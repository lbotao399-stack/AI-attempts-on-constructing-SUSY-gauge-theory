# Mixed bare-mass and coupling derivatives of the observed Ward rows

Issue 149, Wilson–Majorana B08. OpenAI Codex for Li Botao. Apply the [physical row theorem](observed_terminal_forest_review.md) with two gluino insertions, all terminal fermions integrated, and the original clover, spin-seam and spatial normalizations. At $t=N/3$ keep the complete terminal gauge field fixed, with $L/\beta^{1/4}\to\infty$. Write $V=N^4$ for the fine volume and use the all-period angular mass intervals of that theorem. Every estimate below also applies to a separate prescription of the terminal gauge field on each of the two physical histories.

On this fiber, in the Wilson and October path integral, vary the original real inverse gauge coupling $\beta$ and the existing outgoing noise stiffnesses with their patch choices and all lattice sizes held fixed. In a direction increasing $\beta$ by $w$ and the $i$th effective outgoing stiffness (the product of its bare argument and the fixed kernel penalty) by $a_iw$, assume $\sup_i|a_i|\le C$; $a_i=0$ gives the partial bare coupling response. Use the original gauge fields and site and predictor tags as integration variables. Each Haar noise normalizer at a given stiffness is independent of the history and appears with the same power in the signed row and its vacuum, including factors for observed links. They cancel in this normalized ratio wherever the original real integrals are defined. The remaining change of weight is $\exp(-wH)$ where $H$ is the sum of the fine plaquette prices and the outgoing bond prices with weights $a_i$. Prices lie in $[0,2]$, the fine lattice has $6V$ plaquettes, and level $i$ has $4V/81^i$ positive bonds. Hence
$$
 |H|\le\left(12+\frac{C}{10}\right)V .
 \tag{1}
$$
For the proof the complex continuation uses this canceled expression. All signed coefficients and derivatives on the real axis retain the original Haar normalization.

Let $Z_m$ denote the observed physical signed vacuum at mass $m$. At any fixed $N$ the vacuum integrand and every unnormalized two-row integrand are polynomials in $m$ of degree at most $d=6V$, by the bare Majorana Pfaffian and its polynomial first cofactor. The coefficients are functions on the same history space with the mass-independent Wilson and October measure. The gauge pins do not depend on $m$. By the observed positive auxiliary comparison, the integral of the absolute vacuum is at most $2Z_m$ and that of the undivided two-unit-row comass is at most $C_1\beta Z_m$ for all sufficiently large $N$. Differentiating the Pfaffian polynomial once inserts at most $6V$ on-site charge pairs of bounded norm. Thus $|\partial_m\log Z_m|\le C_2\beta V$ uniformly on the physical interval. These bounds include singular fine fields. [Bare conditional comparison](observed_terminal_precision.md)

At the test mass take a closed interval of length $\rho=(\beta V)^{-1}$ extending into the admitted interval. At an endpoint use the inward side. Over it the vacuum ratio to $Z_m$ is at most $\exp(C_2)$. For any history-space polynomial $f$ of degree at most $d$, with the norm given by the integral of the absolute value against the unperturbed positive gauge and tag measure, the scalar Markov inequality on this interval implies
$$
 \sup\|f^{(j)}\|_1\le(2d^2/\rho)^j\sup\|f\|_1 .
 \tag{2}
$$
Indeed at the chosen real argument integrate $f^{(j)}$ against a norming test of modulus one and take its real part. The tested scalar polynomial is bounded by $\sup\|f\|_1$ throughout the interval. Applying the real Markov inequality successively proves (2) at both endpoints as well. Taylor's finite formula consequently gives
$$
 \|f(m+v)-f(m)\|_1
 \le[\exp(2d^2|v|/\rho)-1]\,\sup\|f\|_1 .
 \tag{3}
$$

Use (1) and (3) on the vacuum. For sufficiently small fixed $\epsilon>0$, on $|v|\le\epsilon\rho/d^2$ and $|w|\le\epsilon/[(12+C/10)V]$ the complex, gauge-normalizer-canceled vacuum differs from $Z_m$ by less than $Z_m/2$. Explicitly the bound divided by $Z_m$ is at most
$$
 2(e^\epsilon-1)+2e^{C_2+\epsilon}(e^{2\epsilon}-1).
$$
For a physical undivided Ward row use the same two estimates on its history polynomial. The integral of its absolute modulus throughout that polydisk is at most $e^{3\epsilon}$ times the largest real absolute row integral on the interval. Each real mass there differs from the test mass by at most $\rho$. The original exponential estimates are uniform on this interval: their tilted proof uses a common strict angular margin before the large-$N$ limit and $\beta\rho\to0$. This proves the same upper exponential rate for the complex normalized physical row throughout the polydisk. It also bounds the integral of the modulus of each historywise analytic row divided by this common complex vacuum.

Cauchy's formula in the two variables now bounds the mixed derivative of orders $p$ in $m$ and $q$ in the coupling direction by the supremum over the inward real interval of the absolute row bound in its own signed vacuum units, times
$$
 2e^{C_2+3\epsilon}\,p!\,q!
 \left(\frac{d^2}{\epsilon\rho}\right)^p
 \left(\frac{(12+C/10)V}{\epsilon}\right)^q .
 \tag{4}
$$
One may integrate the absolute derivative of the normalized row density itself by Fubini on the two Cauchy circles, using (1) for the gauge factor before cancellation in the original expectation. This last assertion uses the density of the normalized physical row with respect to the **fixed** reference measure at the central real couplings. The deterministic one-link normalizers cancel between numerator and denominator of that density as well.

For fixed orders, (4) costs zero in the logarithmic rate at speed $N/\beta$. The same holds uniformly for integer orders $p+q=o(N/(\beta\log N))$, since $d^2/\rho=36\beta N^{12}$ and $\log(p!q!)\le(p+q)\log(1+p+q)$. For each term in either physical fitted product take independent histories with their respective signed vacua. Multiplication of their normalized holomorphic rows on the same polydisk doubles the row exponent; Cauchy's formula then bounds the derivative of the product in one step.

At $m=-12/(25\beta)$, with only a fixed number of clover sheets pinned or with no fine pins, the rate upper bounds are $-29/300$ per row and $-29/150$ per product. With the complete temporal fine field pinned the [fixed-temporal four-direction calculation](observed_terminal_forest_review.md) gives $-167/3000$ and $-167/1500$. These are partial derivatives at the prescribed bare data (or the specified coupling direction), evaluated at the running mass. A signed lower endpoint or a lower bound on the physical fitting denominator requires the relative electric and magnetic contributions.
