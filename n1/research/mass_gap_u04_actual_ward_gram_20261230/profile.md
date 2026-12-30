# From the effective count to the physical expectation

Use the matrices and notation of [the comparison estimate](filter.md). For $p\geq1$ and $t>0$ set

$$b_i(t)=\sigma_i^{2p}+t^{2p},\quad
 q_i(t)=\frac{t^{2p}}{b_i(t)},\quad h_t=\sum_i q_i(t),\quad
 M_t=\int g_\beta(U)\,\rho_t(U)h_t(U)\,dU.$$

The [trace identity](WardGramRank.lean) expresses $h_t$ as the real trace of $t^{2p}((A^*A)^p+t^{2p}I)^{-1}$. It lies in $[0,N]$. The [weighted integrand](WardGramMoment.lean) is continuous and integrable on the original configuration space at every positive $t$. The comparison $Z_t=\int g_\beta\rho_t$ is [strictly positive](WardGramPositive.lean) there. Its value at $t=0$ agrees with the real vacuum integral by [the Pfaffian sign on the admitted support](WardGramEndpoint.lean) and [the original measure identity](WardGramOriginal.lean).

## Exact first-moment cost

Fix $a>0$ and an integer $r>0$. Assume [`PowerProfile`](WardGramProfile.lean)

$$M_{a u^r}\leq D\,u\,Z_{a u^r}\qquad (0<u\leq1). \tag{1}$$

Then [`sharp_cost`](WardGramSharp.lean) gives

$$Z_a\leq e^{rD/2} Z_0. \tag{2}$$

In particular $Z_0>0$. This argument controls the ratio even when some individual backgrounds have a zero vacuum. The exponent matches integration of the formal log derivative $d\log Z_t/d\log t=M_t/(2 Z_t)$. The proof does not differentiate at a singular endpoint.

Take $0\le x<y$. The ratio $b_i(x^2)/b_i(y^2)$ equals $1-(1-(x/y)^{4p})q_i(y^2)$. Convexity of the integer power $4p$ gives

$$\left(1-(1-x/y)q_i(y^2)\right)^{4p}
 \leq 1-(1-(x/y)^{4p})q_i(y^2).$$

Multiply, take the nonnegative root and bound the loss of a product of factors in $[0,1]$ by the sum of their losses. [These inequalities](WardGramConvex.lean) keep the root inside the estimate. Thus [the integrated increment](WardGramRadius.lean) is

$$Z_{y^2}-Z_{x^2}\leq(1-x/y)M_{y^2},$$

including $x=0$. Apply this at radii $\sqrt a\,x^r,\sqrt a\,y^r$. By (1) at $u=y^2$ and $1-z^r\le r(1-z)$ the function $F(y)=Z_{a y^{2r}}$ satisfies

$$F(y)-F(x)\leq rD(y-x)y F(y)\qquad(0\leq x<y\leq1).$$

For $b>rD$, choose $J$ large enough that $rD(1+b/J)\le b$. On the mesh $y=j/J$ one step costs at most $\exp(by/J)$ by [the elementary step](WardGramGronwall.lean). The product costs $\exp(b(1+1/J)/2)$ by [the finite sum](WardGramRadial.lean). [Taking the infimum](WardGramMeshLimit.lean) gives (2). No continuity assumption on this abstract $F$ is needed.

## Quantifiers

With $V$ cells choose $D=CV$ before choosing an insertion word. [Cancellation](WardGramNormalize.lean) uses the same $Z_0$ for all words and the original denominator on the left. [`many_rows`](WardGramCells.lean) now applies simultaneously to the continuous arrays at this regulator with $k\le k_0V$ and each physical row length bounded by $L\ge1$ on the live support. Uniform control in a cutoff family requires the same $r,p,C,k_0,L$ at all applicable regulators. The theorem cannot supply these constants by finite-dimensional compactness.

For a route with no eigenvectors and a physical one-slot test, see [the resolvent calculation](columns.md).
