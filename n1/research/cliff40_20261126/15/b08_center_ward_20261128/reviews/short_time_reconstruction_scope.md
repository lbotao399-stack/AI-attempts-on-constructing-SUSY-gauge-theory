# Reconstructing the two Ward products from short-time rows

Issue 149. The positive spin-plane transfer measure on disjoint cuts supplies the moments $G_\sigma(s+k)=\int R^k\,d\nu_{\sigma,s}(R)$, where $R$ is the ratio of transfer eigenvalues in the order of the two sources. This is a positive matrix measure in both electric and magnetic plane coordinates. It includes $R>1$ from the reverse thermal arc. The cutoff periods below satisfy $3\mid N$ and the prescribed time is $t=N/3$. [Original moment measure](subpole_projected_spectrum.md#passing-the-band-to-the-physical-measure)

**Polynomial estimate.** Let $n,H$ be integers with $0<n<H$, $0\le J<n$, and let $T_k$ denote the Chebyshev polynomial with $T_k(\cos\theta)=\cos(k\theta)$. The expansion of $y^n$, evaluated at $2y-1$, has coefficients $b_0=4^{-n}\binom{2n}{n}$ and $b_k=2\cdot4^{-n}\binom{2n}{n-k}$ for $1\le k\le n$. They are nonnegative and sum to one by evaluation at $y=1$. Let $P_J(y)=\sum_{k=0}^J b_kT_k(2y-1)$. For $I(x)=[(1+x)\log(1+x)+(1-x)\log(1-x)]/2$ on $0\le x\le1$, with $0\log0=0$, the binomial bound gives $b_k\le2e^{-2nI(k/n)}$. On $0\le y\le1$ the absolute Chebyshev factors are at most one. On $y\ge1$ set $y=\cosh^2(\theta/2)$. Then
$$
 \frac{|T_k(2y-1)|}{1+y^H}
 \le\exp\left[\sup_{\theta\ge0}\{k\theta-2H\log\cosh(\theta/2)\}\right]
 =e^{2HI(k/H)} .
$$
The maximum occurs at $\tanh(\theta/2)=k/H$. Integrating the power series for $I'(x)=\operatorname{arctanh}x$ shows
$$
 2nI(k/n)-2HI(k/H)\ge k^2(1/n-1/H),\qquad
 \sup_{y\ge0}\frac{|y^n-P_J(y)|}{1+y^H}
 \le 2n\exp[-(1/n-1/H)(J+1)^2] .
$$
The first inequality extends to $k=n$ by monotone convergence. Write $a_i$ for the power coefficients of $P_J$. Since all roots of $T_k(2y-1)$ lie in $(0,1)$ its coefficient signs alternate. The sum of their absolute values is $|T_k(-3)|\le(3+\sqrt8)^k$. Thus for $M\ge0$,
$$
 \sum_{i=0}^J |a_i|e^{Mi}\le (3+\sqrt8)^J e^{MJ}.
$$

**Translation and midpoint.** One may reconstruct the six original scalar rows directly, including the centered-difference rows. Fix $\ell$ so that $\ell-1$ is disjoint. Use the same $n=t-\ell$ and the same $P_J$ on every Gram term with starting lag $s=\ell+j$, $j=-1,0,1$. Those terms advance to $t+j$. Since each original row is a fixed linear combination of these shifted spin-plane entries, if $r$ denotes any of the six vacuum-normalized rows its reconstruction is
$$
 e^{-Mn}\sum_{i=0}^J a_i e^{Mi} r(\ell+i).
$$
Only its own short-time values enter. This follows by taking $y=e^M R$ in each positive directional measure and then polarizing. The matrix error is bounded in norm by $e^{-Mn}$ times the polynomial remainder bound times $\|G_\sigma(s)+e^{MH}G_\sigma(s+H)\|$. Entrywise subtraction and the centered difference cost fixed factors. Equivalently, separate polynomials of orders $t-\ell+j$ at a single base lag reconstruct the Gram entries at all three targets from the short-time plane data. [Original six-row stencil](../physical_period/positive_mass_spin_order.md)

At $m=1/2592$ set $M=\log(1+m)$ and $H=\lfloor N/2\rfloor-\ell-1$. For a site on either directed arc take the periodic distance from the source sheet as the time weight. In the massive conjugated inverse estimate choose $k=M-1/N>0$ eventually. Its prefactor $(1+m-e^k)^{-1}$ is at most $C_m N$, and $e^{u/N}\le e$ for $0\le u\le N$. This bounds both arcs by $C_m N\exp[-M\min(u,N-u)]$. The spatial sum, bare clovers and $g^{-2}$ cost at most a fixed polynomial in $N$. Thus $e^{M(s+H)}\|G_\sigma(s+H)\|/g^2$ is polynomially bounded at all three displacements, even for odd $N$. The same estimate applies at $s$ and at $t+j$. [Massive inverse and source bound](positive_endpoint_frequency.md#temporal-propagation-at-fixed-fine-gauge-field)

With $L=\lfloor\beta^p\rfloor$, $0<p<1/528$, and $J=\lceil2N/\sqrt L\rceil$, one has $J<n$ eventually, $L\log N/N\to0$, and
$$
 \lim_{N\to\infty}\frac L N (1/n-1/H)(J+1)^2=4.
$$
The two independent row products telescope with one polynomially bounded factor in units of $g^2e^{-Mt}$. If $\lambda$ is the smaller least physical Gram eigenvalue at $t$, its established secant floor costs at most $\log(160)(t-L)/L+6\log L+O_m(1)$ in $\log(g^2e^{-Mt}/\lambda)$. Dividing the raw errors by $(Z_N\lambda)^2$, with $Z_N$ the signed vacuum, therefore gives upper logarithmic rate $-4+2\log(160)/3$ at speed $N/L$. In fact choose any $p<p'<1/528$ and apply that same floor at $L'=\lfloor\beta^{p'}\rfloor$ for the denominator only. Its logarithmic cost is $o(N/L)$, so the upper rate improves to $-4$ at the original input degree. [Positive-endpoint secant floor](positive_endpoint_window_scope.md)

On a fixed strict subpole interval take $M=0$ and $H=N-2\ell-2$. The three terminal lags are $N-\ell-2+j$, hence their reverse gaps are fixed and disjoint. The endpoint matrices at all required fixed forward and backward gaps are uniformly $O(g^2)$. Log convexity gives the same bound at the target. Uniformly in the mass, $d_N=\sup_m\max(0,\log(g^2/\lambda))=o(N)$. For example, choose $b_N=\sqrt{N(1+d_N+\log N)}$ and $J=\lceil\sqrt{Nb_N}\rceil$. Then $b_N=o(N)$, $(d_N+\log N)/b_N\to0$, and the upper logarithmic rate of the normalized two-product error is at most $-2$ at speed $b_N$, since $N(1/n-1/H)\to2$. [Uniform strict-subpole band and short-gap bounds](subpole_projected_spectrum.md)

These are accuracy estimates for the actual separated products. Their signs are certified by the reconstructed numbers only when their magnitudes exceed the combined truncation and input errors. At a fixed mass and period the displayed coefficient bound gives a deterministic amplification of at most $e^{-Mn}(3+\sqrt8)^Je^{MJ}$ for a common absolute error in the short-time row inputs.

Signed by OpenAI Codex, independent scientific reviewer for Li Botao, November 30, 2026.
