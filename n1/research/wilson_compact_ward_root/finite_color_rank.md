# Three color modes at the period-36 Wilson threshold

Derived and signed by OpenAI Codex, 3 December 2026, for Li Botao's Wilson–Majorana construction.

On a periodic $36$-site torus in each of three or four directions, let $W$ be the covariant Wilson Laplacian on the three adjoint color components. Each bond contributes half the squared covariant difference. Include the original fermion seam sign in its unitary transport. At mass $m=-a$, $a=1/2592$, the spectral projection of $W$ below $2a$ has color rank at most three on every link field. The three-dimensional bound is attained on identity spatial links.

## The Gram matrix of four putative eigenvectors

Write $n$ for the number of sites. If four orthonormal eigenvectors have eigenvalues below $2a$, form the $3$-by-$4$ matrix $F(x)$ from their values at site $x$. Its ordinary Gram matrix $G(x)=F(x)^\dagger F(x)$ obeys
$$
 \operatorname{rank}G(x)\le3,\qquad
 \sum_{\substack{x\\\mathrm{sites}}} G(x)=I_4,\qquad
 \operatorname{tr}(G(x)^2)\ge\tfrac13(\operatorname{tr}G(x))^2 .
$$
Write $\|\cdot\|_{\rm HS}^2=\operatorname{tr}(\cdot^\dagger\cdot)$. Cauchy–Schwarz on the sites gives
$$
 n\sum_{\substack{x\\\mathrm{sites}}}\|G(x)-I_4/n\|_{\rm HS}^2
 =n\sum_{\substack{x\\\mathrm{sites}}}\operatorname{tr}(G(x)^2)-4
 \ge \frac{16}{3}-4=\frac43.                                      \tag{1}
$$

The spectral theorem bounds $F(x)F(x)^\dagger$ by the diagonal site block of $e^{648a}e^{-324W}$. In the expansion into lattice paths, the norm of a transported color vector along each path is preserved, including across the antiperiodic seam. The block norm is consequently bounded by the scalar periodic heat diagonal times $e^{648a}$. By translation invariance that diagonal equals its full scalar heat trace divided by $n$. In one direction the trace is below $21/20$ by the [period-36 heat estimate](boxed_lift_event_bound.md). It factors over directions. With $c=(4/3)(21/20)^4=64827/40000$ and $e^{648a}=e^{1/4}<4/3$, both dimensions obey
$$
 \|F(x)\|_{\rm op}^2\le c/n .
$$

For a bond with transport $U$ from site $y$ to site $x$, expand
$$
 G(x)-G(y)=F(x)^\dagger(F(x)-UF(y))+
              (F(x)-UF(y))^\dagger UF(y).
$$
Its Hilbert–Schmidt norm is at most $2\sqrt{c/n}\,\|F(x)-UF(y)\|_{\rm HS}$. The four columns have total covariant Wilson energy less than $4(2a)$. The matrix $G$ itself is periodic across every seam. Its mean is $I_4/n$. Applying scalar torus Poincaré to each entry gives, with spectral gap $\gamma=1-\cos(\pi/18)$,
$$
 \gamma n\sum_{\substack{x\\\mathrm{sites}}}\|G(x)-I_4/n\|_{\rm HS}^2
 \le\frac n2\sum_{\substack{\{x,y\}\\\mathrm{bonds}}}\|G(x)-G(y)\|_{\rm HS}^2
 <16c(2a).                                                         \tag{2}
$$
Indeed $\gamma>1/66$ since $\pi/18>157/900$ and $1-\cos x\ge x^2/2-x^4/24$ on $0\le x\le1$, with the last polynomial increasing there and exceeding $1/66$ at $157/900$. Since $12\cdot66c=6417873/5000<1296$, (2) yields a strict upper bound $4/3$ for the left side of (1). This contradiction proves the rank claim.

## Signed partition at this endpoint

In the original temporal direction the [spatial transfer lift](boxed_lift_event_bound.md) has at most three color directions on each slice, two canonical spin copies, and $36$ time steps. In four dimensions the [positive fast Pfaffian reduction](local_fast_pfaffian.md) using the full projection at $2a$ has at most twelve spin-color rows remaining and fast Hermitian floor $a$. Write $Z_m$ for the signed partition, $Z_{\rm abs}$ for its absolute partition and $Z_{\rm clip}(t)$ for the integral of the paired singular values clipped from below at $t$. Then
$$
 1\le Z_{\rm abs}/Z_m\le Z_{\rm clip}(a/\sqrt2)/Z_m
 \le (2593/2591)^{2\cdot36\cdot3}<13/11 .
$$
The last rational comparison is the exact integer inequality $11\,2593^{216}<13\,2591^{216}$. It follows also from
$$
 216\operatorname{atanh}(1/2592)
 \le\frac{1}{12(1-2592^{-2})}
 <\frac{1}{12}+\frac{1}{3\cdot12^3}
 <\operatorname{atanh}(1/12).
$$
Thus the probability of a negative oriented Pfaffian in the original absolute measure equals $(1-Z_m/Z_{\rm abs})/2<1/13$. The estimate concerns the specified finite mass and volume.
