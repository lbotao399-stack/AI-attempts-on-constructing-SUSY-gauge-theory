# A free estimate and a flat obstruction

This page gives two analytic checks on [the column hypothesis](columns.md). The scalar Fourier calculation here is separate from the Lean proof. [The numerical program](check_overlap.py) exercises both the spectrum and the actual Wilson construction.

## Identity connection with the four literal AP seams

Use $n$ sites per side, the U01 Wilson mass shift $-1$ and $q_\mu=2\pi(j_\mu+1/2)/n$. Put $s_\mu=\sin^2(q_\mu/2)$, $w=-1+2\sum_\mu s_\mu$ and $d^2=w^2+\sum_\mu\sin^2 q_\mu$. The Wilson symbol is $w+i\sum_\mu\gamma_\mu\sin q_\mu$. Hermiticity and the Euclidean Clifford relations give the normal eigenvalue $\lambda=(1+w/d)/2$ of the massless overlap. It is scalar on the twelve spin and color components. The charge factor is unitary. The AP plane waves have pointwise squared magnitude $n^{-4}$.

Now $d^2=1+8\sum_{\mu<\nu}s_\mu s_\nu\ge1$. For $w<0$ we have $\lambda\ge(1+w)/2=\sum_\mu s_\mu$. For $w\ge0$, $\lambda\ge1/2\ge\sum_\mu s_\mu/8$. Thus uniformly $\lambda\ge\sum_\mu s_\mu/8$. The positive-mass normal eigenvalue $\lambda+m^2(1-\lambda)$ is at least as large.

Use the arithmetic-geometric mean on the four numbers $t^2+s_\mu/2$. For every input column the squared two-filter output is bounded by

$$\begin{aligned}
 L_t(j)&\leq n^{-4}\sum_{q}
  \prod_\mu\frac{t^2}{t^2+\sin^2(q_\mu/2)/2}\\
 &=\left(\frac1n\sum_{\ell=0}^{n-1}
     \frac{t^2}{t^2+\sin^2(\pi(\ell+1/2)/n)/2}\right)^4.
\end{aligned}$$

Set $b=\sqrt{t^2+1/2}$ and $z=(b-t)/(b+t)\in(0,1)$. The one-dimensional summand equals
$(t/b)(1+2\sum_{k\ge1}z^k\cos(kq))$ by the geometric series. The AP average of the cosine vanishes except at $k=hn$, where it is $(-1)^h$. Hence the bracket is $(t/b)(1-z^n)/(1+z^n)\le\sqrt2\,t$.

This proves $L_t(j)\le4t^4$ with no dependence on the side, spacing or mass. At $t=ay^r$ it gives $4a^4y$ for $0<y\le1$ and integer $r\ge1$. The identity field alone does not imply the gauge average.

## The same plaquettes and eight exact zero modes

On every link in every direction take the same SU(2) diagonal matrix with eigenvalues $\exp(\pm i\pi/(2n))$. All plaquettes are one. On the two charged adjoint lines the shifts gain phases $\exp(\pm i\pi/n)$, so each line has exactly one AP four-momentum at which the shifted momentum vanishes modulo $2\pi$. The neutral line retains the AP shift. The above Fourier calculation shows that $\lambda=0$ exactly at vanishing shifted momentum. There are eight zero directions, including spin. This background has positive gauge density.

At $m=0$ the filter equals one on the kernel, so $\sum_j L_t(j)\ge8$ for every $t>0$. A bound $L_{ay^r}(j)\le C_*a^4y$ at every $j$ and every positive $y\le1$ is impossible at fixed $n,a$. For any fixed finite proposed constant choose $y$ small enough for strict failure. Continuity at that positive $t$ gives a neighborhood with failure, so deletion of a Haar-null set of backgrounds does not repair the pointwise claim. The weighted average is different. The eight zero modes contribute $t^4$ to $\rho_t$ here.

The omitted vacuum cannot be canceled at that field. Choose the rows of $F$ to be the conjugate transposes of an orthonormal kernel basis. In the corresponding unitary congruence the kernel directions decouple, giving
$|W(A,F)|^2=\prod_{\sigma_i>0}\sigma_i>0$. For $0<t\le\min_{\sigma_i>0}\sigma_i$ the clipped estimate is an equality. This is also why retaining only the vacuum factor would lose a physical numerator. It establishes an obstruction to a **pointwise route**, with no conclusion against the integrated profile.
