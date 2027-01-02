# A negative Fourier coefficient at every even period

[Finite reflection test and the notation for the flat Pfaffian](reflection-test.md#which-pfaffian-enters)

For every even gluino period $N\ge4$, the normalized holonomy
dependence $K$ in the finite reflection test has infinitely many
negative Fourier coefficients. We only need one. The position and
size of a negative coefficient may depend on $N$.

## Two rays in the holonomy plane

For fixed spatial momentum keep
$d=3-\sum_{\substack{i=0,1,2\\\text{spatial axes}}}\cos p_i>0$
and $s=\sum_{\substack{i=0,1,2\\\text{spatial axes}}}\sin^2 p_i>0$.
For $t\ne0$ write $c(t)=(t+t^{-1})/2$. The time product uses all
roots of $t^N=-z$. Its factors are

$$
 \frac12\left(1+\frac{d-c(t)}
 {\sqrt{1+d^2+s-2d c(t)}}\right).
$$

At $|z|=1$ the square roots are strictly positive. On an annulus
about that circle all radicands have positive real part. The roots
$t$ may permute around the annulus, but their full product of factors
does not depend on the order. This defines $P(z)$ there. Substitution
$t\mapsto t^{-1}$ gives $P(z)=P(z^{-1})$. In particular the holomorphic
extension of $K$ is $P(z)^2/P(1)^2$.

On the **positive real ray**, none of the $N$ roots $t$ is real,
since $N$ is even. Off the unit circle,
$\operatorname{Im}c(t)=(1-|t|^{-2})\operatorname{Im}t/2\ne0$.
Thus $K$ continues regularly along this entire ray.

On the **negative real ray**, there are genuine singularities.
For each spatial momentum the radicand vanishes when

$$
 c(t)=\frac{1+d^2+s}{2d}>1.
$$

Take $c_*$ to be the largest of these finitely many numbers.
At $p_i=\pi-\pi/N$ on all three spatial axes,
$d=3+3\cos(\pi/N)>5$, so $c_*>d/2>2$.
Put $t_*=c_*+\sqrt{c_*^2-1}$ and $z_*=-t_*^N$.

Continue the product from the annulus along a path to $z_*$ avoiding
zero and all the finitely many radicand zeros until the endpoint.
There is no choice of signs that makes the product bounded there.
Indeed, among the $N$ roots at the endpoint only $t_*$ has $c(t)>1$.
At each vanishing radicand its numerator $d-c_*$ is nonzero, since
$d=c_*$ would imply $c_*^2=1+s\le4$. The zero of the radicand is
simple, by $c'(t_*)=(1-t_*^{-2})/2>0$ and
$\frac{d}{dt}(-t^N)|_{t=t_*}\ne0$.

No other factor vanishes to cancel this divergence. A zero would
require $(d-c)^2=1+d^2+s-2dc$, or $c^2=1+s\le4$.
The two real values of $c$ at $z_*$ are $\pm c_*$, and all others
are nonreal. Hence the continuation of $K$ is unbounded there.

## Why nonnegative coefficients are impossible

Let $a_j$ be the Laurent coefficients of $K$ on the annulus. They
are real and satisfy $a_j=a_{-j}$ by the real even boundary values.
Write $f(z)=\sum_{\substack{j\ge0\\\text{Laurent modes}}}a_jz^j$.
Then

$$
 K(z)=f(z)+f(1/z)-a_0 .
$$

The radius $R$ of $f$ exceeds one. It is finite, since an entire $f$
would give a single holomorphic continuation on the punctured plane,
contradicting the divergence at $z_*$. Despite this finite radius,
$f$ continues through $R$ on the positive ray by
$f(z)=K(z)-f(1/z)+a_0$.

Suppose only finitely many $a_j$ were negative. Subtract a polynomial
from $f$ to leave a series with coefficients $b_j\ge0$, the same
radius and the same continuation through $R$. Choose $\delta>0$ small
enough that the continuation is holomorphic in $|z-R|<4\delta$,
with $x=R-\delta>0$. Its Taylor series about $x$ converges at
$x+2\delta$. All the following terms are nonnegative, so taking
increasing finite subsums in either order gives

$$
 \sum_{\substack{k\ge0\\\text{Taylor orders}}}
 (2\delta)^k
 \sum_{\substack{j\ge k\\\text{series terms}}}
 \binom jk b_j x^{j-k}
 = \sum_{\substack{j\ge0\\\text{series terms}}} b_j(R+\delta)^j <\infty .
$$

This contradicts the radius. In particular some $a_k<0$ with $k>0$.

## A finite list of real tests

Set $z_j=\exp(2\pi\mathrm i j/L)$ for a positive integer $L$ and
$0\le j<L$. For all sufficiently large $L>2k$,

$$
 \frac1L\sum_{\substack{0\le j<L\\\text{sampled rotations}}}
 K(z_j)\cos(2\pi kj/L)<0 ,
$$

because these Riemann sums converge to $a_k$. The corresponding sine
sum vanishes by inversion. Thus $\cos(2\pi kj/L)$, as a vector
indexed by $j$, is a real eigenvector with negative eigenvalue for
the matrix $K(z_{j-i})$. Its first component is one. Use the lifts
$T_j=\exp(\mathrm i\pi j\sigma_3/L)$ in the
[two-slab argument](reflection-test.md#integrating-the-two-gaps-between-the-slabs).
