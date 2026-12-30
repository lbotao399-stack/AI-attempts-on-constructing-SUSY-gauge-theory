# Locality of the change of gauge weight

Assume an even torus of side $n\ge4$, $u\ge0$, and write $p=6n^4$.
On the support of the original gauge density the Hermitian Wilson
matrix has $1/4\le\lambda^2\le199/4$. [Its trace vanishes](TraceFree.lean).
The scalar in the heat identity therefore has the decomposition

$$
 \log Z_u = \tfrac u2\operatorname{Tr}|H|+R,\qquad
 R=\tfrac12\sum_j\log(1+e^{-2u|\lambda_j|}),\qquad
 0\le R\le p e^{-u}.
$$

[The estimate](Extensive.lean) is extensive. To isolate local terms
one needs the diagonal blocks of the first trace, including paths
that cross the antiperiodic seams.

## A finite polynomial in the squared Wilson matrix

Let $q=7/8$, $t=(113/4-\lambda^2)/28$, $|w|=1$ with
$\operatorname{Re}w=t$ and $z=qw$. Then $4|1-z|=|\lambda|$.
Use $a_j=\binom{2j}{j}/4^j$, $a_{-1}=0$, $b_j=a_j-a_{j-1}$
and $B_d(z)=\sum_{j=0}^d b_j z^j$.

The [convolution identity](RootCoefficients.lean) for $b$ has
values $1,-1,0,\ldots$. In $B_d^2-(1-z)$ only terms with
$i+j>d$ survive when $d\ge1$. They have $i,j\ge1$ and
$\sum_{i=1}^d |b_i|=1-a_d\le1$. The [disk estimate](RootPolynomial.lean)
is $\left|B_d^2-(1-z)\right|\le q^{d+1}$, including $d=0$ by
direct computation. Passing to moduli gives a real Chebyshev
polynomial

$$
 P_d(\lambda)=4|B_d(z)|^2
 =4\sum_{i,j=0}^d b_i b_j q^{i+j} T_{|i-j|}(t),
 \qquad |P_d(\lambda)-|\lambda||\le 4q^{d+1}.
$$

Its degree in $\lambda^2$ is at most $d$. [The spectral bound](CircleRoot.lean)
extends to [the operator norm](PolynomialMatrix.lean).
The expression defining the polynomial makes sense on **all**
link fields. The approximation estimate uses the spectral bounds
on admitted links.

## Site traces and locality

For a site $x$ put $A_d(x)=\operatorname{Re}\operatorname{Tr}_x P_d(H)$,
summing the twelve spin and colour components. The symbol
[`sameBall`](Neighborhood.lean) asks for equality of all outgoing
links based at sites reachable in at most $d$ nearest-neighbour
steps on the periodic graph. Steps that stay put are allowed.

The diagonal of $H^{2k}$ is a contraction of two $k$-step
rows by Hermiticity. The [return argument](Return.lean) thus
needs only a ball of radius $k$, even for a backtracking walk.
[Induction for the Chebyshev modes](ModeWalk.lean) proves exact
dependence of $A_d(x)$ on the specified ball. No path winding
or boundary condition is dropped.

The [exact density](ExactCells.lean)
$A(x)=\operatorname{Re}\operatorname{Tr}_x(H\,{\rm sign}(H))$
differs from $A_d(x)$ by at most $48q^{d+1}$. Thus changing only
links outside radius $\ell$ changes $A(x)$ by at most
$96q^{\ell+1}$ between two admitted fields. An [exact sum](LogCells.lean)
for $\log Z_u$ includes the diagonal residual as well.

## Approximation used along the path

Let $G$ be the sum of half fundamental plaquette traces, with each
unordered direction pair used once per site. Set

$$
 L=(\beta'-\beta)G+\log Z_u,\qquad
 L_d=(\beta'-\beta)G+\tfrac u2\sum_x A_d(x).
$$

The [local cells](Density.lean) of $L_d$ have range $d$ for $d\ge1$.
Their [sensitivity](FarLinks.lean) to changing links beyond
$\ell\ge1$ is bounded by $192u q^{\ell+1}$ uniformly in $d$.
The global [logarithmic error](LocalAction.lean) obeys

$$
 |L-L_d|\le p(e^{-u}+4u q^{d+1})\le 5p e^{-u}
 \quad\text{for }d\ge16u .
$$

Only the last inequality needs the depth condition.
[The comparison](comparison.md) puts the entire residual at
the end near the original measure. This keeps the heat endpoint
exact. No limit with fixed $d$ or with a fixed ratio of $d$ to
the physical smearing distance is assumed.
