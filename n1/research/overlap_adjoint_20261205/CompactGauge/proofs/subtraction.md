# A logarithmic-radius high-energy subtraction

## Exact split

Take $N$ divisible by six on the fixed physical torus of length $\ell$,
$a=\ell/N$, $0\le m\le1$. For the estimate one can take
$g_0^2=K/\log N$, $K>0$ fixed. The unconverted estimate is uniform
over couplings. Use any two clover spin rows $J_x,R_y$ of
[the current and spectator](ward.md), with their increasing planes
and a fixed bound $B$ before canonical coupling conversions. On
smooth signed tests $f,h$ the exact ordered two-source insertion
after the first fermion integral is

$$
 a\sum_{\substack{x,y\\\mathrm{sites}}}\bar f(ax)
 \left[J_x(M\chi)_x(M\chi)_y^T R_y^T+K_{xy}\right]h(ay),
 \qquad K_{xy}=-J_xG_{xy}C^{-1}R_y^T .
$$

Here $M,G$ are the mean and lifted inverse in [the Schur formula](lift.md).
The power is $a^{8-7}$. Keep the scalar, the gauge factors and the
first term exactly. Integrating the remaining field against the
second term multiplies it by the **physical** Pfaffian. Thus at a
physical zero the second term vanishes and the first still includes
any saturated pair. This argument allows arbitrary bounded additional
gauge spectators.

## Restrict after truncating the full sign

Use $c=1/95$, $\alpha=1/200000$ from [the lift](lift.md). For a ball
of graph radius $R$ about $x$ with projection $P$, let $L_P=PLP$
act on the range of $P$. Its real part is at least $c$.
Writing $G=L^{-1}$ one has

$$
 PG P-L_P^{-1}=-PG(1-P)LP L_P^{-1},\qquad
 \|1_xG(1-P)\|\le(2/c)e^{-\alpha R}.
$$

The second bound uses the operator estimate on sets. For the first,
multiply $PG L P=P$ out before subtracting the compression inverse.
Use the truncated $D^{[k]}$ of [the sign series](finite.md) in
$L_k$. If $t^{k+1}/2\le\min(c/2,N^{-10})$, then
$\|(PL_kP)^{-1}-L_P^{-1}\|\le2N^{-10}/c^2$ by the inverse identity.
Choose the least such $k$ and $R=\lceil10\log N/\alpha\rceil$.
The row $1_x(PL_kP)^{-1}P$ approximates $1_xG$ within
$(2/c+6/c^2)N^{-10}$ including the omitted tail. This proves a
uniform error for every block.

Only terms of the **full** polynomial with endpoints in the ball are
compressed. No sign is taken on a cut Wilson kernel. The polynomial
paths and $Q$ use actual links in the enlarged ball of radius
$R+\max(2k+1,16)+4$, including both clovers. This is bounded by
$C(1+\log N)$, with physical radius tending to zero. Both the inverse
on the retained patch and its field endpoints transform covariantly.
Using the analytic inverse on the patch instead of a second path
series avoids multiplying the two logarithmic radii.

## Test derivatives

Write $K^{\rm loc}$ for the substituted kernel. Lift
$x+r=y+Nw$ by shortest displacements, fixing ties in a reflection
average if necessary. Put $\varepsilon_w=(-1)^{\sum_{\substack{i\\
\mathrm{axes}}}w_i}$. For a derivative multi-index $\beta$ define

$$
 k_\beta(x)=
 \frac{a^{1+|\beta|}}{\beta!}\sum_{\substack{y\\\mathrm{sites}}}
 K^{\rm loc}_{xy}\varepsilon_w r^\beta,\qquad
 \sum_{\substack{x,\ |\beta|\le4\\\mathrm{sites,\ Taylor\ terms}}}
 \bar f(ax)k_\beta(x)\partial^\beta h(ax) .
$$

The second expression is the subtraction. Gauge indices cancel at
both endpoints. The exact kernel has row moments through order five
bounded by the weighted inverse. Replacing it changes a moment of
order $j\le5$ by at most
$B^2(2/c+6/c^2)N^4(2N)^j N^{-10}$. Before Taylor expansion the
replacement error on the pair is at most $C a N^8 N^{-10}$.
Taylor expansion of $h$ on the signed cover adds at most
$C\|f\|_\infty\|h\|_{C^5}N^4a^6$. Thus the total error is bounded
by $C_{f,h,\ell}a^2$. The sum over $x$ of the absolute coefficient
of order $j$ is at most $C N^4a^{1+j}$, in particular $C_\ell a$
at order four.

For an integral density let $\rho$ be the degree-four polynomial
representing evaluation at zero on $[-1/2,1/2]$ by Lebesgue integration.
Its coefficients are the first column of the inverse monomial Gram
matrix. Positivity of the squared integral of a nonzero polynomial
gives invertibility. Spread the coefficients by
$a^{-4}\rho^{\otimes4}((u-ax)/a)$ in the corresponding cells.
This costs $\|\rho\|_1^4$ in variation, at most $2a$ in radius and
$C a^5\sum_{\substack{x,\beta\\\mathrm{sites,\ Taylor\ terms}}}
\|k_\beta(x)\|\le C'a^2$ in test error, by the four reproduced
moments.

These bounds hold before the gauge integral. After multiplication
by a bounded gauge test they cost its supremum by positivity of the
normalized *physical* vacuum weight. In canonical units the two
curvature factors add $g_0^{-2}$ and the two spin conversions $1/2$.
At logarithmic running the highest variation is bounded by
$C a\log N$ and the error by $C'a^2\log N$. For a neutral orbit
the lifted kernel is independent of its local continuous links.
If its coupling tends to zero faster, the same averaged bound with
the two **canonical** clovers follows by the bounded second moments
of the free-sector comparison on the chosen physical family. No
analogous claim is made here for unbounded collar forces.

## Fast central coupling with arbitrary bounded gauge tests

Apply exactly the same finite-patch differential expression
**at the given links**, on the equal-sided trajectory at fixed
physical side, before integrating a spectator. The unconverted
pointwise error bound alone does not imply a converted uniform
supremum over all fields at the faster coupling.
For a positive real orbit let $U_x$ be the sum of the norms of
the finitely many canonical clovers used there, with plane
coefficients bounded by one, and let $\mathbb P_m$ be the
full normalized gauge marginal including the physical Pfaffian.
In this section allow any $\beta_i\le C(1+\log N)$ on the
simple factors and the specified fast coupling on the center.
Use the separate proof in
[Canonical center contact](ward.md). In particular for all
sufficiently large $N$ at fixed side,

$$
 \sup_{x,y}\int U_x U_y\,d\mathbb P_m
 \le \sup_x\int U_x^2\,d\mathbb P_m
 \le
 \begin{cases}
 C,&\text{center},\\
 C(1+\log N),&\text{simple orbit}.
 \end{cases}
$$

In the first inequality use Cauchy–Schwarz after taking the
full probability. Zero modes in the low term have not been
multiplied by an inverse. In the second inequality use
the lifted identity correction for the lower bound, the
conditional toral Gaussian bound and the suppressed nonzero
class estimate. No limiting statement about the interacting
dynamics is needed.

For a pointwise envelope the row error on the canonical
kernel at $(x,y)$ after compression is at most
$C U_x U_y N^{-10}$. The Taylor remainder can be taken
on the original full kernel with its exact decay,
giving $C U_x U_y e^{-\alpha|r|_1}a^5 |r|_1^5$ times the
test norm. In replacing its polynomial terms use
$a|r|_1\le 2\ell$. Thus before gauge averaging the
absolute remainder is bounded on this entire domain by

$$
 C_{f,h,\ell}\, a
 \sum_{\substack{x,y\\\mathrm{sites}}}
 U_x U_y\left(N^{-10}+a^5(1+|r|_1)^5 e^{-\alpha|r|_1}\right).
$$

This is $O(a^2(1+\log N)^2)$ uniformly where $U_x\le
1+\log N$ at every site. On a toral zero sheet the probability
of its complement is bounded by
$C N^4\exp[-c(1+\log N)^2]+C\exp(CV-c/\sqrt{g_0})$
by the one-face Gaussian bounds with a union over sites.
For the **whole** measure the normalized integral of the
absolute envelope is bounded by $C_{f,h,\ell} a^2$ on
the torus block and by $C_{f,h,\ell}a^2(1+\log N)$ on a
simple block. Integrate each product using the displayed
second-moment bound, with $N^4$ choices for the first site,
$N^4$ for the second in the first term and a constant sum
in the second term. The identical argument gives an integrated
variation bound $C_\ell a$ on the highest canonical coefficient
on a torus block and $C_\ell a(1+\log N)$ on a simple block,
including the density spreading. In particular the error is
small in the supremum over **all** gauge multipliers bounded
by one, even cutoff-dependent ones. The coefficient formula
has used no gauge average, cutoff on the observable, or
sector normalization. The low-energy coefficient remains
exact for every gauge argument.


One can also check the **unnormalized**, locally weighted
pointwise statement used in taking a conditional integral.
Remove the Wilson constant and divide each positive collar
by its identity value. Keep half the action. In the other
half, for the two indicated clovers assign each face one
share per occurrence in their at most eight loops. Each
canonical chord $u/g_0$ against its share satisfies
$(u/g_0)\exp[-u^2/(16g_0^2)]\le\sqrt{8/e}$.
The collar ratios are at most one. Thus after this local
weight the pointwise error is at most $C a^2$ even on the
exceptional set with no conditioning. The separate
probability calculation above avoids any loss from dividing
this estimate by a small partition function.

