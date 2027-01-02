# A quantitative lower bound before selecting the temporary mass

## A product of explicit link balls

Use the [actual probabilities and chords](finite.md). Let $N_*$ be
the largest extent, $V$ the site count and $n=4dV$. For each
cover block $i$ with representation dimension $l_i$ and fixed cap
parameter $r_i$, put

$$
 \delta_i=\min(r_i/16,1/(512N_*)),\qquad
 p_i(t)=(1+\lceil 4l_i/t\rceil)^{-2l_i^2}.
$$

The probability of a represented chord ball of radius $t$ about
identity is at least $p_i(t)$. Indeed subdivide each real and
imaginary entry interval $[-1,1]$ into $\lceil4l_i/t\rceil$
equal parts. A nonempty product cell has chord diameter at most
$t/\sqrt2$. Translate a cell of maximum Haar mass to include
identity. This also works for a proper subgroup of the unitary
group, without a Jacobian comparison.

Keep links in $H$ with independent lifts in these balls. A
plaquette chord is at most $4\delta_i$. For convolution restrict
the integration variable to chord $r_i/4$. Both arguments have
chord at most $r_i/2$, giving a product at least $e^{-8/3}$.
The real normalized character equals one minus the squared
chord divided by $2l_i$. In the folded sum keep the identity
correction only. For the upper bound at mass one use at most
$|\Gamma|$ terms, $w\le1$ and normalized character at most one.
This does not divide by the probability of the small chart.

For each signed momentum of the free operator
$|\sin p|^2\ge16/N_*^2$ since all four extents are even.
If the Wilson scalar $h$ in [the symbol](finite.md) is negative,
$-1\le h<0$ and its $R^2\le5$. Thus

$$
 D^*D=\frac{|\sin p|^2}{2R(R-h)}1\ge\frac4{5N_*^2}1 .
$$

For $h\ge0$ use $D^*D\ge1/2$. Set
$\delta_*=\max_i\delta_i$ for $d>0$. On the link balls
$\|\Delta H_W\|\le16\delta_*$ by adjoint conjugation in
the kinetic metric and the eight shifts. For the sign use
the difference of the two imaginary-line resolvent integrals.
The gap at both endpoints is at least $1/\sqrt2$. Hence

$$
 \|\Delta D\|
 \le\frac{\|\Delta H_W\|}{2\pi}
       \int_{\mathbb R}\frac{dt}{t^2+1/2}
 \le\frac{16\delta_*}{\sqrt2},\qquad
 s_{\min}(D)\ge\frac1{4N_*}.
$$

The integral follows by integrating $(s-it)^{-1}$ symmetrically
on each real eigenvalue $s$ and taking the difference before
absolute values. Squaring the Pfaffian and using its sign gives
the following bound for $z=Z_0/Z_1$ at **all** finite positive
couplings including $\beta_i=0$,

$$
 z\ \ge\
 (4N_*)^{-n/2}
 \left(|F|^{-1}\prod_i p_i(\delta_i)\right)^{4V}
 \left[
 |\Gamma|^{-1}\prod_i
 p_i(r_i/4)\exp\!\left(-8/3-8\beta_i\delta_i^2/l_i\right)
 \right]^{6V}>0 .
$$

All products are over the cover blocks including the torus if
present. The estimate may be small. It is quantitative before
choosing the temporary mass. If $d=0$ the empty integral cancels
exactly and $z=1$.

## Moving physical rows

Let $z_*$ denote the explicit right side (one at $d=0$).
Take the common temporary value

$$
 m=\frac{z_*^2}{2^n(1+n^2)(1+V)^{n+1}}
$$

or use the larger value with $z$ in [the direct
comparison](finite.md). Compression and the complementary
minor derivative give that comparison for any value between
zero and the larger one. To avoid even a combinatorial
constant ambiguity, for $0\le m\le1$,

$$
 \sum_{\substack{I\subset\{1,\ldots,n\}\\\mathrm{coordinate\ lists}}}
 \|\mu_{m,I}-\mu_{0,I}\|_{\rm TV}
 \le 2^n m n(n-1)/z^2 .
$$

For a fixed list telescope each difference of rows and
multipliers at the mass-zero measure **after** first comparing
the measures at fixed rows. Suppose the total sum of absolute
coordinate coefficients with uniform link suprema is at most
$P(V)$ and that of their $m$ derivatives at most $P'(V)$,
where both bounds are polynomials, the prime denoting a second
bound. The normalized error is at most

$$
 P(V)(1+V)^{-n-1}+m P'(V)/z
 \le [P(V)+P'(V)](1+V)^{-n-1}.
$$

Indeed the mass-zero variation of each coordinate measure is
at most $1/z$. Each fixed exterior determinant and pairing
product has such bounds for polynomially bounded rows and
their mass derivatives. In particular differentiating an
equation row replaces $D_m$ by $1-D$ of norm at most one.
Differentiating contact or noise terms uses every ordered
factor. An analytic contact conversion containing $(1-m)^{-1}$
can be bounded on $[0,1/2]$, containing these chosen masses.
A family of fixed tests depending only on the links needs no
mass regularity. If the same moving test is compared at both
measures only the first term is needed. The estimate does
not give continuity of an arbitrary discontinuous change of
test with mass. At fixed physical sides all fixed inverse
spacing costs are polynomial in $V$. At $d>0$ the exponent
$n+1$ grows with $V$. At $d=0$ there are no fermion rows
and the vacuum is independent of mass, so omit the regulator.
The saturated coefficients are present in these norms.

The temporary value is used for this all-minor comparison
alone. The separate sharp spectral limit cannot be deduced
from it.

