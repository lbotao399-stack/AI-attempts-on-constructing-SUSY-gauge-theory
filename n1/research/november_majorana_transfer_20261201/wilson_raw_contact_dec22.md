# The half contact and the cross-plane term for raw Wilson clovers

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at D02–D04. Human operator Li Botao. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. Base **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

## 1. The actual clover multiplier

Use [raw readings (1)–(4)](wilson_raw_hierarchy_dec22.md).
The Fourier variable $p$ belongs to $[-\pi,\pi]^4$ with measure
$d^4p/(2\pi)^4$. For two ordered planes write $\Pi_{\mu\nu,\rho\sigma}(\xi)$
for the curl projection at the real nonzero four-vector $\xi$,
in the Euclidean axis basis with metric $\delta$:
$$
 \Pi_{\mu\nu,\rho\sigma}(\xi)=
 \frac{\xi_\mu\xi_\rho\delta_{\nu\sigma}
       -\xi_\mu\xi_\sigma\delta_{\nu\rho}
       -\xi_\nu\xi_\rho\delta_{\mu\sigma}
       +\xi_\nu\xi_\sigma\delta_{\mu\rho}}{|\xi|^2}.
$$
It is the matrix of exterior multiplication by $\xi$ composed
with its Euclidean adjoint, divided by $|\xi|^2$. Set its value
at zero to zero. Write $\widehat p_\alpha=2\sin(p_\alpha/2)$,
$c_\alpha(p)=\cos(p_\alpha/2)$, and
$D_b(p)=\sum_{u\in[0,b)^4\ {\rm integer\ offsets}}e^{{\rm i}p\cdot u}$.
For a pair of cells as in (3) there, the scalar multiplying the
inverse adjoint metric is
$$
 \boxed{\displaystyle
 \frac1{B^4}\int_{[-\pi,\pi]^4}\frac{d^4p}{(2\pi)^4}
    D_{b_i}(p)\overline{D_{b_{j'}}(p)}
    c_\mu(p)c_\nu(p)c_\rho(p)c_\sigma(p)
                          \Pi_{\mu\nu,\rho\sigma}(\widehat p) .}      \tag{1}
$$
Indeed the coefficient on the $\nu$ bond in the positively
oriented linear face is $e^{{\rm i}p_\mu}-1$ and that on the
$\mu$ bond is $-(e^{{\rm i}p_\nu}-1)$. The four leaves multiply
this row by $(1+e^{-{\rm i}p_\mu})(1+e^{-{\rm i}p_\nu})/4$.
This uses precisely $q^i/(2g)=\sqrt\beta q^i/4$ per color and
leaf. The phase on the $\nu$ column is now
$e^{-{\rm i}p_\nu/2}$ after extracting $\mathrm i\widehat p_\mu c_\mu c_\nu$,
and cancels with its conjugate on the same column. Equivalently
one may first use bond midpoint coordinates. The resulting
symbol in (1) is the Fourier transform of $P^{\rm cl}$.
It is bounded and continuous away from zero. The Riemann
sums on $N^4$ with zero mode omitted therefore converge for
every fixed pair of cell sizes.

In particular for a single common side $b$ all different
ordered planes have zero covariance, by reflection in an
axis occurring just once. For identical planes the coefficient
lies in
$$
                           [\,1/2-1/b,\,1/2\,] .                    \tag{2}
$$
To check this, the density $|D_b|^2/b^4$ has integral one by
orthogonality. It is axis symmetric, so each of the four
terms $\widehat p_\alpha^2/|\widehat p|^2$ has integral $1/4$
in this density. Dropping $c_\mu^2 c_\nu^2$ therefore gives
$1/2$. The loss is at most the integral of
$\sin^2(p_\mu/2)+\sin^2(p_\nu/2)$. Each integral is $1/(2b)$
by cancellation of $1-e^{{\rm i}p_\mu}$ in the geometric sum
or by counting neighboring offsets. In particular the answer
at large $b$ differs from the single-site clover average.

## 2. Relative scales with the same corner

Let $b_i=3^{n_i}b$ with each $n_i$ a fixed nonnegative
integer, and send the common ternary side $b$ to infinity.
For the selected pair put $s=b_i/B$, $s'=b_{j'}/B$;
one is one. Write $D(s,\xi)=\int_{[0,s]^4}e^{{\rm i}\xi\cdot x}\,d^4x$.
The limit of (1) is
$$
 \boxed{\displaystyle
    \int_{\mathbb R^4}\frac{d^4\xi}{(2\pi)^4}
         D(s,\xi)\overline{D(s',\xi)}
                         \Pi_{\mu\nu,\rho\sigma}(\xi) .}             \tag{3}
$$
Under $p=\xi/B$ the factors $B^{-4}D_{b_i}(\xi/B)$ converge
to $D(s,\xi)$. On the transformed box their moduli are
bounded by the product over axes $\alpha$ of
$\min(1,\pi/|\xi_\alpha|)$ by the sine bound in the geometric
sum. Extend by zero. The square of this product is integrable,
so dominated convergence gives (3). For identical planes this
equals $\min(s,s')^4/2$ by axis symmetry and Parseval on the
overlap of the two cubes. For disjoint planes the value is
zero. With $s=s'$ the full result is one half the identity on
the six planes.

There is a further term at **unequal** scales. For example take
$0<s<1=s'$ and planes $01,02$. Write
$G_t(x)=e^{-x^2/(4t)}/\sqrt{4\pi t}$ for the heat kernel on the
line, $t>0$, and put
$$
 A(t)=\int_0^s dx\int_0^1 dy\,G_t(x-y),\qquad
 J(t)=\int_0^1\big[G_t(s-y)-G_t(y)\big]\,dy .
$$
The entry in (3) is exactly
$$
                       -\int_0^\infty A(t)^2J(t)^2\,dt<0 .          \tag{4}
$$
In fact the projection numerator is $\xi_1\xi_2$.
Use $|\xi|^{-2}=\int_0^\infty e^{-t|\xi|^2}\,dt$. Absolute
integrability before separation follows by integrating the
absolute momentum numerator times the heat factor in $t$
and using $|\xi_1\xi_2|/|\xi|^2\le1/2$ and the two square
integrable box transforms. On an unmarked axis the integral
is $A(t)$, and on each marked axis it is $-{\rm i} J(t)$
by differentiating the heat kernel in $x$ and integrating
on $[0,s]$. Finally
$$
       J(t)=\int_0^s G_t(x)\,dx-\int_{1-s}^1 G_t(x)\,dx>0
$$
by strict decrease on the positive half line. This term is
sensitive to the corner shared by the two cell sizes. Centering
both box profiles about the same point would incorrectly set
it to zero.

These real symmetric covariance matrices on any finite list
are nonnegative as quadratic forms. Already in (1) the integral
before $B^{-4}$ is a Gram matrix by the curl projection. The
extra matrix has entries
$\min(b_i^{-4},b_{j'}^{-4})$, the Gram matrix of interval
indicators starting at zero. Tensor the two Gram families,
restore the positive adjoint metric and pass to the limit.
This statement concerns only the curvature contacts.

## 3. One joint sequence

Use $j$ and $a$ of (1) of the raw readings. There is a common
nondecreasing integer $q(j)\to\infty$ with $2q(j)\le j$ eventually
such that for **every** fixed list of the above $n_i$ the full
readings with sides
$$
                            b_i=3^{q(j)+n_i}                        \tag{5}
$$
have limit (4) of those readings, using (3) here and the mixed
coefficient $(h/B)^4$ there. Indeed for each integer $q\ge1$
use their fixed-side estimate with $b=3^q$ for all orders
$k+l+r\le q$, $0\le n_i\le q$, all component choices and the
support box of radius $q$. All these lists are finite and the
test estimate is uniform on the unit ball of $\mathcal T$ and
on the mass cap. Choose strictly increasing thresholds $j_q\ge2q$
so the fixed-side error is at most $1/q$ on those balls for
every $j\ge j_q$. Require the support and cells to fit with a
margin and all sides to divide the period there. Use the largest
$q$ with $j_q\le j$ and any allowed common side before $j_1$.
Then take the limit of the coefficients by §2 for each fixed
list. No time, mass, component or test dependent choice of
the sequence remains. This proof gives existence without
a numerical rate for $q(j)$.

For example the same-scale raw two-clover limit in orthonormal
colors $i,i'$ and the same plane is
$$
                \frac{\delta_{ii'}}2
                      \int_{\mathbb R^4}\Phi(x,x)\,d^4x .
$$
Here $\delta_{ii'}$ is the color metric in that frame. At four
curvatures (4) of the readings includes all three pair
partitions. At every order the coefficients respect the
original graded exchange and the empty reading equals one.

For each fixed label $a b_i\to0$. These are raw local contact
limits with an increasing number of fine tree steps. They
do not estimate the raw coefficients of the tree of fixed
positive physical side, an unsplit local product at its own
canonical dimension or the original Ward quotient. In particular
(3) supplies no interaction witness at separated positions.
The unequal-scale plane term does not establish Euclidean
covariance for the generating physical observable family.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
