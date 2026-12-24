# The contracted second link variation of the Wilson flow

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. C14.1 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [heat (1)–(7)](overlap_folded_heat_dec24.md)
at **e0c3a327953b10dd7daaae5856955c128c8d0e23**.
The analytic bounds use (1) there with fixed room in the small
constant. Given the initial link perturbation $Y(0)=zZ$ in
the relative flow, write
$$
 K_t=K_{t,0},\quad
 M_t=\mathbb E_Z\,\partial_z^2Y(t)|_{z=0},\quad
 P_u=\mathbb E_Z\mathcal Q_u(K_u Z,K_u Z).
$$
Here $Z$ uses the real product metric of heat §4. All contractions
are bilinear even for a complex background. Differentiation of
the relative equation gives
$$
 M_t=\int_0^t K_{t,u}P_u\,du .
                                                                    \tag{1}
$$
For a gauge invariant analytic scalar $G$, its first and second
derivatives at a field below are in the chart $e^Y\bar U$ at
$Y=0$. Write $\Delta_{\rm Haar}$ for the sum of second derivatives
along the three translated unit axes on each bond and $\Phi_t$
for the original negative gradient evolution. In this convention
$$
 \Delta_{\rm Haar}(G\circ\Phi_t)(U)=
        \mathbb E_Z G''(\bar U(t))[K_t Z,K_t Z]+G'(\bar U(t))[M_t].
                                                                    \tag{2}
$$
Indeed each diagonal chart derivative uses exactly that one
group exponential. At both ends the site velocities act by
gauge transformations. No claim that the second derivative of
an arbitrary gauge-dependent lift is given by (2) is needed.

## 1. Statement and the local source

Use $r=\sqrt{1+t}$, $\lambda=\sqrt{1+u}$, $b_t=\max(a,r)$,
and let $M_t^{(1)}$ denote the linear term in initial logarithms.
For $0\le j\le2$,
$$
 \boxed{\begin{aligned}
 \|\partial^j M_t^{(1)}\|_\infty
           &\le C\ell^C r^{-j}q b_t^{-5/2},\\
 \|\partial^j(M_t-M_t^{(1)})\|_\infty
           &\le C\ell^C r^{-j}q^2/a,\\
 \|\delta M_t\|_1&\le C\ell^C(r^{-2}+q/\sqrt a+r q^2/a)\|\delta X\|_1 .
 \end{aligned}}                                                     \tag{3}
$$
The last norm here is the sum over positions and link components.
For $b=\sqrt{1+v}$, $0\le v\le t$, we also prove
$$
 \boxed{\displaystyle
 \|M_t-K_{t,v}(M_v-M_v^{(1)})\|_\infty
               \le C\ell^C(q r^{-5/2}+q^2/b^2).}                    \tag{4}
$$
This separates an early nonlinear term, before taking a
further Haar derivative.

First $P_u$ vanishes at identity. Simultaneous color rotation
preserves the input covariance and acts on the output by the
adjoint representation, which has no invariant vector.
For a general field use the one-norm and entry bounds in
heat (6) on each row of $K_u$. Write $\|Y\|_{\infty,2}$ for
the maximum of the probability second norms of its components.
Then
$$
 \|\partial^j K_u Z\|_{\infty,2}\le C_j\lambda^{-2-j},\qquad
                 \|\partial^j P_u\|_\infty\le C_j\lambda^{-5-j}.
                                                                    \tag{5}
$$
Indeed the squared row norm is at most its absolute sum times
its maximum entry. Apply heat (4) with the shifted product rule
and Cauchy–Schwarz, using $q b_u^{-1/2}\le C/\lambda$.
These bounds hold also at time $u$ for any input in the
supremum ball of radius $c_1/(\lambda\ell^2)$, since one may
use heat (1) with length $\max(1,\lfloor\lambda\rfloor)$,
initial smoothing one and segment parameter at most
$C c_1/(\sqrt\lambda\,\ell^2)$. If that length exceeds $R$
by a fixed factor, use $R$ and the allowed time constant.
For the whole interval take $t\le C_0 R^2$.

Write $P_u=L_u X+P_u^{\rm rem}$. Cauchy's estimate on the
last ball when $a\ge\lambda$, or scaling the initial array
in the segment norm at length $\lambda$ when $a<\lambda$,
gives
$$
 \|\partial^j P_u^{\rm rem}\|_\infty
       \le C_j\ell^C q^2\lambda^{-5-j}
                              \min(\lambda,\lambda^2/a).           \tag{6}
$$
Indeed the ratios to the two analytic radii are respectively
$C q\lambda\ell^2/\sqrt a$ and $C q\sqrt\lambda\,\ell^2$.
Shrink the constant of heat (1) so the appropriate one is
less than one half. The same estimates on smaller concentric
balls may be used below.

## 2. Two differences on the linear term

At the identity $L_u$ is a convolution on oriented links.
For $j=0,1,2$, the kernel of $\partial^j L_u$ has absolute
row and column sums with weight
$e^{c'\operatorname{dist}(x,y)/\lambda}$ at most
$C_j\ell^C\lambda^{-4-j}$.

Here is a direct verification including the spatial weight.
At time $v$ the linearized reference is $e^{-v\Delta}X$.
In the derivative of $P_u$ at zero, the differentiated
coefficient of $\mathcal Q_u$ costs two rows of the free
heat kernel contracted at a common input and one differentiated
reference. This costs $C\lambda^{-4}$ in the stated sum.
For a row varied through $K_u$ insert the single variation
of $\mathcal A_v$ between the two free heat evolutions and
integrate over $v$. For initial data bounded by one,
at $l=\sqrt{1+v}$ the varied reference has size $C$ and
first difference $C/l$. By heat (5), the insertion times
the earlier propagation therefore has sum norm $C/l$ and
entry norm $C/l^5$. Splitting at $u/2$, as in heat (6), the
integrated varied kernel has sum norm $C\lambda$ and
entry norm $C\lambda^{-3}$. One output difference gains
$C/\lambda$ by the same split. Thus in the contracted rows
of $\mathcal Q_u$ at zero, which have at least one difference
in total, the cost is $C\lambda^{-4}$.
For additional output differences, distribute them by the
product rule. On the late half of the integral put at most
one difference on the last free kernel and the others on
the insertion and its inputs. All evolved inputs there have
length comparable to $\lambda$, giving the stated gain per
difference. These are absolute kernel estimates with one
exception, the difference bounds on the individual free
heat kernels, taken **before** summing their absolute values.
For each term the distance from output to the varied initial
link is at most the sum of distances on its kernel path plus
a fixed constant. The weighted estimates in heat §3 apply
on that path. The same proof therefore sums absolute
coefficients over that initial link with the claimed weight.
Translation gives the column assertion.

The two cancellations use the gauge and lattice symmetries.
For a reference changed by site frames, the time-dependent
frames intertwining its evolution with the initial evolution
act by adjoint rotations at the starts of the perturbed bonds.
In fact $Y$ is conjugated there, $d_{\bar U}^{\,*}Y$ is
conjugated at each site and the additional common frame
velocity accounts for the change in $d^*X$. Thus the relative
equation is equivariant between the moving frames, with
$\mathcal Q$ transforming as a bilinear map. In (1) the
initial contracted covariance is invariant under these
rotations. Consequently $P_u$ is zero on every pure gauge
field in the chart and $L_u d=0$.

This annihilates constant link inputs on the infinite lattice.
On the periodic lattice use a site function linear on the
centered cube of radius one quarter of the period, bounded
by a constant times the period elsewhere. Its differences
there are the desired constant array. At the center the error
is exponentially small in the period divided by $\lambda$,
by the weighted kernel estimate. The argument applies to
each derivative kernel as well. Next reverse all four axes,
placing each link at its midpoint. Reversing a bond sends
the relative logarithm to
$-\operatorname{Ad}_{\bar U_e^{-1}}Y_e$ and is linear in $Y$.
The two site velocities have the transformed values, since
$d^*X$ and $d_{\bar U}^*Y$ use incoming and outgoing bonds
with opposite signs. At identity both the initial linear
input and the output change sign. It follows that the
midpoint displacement kernel of $L_u$ is even for each pair
of link directions. Its first moments vanish up to the same
exponential tail. Differences of the kernel retain this
cancellation, because a translate of a kernel adds just its
displacement times the zeroth moment to its first moment.

For an input $Y$, subtract its affine difference approximation
at the output separately in each input component. Constant
and linear terms cost an exponentially small multiple of
$\|Y\|_\infty$, also after shifting between starts and midpoints.
The residual on a displacement $z$ costs
$C(1+|z|)^2\|\partial^2 Y\|_\infty$ by telescoping the first
differences along a coordinate path. Thus
$$
 \|\partial^j L_u Y\|_\infty\le
 C_j\ell^C\lambda^{-2-j}\|\partial^2Y\|_\infty
                          +C_j e^{-c'\beta^2}\|Y\|_\infty .
                                                                    \tag{7}
$$
The exponent uses the polynomial lower bound on the period.
With period $N$ the same tail bound holds. These moment
bounds also apply to the action of $L_u$ on a scalar heat
kernel in counting one-norm, by summing the translated
Taylor remainders in that norm.

In (1) the linear evolution at zero is $e^{-(t-u)\Delta}$.
For $u\le t/2$ commute this scalar kernel to the input of
$L_u$ and use (7) at $j=0$ after taking the output differences
on the heat kernel. The second differences of the smoothed
input cost $C_j q b_t^{-5/2}r^{-j}$ by heat §1, using
two differences on the input for $a\ge r$. Integrate
$\lambda^{-2}$ at cost $C\ell$. For $u\ge t/2$ and $a\ge r$
use (7) directly. When $a<r$ use (5) and Cauchy in the segment
parameter, giving $C_j\ell^C q\lambda^{-9/2-j}$ on this half.
This proves the first bound of (3). With an arbitrary initial
one-norm variation use (7) on the early heat kernel and the
row and column estimate on the late half. This gives
$\|M_t^{(1)}(\delta X)\|_1\le C\ell^C r^{-2}\|\delta X\|_1$.

## 3. Nonlinear propagation

Subtract the free linear equation from (1) to get
$$
 M_t-M_t^{(1)}
   =\int_0^t K_{t,u}
             (P_u^{\rm rem}+\mathcal A_u M_u^{(1)})\,du .            \tag{8}
$$
For $j=0,1$ the $j$-th difference of the source in parentheses
is at most $C\ell^C q^2\lambda^{-j}$ times
$$
 \begin{cases}
          \lambda^{-3}/a,& \lambda\le a,\\
          \lambda^{-4},& \lambda\ge a .
 \end{cases}                                                       \tag{9}
$$
For the first term use (6). For the second use the first
line of (3) just proved and heat (4). In particular when
$\lambda\le a$, the cost without differences is at most
$C\ell^C q^2(a^{-3}/\lambda+a^{-4})$.
With one difference the shifted product bound gives the
additional factor $C/\lambda$.

Integration of (9) gives $C\ell^C q^2/a$, or $C\ell^C q^2/b^2$
when integrating from $v$ since both cases are at most
$\lambda^{-4}$. For one or two output differences use heat (6)
on the early part. On the late part one may propagate in the
free equation with the extra source $\mathcal A_u(M_u-M_u^{(1)})$.
More precisely restart at $t/2$ with the bound on the value
just obtained. On that interval use the first and second
difference estimates at times $u$ with the weight
$(1+u)^{j/2}$ in a continuity bound on the full trajectory.
Put only one difference on the late free kernel, the remaining
one if present on the source. The unknown differentiated terms
contribute a factor $C q\sqrt r$ times the weighted bounds
by heat (4) and its differentiated version. The restart term
and (9) cost $C\ell^C q^2/a$ after weighting. This closes
the second estimate of (3). Splitting (8) at $v$ and using
the propagator composition for its first part proves (4).

## 4. Variation in a summable direction

Normalize $\|\delta X\|_1=1$. Let $Y_u$ be the varied reference
logarithms, with $\|\partial^jY_u\|_1\le C_j\lambda^{-j}$ by
heat (6). Write $\|\cdot\|_{1,2}$ for the sum of component
second norms in $Z$. For the varied random column
$\delta K_u Z$ we have
$$
       \|\delta K_u Z\|_{1,2}
               +\lambda\|\partial(\delta K_u Z)\|_{1,2}\le C .
                                                                    \tag{10}
$$
Indeed insert $(\delta\mathcal A_v) K_v Z$ in the relative
evolution from $v$ to $u$. At $l=\sqrt{1+v}$ its norm
$\|\cdot\|_{1,2}$ is at most $C l^{-3}$ by heat (5), (5) here
and the bounds on $Y_v$. Integrate, using heat (6) with
one output derivative for the second estimate. Hence
$\|\delta P_u\|_1\le C\lambda^{-3}$ by the two terms of
heat (5), (5) here and (10).

For $\lambda\le a$ apply this last estimate along the complex
line through the initial array, on the supremum ball of radius
$c_1/(\lambda\ell^2)$ used in §1. Subtract the value at the
origin. For $\lambda>a$ scale the field in its segment domain
and subtract the value at zero there. This gives
$$
 \|\delta P_u^{\rm rem}\|_1\le C\ell^C\lambda^{-3}
          \begin{cases}
            q\lambda/\sqrt a,&\lambda\le a,\\
            q\sqrt\lambda,&\lambda>a .
          \end{cases}                                               \tag{11}
$$
In the second case the gain shown uses Cauchy on the segment
domain at length $\lambda$ as in (6). The bound (10) applies
there to every fixed one-norm direction without a segment
condition on that direction. Integration costs $C\ell^C q/\sqrt a$.

Finally differentiate the evolution in (8). Besides (11)
the sources are
$(\delta\mathcal A_u)M_u$ and
$\mathcal A_u M_u^{(1)}(\delta X)$.
For the latter use the linear one-norm estimate above also
with one difference, of cost $C\ell^C\lambda^{-3}$
by the same heat estimate. Its integral is bounded by
$C\ell^C q/\sqrt a$. For the former, by heat (5) and (3)
for the values and differences, the bound is
$$
  C\ell^C\lambda^{-1}
       \left(q b_u^{-5/2}+q^2/a\right).
$$
Here $q/\sqrt{b_u}\le C/\lambda$. The term $q^2/a$
requires care for late $u$. In applying (5) to the
multiplication by the varied reference one gains the actual
factor $\|\partial Y_u\|_1\le C/\lambda$, but its time
integral alone could still cost $C r q^2/a$.
We retain that cost. In particular the precise conclusion
from these estimates for a general initial direction is
$$
 \boxed{\displaystyle
 \|\delta M_t\|_1\le
 C\ell^C(r^{-2}+q/\sqrt a+r q^2/a)\|\delta X\|_1 .}                \tag{12}
$$
The last term is not absorbed into the middle term when $r$
is much larger than $\sqrt a/q$. It is included in (3)
for all lengths.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
