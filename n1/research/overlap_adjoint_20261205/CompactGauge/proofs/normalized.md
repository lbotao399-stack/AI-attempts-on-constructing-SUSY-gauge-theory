# Integrated physical bounds on the selected cubes

## Common scalar and both sides of the pressure bound

Take the [fitted parameters](tuning.md), fixed group,
$D_0=3^i$, $a=a_N$, $n=D_0/a$, $V=n^4$ and $V_s=n_s^4$.
The spin character on the base is minus on **each** generator.
Use zero bare mass. Take the common full-measure choice and
then the depths and expanding periods of [the reference
lower bound](vacuum.md). All assertions uniform in the period
are on these periods past their respective cutoff onsets.

In the [empty count](count.md) first keep the untwisted
reference $R_N=\mathcal Z_{\rm ref} I^T_{1,1}(1)$, where
$\mathcal Z_{\rm ref}$ includes every simple copy. Let $u_s$
be the sum of the actual unmarked simple constants at stop
$s$, starting with $6V(\beta_{\rm bare}+\log w(1))$
**per copy**, followed by the [two shifts](fit.md) and
all other extracted scalars on that copy. At zero displacement
of the field the collar factor is
$w(1)=\int f(v)^2\,dv>0$. For the central torus $T$ write
$W_T$ for its upstairs face weight and use the rank $r$,
lattice covolume $u$, Gaussian width $g_0$,
Laplacian symbol $K$ and squared spin symbol $d_0(p)$
of [the affine sheets](toral.md). For a periodic function
$f$ let $\int f$ below denote its Brillouin-zone integral
with measure $d^4p/(2\pi)^4$. The unmarked central
constant can be taken to be

$$
 6V\log W_T(1)+3r(V-1)\log(\sqrt{2\pi}g_0)
 -3(V-1)\log u +rV\int(\log d_0-\log K).
$$

Denote it by $u_T$, zero when $r=0$. Indeed the logarithm
of the zero-sheet Gaussian mass is
$3r(V-1)\log(\sqrt{2\pi}g_0)-\log b_2$.
In $\log b_2$ the term $-2r\log n$ cancels the omitted
gauge modes in $r\log D_0(K)$, where the subscript on
$D_0(K)$ denotes zero shift. The antiperiodic spin grid
has no origin. The quadrature remainder has absolute value
at most a fixed $C$, and the relative error of the
zero-sheet return including the other sheets is at most
$C g_0$. In particular after onset

$$
          |\log I^T_{1,1}(1)-u_T|\le C'.
$$

For the product of simple groups the separate divisions in
[the heat comparison](comparison.md) and the four
[empty cuts](cut.md) give at **each** correction class

$$
 0\le \frac{J_{f,C}(1)}{\mathcal Z_{\rm ref}}
       \le 1+2^{-N/4}e^{C A_t}\le 2 .
$$

The lower sign here comes from the physical Pfaffian.
The constant $A_t$ is the retained-volume expression
of [the complete-line calculation](variation.md).
At each fixed period it is $o(N)$ by the moving stop.
For the empty classical central ratio use the same
translation if the action is trivial and the class is
zero, and the [suppressed-sheet bound](toral.md)
otherwise. The resulting upper bound is at most two
after increasing each onset. Empty products are one.
All relative counting coefficients depend only on
the original finite group data. Thus with $F$ the
component group and $\Gamma$ the covering kernel,

$$
  1\le\frac{I_G(1)}
       {|F|^{-3V-1}|\Gamma|^{3V-3}R_N}
 \le 4 \sum_{\substack{f\\\mathrm{based\ holonomies}}}
    \frac{|\Gamma|^3|H_f^0(\Gamma)|}{|H_f^1(\Gamma)|}
                                  |\mathfrak C_f|.
$$

The lower bound is just the trivial term. The empty
integral for a finite group is exactly
$|G|^{-3V-1}|\operatorname{Hom}(\mathbb Z^4,G)|$.

Subtract $(3V-3)\log|\Gamma|-(3V+1)\log|F|+u_T+u_s$
from $\log I_G(1)$ and divide by $V_s$. By the preceding
inequalities and [the unmarked induction](continuation.md)
the result lies between

$$
 -C_*H_s^{-4}-
 \sum_{\substack{0\le l<s\\\mathrm{steps}}}
 C'_{J_{l+1}}(1+\log x_{l+1})M_{l,s}^{-4}
 \qquad\text{and}\qquad C'_{J_s}(1+x_s),
$$

enlarging the constants over the fixed copies. Here
$H_s=a_0/a_s$, $M_{l,s}=a_l/a_s$ and $x_s$ may be the
largest center when bounding the errors. The bounded
log errors divided by $V_s$ cost at most $C H_s^{-4}$.
This calculation applies also at $s=0,N$. No scalar
from the twisted or comparison fit is substituted for
a physical reference scalar.

## Compulsory slots before any division

At a gauge field on the original support use $r_\pm$
for the complex dimensions of the two chiral kernels
of $D$. On each chiral space take the paired orientation
of [the occupied volume](frame.md). List the positive
kernel pairs before the negative ones and write $U$
for the matrix of their orthonormal columns. Put
$k=r_++r_-$. Both dimensions are even. With $F_I$ the
matrix of centered source rows in order $I$, the part
of the coefficient at this field is exactly

$$
 (-1)^{r_-/2}
 \sum_{\substack{L\subset I,\ |L|=k\\\mathrm{ordered\ sublists}}}
 \operatorname{sgn}(L,I\setminus L)\,
 \det(F_L U)\,\Phi_{\perp,I\setminus L}.
$$

The sign moves the chosen positions to the front
without changing either internal order. The last
factor is the coefficient on the remaining paired
lines evaluated with those remaining rows. Indeed
each empty plus mismatch contributes the top
two-form of sign $+1$, each filled minus mismatch
that of sign $-1$. Expanding their product on the
rows gives the determinant. On a nontrivial two-pair
block the three degrees carry
$c^2,cs\,i\sigma_2,-s^2$ with $c^2+s^2=1$.
They have bounded limits at both endpoints. Thus the
identity retains all arbitrarily small singular values,
all accidental opposite pairs, and every choice of
surplus rows. Field order and the raw contact
exponential of [the same calculation](frame.md)
act on this **whole** polynomial. For an equation
row $F_j=v^TD$ its restriction to the kernel is zero.
A noise or restored contact pairing uses up both its
positions and leaves the compulsory sublist to other
slots. None can supply a missing kernel column.

With only ordinary rows of plus chirality, no other spin
insertions and a singular contribution, necessarily
$r_-=0$ and $0<r_+\le |I|$. On one trivial simply
connected simple sheet $r_+$ then lies in
$2h^\vee\mathbb Z$ by [the lattice index](index.md).
For the defining $SU(3)$ sheet $h^\vee=3$. Four such
rows give zero there. Six require $r_+=6$, with no
remaining contact or noise. The normalized absolute
integral on that singular set, with any bounded
gauge-only spectator of modulus at most one, is at most

$$
                  [C\,7^{9/10}a^{10^{-9}}]^6 .
$$

Indeed at the moving stop the empty retained component
is bounded by the full vector norm of [the centered
ordinary rows](rows.md), in precisely those row units.
Restriction to a measurable set can only decrease its
integral. The fixed scalar conversion of each physical
row is included in $C$. The same argument on a simple
sheet at the lowest allowed nonzero untwisted index
uses $2h^\vee$ in place of six. For a negative index
interchange the two chiralities. In a corrected sector
use its actual orbit residue, which can permit two,
and the reference divisor. No statement on six
microscopic slots has been used for six renormalized
insertions or on an arbitrary cover.

For extra rows use the full partner sum and both
complete-line factors of [the positive identity](variation.md).
It bounds the integral of the norm, even when the
empty component vanishes. On a periodic central spin
origin retain its original four-slot integral. For
$q_0$ periodic colors and $k'$ used origin slots the
weight including the nonzero determinant is bounded by
$C(mn)^{2q_0-k'/2}D_0^{k'/2}$ for $0\le mn\le1$ by
[the mode computation](free_graph.md). At $m=0$ keep
the term $k'=4q_0$. Perform equation contacts with
the whole polynomial before omitting a constant mode
on an open line. This proves the saturation rule in
the presence of the central factors. We take no
individual integer-index projection through the
renormalized diagonal subtractions.


## Full coefficient norm at every measured width

Use the [physical continuation](continuation.md)
on a compact box $B$ containing all observations,
stencils, paths and endpoints. Retain the following
arguments and budgets.

* On the auxiliary history from fixed $s$ to zero
  take arbitrary joint Borel tests, centered coordinate
  slots and their specified raw conversions. At fixed
  levels the latter are finite sums of pairs with
  bounded row norms. Keep the compact $C^4$ profile
  list of clover currents and alternating pairs,
  diagonal preimages, scalar Taylor terms and both
  starts as specified in [the graph](graph.md).
  On central factors use [the central series](free_graph.md).
* Use the equation, noisy and noiseless ordinary lists
  of [the elementary integral](births.md) and
  [the central rows](free.md), with total radius $R$
  per kind. Include the centered digits, direct
  orders, four and six runs, rays and prescribed local
  columns. Keep the [incident contacts](incident.md),
  all previous rows and common births. Use the
  [gauge averages](graph.md) with total radius $R_g$,
  fixed measured grids and polygon products with
  common subdivision. The variation tests are on
  this joint graph. A varying stencil remains under
  its prescribed sum.
* At $0\le k\le J$, $3^J\le n/32$, include every
  continuation allowed by these budgets. Take the
  sum over label sublists of the coefficient variations
  times products of their radii, then the supremum
  over these lists. Use one total budget $\eta$ for
  the normalized composite profiles. Repeated even
  labels have distinct names before specialization.
  Retained coordinate sums are finite on this box.

We prove a bound $C_{B,s,R,R_g}$ for the maximum of
these norms over $k$ on the normalized integral,
with some $\eta>0$ independent of $D_0,N$. The constant
may depend on the fixed stencil and geometry bounds
and on the group.

For the simple product first fix the global data.
Write $\nu_{s,N}$ for the local profile measure in
untwisted units with the auxiliary coordinates open,
and $W$ for the graph map. By [the tile estimate](radius.md)
in the same units,

$$
       \|\nu_{s,N}\|_\eta\le C_{B,s}.
$$

Here the comparison uses the original insertions
at the moving start on both laws. Its full-array
error is paid at fixed period **before** taking
the $M$-th root of the bound for the array. The
change to $N$ uses both actual starts on the same
physical history.

At start $t$ with elementary variables present,
[the graph comparison](graph.md) has leading measure

$$
 \bar E\, W_*(\widehat Z E\,d\gamma_t)\otimes\nu_{s,N}.
$$

Here $\bar E$ is the scalar small-width gauge factor,
$E$ the retained gauge exponential, $\widehat Z$ the
replaced connector polynomial and $\gamma_t$ the
probability obtained from the norm of the unmarked
output. Its mass cancels by [the short network](network.md).
If this norm has zero integral the undivided marginal
at $t$ vanishes. Use an arbitrary invariant probability
there and the two-start bound to change that marginal.
By [the fourth orbit bound](births.md) and the
[remaining contacts](connectors.md) the first
factor costs at most

$$
 e^{C_B(R_g+R^2)} A_R,\qquad
 A_R=\sum_{\substack{b\ge0\\\mathrm{elementary\ degree}}}
             (2R)^b[C\sqrt{1+b}]^b/b! <\infty .
$$

Rotations preserve $\gamma_t$ and the bound uses
the integrated orbit majorant. The ratio of consecutive
terms in $A_R$ is bounded by $2 C R\sqrt{2e}/\sqrt{1+b}$
for $R>0$. Projection onto fewer observations decreases
variation. The error on the enlarged lists at fixed
period is bounded by

$$
 C_{B,s,D_0,R,R_g}\big(
 a^{10^{-9}/2}+H_N^{-1/12}+y^{-6}
                 +y^{-1/100}+ M_{s,t-1}^{-1/40}\big)
$$

by [the full iteration](continuation.md), with
$y$ the smallest final interacting center. Keep
this cost below one by onset. In the purely central
case omit all interacting factors and errors.


For a joint Borel stencil on toral and simple links
apply [the position expansion](continuation.md)
with $\alpha=1+\log n$, $K=\lceil(1+\alpha)^{24}\rceil$
independent samples per label. At gauge degree $b$ the
conditional central cost on a surviving sheet satisfies

$$
 C_{B,R}\exp\{C_{B,R} C_{D_0}a
        (1+\alpha^{13}+bK\alpha)\}
           \le C'_{B,R} e^b .
$$

Choose the onset to bound the constant term and
coefficient of $b$ in the exponent by one each.
Condition on the **same** sampled arguments of
the graph and integrate the conditional absolute
sum by Schwarz. The previous simple estimates
hold at every fixed value of the central data.
The sampled absolute weights cost $C_B^b$, so
summing gauge labels costs at most $\exp(e C_B R_g)$
in place of $\exp(C_B R_g)$. The integrated errors
in the position expansion are those of the iteration,
already summed with the conditional two-norm. This
order allows a variation test of both graphs together.
On translated ordinary sheets the [compact return](free_measure.md)
costs at most $C_{B,s,D_0,R,R_g}g_0^{1/3}$ after
absorbing fixed polynomial losses into $g_0^{1/2}$.
On sheets with $r_A<r$ use the fixed-period constants
for the origins and the additional $g_0^{3(r-r_A)}$.
A nonzero class has the harmonic exponential there.
These errors can all be made at most one, even on
lists of arbitrarily many labels.

Fold to the actual gauge arguments and average the
**whole** list with the component and connected
vertex rotations of [the counting law](count.md).
On a contractible observation choose one component
frame. Changes of frame act on the full tensor.
Lifting an open column with its vertex labels and
applying the corresponding isometry preserves its
norm. The component sum therefore costs at most
the finite sum of relative multiplicities in the
first section, since the common normalized empty
factor there is at least one. This proves the bound
at zero mass without any inverse eigenvalue criterion.

In particular the actual next-step polynomial uses
the old sources plus new ones pulled back by
$(Q')^T/\sqrt3$ and the multiplier
$\exp((\eta')^TC^{-1}\eta'/6)$. The noise coefficient
between widths $h,h'$ in the original row units uses

$$
 a\sum_{\substack{1\le l\le\min(\log_3 h,\log_3 h')\\
                    \mathrm{shared\ births}}} 3^{l-1}
               =a(\min(h,h')-1)/2 .
$$

There is no birth on the equation row or auxiliary
column. On the trivial adjoint part the coherent
fine row and shared-birth budget of [the central
estimate](free.md) are essential. The square sum
over separate widths alone fails to control their
mixed delta. Setting distinct labels to zero and
retaining the same draws gives every prefix and
continuation, with the same denominator. No bound
is multiplied once per measured step. Taking half
the radii gives a tail at most $2^{-b} C_{B,s,R,R_g}$
from degree $b$ on. For $p$ fixed positions a compact
joint $C^{10p+2}$ test is allowed by Fourier expansion
on a larger box. The coefficient bound
$C(1+|m'|)^{-10p-2}$ pays $(1+|m'|)^{4p}$ for
the $p$ separate profile norms and the shell count
$C(1+|m'|)^{4p-1}$. The series converges.

Include the new onsets with the finitely many class
bounds at each [cutoff selection](continuation.md),
then increase the cube only along the selected
periods. The bound passes to any common limit on
these tests by restricting to finite lists first.
No convergence of the profile measure or reflection
positivity of the physical sum was used in removing
the volume loss.
