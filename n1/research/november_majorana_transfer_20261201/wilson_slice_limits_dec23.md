# Local gauge-invariant Wilson source products on the thermal cube

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, D01, D02, D04, D06, D07 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [local (1)–(4)](wilson_slice_local_dec23.md) and
[pressure (1)–(4)](wilson_slice_pressure_dec23.md) through
**369929d0478c08c578f38f05445ebb036f04b7cc**.

## 1. The physical rows and their common limit

Keep the thermal $N^4$ action, $Z_1$, $|m|\le1/2592$ and
$a=(36\cdot3^j)^{-1}$, $d=aN=3^s$ of
[the target](wilson_slice_target_dec23.md), with either
$\beta=4\log N$ or $\beta=4\log(1/a)$.
Here the length restriction is enlarged as follows. Use
a fixed positive physical side $d\ge1$, or send $d$ to infinity.
The test positions lie in a fixed compact box inside a lift
away from the seams. For a fixed finite family of patch
covectors $h$ as in local §1, take the following rows at
independently summed positions, in order:
$$
           a^{3/2} h D_W(m)\lambda,\qquad
           a^{5/2} h\lambda,\qquad a^4 b .                           \tag{1}
$$
Here $b$ is a scalar invariant function of such a spatial
patch, continuous off a Gaussian null set. Include fixed
component matrices, either chirality, and the original
[equation self-contact correction (3)](wilson_critical_products_dec21.md).
Allow the covectors to differ between **all** slots. For
$h$ of growth at most degree $k$ and $b$ of growth at most
$2k$ the result holds in these domains:

* For $k=0$ there is no upper restriction on $d$.
* For $k=1$ allow $d\le a^{-D}$ for any fixed $D>0$.
* For any fixed $k\ge2$ allow $d\le a^{-D}$ for any fixed
  $0<D<1/2$.

For a product of smooth position tests write $f_i$ for
the spinor profiles of $p$ equations and $l$ ordinary
rows, $g_i$ for the profiles of $q$ scalars. Use $h_i,b_i$
for their indicated patch coefficients. With the Euclidean
adjoint metric, $h_i\cdot h_j$ is the **bilinear** product,
including all common faces in a single Gaussian expectation.
In field order the normalized limit vanishes unless $p=l$.
For $p=l$ it is
$$
 \boxed{\displaystyle
 (-1)^{p(p-1)/2}
 \det\!\left[\mathbb E_{\rm G}(h_i\cdot h_{p+j})
             \int f_i(X)^T C^{-1} f_{p+j}(X)\,d^4X
       \right]_{1\le i,j\le p}
 \prod_{i\ {\rm scalar\ slots}}
        \left[\mathbb E_{\rm G} b_i\int g_i(X)\,d^4X\right].}         \tag{2}
$$
Here $C$ is the original charge matrix. The empty determinant
and empty product equal one. For a joint smooth test expand
the determinant, identify the two arguments on each selected
diagonal, and integrate over the remaining independent
arguments. The limits are uniform in the mass choice, with
no mass selection. In particular the same formula holds
after taking the spacing limit first and then sending the
side to infinity on compact supports. The two-plaquette
orthonormal frame alone gives the exact identity matrix
of contacts already before integration on the links.

## 2. One mixed pair is a scalar observation

At fixed gauge links remove the equation block and use
Grassmann integration by parts, placing the equations first
with their permutation signs. No derivative hits a link
function. Each equation must consume a distinct ordinary
tag and gives a mixed contact. In the left exterior source
convention that entry is
$$
       -a^4\sum_{v\ {\rm common\ sites}}
          f_i(av)^T C^{-1} f_{p+j}(av)
                   (h_i\cdot h_{p+j})(v).                           \tag{3}
$$
It is a scalar of the type in (1), including on a shared
patch. Terms with leftover ordinary rows use the whole
undivided Berezin minor. This identity holds even on a
zero of the Pfaffian. It fixes the relative sign in (2)
by the ordered exterior determinant calculation of
[physical products §1](wilson_spatial_physical_dec23.md).
We need the joint limit of any number of ordinary and
scalar factors after this operation.

First use bounded product profiles of modulus at most one,
including cutoff-dependent profiles. Factor one $a$ from
each independent time sum. At fixed time an ordinary row
has spatial weights bounded by $a^{3/2}$, and a scalar
by $a^3$. Take a cube containing all the translated patches
of their support, of side $M$ in sites, with $aM$ bounded
above and below by positive constants. One can take the
entire spatial torus if the box plus its patch collar
requires it at fixed $d$. For $k=0$ take $P=1$.
For $k\ge1$ use pressure (1) on each occupied time.
In the stated range $\beta$ is bounded above and below by
fixed multiples of $\log(1/a)$ when $k\ge1$, and for $k\ge2$
$$
             \frac{M^3}{N^2\beta^{k-1}}
                \ \ge\ \frac{c\,a^{-1+2D}}{\beta^{k-1}}
                           \longrightarrow\infty .
$$
The error (4) there thus tends to zero uniformly at every
fixed degree, even after the time sums since each has
bounded physical length. The restricted joint insertion
is bounded by a constant per factor. The cutoff $P$ is
only a step in estimating the actual, unrestricted trace.

## 3. A small weighted square at a single time

Use $\rho=(T')^N/Z_1$. For each scalar after factoring
the time weight, replace the restricted multiplication
by the constant
$$
                a^3\sum_{x\ {\rm sites}}g(ax)\mathbb E_{\rm G} b
$$
times the identity, plus its difference from that constant.
The profile here includes the fixed time argument. The
difference $A$ has uniformly bounded operator norm and
$\operatorname{Tr}\rho(A^\dagger A+AA^\dagger)\to0$ uniformly
in these profiles. To see this before restriction, expand
the squared average. For two patches at periodic distance
tending to infinity the centered product tends to zero
by the separate-patch assertion of ordered slice (1) and
the uniform integrability argument of local §2. The same
moment bounds control all displacements. For distance
at most $L$ the absolute weight is at most
$C a^3(2L+1)^3$. On its complement the supremum of the
centered moment has upper limit tending to zero as
$L\to\infty$, by choosing a contrary sequence. This proves
the assertion before restriction. The squared change
on restriction is bounded by
$$
 C(1+\beta)^{2k}\operatorname{Tr}\rho(1-P)
      \le C(1+\beta)^{2k}
                 \|(1-P)G\|_{2N}/\|G\|_{2N}                         \tag{4}
$$
for $k\ge1$, by one marked half in the trace. For $k=0$
it is zero.

For one ordinary restricted row $A$ use local (1) on
its unrestricted version, since the spatial profile
has bounded counting norm. By the same argument as (4)
the two-weight square of the change is negligible.
Thus for **either** a scalar difference or an ordinary row,
with $r=\tau_j/\tau_i$ in the physical eigenbasis,
$$
 \lim_{u\downarrow0}\limsup_{a\downarrow0}\ \sup
     \sum_{\substack{i,j\ {\rm states}\\|\log r|\le u}}
                     (w_i+w_j)|A_{ij}|^2=0,\qquad \|A\|\le C .       \tag{5}
$$
The supremum includes all allowed mass and volume choices
and all the above unit profiles. For the fixed-volume case
use a box that fits. The scalar constants are already
evaluated and do not count as insertions in what follows.

## 4. Use the longest empty time interval

For a fixed positive number $n$ of remaining factors,
assign coincident times first in the error bound. Their
total contribution after the independent time sums is
at most $C^n n^2 a$ by the joint coherent bound and
counting, including before the scalar expansion.
For distinct times let $l$ be the least cyclic spacing
in lattice units, with $l=N$ for a single time. Place
the trace cut so that a longest empty interval ends at
$A$. Its left length is at least $N/n$, and the right
length is at least $l$. With $v=\min(l,N/4)$ define
$$
                   Y=\rho^{1/2-v/N} A\rho^{v/N}.
$$
Its Hilbert–Schmidt norm satisfies
$$
 \begin{aligned}
 \|Y\|_2^2
     &=\sum_{i,j\ {\rm states}} w_i^{1-2v/N} w_j^{2v/N}|A_{ij}|^2\\
     &\le \sum_{\substack{i,j\ {\rm states}\\|\log r|\le u}}
                     (w_i+w_j)|A_{ij}|^2+2 C^2 e^{-2vu}.           \tag{6}
 \end{aligned}
$$
Indeed $w_j/w_i=r^N$, and both $2v$ and $N-2v$ are
at least $2v$. The mass of the full two-weight measure
is at most $2C^2$. Hence this norm tends to zero uniformly
if $l\to\infty$ by (5), taking $u$ fixed first.

Only a fraction of these density powers may be available.
Interpolate as in [spectrum (4)](wilson_slice_spectrum_dec23.md),
now with unequal sides. For $\theta=1/n$,
$$
 \|\rho^{\theta(1/2-v/N)} A\rho^{\theta v/N}\|_{2/\theta}
             \le C^{1-\theta}\|Y\|_2^\theta .                       \tag{7}
$$
The analytic family uses the two displayed exponents with
complex parameter in place of $\theta$. Imaginary powers
are unitary on the support. Its left length costs at most
$N/(2n)$ and its right length at most $l$. For one time
both together use $N/2$ of its single interval. All residual
powers have total exponent $1-\theta/2$, precisely the
remaining Hölder allowance, and every other factor costs
at most $C$. Thus each such trace tends uniformly to zero
for $l\to\infty$. This also applies when the largest gap
ends at a scalar difference.

For explicit summation use $l\ge\lceil a^{-1/2}\rceil$
for (6)–(7). The omitted assignments, including a pair
close across a seam, have physical counting weight at
most $C^n n^2 a\lceil a^{-1/2}\rceil$. One can do this
before expanding the scalars, using the initial number
of factors. Removing constant times only increases the
least cyclic spacing. All surviving terms therefore have
no ordinary factor and every scalar replaced by its constant.
The bounded product of constants can be summed over the
omitted assignments as well, with the same vanishing error.
This proves the uniform comparison to the corresponding
**discrete** scalar means for bounded product profiles.
Riemann summation for smooth profiles gives (2).

## 5. Entire series and joint test distributions

Use exterior radii with sum at most $R$ and commuting scalar
sources with total absolute size at most $R$, with factorials
on their repetitions. Sum absolute weighted coefficients.
The restricted time sums in §2 have a majorant
$\exp(CR+C R^2)$ after changing $C$, since an ordinary
row costs $C$, a scalar costs $C$ and each mixed pair
costs $C$. This follows by expanding the mixed exterior
exponential at fixed links before evaluating each product
as a trace. For the error (4) of pressure, the same series
with a factor for the number of occupied times is bounded
by
$$
           C_R\exp[C_R(1+\beta)^k]\,
                         \|(1-P)G\|_{2N}/\|G\|_{2N}
$$
when $k\ge1$. The factor for the number of insertions is
absorbed by doubling the radii. This expression tends to
zero in the stated ranges. The same majorants hold on every
larger fixed radius, so tails beyond degree $j'$ at radius
$R$ cost at most $2^{-j'}$ times the bound at $2R$.
This proves convergence of the entire series to the discrete
comparison in the absolute coefficient norm, also for
countably many summable tags. With fixed smooth profiles
the mixed entry is the negative of the continuum integral
in (2) times its Gaussian coefficient, and the scalar
linear exponent is the sum of the means there.

At fixed degree apply the joint Fourier argument of
[physical products §1](wilson_spatial_physical_dec23.md),
blob **d229f49e979bf3233a58ba14cf54a13748bad126**.
The absolute Fourier sum on a larger compact box is bounded
by a fixed constant times the largest uniform norm after
applying $(1-\Delta)^4$ to any subset of the independent
four-dimensional arguments. Here $\Delta$ is the ordinary
Euclidean Laplacian in the indicated argument. The tail
outside a growing frequency cube tends to zero uniformly on
that unit ball by the summable product of inverse weights.
Apply the bounded-profile estimates to the whole sum
and Riemann convergence first on every finite set of modes.
This gives (2) uniformly on those test balls, including
overlapping collisions and tests meeting the diagonals.
No regularity of the cutoff frame beyond local §1 was used.
Deleting a label, conjugating the coefficients or permuting
the original fields with their graded signs commutes with
the comparison because the same pairing and evaluation
rules apply on every sublist.

The theorem includes the local two-face frame, its products
with the local magnetic readings and the bare $F_{ij}/g$
as a coefficient at the weights in (1). The normalized
physical current $a^{1/2}S_\nu/g$ has a different site
factor. The proof gives no estimate absorbing its extra
$a^{-2}$ per slot, no lower signal estimate at a Ward
root and no nontriviality of the contact limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
