# The central adjoint at arbitrary observation depth

## The actual rows

Keep the four spin cuts, flat component identifications and
[affine logarithm sheets](toral.md). At side $D_0=3^i$ write
$n=D_0/a$, $a=a_N$. Work first at $m=0$ or $0\le mn\le1$.
There are no rows in this argument if the Lie center vanishes.
On a fixed sheet use the canonical physical curvature $X/(g_0a^2)$
for the corrected toral logarithm $X$ and the physical gluino
$\lambda/(\sqrt2 a^{3/2})$. Multiplication by $a^2$ on a field
passes to the counting two-norm convention. In those units put
$Y=X/g_0$, $\psi=\sqrt{a/2}\lambda$. In the Gaussian comparison
the two field-order covariances on the nonzero modes are

$$
 P=d_1(d_1^*d_1)^+d_1^*,\qquad
 S=-\tfrac a2 D_m^{-1} C^{-1}.
$$

Here $+$ in the first expression is the inverse on the orthogonal
complement of the kernel and zero on the kernel. The second
expression omits spatially and temporally constant spin modes
when they occur. Use their exact polynomial below. Centering
the ordinary source removes the corresponding $-a C^{-1}/2$
from its field covariance at zero, and the reverse conversion
is made on the full list. For $m>0$ use the dilation and
mixed contact of [the charged calculation](refit.md). In
particular the centered propagator after undoing the dilation is
$-a(1-D)D_m^{-1}C^{-1}/2$. These shifts have the same upper
bounds. Equations use the complete [self and mixed
entries](spectral.md) in their original units.

The [digit routes](means.md), the four and six runs of
[endpoints](endpoints.md), shifted rays, retained widths,
corner stencils and clovers all use parallel transport.
Continuous torus links drop out of the adjoint transport.
On the trivialized patch the transport on the central summand
is just the endpoint change of parallel frame. With a seam
use the full spin and diagram transition. Treated as local
frame tensors the link-dependent central columns of the
adjoint are thus deterministic conditional on component data,
except for explicit curvature insertions. Restore the vertex
variables jointly by [the sector protocol](count.md).

For the physical observation with $h=3^k$ put
$v_h=(ah)^2 Q_h^T f_h$ where $f_h$ is the original counting
column at that width. Use the entire sum $v=\sum_{h}v_h$
over the widths of **one** tag before extracting its coefficients.
For the equation and ordinary tags the fine arguments are
$a^{-1/2}v^T D_m$ and $\sqrt a\,v^T$, respectively, in lattice
variables. For a noisy tag the independent injection at level
$l$ in the original fine space gives

$$
 u_l=\sqrt{a3^{l-1}}\!
        \sum_{\substack{k\ge l\\\mathrm{noisy\ widths}}}v_{3^k}.
$$

Indeed write $Q_{k:l}$ for the product from $l$ to $k$.
Backward transport of $(a3^k)^{5/2}f_{3^k}$ gives the
factor $3^{-(k-l)/2}Q_{k:l}^T$. The injection has factor
$1/\sqrt3$ and the isometric lift $Q_{3^l}^T$ composes
on the same paths. Thus the $C^{-1}$ pairing of two such
rows, summed over $l\ge1$, has coefficient
$a(\min(h,h')-1)/2$ between widths $h,h'$. In particular
there is **one** random list, not a new one per observed width.
Translation of the scalar sequence by $j=k-l$ has two-norm
at most one, giving

$$
 \left(\sum_{\substack{l\ge1\\\mathrm{births}}}\|u_l\|^2\right)^{1/2}
 \le\frac1{\sqrt3-1}
 \left(\sum_{\substack{h\\\mathrm{noisy\ widths}}}
                         (ah)^5\|f_h\|^2\right)^{1/2}.
$$

This calculation uses no simple-factor estimate. It also
applies to simple factors at fixed links. Fine-only rows and
equations have no birth. At joint observations with further
arguments, sum the rows for each common birth before pairing,
and include the incident mixed contact before any projection.

## The coherent component of a measured test

On the torus use the actual counting norm $\|v\|_2$ for
the total parallel profile, as well as the preceding noise
budget. This norm can be evaluated without any continuous
gauge variables. The finite width hierarchy can equivalently
be given with orthogonal detail coordinates. Write
$P_k=Q_{3^k}^TQ_{3^k}$, $0\le k\le J$. Then
$P_0=1$, $P_lP_k=P_{\max(k,l)}$, and

$$
 \|v\|_2^2=\|P_Jv\|_2^2+
   \sum_{\substack{0\le k<J\\\mathrm{levels}}}
                \|(P_k-P_{k+1})v\|_2^2 .
$$

In this equality the data entering the detail at $k$ are the
sum through $k$, since all later terms are killed. For arbitrary
within-cell profiles one can instead use the first expression
directly. If the same physical test is represented repeatedly,
use its actual sum. For separate tags of width costs $c_l$
one may also sum $\sum_l r_l c_l$ with the label radii. Thus
all original physical rows and every finite linear combination
are available in the norm. Restriction to earlier observations
means setting the **new arguments** to zero, including before
coalescence into an existing label.

There is a precise obstruction to importing the stronger
independent-root estimate to a trivial adjoint. Take $U(1)$,
a common physical cell of volume one tiled by $J$ successively
finer widths in the lift, and a unit spin component. On each
grid in the cell take $f_h=1/\sqrt J$ in that component, zero
outside. Choose widths dividing the side, which is possible
on the declared ternary grids. Then

$$
 \sum_{\substack{h\\\mathrm{widths}}}(ah)^4\|f_h\|^2=1,\qquad
 v_h(x)=a^2/\sqrt J,\qquad \|v\|^2=J .
$$

With a dual component pairing to one under $C^{-1}$ the
equation-ordinary contact is exactly $J$. This holds even
without noise or any gauge observation. In a multiscale
width-only bound the missing factor for these data is
$\sqrt J$ per tag, also sufficient by Schwarz. Equivalently
one can split the input into the orthogonal data above
and its kernel in the fine field, retaining all the birth
rows on the kernel. The sum of squared **independent**
width costs alone does not give a uniform bound on this
group. The source topology on elementary physical tests
used here keeps the parallel component. For one width,
and for separate labels with summable radii, the existing
cost suffices without any increase. No modification is
made on the semisimple summand.

## Bounds on a compact physical support

Let $B$ be the fixed finite union of compact test regions,
with stencils included. Use a lift inside a period, with a
fixed margin. Bounds below are uniform as $D_0$ increases
with this lift fixed. At any one period use a finite smooth
partition across charts, retaining signs on overlap.
On the nonzero momentum mesh
$p=(2\pi/D_0)(j+\varphi)$ the spin multiplier has norm at
most $C/|p|$ by [the free pole](finite.md). This also holds
for centered spin and for nonnegative $mn\le1$. There is
a finite list of shifts, hence at most $C(D_0 R)^4$ modes
through radius $R$ whenever that set contains a nonzero
mode. Consequently the restriction of $S$ at both ends
to $B$ has norm bounded by $C_B$. In fact above frequency
one use Plancherel, below it use the absolute kernel
sum $C D_0^{-4}\sum_{0<|p|\le1}|p|^{-1}\le C'$ in physical
volume units. The local counting kernel equals $a^4$ times
this physical kernel.

More precisely its Schatten five-norm, the fifth root of the
sum of fifth powers of singular values, is bounded by $C_B$.
On each dyadic shell $R\ge1$ use operator norm $C/R$
and squared Hilbert–Schmidt norm at most
$C_B D_0^{-4}\sum_{|p|\le2R}|p|^{-2}\le C_B R^2$
omitting zero, by restricting the first end alone. Thus the
fifth power costs $C_B/R$ on a shell, with summable fifth
roots. At low momenta use the same second moment.
An order-$a$ contact on $O_B(a^{-4})$ sites costs at
most $C_B a^{1/5}$ in this norm. In the cells below
the zero modes are kept outside this argument.

Here are the position estimates also used for local products.
For either edge let $K_e(x)$ be the physical kernel,
$w_e=3$ for spin and $4$ for curvature, and use differences
$\Delta_a$ with the physical divisor $a$. For any fixed $j$,

$$
 |\Delta_a^j K_e(x)|\le C_{B,j}(|x|+a)^{-w_e-j}.
$$

For the proof divide the periodic momentum zone into dyadic
annuli of radius $R$ with a smooth periodic last cutoff.
The multiplier and its derivatives of order $l$ on a shell
are bounded by $C_l R^{w_e-4-l}$ by the rational projection
symbol using $e^{iap_\mu}-1$, or the free overlap formula.
In particular $m/a\le1/D_0$ is bounded by a constant times
every nonzero shell radius. At the lowest shell containing
modes a fixed enlargement and direct counting suffice.
Higher shells give
$C_{j,M} R^{w_e+j}(1+R|x|)^{-M}$ by Fourier integration by
parts with $M>w_e+j+4$, and periodization with the actual
phase. The image sum off the principal chart is bounded by
the same summable estimate with the distance to the nearest
image. Summing in $R$ gives the result. A shifted contact
obeys this bound too. Changing the finite shift at fixed
mass changes the kernel on a smaller interior chart by a
smooth remainder bounded with every prescribed difference.
Indeed the principal integral is identical and only the nonzero
images and the finitely many bottom shells change.

For a smooth test $\phi$ in a ball of radius $r\ge a$,
summation by parts in the largest frequency coordinate
bounds its sampled transform by $C_k r^4(1+r|p|)^{-k}$
times $\max_{l\le k}r^l\|\Delta_a^l\phi\|_\infty$.
Consequently

$$
 \left|a^4\sum_{\substack{x\\\mathrm{sites}}}
        K_e(x)\phi(x)\right|
 \le C_k r^{4-w_e}
        \max_{l\le k}r^l\|\Delta_a^l\phi\|_\infty,\qquad k>w_e+4 .
$$

This last estimate avoids taking absolute values inside the
position sum for a curvature contact. A finite offset or
an extra derivative gives the corresponding estimate with
the increased weight. The same Fourier bounds prove convergence
of the distributional pairings, by truncation first to bounded
frequencies. In the trivial component the limiting physical
multipliers for $m/a\to0$ are

$$
 \frac{p\wedge\iota_p}{|p|^2}\quad(p\ne0),\qquad
 \frac{i\gamma\cdot p}{|p|^2}C^{-1},
$$

where $\iota_p$ is contraction in the Euclidean metric.
The first multiplier is zero on the harmonic component.
The spin sign uses the positive Berezin exponent.
The mesh converges first to Fourier series at the prescribed
period and then to Fourier integration on four-space.
For bounded compact two-norm data the low-frequency loss of
the spin line below $\epsilon$ is at most $C_B\epsilon^3$,
also on the mesh without a zero. High frequencies above $R$
cost $C/R$. This gives the bilinear convergence for converging
step profiles by density. No limit is asserted on an arbitrary
sequence of unrelated cutoff-dependent profiles.
