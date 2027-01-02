# One physical polynomial for dispersion, chirality and tuning

## Common parameters and physical units

Use the [selected reference](vacuum.md) on equal periods
$D_0=3^i$ with $a_s=(n_0H_s)^{-1}$,
$n_s=D_0/a_s$, and $\beta_0=x_*$ in each interacting
orbit. The tuple is restricted by all the full-measure
requirements before increasing the periods. All copies
identified by components use the same solution.
The [two fitted readings](fit.md) on the entire held
output at level zero are $x_*$ for the normalized
gauge Hessian at $2\pi e_0$ and zero for the wave
remainder at $\pm\pi(1,1,1,1)$. For a simple summand
with $l=\dim L$ and trace index $\ell_L$,

$$
 \beta_{\rm bare}=\beta_N-2l\kappa>0,\qquad
 \lim_{N\to\infty}\frac{\beta_{\rm bare}}{\log(1/a_N)}
              =\frac{3\mathcal C}{8\pi^2},\qquad
 \mathcal C=\frac{2l h^\vee}{\ell_L}.
$$

For the defining octet calculation $l=3$,
$\ell_L=1$, $h^\vee=3$, giving $27/(4\pi^2)$.
The central torus has its [canonical kinetic
form](refit.md) with $g_0=\exp(-\log^2(1/a_N))$.
Take $m=0$ on the entire Lie algebra. The gauge
weight is the original compact convolution times
the real Wilson character, folded over the true
kernel on periodic links. All theta weights are one.
Use four antiperiodic spin returns. The temporal
one is the [ordinary closure](temporal.md), with
no constraint on the holonomy. Take the cutoff
limit at each selected fixed side before increasing
that side in all four directions. The reciprocal
time length tends to zero in this latter limit.
Neither a parity-trace denominator, a different
spatial spin structure, nor a fixed-spacing
thermodynamic state enters the prescription.

At every such cutoff the [bare cap](finite.md)
gives $1/2\le H_W^2\le49$ as quadratic-form
bounds and a common geometric locality estimate
for the sign. No support restriction is added
to an actual measured pushforward. The compressed
inverses on the common fine frame and both
stationary graphs in [the iteration](continuation.md)
are auxiliary calculations on that same integral.
The [physical norm](normalized.md) holds directly
at this mass for all continuation prefixes. The
[reflected defect](reflection.md) tends to zero
on its finite positive-time lists after the
original physical normalization. Every onset
needed there can be included with the increasing
class restrictions of the cutoff selection.

## The local mass and the two measurements

On a simple orbit use the excitation logarithm
$W$ of [the full response](refit.md). At zero mass
its same-type coefficient vanishes. The underlying
integer charge of a centered coefficient at fixed
links is its plus count minus minus count.
After arranging the reference into allowed ranks
the exact short rule is this charge modulo
$2h^\vee$. A scalar is neutral, each contraction
removes opposite charges and each stationary
projection preserves the rule. The constant
like-type pair has charge $2$ or $-2$, neither
zero modulo $2h^\vee\ge4$. This argument includes
the entire integrated logarithm. For example the
linear change of its two-slot part by held letters
$\ell_i+\iota_i$ (exterior multiplication and
contraction) contains

$$
 (\ell_1+\iota_1 W_2)(\ell_2+\iota_2 W_2)
                             +\iota_1\iota_2 W_4 .
$$

It is the derivative **after** division by the
full reference line. The derivative of that line
cancels the scalar component. The fourth degree
and all terms in earlier integrations feeding
these two degrees enter the [signed refit](refit.md).

The coefficient here is local. On a lifted
determining patch the correction can be removed
by relift, and the same projected coefficient
is extracted from each actual integral by
[the sector calculation](sectors.md). The remainder
on records that can see a period has norm per
root bounded by $C\exp[-c(n_s/b_s)^{2/3}]$.
At fixed physical observation level the two-slot
reading is a bounded functional of this norm.
The price of the mass conversion is $2/a_s$.
Thus this remainder goes to zero on increasing
cubes even after conversion. This assertion
concerns the charged **local coefficient**, before
pairing the long-distance state with a spectator.
For example in a quotient the summed source
phase can allow charge two. A charged boundary
amplitude or a nonzero vacuum one-point function
does not determine an added local term. In
particular we have not imposed invariance of the
summed state under a broken discrete rotation.

On the analytic kinetic refit let $u$ be the local
trial variable, $m=b_N^{\,c}(\lambda(u))u$ the
bare mass and $f(u)=\mu_0(u)/a_0$ the direction
read on the fitted logarithm. The factor of two
converting this coefficient to physical units
comes from the derivative $i\gamma_\mu/2$ of the
kinetic symbol. By the charged calculation,
$f(0)=0$, $|f'(0)-1|\le1/4$ and $|f|\le M_f$
on a fixed smaller disk of radius $r_*$. On
$|u|\le r_*/2$ Cauchy gives

$$
 |f'(u)-f'(0)|\le \frac{M_f}{r_*}
     \left[(1-|u|/r_*)^{-2}-1\right]
 \le 8 M_f |u|/r_*^2 .
$$

Choose the right side at most $1/4$. Integration
on segments gives
$\tfrac12|u-v|\le |f(u)-f(v)|\le\tfrac32|u-v|$
on that disk, also on every locally uniform limit.
In particular the local zero cannot become a
multiple zero. No oddness assumption was used.

Independently use the [two clover separations](separated.md)
and the [trace check](mass.md). The former uses
all prescribed multipliers and the original force,
product, Bianchi and equation defects. Its matrix
numerator is $m B$ and the denominator of the
summed squares is at least
$4\sum_{\substack{L\\\mathrm{separations}}}d_L^2$
at zero. The latter has
$\mathcal R(P)=m\mathcal R(D-P)$ and
$\mathcal R(D-P)\ge1/144$ on these positive-side
boxes, zero included. Here $P=D^*D$. Both use
the common folded physical integral. Hence
on the [signed neighborhood](tuning.md) of the
actual root the physical measurement and local
mass are related by

$$
 \frac{2\widehat m}{a_N}
 = 2f(u)\frac{b_N^{\,c}(\lambda(u))}{a_N}
                      \frac{u}{f(u)},\qquad
 \frac{b_N^{\,c}(0)}{3a_N}
 \le\frac{2\widehat m/a_N}{2 f(u)}
 \le\frac{3 b_N^{\,c}(0)}{a_N}
$$

on real parameters with the quotient extended at
zero. The interval can depend on the regulator.
The tangent at zero of the physical measurement
is $2 b_N^{\,c}(0)/a_N\ge 2(4/5)^N$.
This identifies the zeros including induced
interactions and fixes the additive term.
Neither denominator was inverted when proving
the profile or reflection estimates. On the
central directions the kinetic derivative is the
same and the mass is exactly $2m/a_N$. A finite
group has no such coordinate. The positive
residual used for sharp spectral tests requires
a further comparison. No estimate on a fixed
signed neighborhood of normalized continuum
integrals is presumed here.


## Equality coefficient by coefficient

For an ordered prescription $P$ use

$$
 \omega_N(P)=
 \frac{1}{I_G(1)}
 \int dU\,G_\beta(U)\!
 \int d\lambda\,e^{\lambda^T CD\lambda/2}\,
               {\bf E}_{\rm aux,meas\mid U,\lambda} P .
$$

Here $G_\beta$ is the product of the actual plaquette
weights, $dU$ is product probability Haar, and the
inner operation is the normalized conditional
gauge sampling, exterior substitutions and measured
kernel integrals. The latter are coefficient maps,
not probability distributions on fermions. Its
value on one is one at every supported field.
The sign of every coefficient is the ordered sign
in [the original integral](finite.md).

At fixed draws take unrestricted bare sources
$\rho$, measured left sources $\xi_b$ at widths
$b=3^j$, auxiliary sources $\zeta_l$ at levels
$l$ and their full column products $B_l$. With
$T_b=Q_b/\sqrt b$ put

$$
 v=\rho+
   \sum_{\substack{b\\\mathrm{measured\ widths}}}T_b^T\xi_b+
   \sum_{\substack{l\\\mathrm{observed\ levels}}}B_l^T\zeta_l .
$$

On real simple data the last sum uses the actual
wave factors. Before any centering the answer is

$$
 J(\xi) P_0(v;U),\qquad
 J(\xi)=\exp\!\left[-\tfrac12
    \sum_{\substack{b,b'\\\mathrm{measured\ widths}}}
                          \xi_b^T N_{bb'}\xi_{b'}\right].
$$

Here $P_0$ is the undivided bare polynomial and
$N_{bb'}$ is the ordered cross covariance in
[the retained-scale identity](block.md). Integrate
each noise backwards once. If several labels use it,
their linear forms add before the skew contraction,
giving precisely $N_{bb'}$. The auxiliary substitutions
give only the last sum in $v$. Thus in fully centered
coordinates multiplication by
$J^{-1}\exp(-v^TC^{-1}v/2)$ gives exactly
$\Phi(\Psi_\Pi;v)$ of [the common frame](frame.md).
There is no rank restriction. Specializing bare
directions and undoing the indicated contractions
gives the [equation, ordinary and incident terms](births.md).
In particular a source pair hitting a retained
output and a measured row is present even at a
shared site. The incident inverse is finite with
constant term one, and all changes act on the
full polynomial. The [top wedge](normalized.md)
cannot be discarded when an empty term is zero.

For renormalized lists use distinct label subsets
before any identification. Apply the actual
[profile columns](columns.md), the
[diagonal recursion](collisions.md) and its
full scalar Taylor operations, and on the free
part the [closed contraction subtractions](free_graph.md).
These extract linear combinations of the same
coefficients multiplied by functions of the joint
draws or by computed numbers. For incident products
the prescribed moving start is $t$, with its own
numerical inverses. For the profile and retained
marginal the start $N$ can be used by [the compact
two-start bound](radius.md). These two numerical
maps are compared, not identified termwise.
The comparison in positivity uses the exact same
$t$ insertion, followed by an error estimate on
the divided physical functional.

On the auxiliary chain the common-field
[comparison and canonical reduction](frame.md)
leave the original bare state on evaluation. At
stop $s$ the simple reference empty integral
after extraction is $e^{-u_s}\mathcal Z_{\rm ref}$.
The twisted integrals use the same reference
scalar with the change of scalar retained on
each. The central and component factors of
[the common denominator](normalized.md) multiply
numerators and denominators equally. On the measured
chain the next-step identity of [the continuation](continuation.md)
is an equality of the full polynomial measures,
with the sum of original and pulled rows taken
before link projection. Thus the sequence of
physical integrations, every possible retained
prefix and the evaluation of the reflected words
start with the same ordered coefficient. A heat
integral enters only the stated inequalities.
No alternative action is used as a physical source.

## Axial identity on this prescription

For the axial operation first rotate the centered
**coordinate** sources in $v$ at each fixed field.
The spin-blind columns $B_l,T_b$ intertwine
chirality and the transported orbit projectors.
An equation row involving $D$ is a specialization
**after** this operation. By [the original source
law](index.md) a simple orbit with angle $\alpha$
gives $e^{i\alpha\nu_{\mathcal O}}$. At
$\alpha=\pi/h^\vee$ this is $e^{-2\pi i P_A(c)}$
with the actual class and cover. Multiply the
phases before folding. Use equal angles on
permuted ideals. On a toral summand the flat
transport gives zero index. The surviving
rotations of the sum are those whose total phase
is one on each supported class. The untwisted
$SU(3)$ polynomial thus has the rule modulo six
including the sectors of excess six. For a given
external correction the answer is the corresponding
termwise law, with the same local data.

The signed projections on current and pair
readings intertwine the action by the charge
decomposition. Their inverses intertwine by
multiplication, including when the two mass
characters agree. In the collision recursion
the total character of a subset is the product
of its input characters. A scalar Taylor term
can be subtracted only in its neutral component.
This follows first on the reference in the
centered expansion and then on its numerical
counterterms in every sector. Raw prescriptions
carry the action conjugated by the exact
restoration of all specified pairs. Differentiating
uses the negative left divergence of [the original
kernel](block.md), the anomaly and the source
variations, including every incident derivative.
Gauge sampling and integration commute with these
finite coefficient operations. The separate heat
fit need have no axial symmetry. The functional
on which the defect tends to zero is the one
on which the axial identity already holds.
