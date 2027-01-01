# One side of the instanton exponent in a calibrated lattice pair

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We improve the exponent of
[Strip pair (6)–(7)](strip-pair.md). The real terminal action
on the whole group and on the charge-one patch need different
bounds. A uniform estimate of order $x$ **per site** in both
places would lose the instanton scale.

Use the massless AP fits of that note, including the same
saturations and the original vacuum, the ordinary periodic
comparison $T$ with no center twist, and the variable history
calibration $z_2=a Z_2$ of [Mass ratio (1)](mass-ratio.md).
Write $x$ for the terminal reference inverse coupling of
[Common (1)–(2)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
in the increasing scheme. Thus $\beta_0/x=1+o(1)$ uniformly
on the admitted histories. Set
\[
 S_x=\exp((\log\log x)^2),\quad
 t_0=x^{-1/2} S_x,\qquad
 x^{1/4}S_x^{-3/8}\le n=d/a_0<3x^{1/4}S_x^{-3/8}.
\]
Fix the test side $d$ for each such $x$ as in
[Variable pair §1](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-P-Band-and-pure-calibrated-magnetic-pair-lower-dec31.md).
The profiles have physical integral one. The choice of
$x$ can require a further common subsequence. We use the
absolute density and marked input bounds of Strip pair,
including the pre-ratio constants, the positive original
terminal marginal, the shifted mass comparison and the
common scalar estimates. The precise additional gauge
bounds used in this note are recorded in §1.

**Result.** For every $\epsilon>0$ choose the periodic
connection and the finite auxiliary parameters in the
order below. At every sufficiently large admissible $x$
the ordinary compensated pair on $T$ obeys
\[
           S_N\ge \exp[-(2\pi^2+\epsilon)x]                          \tag{1}
\]
uniformly in the admitted fine depths and selecting periods.
For this assertion one needs no test involving a higher
supercurrent product in the auxiliary theory. If, in addition,
the fixed-$x$ charge, comparison, reflection and shell
hypotheses of Strip pair §3 hold, the separated **AP** square
in the $Z_2$ units satisfies
\[
                 \xi_2\ge\exp[-(2\pi^2+\epsilon)x] .                \tag{2}
\]
We use a smaller tolerance in (1) when proving (2).
The assertions concern a lower estimate, with the
$\epsilon$-dependent choices made before the final delay.
They do not identify a prefactor, prove a matching upper
bound or show that the comparison inputs hold on an
already fixed numerical trajectory. In particular $x$
is not the bare inverse coupling sent to infinity at
fixed reference, and $\xi_2$ is not in fixed external units
when that reference changes.

## 1. Real terminal action

Here are the gauge data used from
[the prescribed action, pp. 36, 40, 42 and 45, (7.4)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf)
(PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb),
[Reset §2](../overlap_adjoint_20261205/overlap_occupied_reset_dec24.md)
and [First boxes (1)](../overlap_adjoint_20261205/overlap_division_small_dec24.md).
We check the implications of the explicit formula. The
existence of the repeated integration with the indicated
bounds is an input.

* In the defining representation put
  $r_p^2=\|U_p-1\|_{\mathrm{HS}}^2/2$,
  $s_p=r_p^2/2$, and take the Lie coordinate $k_p$
  from the anti-Hermitian part with the corresponding
  color norm. Then $|k_p|\le r_p$. For $T_j=-\mathrm i
  \sigma_j/2$ the norm squared is $1/4$. Count each
  unoriented plane once at a vertex.
* The real base action is a positive direct cost plus
  half the sum of squared transported row values on
  selected plaquettes. Below threshold the direct cost
  is $c_d s_p$, with $c_d>0$. Above it the cost stays
  nonnegative. When every $r_p<t_0$ all selectors are
  one, and at zero momentum in flat frames the squared
  row has matrix $(1-c_d)1$ on the six planes, with
  channel average understood. This last identity is the
  metric normalization $\widetilde H(0)=1$. Use bounded
  absolute coefficient sums with path and displacement
  moments, including channel shifts, uniform at the
  fixed initial data.
* The classical corrections are degree three and four
  contractions of transported $k$, and the loop term is
  quadratic. Each contribution is restricted by the
  original good tests on its full argument support.
  Use fixed classical sums per root and a loop bound
  $\Upsilon=x^{o(1)}$ per root, or just
  $\Upsilon t_0^2=O(1)$. The action in the real
  exponent is $\beta_0$ times the base and classical
  terms plus the unscaled loop term.

For all real links the full action is nonnegative for
large $x$ under these bounds with the per-argument sums
of the cited prescription. In fact a contraction in a
good term of degree $j$ is bounded by a constant times
\[
               t_0^{j-2}(r_{p_1}^2+r_{p_2}^2)/2 .
\]
Sum by each of these two arguments, retaining only the
restriction $r_{p_i}\le t_0$ after charging that argument.
Thus the total negative part is at most
\[
       C\{\beta_0(t_0+t_0^2)+\Upsilon\}
                              \sum_{r_p\le t_0}r_p^2 .
\]
For large $x$ the good direct cost absorbs this since
$\Upsilon/\beta_0\to0$. Dropping the selected squares
is legitimate even where neighboring selectors disagree.
Even with only per-root sums the crude loss
$C n^4(\beta_0 t_0^3+\Upsilon t_0^2)$ is $o(x)$ under
the stated subpower loop bound. Neither argument
requires a sign for the full occupied ket.

Consequently the ordinary compensated **empty** integral
on either test geometry is bounded in modulus by
$\exp(o(x))$. Here are the other costs. The stationary
scalar and graph, absolute regular sum and hit sum of
the disjoint gas cost at most $\exp(C n^4)$ as in
First boxes §1. The normalized reference wedge has norm
one. Discarding incompatibilities bounds the absolute gas
sum by the exponential of its total hit sum. These bounds
are on the real terminal arrays. For the scalar difference
between the two sides use the individual side estimate of
[Paired density §2](paired-density.md) with ordinary
preparation. Explicitly, if the difference per root is
bounded by $C e^{-c u_s}$ with
$u_s=(n_s/b_s)^{3/4}\ge u_0 M_{0,s}^{3/8}$, its total
cost in the logarithm is bounded by
\[
               C n^4\sum_s M_{0,s}^4 e^{-c u_0 M_{0,s}^{3/8}}
                                  =O(n^4).
\]
Use $M_{0,s}\ge3^s$, $u_0\ge1$, and absorb the fixed
step powers in the side comparison first. We require
these estimates with fixed initial constants as $x$ is
increased, or directly total logarithmic costs $o(x)$.
In particular the extensive scalar of the larger box
is evaluated **per site** and only on the smaller volume.
Finally $n^4\log n=o(x)$ by the displayed choice of side.
By Paired density (5) the same upper bound applies to
the ordered limit of the paired AP vacuum at fixed $x$.
The constant of that convergence need not be uniform in
$x$. The spin comparison then gives $|b|\le\exp(o(x))$
in Strip pair §3.

## 2. The action on a genuine charge-one patch

Use [Periodic band §§1–3](periodic-band.md). We use the
smaller radius $n^{-4}$ per link in this proof, so the
perturbation does not change the leading action coefficient.
Write $A_R$ for the clutched smooth connection in that
note. On its fixed unit torus set
\[
       I(A)=\frac12\int \sum_{\mu<\nu}|F_{\mu\nu}|^2
            =\frac18\int\sum_{\mu<\nu,j}|F_{\mu\nu}^j|^2.
\]
The index $j$ denotes coefficients on $T_j$. For any
$\eta>0$ choose first the amplitude $t$ of the three
constant exterior components sufficiently small, then
$R$ sufficiently small with $\rho=R^3$. We have
\[
                     I(A_R)\le 2\pi^2+\eta .                        \tag{3}
\]
Indeed the inner BPST field in
[Thermal charge one](../overlap_adjoint_20261205/thermal_charge_one.md)
has three radial and three tangential curvature components
of equal length $2\rho^2/(r^2+\rho^2)^2$ on orthonormal
planes in the unit quaternion norm. This follows by
differentiating the radial coefficient of the Maurer–Cartan
form there and using the factor two in the tangential
commutator. This norm is exactly the norm of §1 since
a unit imaginary quaternion represents $2T_j$ up to sign.
Its full-space integral is
\[
            24\pi^2\int_0^\infty
                      \frac{r^3\rho^4}{(r^2+\rho^2)^4}\,dr=2\pi^2 .
\]
With $z=r^2/\rho^2$ the remaining integral is half
the integral of $z/(1+z)^4$. The annulus $R<r<2R$
after cutoff costs at most $C R^4(\rho^2/R^4)^2=O(R^8)$.
The interpolation to the constant connection on $2R<r<3R$
costs $O(t^2 R^2+t^4 R^4)$, and the exterior costs at most
$3t^4/8$ by the three commutators $t^2[T_i,T_j]$. This
proves (3). For this fixed $t>0$ the periodic exterior
has the strict Weyl bound in Periodic band §1. Take $R$
small enough also for the opposite chirality bound there.
Neither parameter is sent to zero together with the
continuum cutoff.

On the chosen link patch the **full unit classical action**
is $I(A_R)+o(1)$. To see this, write $y=o/n$ in a smooth
chart. The plaquette coordinate at that vertex is
$n^{-2}F_{\mu\nu}(y)+O_R(n^{-3})$ by Taylor expansion of
the four transports, since the per-link perturbations cost
only $O(n^{-4})$. For example expanding a link along $\mu$
through second order gives the linear connection and half
the sum of its directional derivative and square, in a
consistent transport convention. Around the square the
single-direction terms cancel, leaving the two cross
derivatives and the commutator. Reversing all orientation
conventions consistently has no effect on the squared form.
Also $r_p^2=|k_p|^2+O_R(n^{-8})$ and
$n^{-2}/t_0\le S_x^{-1/4}$. All indicators are good
and every squared row is present.

For a row path of length $l$ staying inside a chart with
fixed margin, the transported curvature differs from the
oriented value at the anchor by $O_R((1+l)n^{-3})$.
This follows from the first derivative of curvature,
the transport bound and the perturbation estimate.
A finite cover supplies uniform margins for lengths up
to $c_R n$. Longer paths, including winding paths, have
summable exponential tails. Apply the stated path moments
and sum the row coefficients **with their signs**. The
leading value in the square is the flat zero momentum
matrix on $n^{-2}F(y)$. The error in that square is
$O_R(n^{-5})$ per vertex. Thus the direct and selected
terms together give the coefficient $1/2$ on
$n^{-4}\sum_{\mu<\nu}|F_{\mu\nu}(y)|^2$ by the normalization
in §1. The Riemann sum converges. The cubic and quartic
unit terms cost at most $C_R n^4(n^{-6}+n^{-8})=o(1)$.
The unscaled loop term costs at most $C_R\Upsilon=o(x)$.
These estimates use genuine transports and apply also
to plaquettes near chart seams by changing the vertex frames.

## 3. Combining the exponents

Choose $t,R$ as above before the initial ratios. Fix
the strip frequency, ratios, letter weight and delays
as in Strip pair. Use the comparison and stationary
estimates with these same choices. The gauge and scalar
factor on the patch after compensation is at least
\[
                \exp[-\beta_0 I(A_R)-o(x)] .
\]
Here the stationary scalar and period differences use
the same absolute bounds as §1. The remaining regular
exponential and mixed terms are already included in the
stripped lower bound of Strip pair §2. They must not
be estimated by subtracting a whole unnormalized error
from an exponentially small final answer. Integrate on
the patch **after** dividing the pointwise marked estimate
by its own positive determinant and restoring it on the
same links. The sign on the complement is the sign of
the original terminal marginal. With the actual link
volume this gives
\[
       S_N\ge \frac{1}{2 n^8 h^4}
           (c n^{-12})^{4n^4}
           \exp[-C n^4-\beta_0 I(A_R)-o(x)] .                       \tag{4}
\]
The factor $1/n^8=a_0^8/d^8$ is important when $a_0$
changes exponentially in $x$. Use physical profiles only
after computing the terminal matrix element in unit-torus
coordinates. The cost of all displayed prefactors in the
logarithm is $o(x)$, including the entire Haar restriction,
since $S_x$ dominates every fixed power of $\log x$.
Taking $\eta$ smaller than $\epsilon$, (3) and (4) prove
(1). For (2) use $S=b\,\xi_2$ in the ordered limits
of Strip pair §3 and $|b|\le\exp(o(x))$. All changes of
preparation and Ward errors go to zero at **fixed** $x$.
This proof never compares a power-law error at varying
$x$ directly to $\exp(-2\pi^2 x)$.

## 4. Conversion to a fixed mass prescription

Let $g_i$ be the two positive limiting reflected mass-sum
readings of Mass ratio (3), at a common regulator sequence
for this fixed $x$. The physical mass normalization of
the first scheme then gives
\[
            \xi_1=(g_1/g_2)\xi_2,\qquad
            \xi_1\ \ge\ (g_1/g_2)\exp[-(2\pi^2+\epsilon)x].
\]
Indeed at the common bare end each plus mark has the
same ratio $Z_1/Z_2$, and the two separated coefficients
carry the square of that ratio. This last formula keeps
the dependence on both Gram readings. Positivity for
each $x$ supplies no subexponential estimate in $x$ on
their ratio. At a fixed reference, a strict lower bound
on the separated square would give the physical
secondary differential of [Weight four (2)](weight-four.md).
We have not evaluated its coefficient in independently
fixed source units.
