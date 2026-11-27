# A positive physical Ward reference determinant for every prescribed period N >= 9

26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `b08_fixed_rate` research agent.
Issue 104 / Issue 149; Wilson–Majorana B08.
Current main: `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
Original physical condition: Claude Code, `claude-fable-5-2`, PR75.

**New result.** The complete fixed-period reference amplitudes calculated
in PR81 have a strictly positive Ward determinant for every `3|N`,
`N>=9`, and every mass in the original interval. Equation (28) gives an
explicit lower bound, and (30) gives a positive bound for the scaled
determinant throughout every bounded scaled-mass interval. The complete
reference Ward numerator is strictly positive at nonnegative mass,
including the upper endpoint `m=0`.

These are exact analytic statements about the reference amplitudes,
without taking a large-period limit. They do not prove the physical
determinant margin at a positive fixed output coupling. The full compact
reference identification retains its original fixed-period weak-coupling
order. No actual trajectory or source comparison is inferred from it.

## 1. Inputs, physical condition, and reference identification

The complete original currents, probe, charge matrix and traces are those
of [PR75]. Retain all four spinor and three adjoint-color coordinates,
all six clover planes and their four leaves, periodic compact links,
spatially periodic and temporally antiperiodic gluino, and

\[
 I=[-1/2592,1/2592],\qquad 3\mid N,\qquad t=N/3.
 \tag{1}
\]

The original full probe is `chi`, and the three sinks are
`chi`, `partial_0^c T_0`, and `partial_0^c S_0`. The two original
contractions are `tr(C .)` and `tr(C gamma_0 .)`. In particular,

\[
 \delta_N=c_1\tau_2-c_2\tau_1,
 \qquad
 \mathfrak m_N=\frac{s_2\tau_1-s_1\tau_2}{\delta_N}.
 \tag{2}
\]

The reference subscript `0` below has the same purpose as in the
[terminal comparison theorem]: it identifies reference amplitudes,
not another mass derivative. Precisely, at each fixed `N` and `m in I`,

\[
 (c_{i,0},\tau_{i,0},s_{i,0})
 =\lim_{g\downarrow0}g^{-2}(c_i,\tau_i,s_i),\qquad
 \delta_{N,0}=c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0}.
 \tag{3}
\]

Their existence, complete compact normalization and exact finite
Fourier representation are [PR81], sections 1–2, equation (4), with
the compact-residue input from [PR76]. This identification includes the
regular flat and central holonomy sectors of the original Haar integral;
it does not fix a holonomy or omit its constant curvature. The present
proof starts from that established reference formula. It proves neither
a rate uniform in `N` for (3) nor a lower bound conditional on every
individual flat holonomy.

Exact source pins are in `source_registry.json`. The essential new
calculation is the finite-period positivity of the full double momentum
sum, which was not supplied by the large-period limit in PR81.

## 2. Every spatial momentum and both thermal images

Sum over the entire spatial grid
`boldsymbol k in (2 pi/N) (Z/NZ)^3`. For a nonzero grid momentum, use
the existing Wilson dispersion variables

\[
\begin{gathered}
 h_i=\cos(k_i/2),\qquad
 w=\sum_{i=1}^3(1-\cos k_i),\qquad
 S^2=\sum_{i=1}^3\sin^2 k_i,\qquad b=1+m+w,\\
 \cosh\omega_b=1+w,\qquad
 \cosh\omega_f=\frac{b^2+1+S^2}{2b}.
\end{gathered}
\tag{4}
\]

Both energies are positive for a nonzero spatial mode and `m in I`.
More generally the algebra below applies for `m>-1`. Indeed `b>0`,
and `2b(cosh omega_f-1)=(b-1)^2+S^2`. In that range a zero fermion
energy would require zero spatial momentum and `m=0`; spatial doubler
zeros would require `m=-2,-4,-6`.

To make the image signs explicit, the periodic boson kernels used below
are

\[
 G_+(t)=
 \frac{e^{-t\omega_b}+e^{-(N-t)\omega_b}}
      {2\sinh\omega_b(1-e^{-N\omega_b})},\qquad
 G_-(t)=
 \frac{e^{-t\omega_b}-e^{-(N-t)\omega_b}}
      {2\sinh\omega_b(1-e^{-N\omega_b})}.
\tag{5}
\]

Thus `G_-` is positive at `t<N/2`; the actual central time difference
satisfies `partial_0^c G_+=-sinh(omega_b) G_-`. The antiperiodic
fermion entries are

\[
\begin{aligned}
 U(t)&=\frac{e^{-t\omega_f}+e^{-(N-t)\omega_f}}
                 {2b(1+e^{-N\omega_f})},\\
 H(t)&=\frac{e^{-t\omega_f}-e^{-(N-t)\omega_f}}
             {2b\sinh\omega_f(1+e^{-N\omega_f})},\\
 Y(t,-\boldsymbol k)
   &=U(t)\gamma_0+iH(t)\sum_i\sin k_i\,\gamma_i
                   +(b-\cosh\omega_f)H(t)I.
\end{aligned}
\tag{6}
\]

Every image in (5)–(6) is retained. At separated integer times these
are exact temporal Fourier sums, not continuum replacements. The
electric clover numerator has a polynomial quotient supported at time
distances at most one. We therefore require `3<=t<=N-3` when also
taking the central difference. At `t=N/3` this holds for `N>=9`.
The period `N=6` is excluded from this theorem; its shifted clover
contact is not discarded.

The two clover strengths used only to display the scalar contraction
calculation are denoted `E` and `B` in the next formulas. They are not
new fields or a replacement of the original defect `B_0`:

\[
\begin{aligned}
 E&=\sum_i h_i^2\bigl[\sinh^2\omega_b
                -2(1-\cos k_i)\cosh^2(\omega_b/2)\bigr]\\
  &=(w+2)\sum_i h_i^2\sum_{j\ne i}(1-\cos k_j),\\
 B&=\sum_{i<j}(h_j^2\sin^2 k_i+h_i^2\sin^2 k_j).
\end{aligned}
\tag{7}
\]

The first line is the negative electric diagonal of the analytically
continued clover Gram matrix. The magnetic diagonal gives the second
strength. Direct expansion gives the useful nonnegative identity

\[
 \boxed{
 E-B=\sum_{i\ne j}(1-\cos k_i)
           [w+1-\cos k_i]h_j^2\ge0,
 \qquad E\ge B\ge0.}
\tag{8}
\]

The fermion scalar coefficient obeys a second exact identity:

\[
 \sinh^2\omega_f-(b-\cosh\omega_f)^2=S^2,
 \qquad
 \left|\frac{b-\cosh\omega_f}{\sinh\omega_f}\right|\le1.
\tag{9}
\]

No comparison between `omega_b` and `omega_f` is assumed.

## 3. Full spinor trace calculation

The next table records the complete two traces of the undifferentiated
sink against the original full `chi` probe, for one nonzero spatial
momentum before the factor `N^(-3)`. Write
`M=b-cosh omega_f` in this table only. The scalar, temporal and spatial
spinor entries remain exactly those of (6):

\[
\begin{array}{c|cc}
\text{sink}&\operatorname{tr}(C\,\cdot)
             &\operatorname{tr}(C\gamma_0\,\cdot)\\ \hline
\chi
 &12(B-E)G_+MH
 &12[(E+B)G_+U+2B\sinh\omega_b\,G_-H]\\
T_0
 &12[EG_+U+B\sinh\omega_b\,G_-H]
 &-12EG_+MH\\
S_0
 &12(B-E)G_+U
 &12(E+B)G_+MH.
\end{array}
\tag{10}
\]

These follow by contracting all 36 pairs of clover planes in the
four-dimensional spinor trace. At the boson pole the electric curl
entries are `i h_i sinh omega_b` in spatial slot `i` and
`-cosh(omega_b/2) sin k_i` in the temporal slot. The magnetic curl
entries on plane `(ij)` are `h_j sin k_i` and `-h_i sin k_j`.
The electric–magnetic contraction against the spatial fermion entry
is `B sinh omega_b G_-H`, with the positive sign displayed in (10).
The factor twelve is the spin trace factor four times the three
adjoint colors. The complete symbolic contraction is verified by the
accompanying program.

For compact notation in the positivity proof, set `h=N/2-t`. For
each nonzero momentum define positive weights and three time functions

\[
\begin{gathered}
 p=\frac{3}{N^3b\sinh\omega_b
                   \sinh(N\omega_b/2)\cosh(N\omega_f/2)},
 \quad a=\frac{b-\cosh\omega_f}{\sinh\omega_f},
 \quad r=\frac{\sinh\omega_b}{\sinh\omega_f},\\
 x(h)=\cosh(\omega_bh)\cosh(\omega_fh),\qquad
 y(h)=\sinh(\omega_bh)\sinh(\omega_fh),\qquad
 z(h)=\cosh(\omega_bh)\sinh(\omega_fh).
\end{gathered}
\tag{11}
\]

These are scalar functions used to evaluate the existing traces, not
additional source or field coordinates.

### The complete spatial zero mode

PR81's compact reference has electric clover covariance `-2/N` and
magnetic covariance `1/N` on each of the three respective planes.
It combines the nonconstant electric contribution `-3/N` with the
constant compact-curvature contribution `1/N` on every plane. Both
parts are required.

Include this mode in every sum below by the following separate values:

\[
\begin{gathered}
 b=1+m,\quad \omega_b=0,\quad\omega_f=|\log(1+m)|,\\
 E=2,\quad B=1,\quad r=0,\quad
 p=\frac{6}{N^4(1+m)\cosh(N\omega_f/2)},\quad
 a=\operatorname{sgn}(m).
\end{gathered}
\tag{12}
\]

At `m=0` use `a=0`. Since `z=0` there, all expressions extend
continuously. In particular the four undifferentiated entries are
`c_1=-12 scalar/N^4`, `c_2=36 U/N^4`,
`T_1=24 U/N^4`, and `T_2=-24 scalar/N^4`, with

\[
 U=\frac{(1+m)^{N-t-1}+(1+m)^{t-1}}
             {2[(1+m)^N+1]},\qquad
 \mathrm{scalar}=
 \frac{(1+m)^{N-t-1}-(1+m)^{t-1}}
             {2[(1+m)^N+1]}.
\tag{13}
\]

The zero mode obeys `E>=B>=0` and `|a|<=1`, and its absent cross
term is exactly `r=0`.

All subsequent sums include every nonzero grid momentum and the
separate mode (12). The table (10) is equivalently

\[
\begin{aligned}
 c_{1,0}&=-\sum p(E-B)a z,&
 c_{2,0}&=\sum p[(E+B)x+2Br y],\\
 T_{1,0}&=\sum p[Ex+Br y],&
 T_{2,0}&=-\sum pEa z,\\
 S_{1,0}&=-\sum p(E-B)x,&
 S_{2,0}&=\sum p(E+B)a z.
\end{aligned}
\tag{14}
\]

Here `T_{i,0}` and `S_{i,0}` are explicitly the undifferentiated
current traces in (10); their central differences are the original
`tau_{i,0}` and `s_{i,0}`. Electric–magnetic mixed contractions have
not been dropped or replaced by a different probe.

## 4. The exact hyperbolic pair inequality

For a function of `h` let `D f(h)=[f(h+1)-f(h-1)]/2` in this
section only. Since `h=N/2-t`, the physical central time difference
is `-D`. The complete addition formulas give

\[
\begin{aligned}
 Dx={}&\sinh\omega_b\cosh\omega_f
              \sinh(\omega_bh)\cosh(\omega_fh)\\
 &+\cosh\omega_b\sinh\omega_f
              \cosh(\omega_bh)\sinh(\omega_fh),\\
 Dz={}&\sinh\omega_b\cosh\omega_f
              \sinh(\omega_bh)\sinh(\omega_fh)\\
 &+\cosh\omega_b\sinh\omega_f
              \cosh(\omega_bh)\cosh(\omega_fh),\\
 Dy={}&\sinh\omega_b\cosh\omega_f
              \cosh(\omega_bh)\sinh(\omega_fh)\\
 &+\cosh\omega_b\sinh\omega_f
              \sinh(\omega_bh)\cosh(\omega_fh).
\end{aligned}
\tag{15}
\]

All these functions and differences are nonnegative for `h>=0`.
For any two momentum labels `i,j`, and `h>=1`,

\[
 \boxed{x_iDx_j+x_jDx_i-z_iDz_j-z_jDz_i\ge0.}
\tag{16}
\]

To prove this, divide the left side by the positive factor
`cosh(omega_{b,i}h) cosh(omega_{b,j}h)`. The exact result is

\[
\begin{aligned}
&\bigl[
 \sinh\omega_{b,i}\cosh\omega_{f,i}\tanh(\omega_{b,i}h)
 +\sinh\omega_{b,j}\cosh\omega_{f,j}\tanh(\omega_{b,j}h)
 \bigr]\cosh[(\omega_{f,j}-\omega_{f,i})h]\\
&\quad+
 [\cosh\omega_{b,j}\sinh\omega_{f,j}
     -\cosh\omega_{b,i}\sinh\omega_{f,i}]
             \sinh[(\omega_{f,j}-\omega_{f,i})h].
\end{aligned}
\tag{17}
\]

Exchange the labels if necessary so that
`omega_{f,j}>=omega_{f,i}`. If the second bracket is nonnegative,
every term is nonnegative. Otherwise its negative is bounded by

\[
\begin{aligned}
&\cosh\omega_{b,i}\sinh\omega_{f,i}
       -\cosh\omega_{b,j}\sinh\omega_{f,j}\\
&\le[\cosh\omega_{b,i}-\cosh\omega_{b,j}]
                                      \sinh\omega_{f,i}\\
&\le\sinh\omega_{b,i}\tanh(\omega_{b,i}h)
                                      \sinh\omega_{f,i}.
\end{aligned}
\tag{18}
\]

For the last inequality, `h>=1` and

\[
\begin{aligned}
&\sinh\omega_{b,i}\tanh(\omega_{b,i}h)
       -(\cosh\omega_{b,i}-\cosh\omega_{b,j})\\
&\quad\ge
 \cosh\omega_{b,j}-\frac1{\cosh\omega_{b,i}}\ge0.
\end{aligned}
\tag{19}
\]

Using `sinh(v)<=cosh(v)` for `v>=0` in (17) now leaves at least

\[
 \cosh[(\omega_{f,j}-\omega_{f,i})h]
 \sum_{l\in\{i,j\}}
    \sinh\omega_{b,l}\,e^{-\omega_{f,l}}
                         \tanh(\omega_{b,l}h)\ge0.
\tag{20}
\]

This proves (16), including either zero boson energy. On the diagonal
the exact value before the division in (17) is

\[
 x_iDx_i-z_iDz_i
 =\sinh\omega_{b,i}\cosh\omega_{f,i}
         \cosh(\omega_{b,i}h)\sinh(\omega_{b,i}h)>0
 \quad(\omega_{b,i}>0).
\tag{21}
\]

The positivity is an algebraic property of these complete reference
images. It is not reflection positivity applied to the physical Ward
determinant, which is the signed mixed spectral expression in the
[physical reflection theorem].

## 5. Positivity of the complete reference determinant

From (14)–(15),

\[
\begin{aligned}
\delta_{N,0}
={}&\left[\sum p((E+B)x+2Br y)\right]
       \left[\sum p(E Dx+Br Dy)\right]\\
 &-\left[\sum p(E-B)a z\right]
       \left[\sum pEa Dz\right].
\end{aligned}
\tag{22}
\]

Every omitted term in the following inequality has a nonnegative
coefficient: `E>=B>=0`, `r>=0`, `|a|<=1`, and (15) imply

\[
\begin{aligned}
\delta_{N,0}
&\ge\left[\sum pE x\right]\left[\sum pE Dx\right]
       -\left[\sum pE z\right]\left[\sum pE Dz\right]\\
&=\frac12\sum_{i,j}p_iE_i p_jE_j
       [x_iDx_j+x_jDx_i-z_iDz_j-z_jDz_i]\ge0.
\end{aligned}
\tag{23}
\]

For the signed product in (22), the bound is termwise:
`(E_i-B_i)E_j a_i a_j z_iDz_j <= E_iE_j z_iDz_j`.
It does not assume that the two sums containing `a` have the same sign.
The complete sum in (22) is unchanged; (23) bounds it from below.

Choose the existing spatial grid momentum

\[
 \boldsymbol k=(2\pi/N,0,0),\qquad
 w=1-\cos(2\pi/N),\quad b=1+m+w,
\]
\[
 \omega_b=2\operatorname{arsinh}(\sin(\pi/N)),\qquad
 \cosh\omega_f=
       \frac{b^2+1+\sin^2(2\pi/N)}{2b}.
\tag{24}
\]

For this momentum the complete clover strengths are

\[
 E=2w(w+2)=2\sinh^2\omega_b,
 \qquad B=2w(2-w)=2\sin^2(2\pi/N).
\tag{25}
\]

Every pair in (23) is nonnegative; the diagonal pair (24) is strictly
positive by (21). No momentum is removed from the reference. Its one
positive contribution provides the explicit lower bound

\[
\boxed{
\delta_{N,0}(m)\ge
 \frac{18\sinh^3\omega_b\cosh\omega_f\sinh(N\omega_b/3)}
 {N^6b^2\sinh^2(N\omega_b/2)\cosh^2(N\omega_f/2)}>0.}
\tag{26}
\]

All quantities in (26) are the explicit elementary functions in (24).
This proves nondegeneracy for every `3|N`, `N>=9`, `m in I`.

### A fully explicit uniform scaled-mass margin

Write `epsilon=1/2592`, as in PR75. For `N>=9`,

\[
\begin{gathered}
 N\sinh\omega_b\ge4,\qquad 2\le N\omega_b\le2\pi,
 \qquad b\le1+\varepsilon+2\pi^2/81,\\
 N\omega_f\le N|\log(1+m)|
       +\frac{2\pi}{\sqrt{1-\varepsilon}}
       +\frac{2\pi^2}{9(1-\varepsilon)}.
\end{gathered}
\tag{27}
\]

For the first line use `sin(pi/N)>=2/N`, `sin(pi/N)<=pi/N`, and
`x<=2 arsinh(x)<=2x` for `0<=x<=1`. For the second line,
`cosh omega_f=cosh(log b)+sin^2(2pi/N)/(2b)` and
`cosh(u+v)>=cosh(u)+v^2/2` for nonnegative `u,v` give
`omega_f<=|log b|+|sin(2pi/N)|/sqrt(b)`. Finally use
`|log b|<=|log(1+m)|+w/(1-epsilon)`.

Since `cosh(N omega_f/2)^2<=exp(N omega_f)`, (26) yields

\[
\boxed{
\begin{aligned}
 N^9\delta_{N,0}(m)
\ge{}&
 \frac{1152\sinh(2/3)}
 {(1+\varepsilon+2\pi^2/81)^2\sinh^2\pi}\\
&\times\exp\!\left[
 -\frac{2\pi}{\sqrt{1-\varepsilon}}
 -\frac{2\pi^2}{9(1-\varepsilon)}
 -N|\log(1+m)|\right]>0.
\end{aligned}}
\tag{28}
\]

For every specified positive `M`, the interval
`|m|<=M/N` intersected with `I` satisfies

\[
 N|\log(1+m)|\le\frac{M}{1-\varepsilon}.
\tag{29}
\]

Thus the right side of (28), with its final term replaced by
`-M/(1-epsilon)`, is a positive constant independent of `N`:

\[
\boxed{
\begin{aligned}
 \inf_{\substack{3\mid N,\ N\ge9\\m\in I,\ |m|\le M/N}}
                 N^9\delta_{N,0}(m)
\ge{}&\frac{1152\sinh(2/3)}
 {(1+\varepsilon+2\pi^2/81)^2\sinh^2\pi}\\
 &\times\exp\!\left[
 -\frac{2\pi}{\sqrt{1-\varepsilon}}
 -\frac{2\pi^2}{9(1-\varepsilon)}
 -\frac{M}{1-\varepsilon}\right]>0.
\end{aligned}}
\tag{30}
\]

## 6. A positive reference endpoint

The full current traces in (14) also give the exact numerator

\[
\begin{aligned}
 &s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}\\
 &=\sum_{i,j}p_i p_j a_i Dz_i
 \left[(B_iE_j+E_iB_j)Dx_j
             +(E_i+B_i)B_jr_jDy_j\right].
\end{aligned}
\tag{31}
\]

The pure-electric antisymmetric double sum cancels exactly; no
electric or magnetic source is substituted for the full probe.
For `m>=0`,

\[
 b-\cosh\omega_f
 =\frac{w^2+\sum_i(1-\cos k_i)^2+2m(1+w)+m^2}{2b}\ge0.
\tag{32}
\]

Hence every term in (31) is nonnegative. At `m=0`, the axis momentum
(24) has `a>0`, `E>0`, `B>0`, `Dx>0`, `Dz>0`:

\[
 b=1+w,\qquad
 b-\cosh\omega_f=\frac{w^2}{1+w}>0,
 \qquad B=2w(2-w)>0.
\tag{33}
\]

Its diagonal term in (31) is strictly positive. It follows that

\[
 \boxed{\mathfrak m_{N,0}(m)>0
       \quad(3\mid N,\ N\ge9,\ 0\le m\le1/2592).}
\tag{34}
\]

In particular, the reference upper endpoint `m=0` is positive at
every such period, and every reference zero in the original interval
must have negative mass. An opposite endpoint estimate and a uniform
mass slope are not proved here.

## 7. The unchanged interacting obligation

The reference margin (26) is a new quantitative input for the original
physical Ward condition. It does not turn the PR81 convergence in (3)
into a bound uniform at a prescribed positive coupling or along an
interacting trajectory. In particular the exponential factor in (28)
is retained on mass intervals larger than a bounded scaled-mass
interval; it cannot be replaced by a constant there.
The interval in (30) does not contain a trajectory satisfying
`m_N<=-c/log N` eventually for a fixed `c>0`: then
`N|m_N|>=cN/log N` tends to infinity. A comparison with the actual
renormalized mass coordinate is required before applying a bounded
scaled-mass reference window to such a trajectory. No mass coordinate
has been silently replaced here.

For the fixed-output-coupling prescription, the actual condition remains
`beta_0(beta(m),m)=bar beta` together with the original physical Ward
condition at `t=N/3`. The exact required slope is [coupled response]

\[
 \left.\frac{d\mathfrak m_N}{dm}\right|_{\beta_0=\bar\beta}
 =\partial_m\mathfrak m_N
   -\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
                              \partial_\beta\mathfrak m_N.
\tag{35}
\]

The present proof neither changes that path nor replaces it by ordered
weak coupling. The [common mass/coarse/source domain] and [Ward mass
tail] of PR173 keep their canonical first-step scope. Their body
nonvanishing and local coefficient readouts do not alone compare the
six fully normalized, transported physical amplitudes with (3).
The original signed partition, source dictionary, complete remainder,
and coupling derivative in (35) must be paid on the same actual law.

B08, the physical trajectory, the complete endpoint/slope margins and
the score remain open. This note proves a reference determinant and
one reference endpoint, not a new acceptance criterion.

## 8. Exact verification scope

The verifier checks the six complete Clifford traces, the clover
nonnegative decomposition, the fermion scalar identity, the central
difference and symmetrized-pair algebra, and (31). Rational exponential
parameters test the nontrivial negative-bracket branch of (17) as well
as zero energies and half-integer separations. Exact temporal recurrences
check both periodic and antiperiodic image conventions, including the
fermion contact at zero separation. The electric clover polynomial
division also retains the nonzero time-one contact responsible for the
`N=6` exclusion. Negative controls detect reversing
the central difference and deleting the compact harmonic contribution.

The proof supplies every period and the explicit constants. The finite
checks do not evaluate a compact interacting Ward determinant or
establish a fixed-output-coupling trajectory. No Lean proof is claimed.

[PR75]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0e7deca4718a7fcbb4238abc500a4d9f281e9d37/n1/research/team_20261124/b08/README.md
[PR81]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md
[PR76]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/eb2eda478c50c07ba5a786666c6a0be128151c60/n1/research/wilson_thermal_mass_root/local_plaquette.md
[terminal comparison theorem]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a4d470c9c68d30df6db51bd42ad8749dffe54de9/n1/research/stage41_ward_20261124/mass/terminal_ward_root_stability.md
[physical reflection theorem]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a4d470c9c68d30df6db51bd42ad8749dffe54de9/n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md
[coupled response]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md
[common mass/coarse/source domain]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/94e92ae5657274ee132779de563dae700ac32a1a/n1/research/cliff40_20261126/16/mass_response/joint_mass_coarse_domain.md
[Ward mass tail]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/94e92ae5657274ee132779de563dae700ac32a1a/n1/research/cliff40_20261126/16/ward_mass_tail/ward_mass_tail.md
