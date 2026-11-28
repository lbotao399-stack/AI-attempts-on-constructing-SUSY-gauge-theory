# Complete massive reference endpoint limits with a nonzero determinant

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/tuning_analysis`. Client date: 27 November 2026,
America/Los_Angeles. Original Wilson–Majorana route, Issue 149,
task `cliff40-15`, pull request 166. Exact input:
`47c86c54fef029f2fd68d024d02c39a605bd7459`.

**New bounded reference theorem; no additional milestone credit.**
The original interacting logarithmic-coupling tuning remains unproved.
This calculation gives the full massive endpoint limits of the already
established ordered compact reference. In particular, it evaluates the
first nonzero determinant and numerator on both signed cap endpoints.
It does not infer a quotient limit from two vanishing raw amplitudes.

The source maps, clovers, spinors, colors, compact harmonic curvature,
spatial momenta and both thermal orientations are those of the pinned
compact Ward-root theorem [1]. The subscript zero has its existing
meaning: divide each complete two-current amplitude by `g^2`, and take
`g` to zero at a fixed period first. The original full probe is `chi`.
No new source condition or field restriction is introduced.

## 1. Statement at every fixed nonzero bare mass

Keep `3|N`, `t=N/3`, and

\[
0<|m|\le1/2592.
\tag{1}
\]

In the inherited notation of [1], the nonzero spatial momentum labels
are `x in 2 pi Z^3`, `q=|x|`, `rho=1/3`, and

\[
G=\frac{e^{-q/3}+e^{-2q/3}}{2q(1-e^{-q})}.
\tag{2}
\]

Every sum below includes every `x` in that nonzero spatial lattice.
The sum of `q^2 G` converges and is strictly positive. The sign function
has its usual real meaning, `sgn(m)=1` for `m>0` and `sgn(m)=-1` for
`m<0`; it labels a scalar coefficient, not a spinor restriction.

The following are the exact limits of the complete amplitudes after
multiplication by the same factor

\[
(1+m)N^4\exp\!\left[\frac N3|\log(1+m)|\right]:
\tag{3}
\]

| Original complete readout | Limit after (3) |
|---|---|
| `c_{1,0}` | `-6 sgn(m)` |
| `c_{2,0}` | `18+24 sum_x q^2 G` |
| `tau_{1,0}` | `-sinh(|log(1+m)|)(12+12 sum_x q^2 G)` |
| `tau_{2,0}` | `sgn(m) sinh(|log(1+m)|)(12+12 sum_x q^2 G)` |
| `s_{1,0}` | `6 sinh(|log(1+m)|)` |
| `s_{2,0}` | `-sgn(m) sinh(|log(1+m)|)(18+24 sum_x q^2 G)` |

Consequently the full original determinant has the strictly positive
first nonzero limit

\[
\boxed{
\begin{aligned}
&\lim_{\substack{N\to\infty\\3\mid N}}
(1+m)^2N^8
e^{(2N/3)|\log(1+m)|}\delta_{N,0}(m)\\
&\quad=
\sinh(|\log(1+m)|)
\left(12+12\sum_xq^2G\right)
\left(12+24\sum_xq^2G\right)>0.
\end{aligned}}
\tag{4}
\]

For the original numerator
`s_{2,0} tau_{1,0}-s_{1,0} tau_{2,0}`, the limit under this same
quadratic factor is the right side of (4) multiplied by
`sgn(m) sinh(|log(1+m)|)`. The quotient and the original mixing therefore
obey

\[
\boxed{
\lim_{\substack{N\to\infty\\3\mid N}}
\mathfrak m_{N,0}(m)
=\sinh(\log(1+m))
=\frac{m(2+m)}{2(1+m)},
\qquad
\lim_{\substack{N\to\infty\\3\mid N}}A_{N,0}(m)=0.
}
\tag{5}
\]

All these limits are uniform when `m` ranges over a compact subset of
the punctured cap (1). They are not claimed uniformly across `m=0`.
The earlier constructed reference chart [2] treats the different
shrinking interval `|m|<=2/N` and its critical center. Equation (5)'s
elementary scalar already appeared in its exact cancellation identity;
the new result is the fixed-mass full-signal limit (4), which makes that
cancellation effective at the fixed cap endpoints.

## 2. The exact massive fermion images and the whole dispersion

Retain the complete finite Wilson temporal symbol of [1]. At spatial
momentum `k`, its existing quantities are

\[
b=1+m+\sum_{j=1}^{3}(1-\cos k_j),\qquad
S^2=\sum_{j=1}^{3}\sin^2 k_j,\qquad
2b\cosh\omega_f=b^2+1+S^2.
\tag{6}
\]

Here `S^2` is the scalar sine sum in the inherited dispersion, not the
supercurrent. For every separated time `0<t<N`, the full four-spinor
temporal inverse, with the same spatial sign as [1, equation (4)], is

\[
\begin{aligned}
Y(t,-\boldsymbol k)
={}&\frac{
\bigl[(b-\cosh\omega_f)I+\gamma_0\sinh\omega_f
       +i\sum_j\gamma_j\sin k_j\bigr]e^{-t\omega_f}}
{2b\sinh\omega_f(1+e^{-N\omega_f})}\\
&+\frac{
\bigl[-(b-\cosh\omega_f)I+\gamma_0\sinh\omega_f
       -i\sum_j\gamma_j\sin k_j\bigr]e^{-(N-t)\omega_f}}
{2b\sinh\omega_f(1+e^{-N\omega_f})}.
\end{aligned}
\tag{7}
\]

The time-diagonal contact in the scalar numerator is absent at these
separated times. Formula (7) retains both antiperiodic images and every
spinor coefficient. It follows by multiplying the exact thermal scalar
inverse by `b-cos k_0-i gamma_0 sin k_0+i sum_j gamma_j sin k_j`.
In particular, the scalar image is a difference and the gamma-zero
image is a sum.

At zero spatial momentum,

\[
\omega_f(0)=|\log(1+m)|,\qquad
\frac{1+m-\cosh\omega_f(0)}{\sinh\omega_f(0)}
=\operatorname{sgn}(m).
\tag{8}
\]

The zero momentum is a minimum of the **entire** dispersion for both
signs in (1). To verify this without a local expansion, put
`w_j=1-cos k_j`, `w=sum_j w_j` only in the following exact algebra;
these are the existing Wilson symbols of [2]. Since
`S^2=2w-sum_j w_j^2`, multiplication of (6) gives

\[
\boxed{
\begin{aligned}
&2b(1+m)
\left[\cosh\omega_f(\boldsymbol k)
      -\cosh|\log(1+m)|\right]\\
&\quad=
\bigl((1+m)^2+2(1+m)-1\bigr)w
+2(1+m)\sum_{i<j}w_iw_j.
\end{aligned}}
\tag{9}
\]

Both terms are nonnegative throughout (1). The coefficient of `w`
is strictly positive because `1+m>=2591/2592>1/2` and in fact

\[
\left(\frac{2591}{2592}\right)^2
+2\left(\frac{2591}{2592}\right)-1
=\frac{13426561}{6718464}>0.
\tag{10}
\]

Thus `omega_f(k)>=|log(1+m)|` on the full Brillouin zone, with
equality only at the zero spatial momentum. This includes every would-be
spatial doubler. For a fixed nonzero mass, the denominator in (7) is
bounded away from zero after the common exponential is removed:
`b>=2591/2592` and `sinh omega_f>=sinh|log(1+m)|>0`.

For each fixed `x in 2 pi Z^3`, take `k=x/N`. The elementary bound
`0<=1-cos(x_j/N)<=x_j^2/(2N^2)` and (9) imply

\[
N\left[\omega_f(\boldsymbol x/N)
       -|\log(1+m)|\right]\longrightarrow0.
\tag{11}
\]

For completeness, on the fixed signed cap the numerator of the
cosh difference is bounded above by
`w+2w^2+2 S^2`, and its denominator is greater than `1/2`.
For each fixed `x` and all `N>=|x|`, this bounds that difference by
`6|x|^2/N^2`. The derivative of `arcosh` is at most
`1/sinh|log(1+m)|` on this range, so its corresponding frequency
difference times `N` is at most
`6|x|^2/[N sinh|log(1+m)|]`. This proves (11), also uniformly on
compact subsets away from zero mass.

Apply (7), (8), and (11), with `t=N/3`. The backward image is bounded
by its full numerator times
`exp[-(N/3)|log(1+m)|]` after the common forward exponential has been
removed. It therefore tends to zero; it was retained until this bound.
The exact full-spinor limit is

\[
\boxed{
\lim_{\substack{N\to\infty\\3\mid N}}
(1+m)e^{(N/3)|\log(1+m)|}
Y(N/3,-\boldsymbol x/N)
=\frac{\gamma_0+\operatorname{sgn}(m)I}{2}.
}
\tag{12}
\]

Equation (12) is the evaluated limit of the complete matrix in (7).
It is not imposed on any finite-regulator fermion or source space.
At the neighboring times `t+1` and `t-1`, the same limit is multiplied
by `exp[-|log(1+m)|]` and `exp[|log(1+m)|]`, respectively.

## 3. Complete curvature, all spatial modes, and the harmonic term

The compact ordered weak-coupling covariance in [1, section 1] is
unchanged. At spatial zero, for every separated time, `N X` is diagonal
with value `-2` on each electric plane and `+1` on each magnetic plane.
This combines the complete nonconstant contribution and the compact
harmonic curvature; omitting the latter changes these two coefficients.

For each nonzero fixed spatial label `x`, use an orthonormal spatial
frame with `x` along its third direction solely to evaluate its full
spinor contraction. The two nonzero curvature blocks on planes
`(0j,j3)`, `j=1,2`, have the inherited limit

\[
3\begin{pmatrix}
-q^2G&i qG'\\
i qG'&q^2G
\end{pmatrix},
\qquad
G'=\frac{-e^{-q/3}+e^{-2q/3}}{2(1-e^{-q})}.
\tag{13}
\]

This is the same full four-leaf clover covariance as [1, section 2].
Every original spatial grid momentum retains its multiplicity. The
frame evaluates a tensor contraction and does not select a subset of
the momentum or spinor variables.

The complete boson estimates in [1, section 2] bound `N X`, at all
three times `t-1,t,t+1`, by a fixed polynomial in `1+|x|` times
`exp(-c|x|)` for a fixed positive `c`. These inherited bounds are
for the original complete clover covariance, including every Fourier
entry and temporal Laurent shift. They are independent of `N` on the
centered nonzero grid. Equation (9) and the positive denominator in
(7) give a mass-dependent uniform bound on
`(1+m) exp(t|log(1+m)|)Y` throughout that entire grid, and at its two
neighboring times. The constants are uniform on a compact punctured
mass interval. Their product is therefore summable over the entire
nonzero spatial lattice.

Extend each finite grid summand by zero outside its centered grid.
The bound just proved permits dominated convergence in the **full**
spatial sum. This retains all high spatial momenta before taking the
limit. The separate finite zero-momentum calculation retains its
harmonic contribution exactly. No finite momentum subset is used as a
replacement for either the reference integral or its limit.

## 4. All original spinor traces and the first nonzero determinant

The original exact full amplitude formula is [1, equation (4)]

\[
-\frac1{N^3}\sum_{\boldsymbol k}
\sum_{A,B\,\mathrm{planes}}
X_{AB}(t,\boldsymbol k)
\operatorname{tr}(\Gamma P_A Y(t,-\boldsymbol k)Q_B),
\qquad\Gamma=I,\gamma_0.
\tag{14}
\]

Here `P_A,Q_B` are the inherited complete sink and probe plane
matrices, and the common minus sign includes the original Majorana
transpose convention. Evaluate all six plane matrices and every
four-spinor trace using (12)–(13). The table displays the two traces
for each sink before its centered time difference. The electric and
magnetic columns are retained separately to show their complete sum,
which is the original probe throughout the theorem.

| Sink | Nonzero spatial label: electric probe contribution | Nonzero spatial label: magnetic probe contribution |
|---|---|---|
| `chi` | `(-12 sgn(m) q^2 G, 12 q^2 G)` | `(12 sgn(m) q^2 G, 12 q^2 G)` |
| `T_0` | `(12 q^2 G, -12 sgn(m) q^2 G)` | `(0,0)` |
| `S_0` | `(-12 q^2 G, 12 sgn(m) q^2 G)` | `(12 q^2 G, 12 sgn(m) q^2 G)` |

The off-diagonal entries `i qG'` of (13) have been included in each
trace. Their complete contributions vanish against (12); their
finite-`N` products with the spatial gamma term in (7) are bounded by
the summable bound of section 3 and tend to zero. They are not dropped
from the finite reference family.

For the zero spatial mode, all six harmonic-corrected plane entries
give instead

| Sink | Electric probe contribution | Magnetic probe contribution |
|---|---|---|
| `chi` | `(-12 sgn(m),12)` | `(6 sgn(m),6)` |
| `T_0` | `(12,-12 sgn(m))` | `(0,0)` |
| `S_0` | `(-12,12 sgn(m))` | `(6,6 sgn(m))` |

Adding both columns, then every nonzero spatial label and the zero
mode, gives the limits of the undifferentiated complete currents.
At the neighboring times the boson limit remains (13), since
`(t+1)/N` and `(t-1)/N` have the same limit `1/3`, while (12) is
multiplied by the two opposite exponentials stated after that equation.
Hence the centered difference contributes exactly

\[
\frac{e^{-|\log(1+m)|}-e^{|\log(1+m)|}}2
=-\sinh(|\log(1+m)|).
\tag{15}
\]

This proves every entry of the table in section 1, including both
derivative currents. In particular the two full spinor readouts do
not become a single polarized scalar channel: the complete electric,
magnetic and harmonic contributions give `|c_1|=6` and
`c_2=18+24 sum_x q^2 G` after the scaling (3).

Now multiply the two independently integrated amplitudes in each
original product. Their common factor is the square of (3), precisely
the factor in (4). The determinant calculation is

\[
\begin{aligned}
&(-6\operatorname{sgn}(m))
\left[\operatorname{sgn}(m)\sinh(|\log(1+m)|)
 \left(12+12\sum_xq^2G\right)\right]\\
&\quad-
\left(18+24\sum_xq^2G\right)
\left[-\sinh(|\log(1+m)|)
 \left(12+12\sum_xq^2G\right)\right]\\
&=\sinh(|\log(1+m)|)
 \left(12+12\sum_xq^2G\right)
 \left(12+24\sum_xq^2G\right).
\end{aligned}
\tag{16}
\]

All three factors on the last line are strictly positive. The same
full multiplication gives the mass numerator as that last line times
`sgn(m) sinh(|log(1+m)|)`. The full mixing numerator
`s_{1,0} c_{2,0}-s_{2,0} c_{1,0}` has zero limit under the square of
(3). Division is legitimate because (16) is strictly positive.
Equations (4) and (5) follow.

## 5. Exact endpoint signs and their limited physical scope

Substitute the original endpoints in (5):

\[
\boxed{
\lim_{\substack{N\to\infty\\3\mid N}}
\mathfrak m_{N,0}(1/2592)
=\frac{5185}{13442112}>0,
\qquad
\lim_{\substack{N\to\infty\\3\mid N}}
\mathfrak m_{N,0}(-1/2592)
=-\frac{5183}{13431744}<0.
}
\tag{17}
\]

Consequently, for every sufficiently large admitted period, the
complete ordered-reference endpoints obey the fixed positive margins

\[
\mathfrak m_{N,0}(1/2592)>\frac{5185}{26884224},
\qquad
\mathfrak m_{N,0}(-1/2592)<-\frac{5183}{26863488}.
\tag{18}
\]

No finite numerical period threshold is asserted in (18). The proof
establishes existence of a threshold by complete dominated convergence;
the exact finite-grid formulas and summable tails provide a route to
effective evaluation, which is not executed here.

The determinant scale is also explicit in (4): it contains
`N^(-8) exp[-(2N/3)|log(1+m)|]`. A volume-independent absolute error
on raw interacting amplitudes is therefore insufficient to preserve
either endpoint ratio. One needs an actual relative massive-current
comparison, or another physical existence estimate, at the prescribed
`g_N^2=1/log N`. The present calculation takes the ordered compact
limit first and supplies no such interacting comparison.

Opposite numerator signs alone would still require the established
original admissibility test at an intervening zero, or a nonzero
boundary degree for the complete two-residual map. Common numerator
and determinant zeros cannot be silently declared physical masses.
The fixed-mass reference signs do not remove this separate requirement.

The new result is therefore a full-signal endpoint supplier for the
reference side of the massive strategy. B08.3 actual tuning, B08.4
trajectory compatibility, and B08.5 critical physical-source
identification remain open. The accepted score is unchanged at
`202/5 = 40.40`; the general-theta family is unassessed.

## 6. Verification and immutable inputs

`verify_fixed_mass_reference_endpoints.py` checks the exact entire
Clifford frame, every plane trace in both tables, the full dispersion
identity (9), both signed endpoint fractions, the independent-product
determinant and numerator limits, the mixing cancellation, and the
centered-time multiplier. These are finite exact algebra checks. The
all-period analytic conclusion relies on the dominated-convergence
argument in sections 2–3, not a finite lattice sample.

The adjacent source registry pins the exact input bytes and Git blobs.

[1]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47c86c54fef029f2fd68d024d02c39a605bd7459/n1/research/cliff40_20261126/15/b08_actual_tuning_20261128/inputs/compact_ward_root.md
[2]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47c86c54fef029f2fd68d024d02c39a605bd7459/n1/research/cliff40_20261126/15/b08_interacting/tuning/constructed_reference_mass_chart.md
