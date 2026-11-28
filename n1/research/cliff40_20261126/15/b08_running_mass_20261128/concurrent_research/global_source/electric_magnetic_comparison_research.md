# Original electric/magnetic comparison: exact reference margin and missing actual estimate

28 November 2026 UTC; 27 November 2026 America/Los_Angeles.  
Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/tuning_analysis`. Issue 149, task `cliff40-15`, PR 166.  
Exact input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.

**Research outcome:** the complete compact weak-coupling reference
supports the proposed electric/magnetic comparison on the entire
original signed mass cap. At fixed nonzero mass its relative margin has
a strictly positive limit. At zero mass the relative margin tends to
zero with the exact `N^2`-rescaled limit below. No actual comparison on
`g_N^2=K_0/log N`, endpoint sign, or tuning witness has been obtained.
No new completion credit is claimed.

All sources below retain every original clover, gauge and Majorana
variable, the four spinor output positions, both coherent orderings,
the physical partition and both thermal images. The five imported
files are copied byte-exactly and pinned in `source_registry.json`.

## 1. The proposed comparison is exactly the sign of the original first divergence readout

Use the complete original thermal form of the accepted electric/magnetic
theorem, its exact centered difference, and the original identity
`S_0=gamma_0(chi^B-chi^E)`. Hermitian symmetry of that thermal form gives

\[
\operatorname{Re}\langle\chi,\gamma_0S_0\rangle_t
=\langle\chi^B,\chi^B\rangle_t
 -\langle\chi^E,\chi^E\rangle_t.
\tag{1}
\]

The two real mixed terms cancel. The unchanged original first readout
of the supercurrent divergence is therefore exactly

\[
\boxed{
s_1=-\partial_0^c\langle\chi^E,\chi^E\rangle_t
       +\partial_0^c\langle\chi^B,\chi^B\rangle_t.}
\tag{2}
\]

Consequently equation (27) of the accepted response theorem is the
actual assertion `s_1>=0`. Combined with the original current identity
and strict complete selfresponse, it would give

\[
\tau_1=\tfrac12(\partial_0^c c_2-s_1)
\le\tfrac12\partial_0^c c_2<0.
\tag{3}
\]

Thus it would exclude a common numerator/denominator zero wherever it
holds. It would still not establish that the numerator has a zero.
The exact Ward equation also writes `s_1=-b_1-mc_1`; neither term in
that complete mixed source expression has an established sign on the
necessary interacting mass domain. Its cubic and other defect terms
remain part of the identity.

## 2. Exact complete reference sign

The subscript zero means the established limit at fixed `N` after
division by `g^2`. It is the complete compact reference, including its
harmonic curvature, not a fixed background or a changed source.

Use precisely `p,E,B,x,h` from equations (7), (11) and (12) of
`all_period_reference_determinant.md`. The original full spin trace
with electric planes at both ends leaves only its temporal fermion
entry and equal-plane contractions. It gives `p E x`. Magnetic planes
at both ends similarly give `p B x`. The distinct electric/magnetic
terms are the already calculated `p B r y` and remain in the complete
mixed and full-current readouts. Therefore

\[
\langle\chi^E,\chi^E\rangle_{t,0}=\sum pE x,
\qquad
\langle\chi^B,\chi^B\rangle_{t,0}=\sum pB x.
\tag{4}
\]

Every spatial momentum, including the separate harmonic mode, occurs
in these sums. With the source's `D x(h)=[x(h+1)-x(h-1)]/2`, the
physical centered difference is `-D`, and hence

\[
\boxed{s_{1,0}=\sum p(E-B)D x>0.}
\tag{5}
\]

The existing exact identity `E-B>=0` and the complete hyperbolic
addition formula give nonnegativity of every summand. Strictness holds
for `3|N`, `N>=9`, `t=N/3`, throughout the original mass cap: the two
momenta `(±2 pi/N,0,0)` have

\[
E-B=4[1-\cos(2\pi/N)]^2>0,
\]

and have positive `p` and `D x`. In particular the complete reference
does not falsify the desired actual inequality.

The separate harmonic mode has `E=2,B=1`. Its electric/magnetic
difference is essential at nonzero mass. At `m=0` its time-dependent
fermion entry is constant, so its centered derivative is exactly zero;
this does not change its unequal electric and magnetic covariances.

The all-period positivity identity already proves (5) in substance.
The next section isolates the exact smaller reference scale that a
simultaneous-coupling argument must address.

## 3. Exact zero-mass relative margin

Use the inherited full spatial lattice `x in 2 pi Z^3` excluding zero,
and `q=|x|`. The limits below retain the original prescription `t=N/3`
and take `N` through periods divisible by three. At exactly `m=0`,

\[
\boxed{
\lim_{N\to\infty}N^7s_{1,0}
=3\sum_x\left(q^4+\sum_{i=1}^3x_i^4\right)
\frac{e^{-2q/3}-e^{-4q/3}}{1-e^{-2q}}>0.}
\tag{6}
\]

The complete full-current derivative has the limit

\[
\boxed{
\lim_{N\to\infty}N^5[-\partial_0^c c_{2,0}]
=48\sum_xq^2
\frac{e^{-2q/3}-e^{-4q/3}}{1-e^{-2q}}>0.}
\tag{7}
\]

Consequently

\[
\boxed{
\lim_{N\to\infty}
N^2\frac{s_{1,0}}{-\partial_0^c c_{2,0}}
=\frac{
\displaystyle\sum_x
 (q^4+\sum_i x_i^4)
 \dfrac{e^{-2q/3}-e^{-4q/3}}{1-e^{-2q}}
}{
\displaystyle16\sum_xq^2
 \dfrac{e^{-2q/3}-e^{-4q/3}}{1-e^{-2q}}
}>\frac{\pi^2}{2}.}
\tag{8}
\]

All series converge absolutely; every displayed weight is strictly
positive. The final strict lower bound follows from `q^2>=4 pi^2`
and `sum_i x_i^4>=4 pi^2 q^2` on this lattice, with strict inequality
in their sum for infinitely many retained momenta.

Here is the complete limiting calculation. Set `k=x/N` in the original
dispersion formulas. The exact strength identity gives

\[
\lim_{N\to\infty}N^4(E-B)
=\frac12\left(q^4+\sum_i x_i^4\right).
\tag{9}
\]

For the same full kernels, the source's interpolation `u=t/N` obeys
`N^{-1}G_+ -> G` and `U -> U`. At `m=0` its product is exactly

\[
GU=
\frac{e^{-2qu}+e^{-2q(1-u)}+2e^{-q}}
     {4q(1-e^{-2q})},
\qquad
-\frac{d(GU)}{du}=
\frac{e^{-2qu}-e^{-2q(1-u)}}{2(1-e^{-2q})}.
\tag{10}
\]

The nonzero-mode contribution to `s_{1,0}` is
`12 N^{-3}(E-B)[-partial_0^c(G_+ U)]`. Substituting (9) and (10)
gives (6), including its factor three. The harmonic contribution
vanishes exactly at this mass. The complete first-row limit in the
compact reference theorem gives (7); its harmonic constant also has
zero derivative. Both temporal images occur explicitly in (10) and
in every summand of (6)–(8).

For justification under the complete sum, `1-cos k_i<=k_i^2/2` and
`h_i^2<=1` in the exact nonnegative strength formula give
`0<=N^4(E-B)<=q^4`. The imported full-zone bosonic and fermionic
interpolation bounds control the differentiated product in (10) by a
polynomial in `1+q` times `exp(-c q)`, with a positive fixed `c`.
These bounds hold for every retained nonzero momentum at zero mass.
Extending the finite-grid summands by zero and using their summable
majorant proves (6) without a spatial mode restriction. The original
centered difference is the average interpolation derivative over the
two neighboring times, so the same domination applies to it.

The earlier constructed mass-chart theorem already bounded
`|s_{1,0}|<=10^18/N^7` at zero mass. Formula (6) gives its positive
leading coefficient, rather than claiming that the earlier bound or
reference positivity is new.

## 4. Fixed nonzero signed masses have a different limit

For each fixed `0<|m|<=1/2592`, the already proved complete massive
reference limit and (4) give

\[
\begin{aligned}
&\lim_{N\to\infty}
\frac{(1+m)N^4e^{(N/3)|\log(1+m)|}}
     {\sinh|\log(1+m)|}
[-\partial_0^c\langle\chi^E,\chi^E\rangle_{t,0}]
=12+12\sum_xq^2G,\\
&\lim_{N\to\infty}
\frac{(1+m)N^4e^{(N/3)|\log(1+m)|}}
     {\sinh|\log(1+m)|}
[-\partial_0^c\langle\chi^B,\chi^B\rangle_{t,0}]
=6+12\sum_xq^2G,
\end{aligned}
\tag{11}
\]

where the inherited periodic boson function here is

\[
G=\frac{e^{-q/3}+e^{-2q/3}}{2q(1-e^{-q})}.
\]

Thus

\[
\boxed{
\lim_{N\to\infty}
\frac{s_{1,0}}{-\partial_0^c c_{2,0}}
=\frac6{18+24\sum_xq^2G}>0.}
\tag{12}
\]

The constant six is the full harmonic derivative difference. Every
nonzero soft mode has equal leading electric and magnetic strengths;
its strength difference first contributes at the fourth spatial order
in (9). The complete massive domination proof applies separately to
the two diagonal positive sums in (4), with the actual neighboring-time
images retained. These limits are uniform only on compact punctured
mass intervals. They do not extend through `m=0`, as (8) demonstrates.

## 5. Actual consequence and the precise remaining comparison

The imported compact convergence is uniform in mass on the fixed
closed cap at each fixed period. The positive continuous reference
quantity (5) therefore has a strictly positive minimum there, and
for all sufficiently small positive couplings at that fixed period,

\[
\boxed{
s_1\ge\frac{g^2}{2}\min_{|m|\le1/2592}s_{1,0}>0.}
\tag{13}
\]

This is an actual full-integral consequence of the existing reference
identification. The coupling threshold depends on the cutoff; no
lower bound on those thresholds has been established. It consequently
does not supply (13) at `g_N^2=K_0/log N` for one fixed positive `K_0`
and every required cutoff. Fixed-period positivity is not counted as
new simultaneous-family existence credit.

At zero mass, (8) shows why a hypothetical relative comparison error
bounded only by a constant times `g_N^2` would not by itself preserve
this particular reference margin:

\[
\lim_{N\to\infty}\frac{N^2K_0}{\log N}=+\infty.
\tag{14}
\]

Equation (14) compares potential error scales; it is not a proved
estimate for the actual radiative correction. At fixed signed cap
endpoints, (12) instead supplies a nonzero reference relative margin,
but the needed actual normalized-source comparison is still absent.
Absolute source bounds do not supply it when the separated physical
amplitudes are exponentially small.

No source-free mass convexity, highest mass coefficient, generic
analytic continuation, or strict self-Wronskian of each real source
combination determines the sign in (2). The unresolved physical task
is an actual inequality for this complete current on the same running
family, or a different actual admissibility proof. Actual opposite
numerator signs or another existence supplier remain necessary as
well. No auxiliary thermal model or new conditional tuning certificate
is introduced by this note.

## Verification and scope

`verify_electric_magnetic_reference_margin.py` checks the complete
clover-strength polynomial, its fourth spatial order, the two-image
product and its exact derivative, the leading coefficients, and the
inherited harmonic constants. It passes three scientific algebra
groups with twelve internal exact assertions. Five source-pin checks
are counted separately. These finite checks supplement the complete
sum domination above; they do not evaluate an interacting integral
or establish a simultaneous-cutoff coupling comparison.
