# The inherited current stopping margin is negative on the original trajectory

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Author: `/root/current_margin_40`. Input: PR 229,
`de25a119e610177b1b97456b57e6f7380c62cc61`, tree
`0b7e26b1116fe77b3e873a3eb6a04b51b18c46ef`.

This packet proves an obstruction to a specified error certificate. It
does not prove a negative physical current, a physical numerator sign,
or nonexistence of admissible tuned masses. The reviewed score remains
40.44; no completion increment is claimed.

## 1. Original source and exact scope

Keep the complete unweighted Berezin polynomial `hat c_2(U,m)`, the
original separated current, all spinor outputs, clover leaves and both
thermal arcs, the Pfaffian polynomial on every retained-kernel stratum,
and all original source and normalization contacts. The parameters are

\[
3\mid N,\qquad N\ge36,\qquad |m|\le1/2592,\qquad
t=N/3,\qquad\beta_N=4\log N.
\tag{1}
\]

The original finite character center and omitted coefficient mass
`q_{N,J}` are those in the pinned
[character theorem](inputs/structured_character_tail.md), equations
(3), (5), (8) and (11). In particular,

\[
\widehat c_2^{\mathrm{char},J}
=\int dU\,w^{\mathrm{char},J}(U)\widehat c_2(U,m),\qquad
J=\lceil64\log N\rceil-2,
\tag{2}
\]

\[
q_{N,J}
=\sum_{\ell=J+1}^{\infty}
\frac{2(\ell+1)^2N^{-4}I_{\ell+1}(\beta_N)}{\beta_N},
\qquad 0<q_{N,J}<N^{-128}.
\tag{3}
\]

The Bessel function `I_k` has the positive-series definition in that
input, equation (2). All Haar measures here have total mass one. The
quantity under the square root below is the **actual complete**
unweighted Haar second moment, not a coefficient budget or a modified
source:

\[
\left\langle|\widehat c_2(U,m)|^2\right\rangle_{\mathrm{Haar}}.
\tag{4}
\]

It is strictly positive. Indeed, the pinned
[complete-current bound](inputs/complete_current_absolute_normalization.md),
equation (3), gives

\[
\widehat c_2=Z_Nc_2\ge
\frac{e^{-(2200N-6800)N^3}}
{N^3\beta_N^{64(N-3)N^3}}>0.
\tag{5}
\]

A zero second moment in (4) would make the full polynomial vanish
almost everywhere and hence contradict (5). Pointwise reality, when
used, changes (4) to the same polynomial square; it is not needed for
the following upper bounds.

## 2. Exact disjoint staples give an extensive weight norm

Use exactly the temporal links whose starting spatial coordinates obey
`x_1+x_2+x_3=0 mod 3`. The pinned
[staple theorem](inputs/exact_independent_link_integration.md), sections
1 and 4, proves that there are `N^4/3` such links and no two belong to
the same plaquette. Each belongs to six plaquettes. Thus `2N^4`
plaquettes touch this batch and `4N^4` do not.

For one selected link, after all remaining links are fixed, the product
of its six original plaquette weights is

\[
e^{-6\beta_N}e^{v\cdot q},\qquad |v|\le6\beta_N.
\tag{6}
\]

Here `q` is that link's unit quaternion and `v` its actual staple
argument, with precisely the meanings of the pinned staple theorem.
Its exact radial integral therefore gives

\[
\begin{aligned}
\int dH(U_e)\left[e^{-6\beta_N}e^{v\cdot q}\right]^2
&=e^{-12\beta_N}\frac{2I_1(2|v|)}{2|v|}\\
&\le e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}.
\end{aligned}
\tag{7}
\]

The value at a zero staple is the continuous series value. Monotonicity
in `|v|` in (7) follows term by term from its positive even series.

The sum of the retained positive character coefficients on one
plaquette is `1-q_{N,J}`. For the **entire six-plaquette product** the
sum of omitted positive coefficient masses is consequently

\[
1-(1-q_{N,J})^6\le6q_{N,J}.
\tag{8}
\]

Every normalized character has modulus at most one. Equation (8)
therefore bounds the sup norm of the difference between (6) and the
product of its six finite character kernels. It does not assume that
any finite character kernel is positive. The triangle inequality in
the one-link Haar square norm gives the bound

\[
\left[
e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}
\right]^{1/2}+6q_{N,J}
\tag{9}
\]

for each complete finite six-plaquette block.

All other plaquette kernels have modulus at most one. Conditional
integration of the independent batch, followed by the remaining Haar
integrals, proves

\[
\left\|w^{\mathrm{char},J}\right\|_{L^2(\mathrm{Haar})}
\le
\left\{
\left[e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}\right]^{1/2}
+6q_{N,J}
\right\}^{N^4/3}.
\tag{10}
\]

No assumption on a source factorization is made here. Cauchy–Schwarz
with the complete original polynomial then gives

\[
\frac{|\widehat c_2^{\mathrm{char},J}|}
{\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\mathrm{Haar}}}}
\le
\left\{
\left[e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}\right]^{1/2}
+6q_{N,J}
\right\}^{N^4/3}.
\tag{11}
\]

## 3. Exact constants: the old current margin is strictly negative

For any positive radial argument `r`, the normalized SU(2) class
integral and a positive real integral imply

\[
\begin{aligned}
e^{-r}\frac{2I_1(r)}r
&=\frac2\pi\int_{-1}^1 e^{-r(1-x)}\sqrt{1-x^2}\,dx\\
&=\frac2\pi\int_0^2e^{-ru}\sqrt{u(2-u)}\,du\\
&<\frac{2\sqrt2}{\pi}\int_0^\infty e^{-ru}\sqrt u\,du
=\sqrt{\frac2\pi}\,r^{-3/2}<r^{-3/2}.
\end{aligned}
\tag{12}
\]

The integral on the last line is `sqrt(pi)/(2 r^(3/2))`. For `N>=36`,
`log N>3`, so `12 beta_N>144`. Consequently

\[
e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}
<\frac1{1728}<\frac1{1024},\qquad
6q_{N,J}<\frac6{36^2}=\frac1{216}<\frac1{32}.
\tag{13}
\]

The bracket in (11) is strictly smaller than `1/16`.

For completeness, the same actual tail in (3) also has a **lower**
bound. In the next calculation only, `n=J+2=ceil(16 beta_N)` is the
index of the first omitted Bessel function. Then
`16 beta_N<=n<=17 beta_N`. Its first positive series term gives

\[
\begin{aligned}
q_{N,J}
&>\frac{2n^2N^{-4}}{\beta_N}
\frac{(\beta_N/2)^n}{n!}\\
&\ge N^{-4}\left(\frac{\beta_N}{2n}\right)^n
\ge N^{-4}34^{-n}
>N^{-276}.
\end{aligned}
\tag{14}
\]

Here `n!<=n^n`, `2n^2/beta_N>=1`, `n<=68 log N`, and
`log 34<4`. The last strict logarithmic inequality follows from

\[
e^4>\sum_{k=0}^4\frac{4^k}{k!}=\frac{103}3>34.
\tag{15}
\]

Also `log 16>1`, `log N<N`, and `N^3/3>=15552>276`. Hence

\[
16^{-N^4/3}<N^{-276}.
\tag{16}
\]

Combining (11)–(16) gives, at every original mass in (1),

\[
\boxed{
\frac{|\widehat c_2^{\mathrm{char},J}|}
{\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\mathrm{Haar}}}}
<16^{-N^4/3}<N^{-276}<q_{N,J}
\le1-(1-q_{N,J})^{6N^4}.}
\tag{17}
\]

Therefore the old proposed current lower margin is strictly negative:

\[
\boxed{
\widehat c_2^{\mathrm{char},J}
-[1-(1-q_{N,J})^{6N^4}]
\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\mathrm{Haar}}}<0.}
\tag{18}
\]

Equation (18) is an all-period theorem about the actual complete
current and its actual second moment. Their numerical evaluation is
unnecessary for this obstruction. In particular, an exceptionally
favorable value of that second moment cannot make this particular
stopping test succeed at the inherited cutoff.

## 4. An exact necessary cutoff scale for the old certificate

Now allow an arbitrary `J` and put `n=J+2`. Suppose
`n>=beta_N` and `q_{N,J}<=1/192`. Equations (12)–(13) imply that
the bracket in (11) is still strictly smaller than `1/16`.
A positive old current margin would therefore require

\[
q_{N,J}<16^{-N^4/3}.
\tag{19}
\]

The first omitted positive coefficient, using `n!<=n^n`, gives

\[
q_{N,J}>
e^{-\beta_N}\left(\frac{\beta_N}{2n}\right)^n.
\tag{20}
\]

Taking logarithms of (19)–(20) yields the necessary condition

\[
\boxed{
\beta_N+n\log\!\left(\frac{2n}{\beta_N}\right)
>\frac{N^4}{3}\log16.}
\tag{21}
\]

For any fixed bound on `n/log N`, the left side of (21) is bounded
by a fixed multiple of `log N`, whereas the right side is at least
`N^4/3`. The necessary condition fails for all sufficiently large
periods. This is a necessary scale for the old certificate, not an
instruction to increase a universal cubature degree, and not a claim
that a larger character cutoff proves mass tuning.

## 5. The full source degree also limits a source-independent square-norm budget

The complete source has degree at most thirteen in each link, as proved
in the pinned character theorem, section 2. No term is removed to use
this fact. Every such polynomial on SU(2) has a finite expansion in
matrix coefficients of the representations with labels `0,...,13`.
Normalized Haar orthogonality and the Hilbert–Schmidt norm identity of
each full unitary representation matrix give the exact point-evaluation
bound

\[
|\widehat c_2(U,m)|^2
\le\left[\sum_{\ell=0}^{13}(\ell+1)^2\right]
\int dH(U_e)|\widehat c_2(U,m)|^2
=1015\int dH(U_e)|\widehat c_2(U,m)|^2,
\tag{22}
\]

with every other link fixed. This is an inequality for the complete
polynomial, not a change of the source or of the physical state space.
The sum of squared norms of the normalized matrix coefficients is the
constant `1015` at every link value; Cauchy–Schwarz proves (22).

Integrating the original positive six-plaquette block against that
complete polynomial, then adding its finite-character difference (8),
bounds the one-link integration functional on the source space by

\[
\sqrt{1015}\,e^{-6\beta_N}\frac{2I_1(6\beta_N)}{6\beta_N}
+6q_{N,J}.
\tag{23}
\]

Indeed, the original block uses its exact positive Haar integral times
the supremum in (22); its difference uses (8) times the Haar square
norm. The selected staples contain no other selected link. The
conditional functionals thus act on independent gauge variables.
Their norm bound multiplies on the full finite polynomial tensor
space, regardless of the couplings between source coefficients.
Integration over the remaining links and Cauchy–Schwarz give

\[
\frac{|\widehat c_2^{\mathrm{char},J}|}
{\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\mathrm{Haar}}}}
\le
\left[
\sqrt{1015}\,e^{-6\beta_N}\frac{2I_1(6\beta_N)}{6\beta_N}
+6q_{N,J}
\right]^{N^4/3}.
\tag{24}
\]

There is a useful exact comparison to the companion's contracted
square-norm remainder. For `r>=1`, restriction of the positive integral
in (12) to `0<=u<=1/r`, with `e<3` and `pi<4`, gives

\[
e^{-r}\frac{2I_1(r)}r
>\frac16\int_0^{1/r}\sqrt u\,du
=\frac1{9r^{3/2}}.
\tag{25}
\]

Using (12) for the numerator and (25) for the denominator,

\[
\frac{\sqrt{1015}\,e^{-6\beta_N}2I_1(6\beta_N)/(6\beta_N)}
{[e^{-12\beta_N}2I_1(12\beta_N)/(12\beta_N)]^{1/2}}
<\frac{3\sqrt{1015}}{(3\beta_N)^{3/4}}<\frac14
\qquad(\beta_N\ge1024).
\tag{26}
\]

The last inequality is the integer comparison

\[
(3\cdot1024)^3=28991029248
>12^4\cdot1015^2=21362745600.
\tag{27}
\]

For all periods in (1), the inherited tail (3), `beta_N<=N`, and (25)
also imply

\[
\begin{aligned}
\frac{6q_{N,J}}
{[e^{-12\beta_N}2I_1(12\beta_N)/(12\beta_N)]^{1/2}}
&<18N^{-128}(12\beta_N)^{3/4}\\
&<216N^{-127}<\frac14.
\end{aligned}
\tag{28}
\]

For the last inequality, `864<36^2<=N^127` suffices. Equations
(24), (26) and (28) prove the sharper source-dependent upper bound

\[
\boxed{
\frac{|\widehat c_2^{\mathrm{char},J}|}
{\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\mathrm{Haar}}}}
<2^{-N^4/3}
\left[
e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}
\right]^{N^4/6}
\quad(\beta_N\ge1024).}
\tag{29}
\]

The [companion grouped remainder](../tail/contracted_gauge_remainder.md),
equation (8), includes the nonnegative contribution from the `4N^4`
plaquettes outside the batch:

\[
[1-(1-q_{N,J})^{4N^4}]
\left[e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}\right]^{N^4/6}
\ge q_{N,J}
\left[e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}\right]^{N^4/6}.
\tag{30}
\]

But `log 2>1/2`, `N^3/6>=7776>276`, and `log N<N` give

\[
2^{-N^4/3}<N^{-276}<q_{N,J}.
\tag{31}
\]

Consequently, using that full scalar contracted remainder times the
actual second moment also produces a strictly negative current lower
margin for every mass whenever `beta_N>=1024`. Equation (29) is
uniform on that actual asymptotic portion of the prescribed family.
It does not assert failure at all smaller periods.

The conclusion is about an upper error **budget**: (30) is a positive
term inside a certified upper bound, not a lower bound on the actual
signed current error. The actual source-contracted signed remainder
may be far smaller. Equations (29)–(31) show why the scalar budget
cannot certify that fact. They do not exclude a positive margin from
an actual complete contraction of the source with its remainder.

## 6. Preserved data and unresolved calculation

All estimates use the original gauge weight, including its scalar
`exp(-6 beta_N N^4)`. A common positive rescaling of full and finite
weights rescales both the current center and its certified error by
the same factor. Moving that scalar into the source also rescales its
second moment consistently. Such a convention change cannot repair
(18) or (29)–(31).

No source, spinor readout, Pfaffian contribution, cubic contact,
normalization derivative or thermal sign has been discarded. The
one-current argument does not identify the two independent histories
of the physical numerator and determinant. Those histories still
remain independent in their original products. Their common exact
normalization remains `(Z_N c_2)^2`.

This packet does not evaluate the full physical current, its actual
Haar second moment, the thirteen signed bilinears, a numerator
endpoint, or a determinant margin. It proves that the inherited
scalar-tail test cannot supply the requested current lower margin,
and that the companion source-independent square-norm budget has a
further uniform source-degree obstruction at its inherited cutoff.
To proceed by this route one must contract the signed remainder with
the complete source, or prove another error estimate tied to that
same source. No positive source-specific remainder margin is proved
here. Neither the original small-ratio condition nor an admissible
tuned family has been obtained.

## Verification

`verify_old_current_margin.py` checks the frozen inputs, exact periodic
batch incidences including odd periods, rational logarithmic and
positive-series tail inequalities at the first admissible period,
the exact tensor-space constant, and every integer threshold used
above. The generated certificate explicitly separates these finite
checks from the all-period proof (6)–(31). It contains no evaluated
physical center or credited completion increment.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/current_margin_40`.
