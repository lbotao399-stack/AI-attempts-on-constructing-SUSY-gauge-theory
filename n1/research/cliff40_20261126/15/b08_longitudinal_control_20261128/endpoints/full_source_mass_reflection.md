# Exact mass reflection of the complete Wilson source functional

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/physical_endpoints`. 27 November 2026, America/Los_Angeles.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Immutable input: `1f014a7797c1b7c8b9208652b4343c710bf8ae8f`.

**Bounded algebraic result; no original-cap endpoint supplier or new credit.**
Work at theta zero in the original unfluxed center background.
This calculation keeps the complete original Wilson matrix, all four
spinor positions, three adjoint colors, every gauge integration, the
Berezin orientation and the original spin boundary signs. The exact
reflection acts about mass `-4`, and changes the source momentum. It
does not reflect the original zero-momentum mass condition about zero.

The original action, shifts, clover currents and decomposition `D_W=K+W+m`
are [the complete Ward source][ward], equations (2), (4), (5), and (9).
The original readouts and mass quotient are [the fixed physical condition][condition],
equations (2.2) and (3.2). The original chirality matrix is `gamma_5`;
it anticommutes with all four Euclidean gamma matrices and commutes with
the spin-independent Wilson term.

## 1. Chirality does not implement the required reflection

Directly from the complete decomposition,

\[
\gamma_5D_W(m)\gamma_5=-K+W+m,
\qquad
\boxed{D_W(-m)=-\gamma_5D_W(m)\gamma_5+2W.}
\tag{1}
\]

Thus the original Wilson term remains. Dropping `2W` would change the
regulated theory. Gamma-five hermiticity instead states

\[
D_W(m)^\dagger=\gamma_5D_W(m)\gamma_5
\]

at real mass; it supplies no identity between the original two cap
endpoints. This conclusion concerns an operator identity, not an
estimate of a smooth-background remainder.

## 2. The complete invertible staggering change

Suppose that `N` is even. Multiplication of each original field at `x`
by `(-1)^(x_0+x_1+x_2+x_3)` is periodic on the full torus. Each forward
or backward shift acquires precisely a minus sign, including a shift
through the antiperiodic temporal seam. The original Wilson matrix gives

\[
\begin{aligned}
&(-1)^{x_0+x_1+x_2+x_3}D_W(m)
 (-1)^{x_0+x_1+x_2+x_3}\\
&\quad=m+4+\frac12\sum_{\mu=0}^3
 \big[(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\big]
 =-D_W(-8-m).
\end{aligned}
\tag{2}
\]

The multiplication signs on the first line denote multiplication
operators on the original full field, not selection of a subspace.
Set, in the original Berezin integral, exactly

\[
\lambda(x)\longmapsto i(-1)^{x_0+x_1+x_2+x_3}\lambda(x).
\tag{3}
\]

There are twelve original Majorana coordinates at each site. The
ordinary determinant of (3) is

\[
\prod_x\big[i(-1)^{x_0+x_1+x_2+x_3}\big]^{12}=1.
\tag{4}
\]

The Berezin Jacobian is its reciprocal and is also one. The original
division by `Pf(C)` is unchanged. Because the site multiplier commutes
with `C`, equation (2) gives

\[
\frac12
\left(i(-1)^{x_0+x_1+x_2+x_3}\lambda\right)^T
C D_W(-8-m)
\left(i(-1)^{x_0+x_1+x_2+x_3}\lambda\right)
=\frac12\lambda^TC D_W(m)\lambda.
\tag{5}
\]

Consequently, for **every original polynomial spectator** `O`, including
every source degree and all coincident contact monomials,

\[
\begin{aligned}
&\int dU\,e^{-S_W/g^2}\int d_C\lambda\,
 e^{-\lambda^TC D_W(-8-m)\lambda/2}\,O(U,\lambda)\\
&=\int dU\,e^{-S_W/g^2}\int d_C\lambda\,
 e^{-\lambda^TC D_W(m)\lambda/2}\,
 O\!\left(U,i(-1)^{x_0+x_1+x_2+x_3}\lambda\right).
\end{aligned}
\tag{6}
\]

All gauge variables and their normalized Haar factors are identical on
both sides. No background, source coefficient or kernel stratum is
removed. The identity is polynomial in the mass and is valid even when
the background Dirac matrix is singular. Its source-free case is

\[
\boxed{Z_N(-8-m,\beta)=Z_N(m,\beta),\qquad N\text{ even}.}
\tag{7}
\]

Division by the common partition in (7) is permitted whenever it is
nonzero. In particular the accepted [positivity for `m>-1`][positivity] transfers to
the reflected interval `-8-m<-7`. This interval is a different Wilson
mass branch and does not enlarge the original B08 mass cap by convention.

## 3. Full current sums and the centered derivative

At every admitted separated time, the three original linear clover
currents `chi,S_0,T_0` all transform
by the same scalar in (3), with every clover leaf unchanged. At time `t`
their full timeslice sums therefore transform as

\[
\sum_{\vec x}\Phi(t,\vec x)
\longmapsto
i(-1)^t\sum_{\vec x}(-1)^{x_1+x_2+x_3}\Phi(t,\vec x),
\qquad\Phi=\chi,S_0,T_0.
\tag{8}
\]

The original probe at the origin acquires the factor `i`. Since
`(-1)^(t+1)=(-1)^(t-1)=-(-1)^t`, the **original centered difference**
on `S_0` or `T_0` acquires the additional minus sign. Thus, with the
right-hand readouts constructed from the explicit full staggered sum
in (8), the transformations of all six original scalar readouts are

\[
\begin{aligned}
 c_i(-8-m)&=-(-1)^t
 c_i\big|_{m,\;\sum_{\vec x}(-1)^{x_1+x_2+x_3}},\\
 \tau_i(-8-m)&=(-1)^t
 \tau_i\big|_{m,\;\sum_{\vec x}(-1)^{x_1+x_2+x_3}},\\
 s_i(-8-m)&=(-1)^t
 s_i\big|_{m,\;\sum_{\vec x}(-1)^{x_1+x_2+x_3}},
 \qquad i=1,2.
\end{aligned}
\tag{9}
\]

In each expression on the left the full original unstaggered sum is
understood. The determinant changes sign, while the mass numerator does
not. Therefore, whenever the displayed denominators are nonzero,

\[
\boxed{
\left.\frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1}
 \right|_{-8-m,\;\sum_{\vec x}}
=-
\left.\frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1}
 \right|_{m,\;\sum_{\vec x}(-1)^{x_1+x_2+x_3}}.}
\tag{10}
\]

The original mixing quotient is unchanged under this paired
transformation. Equation (10) relates zero spatial momentum to
`(pi,pi,pi)`, and mass `-8-m` to `m`; it is not an oddness statement
for the original mass quotient at `m` and `-m` with the original probe.
The complete polynomial identity (6) keeps the cubic Ward defect as
well. Its cubic terms acquire their actual sitewise factors from (3);
they are not silently treated as linear currents.

If `N` is odd, (3) changes all spatial spin boundaries from periodic
to antiperiodic and the temporal boundary from antiperiodic to periodic.
The original thermal functional is then not the functional on the right
with the same spin structure. In particular (7) is not asserted for
the original odd-period thermal theory.

## 4. Exact full-integral obstruction to mass-zero reflection

The original source-free Pfaffian polynomial has degree `6N^4` and
leading coefficient one at every gauge field. For `N>=2` no single
shift has a diagonal site entry. Consequently

\[
\operatorname{Tr}D_W(0)=4\cdot12N^4=48N^4.
\tag{11}
\]

The coefficient of `m^(6N^4-1)` in the normalized Pfaffian is one half
of this trace. One way to verify the coefficient without assuming any
inverse at finite mass is to introduce a formal variable `z`: the
normalized Pfaffian of `C(I+zD_W(0))` has constant term one, and its
square is `det(I+zD_W(0))`. Comparing the coefficient of `z` gives
exactly half the trace in (11).

Use the existing `Z_gauge` for the original pure-gauge integral, with
the original Wilson weight and every original Haar integration; it is
strictly positive. After the **complete original gauge integration**, the coefficients of
`m^(6N^4)` and `m^(6N^4-1)` in `Z_N(m,beta)` are therefore, respectively,

\[
\boxed{Z_{\rm gauge},\qquad24N^4Z_{\rm gauge}.}
\tag{12}
\]

Since `6N^4` is even, the coefficient of `m^(6N^4-1)` in
`Z_N(m,beta)-Z_N(-m,beta)` is exactly

\[
\boxed{48N^4 Z_{\rm gauge}\ne0.}
\tag{13}
\]

At `N=36`, the mass degree and these integer coefficients are

\[
6\cdot36^4=10077696,\qquad
24\cdot36^4=40310784,\qquad
48\cdot36^4=80621568.
\tag{14}
\]

Thus evenness of the full signed functional about zero is false; it
cannot be used to infer the required endpoint signs. This calculation
does not assert that every quotient of its source coefficients must
fail every parity identity. The original Ward quotient still requires
its own physical estimate.

## 5. Scope and finite verification

The companion checker verifies the complete four-spinor Clifford and
charge-conjugation algebra; all site/color/spin blocks of a full
192-coordinate thermal Wilson field with noncommuting rational compact
links; the mass-reflection congruence, retained Wilson remainder and
all seam signs; all 4096 local Majorana source monomial phases at each
site parity; the centered-difference and quotient signs; and the exact
highest coefficients. Those finite checks supplement the all-parameter
polynomial change of variables. They do not evaluate a full `N=36`
compact integral or establish original-cap tuning.

No new acceptance requirement, physical endpoint sign, tuned mass,
compatible trajectory, normalized-source improvement or score increase
is claimed. The useful conclusion is the precise symmetry that remains
available, together with the exact reason it does not solve B08.3.

[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/current_and_ward.md
[condition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/original_condition.md
[positivity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1f014a7797c1b7c8b9208652b4343c710bf8ae8f/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md
