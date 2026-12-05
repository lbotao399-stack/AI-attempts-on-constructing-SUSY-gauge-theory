# A positive integrated contact-density body, and its local-action boundary

Human operator: Li Botao (李博滔). Author: ChatGPT GPT-6 Astra Pro,
`/root/axial_index`. Date: 5 December 2026, Asia/Shanghai. Issue #305;
adjoint overlap. Inputs are the actual original measure, the all-field
index theorem and [the exact contact source identity](../../onsite_axial_sources.md).
This note concerns the finite fully gauge-integrated polynomial. It does
not replace the joint gauge/fermion C13 output or claim B08 completion.

Use the existing `D`, `C`, `chir`, `lambda`, `eta`, `Z_0(eta;U)`, `Z_0`,
and the original ordered source transform. The new statements use only
the previously specified invertible contact multiplier and its finite
Grassmann Fourier transform. Every source coordinate and topological
saturation remains in the polynomial.

## 1. The exact body is nonnegative field by field

At a fixed gauge field, consider the full source polynomial

\[
e^{-\eta^TC^{-1}\eta/2}Z_0(\eta;U).
\]

The body of its inverse source transform is its coefficient of the
complete ordered source product. Since the original number of coordinates
is `12|Lambda|`, both `6|Lambda|` and its relevant Fourier parity are even.
The exact polynomial identity is

\[
\begin{aligned}
&[\eta_1\cdots\eta_{12|\Lambda|}]
\left(e^{-\eta^TC^{-1}\eta/2}
\int d\lambda\,
 e^{\lambda^TCD\lambda/2+\eta^T\lambda}\right)\\
&\qquad=
\operatorname{Pf}\begin{pmatrix}CD&-1\\1&-C^{-1}\end{pmatrix}
=\operatorname{Pf}[C(1-D)].
\end{aligned}
\tag{1}
\]

No inverse of `D` or of `1-D` is used in (1). Thus it includes both
physical zero modes and cutoff modes.

The complementary operator `1-D` obeys all of the same finite algebraic
relations used for massless Pfaffian nonnegativity:

\[
\begin{aligned}
(1-D)^TC&=C(1-D),\\
(1-D)^\dagger&=\mathrm{chir}(1-D)\mathrm{chir},\\
(1-D)+(1-D)^\dagger&=2(1-D)^\dagger(1-D),\\
\{1-D,\mathrm{chir}\}&=2(1-D)\mathrm{chir}(1-D).
\end{aligned}
\]

The real quaternionic pairing and the fixed `Pf(C)=1` orientation remain
unchanged. Either the existing spectral product or the positive-mass
continuation applied to `1-D` therefore proves

\[
\operatorname{Pf}[C(1-D(U))]\ge0
\quad\hbox{on every admitted field}.
\tag{2}
\]

Every nonzero-index sector has a cutoff mode by the complete chirality
trace, so its value in (2) is zero. This does not remove any of its other
source coefficients from the transformed polynomial.

## 2. The body after the original gauge integral is strictly positive

At the identity links, the original even temporal extent and antiperiodic
seam give temporal momenta `(2n+1)pi/N_0`. None is zero or pi modulo
`2pi`; hence the free sine in that direction is nonzero. The free overlap
symbol consequently has neither a zero nor a unit eigenvalue. In
particular `1-D` is invertible there, and (2) is strictly positive.

The full collar weight is strictly positive on an open neighborhood of
the identity links. The Wilson-kernel gap makes `D(U)` continuous there.
After intersecting these neighborhoods, `Pf[C(1-D)]` is strictly positive
on an open set of positive Haar measure. The integrand is nonnegative
everywhere else by (2). Therefore the **original** massless normalization
gives the strict inequality

\[
\boxed{
\frac1{Z_0}\int dU\prod_pW_\beta(U_p)
\operatorname{Pf}[C(1-D(U))]>0.}
\tag{3}
\]

The left side is exactly the body of the fully gauge-integrated inverse
transform of the contact-subtracted source polynomial. It is not being
substituted for the physical partition function `Z_0`. Factoring this
nonzero body merely defines the terminating Grassmann logarithm of that
same finite polynomial. This gives an honest logarithm including every
generated degree, despite singular individual physical covariances and
zero-body topological components.

At trivial external center background the all-field index is a multiple
of four. The existing contact-subtracted source polynomial is invariant
under `eta -> (i chir)^T eta`. The Fourier pairing and the determinant-one
change of all source coordinates transport that invariance to the full
field polynomial. Dividing by its invariant body and taking its finite
Grassmann logarithm preserve the invariance. The scalar Majorana
quadratic changes sign because

\[
(i\,\mathrm{chir})^TC(i\,\mathrm{chir})=-C.
\]

Its coefficient in this **fully gauge-integrated finite contact-density
logarithm** is therefore zero, with every higher-degree term kept.
This statement does not require an invertible Legendre Hessian.

## 3. Why this does not identify the C13 local mass coefficient

There are two distinct remaining requirements. First, (3) is a full gauge
integral. It does not give a nonzero body on every conditional coarse-gauge
fiber, nor a volume/step-uniform bound for its reciprocal or its gauge
derivatives. Second, even where the contact transform has a nonzero body,
its field logarithm need not have the local norm required by C13.

The second obstruction already has an exact free-field calculation. Where
`1-D` is invertible the fixed-field inverse transform can be written

\[
\operatorname{Pf}[C(1-D)]
\exp\!\left[\frac12\lambda^TC D(1-D)^{-1}\lambda\right].
\tag{4}
\]

This identity requires only the cutoff complement inverse; the original
polynomial (1) is still the definition at its singularities. Take an even
spatial extent and the momentum with one spatial component pi, the two
others zero, and temporal component `p=pi/N_0`. In the literal Wilson
donor and overlap normalization,

\[
D(p)=\frac12\left[
1+\frac{2-\cos p+i\gamma_4\sin p}{\sqrt{5-4\cos p}}
\right].
\]

Multiplying numerator and denominator in the matrix quotient gives

\[
\begin{aligned}
D(p)(1-D(p))^{-1}
 &=i\gamma_4\frac{\sin p}
 {\sqrt{5-4\cos p}-(2-\cos p)}\\
 &=i\gamma_4\frac{\sqrt{5-4\cos p}+2-\cos p}{\sin p},\\
\bigl\|D(p)(1-D(p))^{-1}\bigr\|
 &\ge\frac2{\sin(\pi/N_0)}\ge\frac{2N_0}{\pi}.
\end{aligned}
\tag{5}
\]

The first equality uses
`(5-4 cos p)-(2-cos p)^2=sin^2 p`; the constant terms cancel in the
matrix numerator and the remaining term is the displayed Clifford
component. The lower bounds use `sqrt(5-4 cos p)>=2-cos p>=1` and
`sin x<=x` for positive `x`. Thus finite antiperiodic boxes avoid the
exact pole but do not give a uniform local Gaussian reference for (4).

A source contact change is local and invertible as a polynomial map. That
fact does not imply that taking a field logarithm after the inverse source
transform preserves a local interaction norm. Equation (5) prevents that
unjustified inference even before gauge fluctuations.

Consequently (1)--(3) supply a finite integrated density logarithm and its
exact scalar selection. A proof that a mass coefficient extracted from
the actual joint C13 output agrees with that selection still needs the
local-output prescription and quantitative estimates. The original
separated two-spin Ward-mass prescription additionally needs nonvanishing
of its two unrestricted readings; positivity in (3) does not calibrate
those different observables. No full B08 or C13 credit is requested here.
