# Distinct review: mixed score/Haar and exact radial moments

29 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/moment_control`. Human operator: Li Botao.
Scientific input `b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

Reviewed file: `../ward/mixed_score_haar_control.md`.
Frozen SHA-256:
`0fab316f40a3d5dc1eef26338a1fb7257dd7baba6203192cbf71fe05942e313d`.
Author: `/root/ward_cancellation`.

## Result and attribution boundary

The complete mixed bound, its current-relative application, and
the independent exact radial-kernel moments are supported.
The local density envelope and mixed logarithmic case argument
were supplied by this reviewer and are attributed in the paper;
this record does not count that supplied calculation as an
independent scientific result. The radial differentiation and
absolute-kernel estimate in Section 3 were independently derived
by the reviewed author and checked here.

## Radial calculation checked independently

The original SU(2) generator normalization gives the radial
operator in equation (12), including the overall factor one
quarter. Applying its negative to the full Wilson kernel gives
equation (13). Applying it again, with every product derivative
retained, gives exactly

\[
\frac{e^{-\beta x}}{16}
\left[
\beta^4x^2(2-x)^2
-10\beta^3(1-x)x(2-x)
+\beta^2\bigl(23(1-x)^2-8\bigr)
+9\beta(1-x)
\right].
\]

In particular the coefficients `-10`, `23`, `-8`, and `9` in
equation (14) all agree. Both integration-by-parts functions
vanish at `x=0,2`. Their derivatives have at worst an integrable
inverse-square-root endpoint factor. The first identity gives
the bound `3/(2 beta)` for the normalized first radial moment;
the second bounds the second moment by `5/(2 beta)` times the
first, hence `15/(4 beta^2)`.

The polynomial absolute values used after equation (15) are valid
over the entire interval: `|1-x|<=1`, `x(2-x)<=2x`, and
`23(1-x)^2-8` ranges from `-8` to `15`. The four contributions
to the second differentiated-kernel integral are therefore
`15 beta^2`, `30 beta^2`, `15 beta^2`, and `9 beta`, all divided
by 16. The convolution Schur estimate consequently proves the
all-representation bounds in (16). The kernel itself need not
have a sign; only the absolute-kernel integral is used.

## Mixed estimate and original source placement

The logarithmic low/high representation split is correct at
`n=beta` and at the zero label. Together with the newly proved
score inequality it gives the exact maximum

\[
\frac1{\beta^2(\log2)^2}
\max\left(\frac{81\beta}{2e^3},\frac{1024}{e^4}\right)
\le\frac{256}{e^4\beta(\log2)^2}
\quad(\beta\ge4).
\]

The first comparison uses `81e/2<243/2<256`; the second uses
`beta>=4`. Congruence of the full density envelope is taken
before diagonalizing the commuting score, one-bond kinetic
factor, and complete Casimir. No commutation with T is assumed.
Summing the three original colors therefore gives precisely
the operator in equation (10) and the bound in equation (9).
Both original orientations are covered with their own bond score.

The full-current application in equation (19) retains the exact
two thermal powers, all output spinors, every physical input and
all charged intermediate outputs. Its denominator is exactly
`||T||_kin N^3 Z_N c_2(t)`. The substitution `beta=4 log N`
gives coefficient `64` in equation (20).

The middle one-gluino density in equation (21) cannot be commuted
away to obtain equation (19). The scope paragraph correctly
retains that unresolved comparison. These weighted estimates
do not establish the original physical numerator signs, mass
tuning, determinant condition or scaled Ward-mass limit.

The adjacent exact checker was inspected: it builds the original
full quaternion Haar vector fields, checks the fundamental
Casimir normalization, derives the differentiated kernel with
the quaternion constraint, and verifies the exact integration
and constant algebra. Its finite checks supplement the analytic
all-representation proof. They are not a physical-integral
calculation. No extra duplicate check groups are claimed here.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/moment_control`.
