# Complete source comparison retaining the full kinetic Hermitian part

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_source`.
Input: PR166 at `3c2b94788222790c91d29f72d5ddf5cd53e147ea`.
This is a bounded mathematical continuation of original Wilson B08.
No completion credit is asserted by the author. Independent review is
separately attributed; none of these AI roles is external human refereeing.

## 1. Existing conventions and new exact comparison

Use the complete original Wilson matrix, unitary real charge matrix `C`,
chirality matrix `gamma_5`, full source row matrix `F`, and ordered source
polynomial `P_m(U)` of the
[published reflected-mass proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a66b7bac4860f046683220c4a23f2fb3bf5db2/n1/research/cliff40_20261126/15/b08_numerator_conditioning/sources/reflected_mass_full_sources.md).
In particular, `K` is the full zero-mass Hermitian form already used in
the original local inverse-moment argument:

\[
K=\frac{D_W(0)+D_W(0)^\dagger}{2}
 =\frac12\sum_\mu(T_\mu-I)^\dagger(T_\mu-I)\ge0.
\tag{1}
\]

Every compact link, all twelve original spinor-color coordinates per site,
and every antiperiodic seam sign remain in (1). For a Hermitian matrix,
the absolute value means the unique positive square root of its square.
Thus `|K+m|` is a full matrix function on the original field space.
No physical field or mode is deleted or integrated with a different action.

The complete source norm, with nonnegative probe parameter `t`, is

\[
\|P_m(U)\|_t^2=\sum_I t^{|I|}|P_{m,I}(U)|^2.
\tag{2}
\]

The sum includes every ordered source subset, all spinor outputs, and exact
kernel-saturated coefficients. The source compatibility conditions are
exactly those of the published proof:

\[
\overline F C=C_oF,\qquad F\gamma_5=\gamma_{5,o}F,
\qquad [C_o,\gamma_{5,o}]=0.
\tag{3}
\]

For every compact gauge configuration, every real bare mass, and every
`t >= 0`, the following full pointwise chain holds:

\[
\boxed{
\begin{aligned}
\|P_m(U)\|_t
&\le
\frac{\operatorname{Pf}\!\left(
C[D_W(m)+|K+m|-(K+m)+tF^\dagger F]\right)}
{\operatorname{Pf}C}
\\
&\le
\frac{\operatorname{Pf}\!\left(
C[D_W(|m|)+tF^\dagger F]\right)}
{\operatorname{Pf}C}.
\end{aligned}}
\tag{4}
\]

Both right-hand expressions are nonnegative. At negative mass, the new
middle expression replaces the full Hermitian part `K+m` by `|K+m|`.
This differs from adding `2|m|` to every original coordinate. In particular
the correction vanishes identically whenever `K+m >= 0`, and the middle
expression then uses the original mass even if that mass is negative.
The correction is exactly zero for every configuration at nonnegative mass.

The inequalities can be strict. The finite checks below include a negative
mass example with an exact physical matrix kernel, nonzero saturation,
and a strictly smaller new positive comparison. The general theorem (4)
does not assume a physical spectral gap.

## 2. Complete source identity at every kernel

The published source calculation proves the exact identity

\[
\|P_m(U)\|_t=
\left|\frac{\operatorname{Pf}\!\left(
C[D_W(m)+it\gamma_5 F^\dagger F]\right)}
{\operatorname{Pf}C}\right|.
\tag{5}
\]

Its invertible-matrix proof uses the full Hermitian operator
`gamma_5 D_W(m)` and the complete exterior polynomial. Squaring (5)
gives an identity of continuous polynomials in all original matrix and
source entries, so it holds on every kernel as well. In particular the
vacuum coefficient may vanish while other coefficients in (2) survive.
The imaginary probe is `it gamma_5 F^dagger F`; removing `gamma_5` changes
the identity. This proof uses (5) without dividing by a background
Pfaffian or discarding kernel-saturated terms.

## 3. Full doubled-matrix positivity

Choose an invertible spinor basis in which chirality is diagonal. Both
chirality blocks and every kinetic off-diagonal block remain. The original
relations `D_W(m)^dagger = gamma_5 D_W(m) gamma_5` and (3) give

\[
D_W(m)=
\begin{pmatrix}K_++mI&A\\-A^\dagger&K_-+mI\end{pmatrix},
\qquad
F^\dagger F=
\begin{pmatrix}R_+&0\\0&R_-\end{pmatrix},
\qquad K_\pm\ge0,\quad R_\pm\ge0.
\tag{6}
\]

The subscripts in (6) label the two retained blocks only. A full
Hermitian matrix obeys

\[
\begin{pmatrix}|K_\pm+mI|&K_\pm+mI\\
K_\pm+mI&|K_\pm+mI|\end{pmatrix}\ge0.
\tag{7}
\]

Indeed the invertible unitary sum-and-difference change of basis makes
(7) block diagonal with blocks `|K_pm+mI|+(K_pm+mI)` and
`|K_pm+mI|-(K_pm+mI)`. Each is nonnegative by the scalar spectral
definition of the absolute value. This changes no field dimension.
Adding the complete source contribution gives

\[
\begin{aligned}
&\begin{pmatrix}
|K_\pm+mI|+tR_\pm&K_\pm+mI\pm itR_\pm\\
K_\pm+mI\mp itR_\pm&|K_\pm+mI|+tR_\pm
\end{pmatrix}
\\
&=\begin{pmatrix}|K_\pm+mI|&K_\pm+mI\\
K_\pm+mI&|K_\pm+mI|\end{pmatrix}
+t\begin{pmatrix}R_\pm&\pm iR_\pm\\\mp iR_\pm&R_\pm\end{pmatrix}
\ge0.
\end{aligned}
\tag{8}
\]

The last source matrix is the tensor product of a positive rank-one
two-by-two scalar matrix with the full positive `R_pm`. No commutation
of `R_pm` with `K_pm` is used.

First add a positive `epsilon I` to both diagonal comparison blocks
in (8). Congruence by their inverse square roots makes the normalized
diagonal probe blocks contractions. Congruence on the full original
Dirac matrix therefore compares

\[
\begin{pmatrix}T_+&B\\-B^\dagger&T_-\end{pmatrix},
\quad \|T_\pm\|\le1,
\qquad\text{with}\qquad
\begin{pmatrix}I&B\\-B^\dagger&I\end{pmatrix}.
\tag{9}
\]

Here `B` is the unchanged complete normalized off-diagonal kinetic
matrix; it is an auxiliary matrix in the proof only. The diagonal
blocks of the first matrix times its adjoint obey

\[
T_+T_+^\dagger+BB^\dagger\le I+BB^\dagger,
\qquad
B^\dagger B+T_-T_-^\dagger\le I+B^\dagger B.
\tag{10}
\]

The determinant bound for a positive block matrix follows directly
from its Schur complement, with a further positive identity and a
limit for singular blocks. Applying that bound and determinant
monotonicity to (10) yields

\[
\begin{aligned}
\left|\det\begin{pmatrix}T_+&B\\-B^\dagger&T_-\end{pmatrix}\right|^2
&\le\det(I+BB^\dagger)\det(I+B^\dagger B)
\\
&=\left[\det\begin{pmatrix}I&B\\-B^\dagger&I\end{pmatrix}\right]^2.
\end{aligned}
\tag{11}
\]

Undoing the common congruences proves the first determinant comparison
in (4) with the positive identity included. The full charge relation
passes from `K+m` to `|K+m|`: real polynomials in a Hermitian
charge-compatible matrix preserve that relation, and continuous
polynomial approximation gives its positive square root. All source
Grams have the same charge relation. Thus the comparison matrix has
an oriented real Pfaffian.

Its Hermitian part `|K+m|+tF^dagger F+epsilon I` is strictly positive,
charge-compatible, and commutes with chirality. Its Pfaffian ratio is
positive: interpolate that Hermitian part to a positive scalar identity
inside the same charge-compatible positive cone. Restoring the entire
anti-Hermitian part cannot cross a zero because the real part stays
strictly positive. Thus the orientation is positive. Take the nonnegative
square root of the determinant comparison, use (5), and let
`epsilon` decrease to zero. Pfaffian continuity proves the first
inequality of (4), including all original and comparison kernels.

## 4. Monotonicity proves improvement over mass reflection

For a nonnegative scalar eigenvalue of `K`, the elementary inequality
`|lambda+m| <= lambda+|m|` gives the full operator inequality

\[
|K+m|\le K+|m|.
\tag{12}
\]

The full real source probe is monotone under this Hermitian increase.
To check that claim without assuming simultaneous diagonalization,
interpolate linearly between the two Hermitian parts in (12), keep the
entire anti-Hermitian kinetic term and `tF^dagger F` fixed, and add
`epsilon I > 0` throughout. For a matrix `D` on this interpolation and
its nonnegative Hermitian derivative `dot D`,

\[
\operatorname{Re}D^{-1}
=D^{-\dagger}(\operatorname{Re}D)D^{-1}\ge0,
\tag{13}
\]

\[
\frac{d}{du}\log
\frac{\operatorname{Pf}(CD)}{\operatorname{Pf}C}
=\frac12\operatorname{Re}\operatorname{Tr}(D^{-1}\dot D)
=\frac12\operatorname{Tr}
\bigl(\dot D^{1/2}(\operatorname{Re}D^{-1})\dot D^{1/2}\bigr)
\ge0.
\tag{14}
\]

The positive real orientation just proved justifies the real logarithm.
The interpolation has the original charge relation and chirality
Hermiticity at every parameter. Integrating (14) and then taking
`epsilon` to zero proves the second inequality of (4). Thus (4)
improves the former comparison pointwise even with source Grams that
do not commute with `K`.

## 5. Physical normalization and the exact unclosed input

For real `m > -1` and positive coupling the original thermal partition
`Z_N(m,beta,0)` is strictly positive. Integrate (4) with precisely its
original gauge weight and divide by that partition:

\[
\begin{aligned}
&\frac1{Z_N(m,\beta,0)}
\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU
\\
&\le
\frac1{Z_N(m,\beta,0)}\int e^{-\beta S_W/4}
\frac{\operatorname{Pf}\!\left(
C[D_W(m)+|K+m|-(K+m)+tF^\dagger F]\right)}
{\operatorname{Pf}C}\,dU.
\end{aligned}
\tag{15}
\]

Every original physical source coefficient obeys the corresponding
bound, since (2) gives

\[
|P_{m,I}(U)|\le t^{-|I|/2}\|P_m(U)\|_t
\qquad(t>0).
\tag{16}
\]

Any bounded joint gauge spectator multiplies this absolute bound by
its actual supremum. Summation over the complete finite external tag
list preserves every original coefficient; arbitrary fixed positive
external radii need not be changed. The right side of (15) remains
an auxiliary positive comparison integral divided by the original
physical partition. It is not a redefinition of the physical law.

Equation (4) permits using every previously established reflected-mass
bound as an upper bound for (15). Such reuse retains the old factor

\[
\left(\frac{1+|m|}{1+m}\right)^{6N^4};
\tag{17}
\]

it does not remove that factor from an already normalized theorem.
The new strict pointwise improvement does not by itself prove a
cutoff-uniform normalized bound on negative masses of order `g^2`.
The full kinetic trace estimate in the companion continuation bounds
the size of the matrix correction, but a trace bound on that correction
alone does not bound the logarithmic Pfaffian derivative through an
uncontrolled physical kernel.

There is a second relevant boundary. Because the absolute-value matrix
function depends nonpolynomially on the gauge links and can be
nondifferentiable at a zero of `K+m`, the new positive integrand does
not inherit the old degree-four circle-polynomial estimate for the
theta interface. Such an interface argument needs its own proof, or
must keep the already proved reflected-mass majorant.

No actual tuned mass, compatible interacting trajectory, conditional
coarse-field supremum, local renormalized output, or physical Ward
limit is asserted here. All original B08 acceptance clauses remain.

## 6. Verification boundary

`verify_full_kinetic_comparison.py` enumerates every external source
subset in the declared complete auxiliary matrices and uses exact
rational complex arithmetic. Its fixtures include all twelve
spinor-color coordinates in a full auxiliary one-cell algebra,
noncommuting compatible source Grams, singular vacuum coefficients
with surviving saturation, an invertible change of the full kinetic
basis, and a strict new-versus-old comparison. These are finite
algebra tests, not Wilson simulations or proofs of uniformity.
The arbitrary-size theorem is proved by (5)--(14).

The author certificate records the actual grouped check count and
all exact fixture values. The author run passes **70 declared grouped
checks in nine complete fixtures**. In its negative-mass exact-kernel
fixture, `m=-1/2592` and `t=3/2592` give

\[
P_{m,\varnothing}=0,\qquad P_{m,\{0,1,2,3\}}=36,
\qquad
\|P_m\|_t^2=\frac{324^2+39^2}{2592^4},
\tag{18}
\]

while the new and old positive probes are exactly

\[
\frac{365}{2592^2}<\frac{391}{2592^2}.
\tag{19}
\]

This is an auxiliary four-generator algebra; it is not a claim of an
exact physical Wilson background with those entries. The separate
twelve-generator fixture enumerates all `4096` subsets.
Input byte hashes are recorded separately
in `source_registry.json`; the published prior proof is cited at its
immutable commit. Independent analytic review and replay are recorded
by their actual reviewers outside this author's directory.
