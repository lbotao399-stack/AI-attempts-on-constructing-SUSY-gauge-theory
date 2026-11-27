# Full kinetic degree and original real mass zeros

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166,
Issue149, task `cliff40-15`. Original Wilson B08/C14.

This is an exact finite-regulator estimate, uniform in all original compact
gauge links. It bounds the degree of the complete kinetic interpolation
and the number of zeros of the original Pfaffian as the real mass varies.
It does not estimate the physical probability of negative Pfaffians or a
normalized source functional. All twelve spinor/color coordinates at
every site remain in the matrices and every count.

## 1. The two counts and the same complete heat trace

The original `K` is the full Hermitian part of the massless Wilson matrix:

\[
K=\operatorname{Re}D_W(0)
=\frac12\sum_{\mu=0}^{3}(T_\mu-I)^\dagger(T_\mu-I)\ge0.
\tag{1}
\]

The complete thermally signed shifts in (1) are unchanged. For a Hermitian
matrix the subscript `+` denotes its positive part, on its entire matrix
space. Thus the complete interpolation used by the companion theorem is

\[
\frac{\operatorname{Pf}\!\left(
C\left[D_W(0)-K+(K+m)_+
       +z(-K-m)_++tF^\dagger F\right]\right)}{\operatorname{Pf}C}.
\tag{2}
\]

Here `z` is the companion's auxiliary kinetic interpolation parameter;
`t` is the original nonnegative source-probe parameter, and `F` keeps the
entire compatible source row family. At `t=0`, `z=-1` gives the original
physical vacuum Pfaffian, and `z=1` gives the kinetic comparison Pfaffian.
No field or source is replaced in the original physical integral.

Fix any negative real `m` and any nonnegative real `t`. The following two
integers each obey the bound (3): the degree in `z` of (2), when that
polynomial is nonzero; and the number of real zeros of the original
polynomial `Pf(C D_W(m'))/Pf C` in the interval `[m,0]`, counted with their
algebraic multiplicities. The prime on `m'` only denotes the mass variable
in this polynomial; the interval endpoint remains the prescribed `m`.

\[
\boxed{\begin{aligned}
\text{each count}
&\le 6e^{s|m|}
 \left[\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}\right]^4\\
&\le 6e^{s|m|}
 \left(1+N\sqrt{\frac{\pi}{8s}}\right)^4,
\qquad s>0,\\
\text{each count}
&\le 6e^2\left(1+N\sqrt{\frac{\pi|m|}{16}}\right)^4.
\end{aligned}}
\tag{3}
\]

Each count is also at most the full Pfaffian degree `6N^4`. An identically
zero interpolation polynomial has no nonzero coefficients and is treated
separately; no degree of a zero polynomial is asserted.

The heat parameter `s` in (3) is an auxiliary positive number. The last
line takes exactly `s=2/|m|`; it does not change the physical temperature.

## 2. Polynomial degree, including every source coefficient

The coefficient of `z` in the skew matrix in (2) is
`C(-K-m)_+`. Its rank equals the rank of the full matrix `(-K-m)_+`.
In the exterior-power formula for a Pfaffian, selecting `j` such factors
requires its `j`th exterior power. That power is zero when `2j` exceeds
this rank. The other factors, including all of `tF^dagger F`, remain
unchanged. Consequently

\[
\deg_z\operatorname{Pf}\!\left(
C[D_W(0)-K+(K+m)_++z(-K-m)_++tF^\dagger F]\right)
\le\frac12\operatorname{rank}(-K-m)_+.
\tag{4}
\]

The same conclusion holds for every coefficient of the full polynomial
in `t`. This is a polynomial identity at all kernels, without an inverse.

For every eigenvalue of `K` less than `|m|`, its contribution to
`e^{s|m|} Tr exp(-sK)` is at least one. Summing on the entire spectrum gives

\[
\frac12\operatorname{rank}(-K-m)_+
\le\frac12 e^{s|m|}\operatorname{Tr}e^{-sK}.
\tag{5}
\]

The accepted complete heat calculation at science commit
`7861bf9c3efaf31afcb26b9bf53aa888809d4e59`,
[`b08_kinetic_source_control/kinetic_budget/full_kinetic_reflection_budget.md`](../../b08_kinetic_source_control/kinetic_budget/full_kinetic_reflection_budget.md),
equations(6)--(9), proves

\[
\operatorname{Tr}e^{-sK}
\le12\left[\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}\right]^4
\le12\left(1+N\sqrt{\frac{\pi}{8s}}\right)^4.
\tag{6}
\]

That calculation includes every closed covariant walk and every thermal
winding sign. The scalar periodic heat trace on the right is an upper
bound, not a changed physical measure. Equations(4)--(6) give the first
assertion of(3). The imported proof's SHA256 is
`f29a7a0ba6fe2515f62059a5907532d651b383e5bf98a5ec8c4c5d38693c1c3a`;
its input Git blob is `827c6414bbd730e5a1d6b7727d2b5e5f691d445c`.

## 3. Original Pfaffian zeros without normality of the Wilson matrix

The matrix `D_W(0)` need not be normal. Use a complete unitary Schur basis
only to calculate its whole spectral list; no field subspace is removed.
Write `lambda_j` for the eigenvalues in that list, including algebraic
multiplicity, and `v_j` for the corresponding orthonormal basis columns.
The diagonal of the Schur matrix gives

\[
\operatorname{Re}\lambda_j=v_j^\dagger K v_j\ge0,
\qquad
e^{-s\operatorname{Re}\lambda_j}
\le v_j^\dagger e^{-sK}v_j.
\tag{7}
\]

The second inequality is scalar Jensen applied to the complete spectral
measure of `K` in this unit vector. Explicitly its weights are the squared
coordinates in any orthonormal eigenbasis of `K`, are nonnegative and sum
to one; the scalar function `exp(-sx)` is convex. Summing all columns,

\[
\sum_{j=1}^{12N^4}e^{-s\operatorname{Re}\lambda_j}
\le\operatorname{Tr}e^{-sK}.
\tag{8}
\]

The exact polynomial identity

\[
\left[\frac{\operatorname{Pf}(C D_W(m'))}
                 {\operatorname{Pf}C}\right]^2
=\det(D_W(0)+m'I)
\tag{9}
\]

shows that a real Pfaffian zero at `m'` has twice its multiplicity as a
real eigenvalue `-m'` of `D_W(0)`. Every zero in `[m,0]` therefore contributes
twice to the full spectral count with real part at most `|m|`. Equations
(7)--(9) give

\[
2\,\text{number of real Pfaffian zeros in }[m,0]
\le e^{s|m|}\operatorname{Tr}e^{-sK}.
\tag{10}
\]

This proves the second assertion of(3), including possible nontrivial
Jordan blocks at negative masses. There are no positive real mass zeros.
The original oriented Pfaffian is monic of degree `6N^4`, so it is not the
zero polynomial.

## 4. The original thermal mass-zero kernel

At zero mass a stronger exact statement is available:

\[
\dim\ker D_W(0)\in\{0,4,8\},\qquad
\operatorname{ord}_{m'=0}\operatorname{Pf}(C D_W(m'))\in\{0,2,4\}.
\tag{11}
\]

Indeed if `D_W(0)` annihilates a vector, its real quadratic form in(1)
is zero, so every `(T_mu-I)` annihilates it. The converse follows because
the entire anti-Hermitian hopping part also vanishes on such a vector.
The same reasoning applies to `D_W(0)^dagger`. Thus the kernel is common
to the matrix and its adjoint, and zero has no nontrivial Jordan block.

The shifts are the identity on the complete four-spinor space. Their color
equations are real, so the complex parallel-color space is the complexification
of its real solution space. A parallel color section is determined by its
three-component value at any vertex.
The antiperiodic temporal cycle requires the adjoint holonomy around that
cycle to act as minus the identity on this value. An SO(3) rotation has a
minus-one eigenspace of dimension at most two. The number of independent
parallel color sections is therefore zero, one or two. Tensoring with
all four spinors proves the first part of(11), and(9) proves the second.
This uses the actual temporal seam, without a physical mass-gap assumption.

If the color dimension is two, every plaquette adjoint rotation fixes two
independent vectors and hence is the identity. Every fundamental plaquette
is then a central element `I` or `-I`. Its anti-Hermitian traceless part
is zero; consequently every original four-leaf clover vanishes. The full
clover-dressed current rows vanish on such a background. The color
dimension-one case is different: an adjoint rotation may fix its axis
while its fundamental anti-Hermitian part along that axis is nonzero.
The companion exact Wilson construction realizes that case, retains all
four current outputs, and saturates its four-dimensional kernel.

## 5. Explicit logarithmic-mass count and the unresolved normalization

For the previously used test family `m=-c/log N`, with fixed positive `c`,
equation(3) gives, separately for each count,

\[
\frac{(\log N)^2}{N^4}\,\text{count}
\le6e^2\left(\frac{\sqrt{\log N}}{N}
                   +\sqrt{\frac{\pi c}{16}}\right)^4.
\tag{12}
\]

In particular its gauge-uniform limit superior is at most

\[
\boxed{\frac{3e^2\pi^2c^2}{128}.}
\tag{13}
\]

The test family is not identified with a physical tuned trajectory. A
bound on the number of interpolation powers or mass zeros supplies no
lower bound on the even-minus-odd coefficient balance in the companion
normalization theorem. A single pair of nearby zeros can make that balance
arbitrarily small. The complete auxiliary twelve-coordinate counterexample
there has bounded interpolation degree and vanishing correction trace,
yet its comparison-to-physical ratio diverges. Neither(3) nor(11) replaces
the original signed denominator or completes an existing milestone.

## 6. Finite verification

`verify_full_kinetic_degree_and_mass_roots.py` checks a complete original
`2^4` thermal Wilson matrix with flat temporal holonomy `i sigma_3`:
all192spinor/color/site coordinates, all four shifts and their thermal
signs, a complete invertible Fourier basis, the whole Pfaffian polynomial,
every real mass zero and its multiplicity, exact interpolation degrees,
and the heat comparisons at `s=log2` using rational arithmetic. It also
checks the explicit constants in(3) and(13). This finite fixture is not
an admitted B08period and is not used to assert the all-period theorem;
the proof above supplies that theorem, including the original B08periods.
