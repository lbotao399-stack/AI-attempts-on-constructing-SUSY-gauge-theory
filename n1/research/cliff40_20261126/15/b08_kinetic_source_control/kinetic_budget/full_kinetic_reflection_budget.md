# A full Wilson heat-trace bound for the kinetic reflection surplus

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`. The sharper scalar exponential
majorant in equation (4) was also supplied independently by
`/root/signed_source` during discussion. Separate analytic review is
attributed in the packet; no external review or formal verification is claimed.

Task `cliff40-15`, Issue 149, original Wilson B08/C14 continuation.
Input: `3c2b94788222790c91d29f72d5ddf5cd53e147ea`, PR 166.
This is an auxiliary full-matrix estimate. It keeps the original gauge
field, all four spinors, all three adjoint colors and the thermal seam.
It is not a bound on a normalized physical source functional.

## 1. Statement in the original Wilson normalization

The canonical Wilson shifts obey the original exact identity

\[
\operatorname{Re}D_W(0)
=\frac12\sum_{\mu=0}^{3}(T_\mu-I)^\dagger(T_\mu-I)
=4I-\frac12\sum_{\mu=0}^{3}(T_\mu+T_\mu^\dagger)\ge0.
\tag{1}
\]

Here `Re` is the Hermitian part of the matrix. The modulus of a Hermitian
matrix is its positive square root after squaring; it acts on the whole
original matrix space. The trace below includes all `12N^4` coordinates.
For a real scalar, its positive part is the maximum of that scalar and
zero. Applying this same continuous function to a Hermitian matrix
defines the positive-part matrix, without deleting any physical field.

For every compact gauge field, every negative real bare mass and every
positive real number `s`,

\[
\boxed{\begin{aligned}
0\le{}&\operatorname{Tr}\bigl(
 |\operatorname{Re}D_W(m)|-\operatorname{Re}D_W(m)\bigr)\\
\le{}&\frac{24e^{s|m|-1}}{s}
 \left[\sum_{j=0}^{N-1}
 e^{-s(1-\cos(2\pi j/N))}\right]^4\\
\le{}&\frac{24e^{s|m|-1}}{s}
 \left(1+N\sqrt{\frac{\pi}{8s}}\right)^4.
\end{aligned}}
\tag{2}
\]

The parameter `s` is only the heat parameter in this estimate; it does
not change the original action, the physical temperature or a source.
Choosing `s=3/|m|` gives the explicit bound

\[
\boxed{\displaystyle
\operatorname{Tr}\bigl(
 |\operatorname{Re}D_W(m)|-\operatorname{Re}D_W(m)\bigr)
\le8e^2|m|
 \left(1+N\sqrt{\frac{\pi|m|}{24}}\right)^4.}
\tag{3}
\]

At nonnegative mass the left side is exactly zero. The theorem holds
in particular on the original signed cap, and does not assume a
physical spectral gap or a restriction of gauge configurations.

The companion [complete source comparison](../signed_source/full_kinetic_comparison.md)
uses exactly this Hermitian replacement, with the entire
anti-Hermitian kinetic part and all source rows retained.

## 2. Scalar bound and the complete covariant heat trace

For a real number `y`, the elementary inequality `e^(sy-1)>=sy`
and positivity of the exponential imply

\[
 \max(y,0)\le\frac{e^{sy-1}}s,\qquad s>0.
\tag{4}
\]

Equivalently, for `y>0` the maximum of `y e^(-sy)` is `1/(es)`;
for `y<=0` the left side is zero. Since every eigenvalue of (1) is
nonnegative, applying (4) on the complete spectral list gives

\[
\begin{aligned}
&\operatorname{Tr}\bigl(
 |\operatorname{Re}D_W(m)|-\operatorname{Re}D_W(m)\bigr)\\
&=2\operatorname{Tr}
 \bigl(|m|I-\operatorname{Re}D_W(0)\bigr)_+\\
&\le\frac{2e^{s|m|-1}}s
 \operatorname{Tr}e^{-s\operatorname{Re}D_W(0)}.
\end{aligned}
\tag{5}
\]

Expand the exponential in (1) in its norm-convergent power series:

\[
 e^{-s\operatorname{Re}D_W(0)}
 =e^{-4s}\sum_{r=0}^{\infty}\frac{(s/2)^r}{r!}
 \left[\sum_{\mu=0}^{3}(T_\mu+T_\mu^\dagger)\right]^r.
\tag{6}
\]

Each diagonal matrix element is a sum over every closed nearest-neighbor
walk on the periodic vertex lattice. Its coefficient is the actual
adjoint parallel transport along that walk, multiplied by its original
thermal sign. All four spinors have the identity action in (1).
The modulus of the trace of an adjoint orthogonal transport is at most
three, and the spinor trace is four. Thus the absolute value of each
closed-walk trace is at most twelve. This includes winding walks; their
thermal signs remain on the left side of the bound.

For each power in (6), the sum of those absolute bounds is twelve times
the trace of the corresponding scalar adjacency power on the periodic
vertex lattice. No charged thermal partition is substituted. Absolute
convergence, using the adjacency norm at most eight, justifies summing
the coefficient bounds. The scalar periodic shifts commute, so the
exact finite Fourier diagonalization of this comparison trace gives

\[
\begin{aligned}
\operatorname{Tr}e^{-s\operatorname{Re}D_W(0)}
&\le12\sum_{j_0,j_1,j_2,j_3=0}^{N-1}
 \exp\left[-s\sum_{\mu=0}^{3}
      (1-\cos(2\pi j_\mu/N))\right]\\
&=12\left[\sum_{j=0}^{N-1}
      e^{-s(1-\cos(2\pi j/N))}\right]^4.
\end{aligned}
\tag{7}
\]

The Fourier calculation is solely of the scalar upper bound; it makes
no Fourier or flat-background substitution in the interacting matrix.
Equations (5) and (7) prove the first upper bound in (2).

## 3. The finite-period Gaussian sum, with its constant

For `0<=j<=N/2`, concavity of sine on `[0,pi/2]` gives

\[
 1-\cos(2\pi j/N)=2\sin^2(\pi j/N)\ge\frac{8j^2}{N^2}.
\tag{8}
\]

Pair the remaining terms with `N-j`. If `N` is even, counting the
term `j=N/2` twice only increases the upper bound. Because the Gaussian
is decreasing on the positive half-line,

\[
\begin{aligned}
\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}
&\le1+2\sum_{j=1}^{\infty}e^{-8sj^2/N^2}\\
&\le1+2\int_0^\infty e^{-8sx^2/N^2}\,dx\\
&=1+N\sqrt{\frac{\pi}{8s}}.
\end{aligned}
\tag{9}
\]

This proves the second upper bound in (2), including the finite-period
term one. Substitution of `s=3/|m|` proves (3).

For comparison, reflecting the entire negative mass uniformly gives
exactly

\[
 \operatorname{Tr}\bigl(
 \operatorname{Re}D_W(|m|)-\operatorname{Re}D_W(m)\bigr)
 =24N^4|m|.
\tag{10}
\]

The companion comparison uses the smaller complete Hermitian matrix,
since the scalar inequality `|x+m|<=x+|m|` holds for every `x>=0`.
Combining (3) with (10), the ratio of the two trace budgets is at most

\[
 \frac{e^2}{3}
 \left(\frac1N+\sqrt{\frac{\pi|m|}{24}}\right)^4.
\tag{11}
\]

The ratio is also at most one by the pointwise matrix comparison.

## 4. Negative logarithmic masses and the exact remaining gap

For a fixed positive real number `c` and the test sequence
`m_N=-c/log N`, substitution in (3) yields

\[
\begin{aligned}
&\frac1{N^4}\operatorname{Tr}\bigl(
 |\operatorname{Re}D_W(-c/\log N)|
       -\operatorname{Re}D_W(-c/\log N)\bigr)\\
&\le\frac{8e^2c}{\log N}
 \left(\frac1N+\sqrt{\frac{\pi c}{24\log N}}\right)^4.
\end{aligned}
\tag{12}
\]

All terms are nonnegative. Multiplication by `(log N)^3`, followed by
the limit of the explicit right side, gives the gauge-uniform statement

\[
\limsup_{N\to\infty}\ \sup_U
\frac{(\log N)^3}{N^4}
 \operatorname{Tr}\bigl(
 |\operatorname{Re}D_W(-c/\log N)|
       -\operatorname{Re}D_W(-c/\log N)\bigr)
\le\frac{e^2\pi^2c^3}{72}.
\tag{13}
\]

This is a comparison on that specified mass sequence; it does not
identify it with an actual Ward-tuned mass. The constant is obtained
without replacing any source coefficient or gauge integration.

A small trace of a Hermitian perturbation is not a small relative
Pfaffian perturbation near a kernel. For example, on the complete
two-coordinate skew algebra with charge matrix
`C=[[0,1],[-1,0]]`, the two positive Dirac matrices `epsilon I`
and `(epsilon+h)I` have perturbation trace `2h`, while the ratio
of their oriented Pfaffians is `1+h/epsilon`. For fixed `h>0`
it is unbounded as `epsilon` decreases to zero. This is an auxiliary
algebraic example, not a Wilson counterexample.

Consequently (3) cannot replace the missing normalization and complete
source-weighted comparison for the original signed physical law. The
companion majorant keeps a new explicit comparison integral, which still
needs to be divided by the original physical partition. No B08 or C14
closure, new score, physical gap or interacting trajectory follows.

## 5. Exact finite checks and imported data

The companion verifier checks the matrix identities and closed-walk
coefficient bounds on a complete four-dimensional `2^4` torus with
noncommuting adjoint link rotations and the original thermal seam.
The spinor factor is retained as the exact tensor identity `I_4`.
It also enumerates the full `972` eigenvalues of the real part on a
flat `3^4` torus with allowed temporal holonomy `i sigma_3`, including
all original thermal signs. At `m=-1/2592` the exact surplus is

\[
 \operatorname{Tr}\bigl(
 |\operatorname{Re}D_W(m)|-\operatorname{Re}D_W(m)\bigr)
 =\frac1{162},\qquad 24\,3^4|m|=\frac34.
\tag{14}
\]

The bound for arbitrary volume is proved by (4)--(9), not by these
fixtures. No numerical exponential evaluations certify the inequalities.

Original normalization and matrix identity:
[reflected-mass full source proof, equations (1), (9)--(15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f8a66b7bac4860f046683220c4a23f2fb3bf5db2/n1/research/cliff40_20261126/15/b08_numerator_conditioning/sources/reflected_mass_full_sources.md).
The full signed-measure limitation is also recorded in
[signed mass transfer boundary, sections 3--5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3c2b94788222790c91d29f72d5ddf5cd53e147ea/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md).
