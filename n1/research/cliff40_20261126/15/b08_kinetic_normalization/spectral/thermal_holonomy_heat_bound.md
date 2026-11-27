# The complete thermal holonomy improves the kinetic heat bound

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166,
Issue149, task `cliff40-15`. Original Wilson B08/C14.
The exact correction-trace supremum in section5 was suggested by
`/root/normalization_research` during independent review; that
contribution is separately attributed from the root-authored heat proof.

The original antiperiodic temporal sign and the full adjoint holonomy
give a stronger heat estimate than replacing every color by a periodic
scalar. All original compact links and all twelve spinor/color positions
at every site remain. The result holds at every integer `N>=2`.

## 1. Complete statement

Keep the full original Hermitian kinetic matrix

\[
K=\operatorname{Re}D_W(0)
=4I-\frac12\sum_{\mu=0}^{3}(T_\mu+T_\mu^\dagger).
\tag{1}
\]

For every compact gauge field and every positive real heat parameter `s`,

\[
\boxed{\begin{aligned}
\operatorname{Tr}e^{-sK}
\le{}&4\left[\sum_{j=0}^{N-1}
 e^{-s(1-\cos(2\pi j/N))}\right]^3\\
&\quad\times\left[
2\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}
+\sum_{j=0}^{N-1}e^{-s(1-\cos((2j+1)\pi/N))}\right].
\end{aligned}}
\tag{2}
\]

The trace includes all `12N^4` coordinates. The two scalar sums are
comparison heat traces, and neither is a new physical partition.
Equation(2) is sharp: equality holds on the full flat field with
temporal seam link `i sigma_3`, every other link identity, and the
original antiperiodic gluino sign.

Let `lambda_9(K)` denote the ninth eigenvalue of the entire Hermitian
matrix in increasing order, with every multiplicity included. Then

\[
\boxed{
\lambda_9(K)>
\frac{\log(36/35)}{1024N^2}
>\frac1{36864N^2}.}
\tag{3}
\]

The lowest eight eigenvalues are retained and may vanish. Equation(3)
is a proved finite-regulator kinetic bound on a specified ordered
eigenvalue, not a positive gap assumption for the physical theory.

Throughout the negative mass tube

\[
-\frac1{36864N^2}\le m<0,
\tag{4}
\]

the complete kinetic interpolation of the companion coefficient theorem
has degree at most four in its auxiliary variable `z`, for every
nonnegative source probe and every compatible original source Gram.
The original fixed-background vacuum Pfaffian has at most four real
zeros, counted with multiplicity, in the entire interval(4) together
with zero. These are vacuum mass zeros at fixed gauge field; they are
not zeros of the gauge-integrated physical Ward numerator.
On the same tube the exact gauge-uniform kinetic correction budget is
`16|m|`, attained by the same complete flat half-turn field.

No bounded physical normalization on(4) is asserted. In particular(4)
is a degree-control domain, not a replacement for the earlier normalized
source domain or an inclusion theorem for the actual tuned masses.

## 2. The matrix trace step retains time and space

The finite-dimensional Golden--Thompson trace inequality states that
`Tr exp(A+B)<=Tr(exp A exp B)` for Hermitian matrices. We use precisely
that standard theorem, with no operator-order strengthening; see
P.J.Forrester and C.J.Thompson,
[*The Golden--Thompson inequality: historical aspects and random matrix applications*](https://arxiv.org/abs/1408.2008v1),
J.Math.Phys.55,023503(2014), equation(1.1) and its proof discussion.
Its hypotheses hold because each complete covariant shift is unitary.

Separate the temporal term from the three spatial terms in(1). The
inequality gives the exact full-space estimate

\[
\begin{aligned}
\operatorname{Tr}e^{-sK}
\le\operatorname{Tr}\bigg[
&e^{-s[I-(T_0+T_0^\dagger)/2]}\\
&\times e^{-s[3I-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger)]}
\bigg].
\end{aligned}
\tag{5}
\]

The first exponential connects only times at a fixed spatial vertex;
the second connects only spatial vertices at a fixed time. In the
trace of their product both constraints therefore force the
intermediate vertex to equal the original vertex. Only the complete
three-color diagonal blocks at that vertex enter. The four-spinor
factor is the identity throughout and contributes exactly four.

Every diagonal color block of the spatial exponential is nonnegative.
Its norm is bounded by the complete scalar periodic spatial diagonal
heat kernel: expand in all spatial closed walks, whose coefficients
are nonnegative and whose color transports are unitary. The triangle
inequality and the complete scalar Fourier sum give

\[
0\le
\left[e^{-s[3I-\frac12\sum_{i=1}^{3}(T_i+T_i^\dagger)]}\right]_{x,x}
\le\frac1{N^3}
\left[\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}\right]^3 I_3.
\tag{6}
\]

The block in(6) denotes the whole color block, before its identity
spinor tensor factor. All paths are included. No simultaneous
diagonalization of the actual spatial links is made.

The temporal diagonal blocks are also nonnegative. For nonnegative
matrices `A,B` and a scalar `h` satisfying `B<=hI`, cyclicity gives
`Tr(AB)<=h Tr A`. Apply this only to the diagonal blocks in(5), using
(6). What remains is the complete temporal trace summed over all
`N^3` spatial vertices.

## 3. The full adjoint temporal holonomy

On each temporal circle, an invertible unitary gauge change moves the
temporal transports to a single holonomy. This is a calculation of
the complete matrix spectrum; it changes neither the measure nor the
thermal sign. The adjoint holonomy is a real proper orthogonal matrix.
Its three eigenvalues consist of one plus-one eigenvalue and a
conjugate pair on the unit circle, including their degeneracies.

The plus-one color axis retains the original antiperiodic sign and
therefore has exactly the scalar heat trace

\[
\sum_{j=0}^{N-1}e^{-s(1-\cos((2j+1)\pi/N))}.
\tag{7}
\]

Each of the two remaining colors has a scalar unitary twist. Expand
its heat trace in all closed temporal walks. For each walk, the
unit twist and thermal factor have modulus one; the coefficient is
nonnegative. Taking absolute values bounds that entire trace by the
periodic scalar trace

\[
\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}.
\tag{8}
\]

The twisted heat operator is positive, so its trace is a nonnegative
real number and the bound on its absolute value bounds the trace
itself. The norm-convergent exponential expansion justifies the sum
over every winding. The three color contributions(7)--(8) are all
retained, even when their eigenspaces are degenerate.

Summing these temporal traces over all spatial vertices cancels the
factor `N^-3` in(6). The spinor trace is four. This proves(2).
For the flat half-turn field stated after(2), two net temporal colors
are exactly periodic, the third is exactly antiperiodic, and all
temporal and spatial kinetic terms commute. Every bound used above
is then an equality, proving the stated sharpness.

## 4. Explicit constants for the ninth complete eigenvalue

The imported complete Gaussian-sum estimate gives

\[
\sum_{j=0}^{N-1}e^{-s(1-\cos(2\pi j/N))}
\le1+N\sqrt{\frac{\pi}{8s}}.
\tag{9}
\]

For the antiperiodic angles, pair the distances from zero. On
`0<=j+1/2<=N/2`, sine concavity gives
`1-cos(2pi(j+1/2)/N)>=8(j+1/2)^2/N^2`. Extending the nonnegative
paired sum to all integers therefore gives

\[
\begin{aligned}
\sum_{j=0}^{N-1}e^{-s(1-\cos((2j+1)\pi/N))}
&\le2\sum_{j=0}^{\infty}e^{-8s(j+1/2)^2/N^2}\\
&\le\frac{2e^{-2s/N^2}}{1-e^{-16s/N^2}}.
\end{aligned}
\tag{10}
\]

The last inequality uses `j(j+1)>=2j`. If the middle angle is unpaired,
the extra count only increases the upper bound.

Take exactly `s=1024N^2`. The elementary bound `pi<22/7<8192/2500`
and(9) give a periodic trace less than `51/50`. The inequality
`exp(x)>=1+x`, applied separately to2048and16384, gives

\[
\frac{2e^{-2048}}{1-e^{-16384}}
\le\frac{2\cdot16385}{2049\cdot16384}
=\frac{16385}{16785408}<\frac1{1000}.
\tag{11}
\]

Consequently the full heat trace satisfies

\[
\begin{aligned}
\operatorname{Tr}e^{-1024N^2K}
&<4\left(\frac{51}{50}\right)^3
       \left(\frac{102}{50}+\frac1{1000}\right)\\
&=\frac{270740691}{31250000}
<\frac{35}{4}.
\end{aligned}
\tag{12}
\]

The complete first nine eigenvalues are at most `lambda_9(K)`, so

\[
9e^{-1024N^2\lambda_9(K)}
\le\operatorname{Tr}e^{-1024N^2K}<\frac{35}{4}.
\tag{13}
\]

Taking logarithms and using
`log(1+x)>x/(1+x)` at `x=1/35` proves(3). This argument retains
all eigenvalues in the heat trace; none is deleted from a field,
source or determinant.

## 5. Full interpolation degree and original vacuum zeros on(4)

At any mass in(4), at most eight eigenvalues of `K` are less than
`|m|`. Hence

\[
\operatorname{rank}(-K-m)_+\le8,
\qquad
\deg_z\operatorname{Pf}\!\left(
C[D_W(0)-K+(K+m)_++z(-K-m)_++tF^\dagger F]\right)\le4.
\tag{14}
\]

The second inequality is the full exterior-algebra identity proved
in [the companion count theorem](full_kinetic_degree_and_mass_roots.md).
It includes all source coefficients. An identically zero polynomial
is again handled by its zero coefficients, not assigned a degree.

The same companion theorem proves, using the full Schur basis even
when `D_W(0)` is not normal, that twice the number of its real
vacuum-Pfaffian mass zeros in `[m,0]` is at most
`exp(s|m|) Tr exp(-sK)`. On(4), with the same heat parameter,

\[
2\,\text{number of original vacuum mass zeros in }[m,0]
<e^{1/36}\frac{35}{4}<9.
\tag{15}
\]

The last strict inequality follows from
`exp(x)<1/(1-x)` for `0<x<1`, at `x=1/36`.
The number of zeros is an integer, so(15) proves its bound by four.
Its algebraic multiplicities include the actual thermal zeros at
bare mass zero. This is not a statement about the separately
integrated Ward determinant or numerator.

Each negative eigenvalue of `K+m` contributes at most `2|m|` to
the complete kinetic correction. There are at most eight of them.
The full flat half-turn field has exactly eight zero eigenvalues
of `K`, and all its remaining eigenvalues exceed `|m|` on(4).
It therefore attains the upper bound, proving the exact supremum

\[
\boxed{
\sup_U\operatorname{Tr}\bigl(|K+m|-(K+m)\bigr)=16|m|,
\qquad -\frac1{36864N^2}\le m<0.}
\tag{16}
\]

At zero source, this same field has interpolation degree exactly four:
its eight kernel coordinates contribute `(|m|z)^4` to the full
Pfaffian, and its remaining coefficient is nonzero. Thus the degree
bound also cannot be lowered on the complete compact domain.

## 6. The original normalization remains an independent obligation

Equation(14) bounds a complete polynomial degree on the negative tube(4);
the earlier bounded normalized-source tube had a negative endpoint
`-1/(12N^4)`. The new negative endpoint extends further only when
`N^2>3072`, hence for admitted multiples of three starting at57.
Their different purposes must not be confused. The exact original denominator remains the even kinetic
coefficient sum minus the odd sum. Even a polynomial of degree two
can have a positive but arbitrarily small such difference, as the
full twelve-coordinate auxiliary fixture proves.

Neither the ninth-eigenvalue estimate nor the degree bound controls
this cancellation after gauge integration, supplies the required
positive source coefficients at physical scale, or puts actual tuned
masses in(4). In particular a specified mass `-c/log N` with fixed
positive `c` eventually lies outside(4). No interacting trajectory,
physical supersymmetry Ward limit, additional milestone credit or
general-theta assertion follows.

The separate finite verifier checks the rational thermal examples,
the sharp complete flat traces, the exact constants and the diagonal
trace factorization on a full noncommuting three-color `2^4` covariant
kinetic matrix, with its complete four-spinor factor retained.
Its precise scope and executed count are in its certificate; the
analytic estimate(2) follows from sections2--3, not finite checks.
