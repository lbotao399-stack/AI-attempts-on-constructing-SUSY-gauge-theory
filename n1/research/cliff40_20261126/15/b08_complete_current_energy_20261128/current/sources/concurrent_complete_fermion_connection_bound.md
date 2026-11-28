# A uniform bound for the complete normalized electric fermion connection

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/ward_supplier_4045`. Original Wilson–Majorana
B08.3, Issue 149, task `cliff40-15`. Exact concurrent input commit
`05ee770eb6127df1cf5a768a85c020b702102ccd`, tree
`ffbe61a4367612a602df753567a207897b51c82c`.

The concurrent temporal-clover calculation is imported, including its
exact cancellation of the scalar spatial gauge density. This note adds
a uniform bound for the entire surviving square-root fermion connection.
It does not repeat the imported source identity or claim an actual
mixed-current sign, critical mass, or score increment.

The author supplied the Gaussian quadratic-operator argument and the
connection estimate. Coordinating `/root` independently confirmed and
contributed the exact sine-integral proof and its coefficient. The
separate agent `/root/relative_supplier_4045` identified that the inherited
`12/(1+m)` bound already includes both incident bonds, and pointed out
the required rowwise treatment of the different creator/annihilator
orders. A distinct review of the completed argument is requested from
that agent, with those prior contributions disclosed.

## 1. Exact statement on the full original density

Retain the original canonical source map, all `6N^3` canonical fermion
modes on the spatial slice, its entire `2^(6N^3)`-dimensional Fock space,
all four original Majorana spinor positions, every spatial gauge link,
the positive density `F_kappa`, and

\[
\kappa=\frac1{2(m+4)},\qquad |m|\le\frac1{2592},\qquad
\beta=\frac4{g^2}>0.
\tag{1}
\]

Its physical application retains the original `3|N`, `N>=36`,
`t=N/3` and the same prescribed running-coupling family. The local
slice estimate itself does not depend on the source separation.

Use the original endpoint derivative
`D_i^j=L_(x,i)^j+R_(x-e_i,i)^j`. Both incident bonds are present. A
commutator with a multiplication density denotes its complete original
link derivative. Then, at every original compact gauge configuration,

\[
\boxed{\begin{aligned}
&\left\|
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}
\right\|\\
&\qquad\le
\frac6{1+m}
\log\left(16\max\left\{\frac1{1+m},m+7\right\}\right)\\
&\qquad=
\frac{6\log[16(m+7)]}{1+m}
\le\frac{15552}{2591}\log\frac{18143}{162}.
\end{aligned}}
\tag{2}
\]

The norm is the operator norm on the **complete** original Fock space.
There is no spatial-volume factor, no `beta` factor and no division by
a physical many-time Pfaffian. The square-root inverses concern the
strictly positive local slice density, which exists on the whole
original signed cap independently of physical Majorana kernel strata.

The expression inside the norm is anti-self-adjoint, because
`[D_i^j,F_kappa^(1/2)]` is a self-adjoint multiplication matrix.

## 2. The imported normalized electric source and derivative price

The exact concurrent identity is

\[
\begin{aligned}
T_{\chi^E}
=\frac1\beta T\sum_{x,i,j}\gamma_0\gamma_i
F_\kappa^{-1/2}
\{D_i^j,F_\kappa[\lambda^j(x)]\}
F_\kappa^{-1/2}T.
\end{aligned}
\tag{3}
\]

For an original annihilation row, its middle operator is exactly

\[
\begin{aligned}
(F_\kappa^{-1/2}cF_\kappa^{1/2})
\bigl(&2D_i^j+
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]\\
&-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}\bigr).
\end{aligned}
\tag{4}
\]

For a creation row the same parentheses stand on the left of
`F_kappa^(1/2)c^dagger F_kappa^(-1/2)`, with the original two-spinor
antisymmetric tensor retained. These two orders are not interchanged.

Scalar multiplication of the density by the original positive `v`
does not change the connection in (2). Differentiating
`(vF_kappa)^(1/2)=v^(1/2)F_kappa^(1/2)` gives the same scalar
`(D_i^j log v)/2` in the two terms of that connection, and their
difference is exactly zero. Thus (2) prices the actual coefficient
left after the imported scalar cancellation.

The inherited complete canonical-density calculation gives

\[
\left\|F_\kappa^{-1/2}(D_i^jF_\kappa)
F_\kappa^{-1/2}\right\|\le\frac{12}{1+m}.
\tag{5}
\]

This is equation (23), with its preceding full expression (22), in
`b08_running_domain/response/polynomial_full_current_response.md`.
The two incident bonds together obey the original trace-norm bounds
`||D B_m||_1, ||D A_can||_1<=8`; the complete number and pairing
contributions give `8+8/2=12`. No further factor two is needed.
Canonical and hopping densities differ only by a positive scalar
independent of the gauge coordinates, which cancels in (5).

## 3. Why both operators in the commutator are complete quadratics

The exact original density is the product of its Gaussian annihilation
factor, its complete exterior-power factor, and its Gaussian creation
factor. The source theorem proves that conjugation by `F_kappa` on the
complete column of all canonical annihilation and creation operators
has the positive Hermitian matrix `S`, with

\[
\|S\|,\ \|S^{-1}\|
\le16\max\left\{\frac1{1+m},m+7\right\}.
\tag{6}
\]

This is the original source theorem, equations (11)–(16), after
substituting (1). Therefore

\[
\|\log S\|
\le\log\left(16\max\left\{\frac1{1+m},m+7\right\}\right).
\tag{7}
\]

All logarithms here are the unique self-adjoint logarithms of strictly
positive finite matrices. The complete linear canonical-operator
space is invariant under conjugation by `F_kappa` and its inverse.
Its logarithm consequently acts there with the full matrix `log S`.
The canonical anticommutation relations identify this infinitesimal
canonical transformation with a self-adjoint quadratic in **all** the
canonical modes. Subtracting that quadratic from `log F_kappa` leaves
an operator commuting with every annihilation and creation operator.
Irreducibility of the complete finite Fock representation makes that
difference a scalar. Hence `log F_kappa` is scalar plus quadratic;
no Fock sector or canonical mode has been removed.

Differentiation preserves this quadratic space. Exact differentiation
of the exponential also gives

\[
\boxed{
F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}
=\int_{-1/2}^{1/2}
F_\kappa^u(D_i^j\log F_\kappa)F_\kappa^{-u}\,du.}
\tag{8}
\]

Conjugation by a Gaussian preserves the complete scalar-plus-quadratic
operator space, so the left side of (8) is also scalar plus quadratic.
It is self-adjoint because `D_i^j F_kappa` is self-adjoint. Formula
(8) retains the derivative of every term in the full local density.

The following norm calculation is useful precisely for these complete
quadratics. The trace norm of a finite matrix is the sum of all its
singular values. In this norm calculation, subtracting the scalar part
means subtracting the normalized trace over the entire original Fock
space, namely its full Fock trace divided by `2^(6N^3)`, times the
identity. This fixes the centered, symmetrically ordered quadratic;
an ordinary normal-ordered `c^dagger c` term alone is not centered.
For this centered self-adjoint quadratic, the canonical normal form
on the **entire** Fock space
has independent occupation signs. Its extreme Fock eigenvalues are
opposite, with magnitude one half of the sum of the absolute
one-mode coefficients. Its complete linear-canonical commutator
matrix has both signs of every one-mode coefficient. Thus

\[
\text{complete Fock operator norm of the centered quadratic}
=\frac14\,
\text{trace norm of its complete linear-canonical commutator matrix}.
\tag{9}
\]

Adding a real scalar shifts these symmetric extreme eigenvalues and
cannot decrease their maximum absolute value. The centered quadratic
norm in (9) is therefore bounded by the norm before scalar subtraction.

Apply (9) to the self-adjoint operator in (8) and to `i` times its
commutator with `log F_kappa`. On the complete linear-canonical space
the latter is, up to the coefficient-row convention's overall sign,
the commutator with `log S`. The trace-norm product inequality applied
to its two terms gives the exact factor
`(1/4) times 2 times 4=2`. Consequently

\[
\boxed{\begin{aligned}
&\left\|
\left[\log F_\kappa,
F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}\right]
\right\|\\
&\quad\le2\|\log S\|
\left\|F_\kappa^{-1/2}(D_i^jF_\kappa)
F_\kappa^{-1/2}\right\|.
\end{aligned}}
\tag{10}
\]

There is no full-Fock condition number in (10). Replacing the full
quadratic argument by an entrywise bound for a general matrix would
not prove this operator-norm estimate.

## 4. Exact square-root derivative and its norm

Differentiation of the complete positive square root gives the
Sylvester identity

\[
F_\kappa^{1/2}[D_i^j,F_\kappa^{1/2}]
+[D_i^j,F_\kappa^{1/2}]F_\kappa^{1/2}
=D_i^jF_\kappa.
\tag{11}
\]

In a complete eigenbasis of `F_kappa`, this identity divides each
matrix element of `D_i^j F_kappa` by the sum of the two positive
square-root eigenvalues. The connection then multiplies the
corresponding relative-density derivative by the difference of those
square-root eigenvalues divided by their sum. Equivalently it is
minus the hyperbolic tangent of one quarter of the logarithmic
eigenvalue difference. This calculation includes every eigenspace and
has zero diagonal connection, including within degeneracies.

To give an operator-norm estimate, use the exact scalar identity

\[
\tanh\frac{x}{4}
=4\int_0^\infty\frac{\sin(ux)}{\sinh(2\pi u)}\,du.
\tag{12}
\]

For completeness, expand the denominator into its positive exponential
series and integrate each sine:

\[
4\int_0^\infty\frac{\sin(ux)}{\sinh(2\pi u)}\,du
=8x\sum_{n=0}^\infty
\frac1{x^2+4\pi^2(2n+1)^2}
=\tanh\frac{x}{4}.
\tag{13}
\]

The last identity is the logarithmic derivative of the complete
product for `cosh(x/4)`; the product is, for example, recorded in
[NIST DLMF 4.36.2](https://dlmf.nist.gov/4.36.E2).
The series in (13) is absolutely convergent for real `x`; the
integral is convergent both at zero and at infinity.

Unitary conjugation by `F_kappa^(iu)` preserves operator norms. Its
derivative is `i` times the commutator with `log F_kappa`. Integrating
that derivative from `-u` to `u` gives

\[
\begin{aligned}
&\left\|
F_\kappa^{iu}
\big[F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}\big]
F_\kappa^{-iu}\\
&\quad-
F_\kappa^{-iu}
\big[F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}\big]
F_\kappa^{iu}\right\|\\
&\qquad\le2u
\left\|\left[\log F_\kappa,
F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}\right]\right\|.
\end{aligned}
\tag{14}
\]

Equations (11)–(13) express the connection as `2i` times the integral
of the difference in (14), divided by `sinh(2 pi u)`. Moreover

\[
\begin{aligned}
\int_0^\infty\frac{u}{\sinh(2\pi u)}\,du
&=2\sum_{n=0}^\infty
\frac1{[2\pi(2n+1)]^2}\\
&=\frac1{2\pi^2}\cdot\frac{\pi^2}{8}
=\frac1{16}.
\end{aligned}
\tag{15}
\]

It follows that the connection obeys

\[
\boxed{\begin{aligned}
&\left\|
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}
\right\|\\
&\qquad\le\frac14
\left\|\left[\log F_\kappa,
F_\kappa^{-1/2}(D_i^jF_\kappa)F_\kappa^{-1/2}\right]\right\|.
\end{aligned}}
\tag{16}
\]

Combining (5), (7), (10) and (16) gives exactly
`(1/4) times 2 times 12=6`, proving the first bound in (2).

On the original signed cap, `m+7>(1+m)^(-1)`. The derivative of
`log[16(m+7)]/(1+m)` has the sign of
`(1+m)/(m+7)-log[16(m+7)]`, which is strictly negative on that cap.
Its largest value is consequently at `m=-1/2592`. Since

\[
1-\frac1{2592}=\frac{2591}{2592},\qquad
16\left(7-\frac1{2592}\right)=\frac{18143}{162},
\]

the last bound in (2) follows without a numerical rounding.

## 5. Both full coherent orders and the remaining current estimate

The same complete canonical-density theorem gives, for each original
canonical annihilation row and its creator order,

\[
\|F_\kappa^{-1/2}cF_\kappa^{1/2}\|,
\quad
\|F_\kappa^{1/2}c^\dagger F_\kappa^{-1/2}\|
\le\frac1{\sqrt{1+m}}.
\tag{17}
\]

Multiply (2) by (17) **in the two orders of (4)**. Each complete
spinor row of the connection contribution is bounded by

\[
\frac{6\log[16(m+7)]}{(1+m)^{3/2}}.
\tag{18}
\]

This product still contains the full induced cubic canonical operator;
the norm estimate does not set that cubic coefficient to zero. For
the complete four-row column the operator norm into four copies of
the Fock space is at most twice (18). The original two-spinor tensor
in the creation rows and `gamma_0 gamma_i` are unitary and preserve
this column norm. Summing all `N^3` sites, three spatial directions and
three colors, the bounded connection contribution to the middle
operator of the complete electric mark (3), including its `1/beta`,
therefore has norm at most

\[
\boxed{\frac{108N^3\log[16(m+7)]}
{\beta(1+m)^{3/2}}.}
\tag{19}
\]

Both outer original transfer factors remain as in (3); multiplying
the right side of (19) by `||T||^2` bounds the corresponding bounded
part of its full marked operator. Formula (19) is an absolute source
bound, not a ratio to the original long-distance current.

The remaining `2D_i^j` part in (4) is still an unbounded differential
operator on the full gauge Hilbert space. In the color-reduced identity
of the concurrent packet, the kinetic-score terms and their complete
source-weighted first derivatives also remain. Neither (2) nor (19)
controls their mixed physical thermal trace relative to the original
`c_2` or the original determinant. In particular moving a derivative
through an outer transfer differentiates its full multiplication
factors; the cancellation proved here is not permission to omit those
new terms.

The original complete Ward-algebra theorem identifies this very
endpoint derivative with its full supersymmetry/Berezin commutator.
The present estimate supplies a bounded coefficient for its surviving
normalized fermion connection. It does not turn the original signed
Ward remainder into a nonnegative polynomial.

## 6. Running coupling, responses and scientific scope

For the same fixed prescribed `K_0`, substitution of
`beta_N=4 log N/K_0` into the coefficient of (18) divided by beta gives
exactly

\[
\frac{3K_0\log[16(m+7)]}
{2(1+m)^{3/2}\log N}.
\tag{20}
\]

This bounds the stated local source contribution along that family.
It does not establish that the original mixed-current response has
this relative rate, that either endpoint has a physical numerator
sign, or that `K_0=1` is an allowed tuning constant.

The connection itself depends on `m` through the full original
`F_kappa` and has no explicit beta dependence at fixed original mass.
The explicit derivative of its `1/beta` coefficient is `-1/beta^2`.
For a complete marked correlation the outer transfer factors, all
source rows and the original partition still differentiate. In
particular the original rule remains

\[
\partial_m\frac{\widehat c_i}{Z_N}
=\frac{\partial_m\widehat c_i}{Z_N}
-\frac{\widehat c_i\,\partial_m Z_N}{Z_N^2},
\tag{21}
\]

and similarly for the other original amplitudes and beta derivatives.
No new mass-response bound for (2) is asserted. The four-history
residual still uses four independent complete integrations.

The result is a new bounded actual-source supplier after the exact
concurrent cancellation. The first missing signed comparison is still
the complete source-weighted derivative/kinetic contribution against
the original full probe, at the original separation, on the same
physical coupling and mass-search family. No B08.3 leaf is completed;
the accepted Wilson score remains `2021/50`.

## Sources and verification

`concurrent_source_registry.json` binds all four imported repository
sources to the exact concurrent input tree. The source theorem supplies
the full Gaussian conjugation matrix and coherent orders; the complete
response theorem supplies (5) and (17); the concurrent temporal-clover
and color-trace papers supply the exact current identities. Their
results are not counted again as new checks or new theorems here.

The adjacent verifier uses the entire 64-state Fock space of six
canonical modes to check a noncommuting quadratic tangent, the exact
Sylvester derivative, both coherent orders, the full linear-canonical
closure and norm constants. These are complete finite algebra fixtures,
not evaluations of a smaller physical lattice. It also checks the
scalar integral coefficient and the exact original-cap arithmetic.
The analytic proof above establishes the volume-independent statement.
No physical integral, actual sign certificate, or tuned mass is
claimed from the finite checks.
