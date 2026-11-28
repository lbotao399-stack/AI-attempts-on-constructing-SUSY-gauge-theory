# Supplementary independent calculation of the full polar commutator

29 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
Task `cliff40-15`, Issue 149. Scientific input:
`5adae318448dc7b80b2eb4d7273e38c138725f3f`.

**Scope:** exact polar commutator and thermal-power Hilbert--Schmidt
estimates, with no bounded inverse-transfer hypothesis. This is a
supplementary calculation. It is not needed when a complete marked
source is transported by exact factor composition. It does not complete
an original sign, admissibility or continuum criterion.

## 1. Original operators and complete logarithmic coefficient

Use the full kinematic gauge/Fock Hilbert space before contracting the
original color index. The original endpoint Haar derivative `D_i^j` is
skew-adjoint and commutes with the Wilson convolution `K`. The positive
multiplier `M_g` is boundedly invertible at each fixed allowed finite
parameter, whereas the injective compact transfer has no bounded
inverse. Put `A=K^(1/2)M_g`, as in the task, and retain `T` for the
potential-centered transfer. The original positive canonical scalar
between `T` and `A^dagger A` is constant under this Haar derivative.
It cancels from every Sylvester identity below; it is not removed from
the physical partition or from transfer powers.

The full polar unitary of A is the one already used by the source
transport theorem [1]. Its existence uses injectivity and dense range
of A and its adjoint. At a fixed parameter,

\[
\begin{aligned}
M_g^{-1}[D_i^j,M_g]
={}&\frac12(D_i^j\log v)I
+F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}],\\
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
={}&\frac12F_\kappa^{-1/2}[D_i^j,F_\kappa]F_\kappa^{-1/2}\\
&+\frac12\left(
F_\kappa^{-1/2}[D_i^j,F_\kappa^{1/2}]
-[D_i^j,F_\kappa^{1/2}]F_\kappa^{-1/2}\right).
\end{aligned}
\]

The complete symmetric density tangent and both incident bonds in [2]
give `|D_i^j log v| <= 4 beta` and the bound `12/(1+m)` for the first
Fock operator in the second line. The entire antisymmetric connection
is bounded by 31 in [3]. Thus, throughout `|m| <= 1/2592`,

\[
\boxed{\quad
\|M_g^{-1}[D_i^j,M_g]\|
\le2\beta+\frac6{1+m}+\frac{31}2
<2\beta+22.
\quad}
\tag{1}
\]

The adjoint coefficient has the same norm. The complete Fock scalar in
the symmetric tangent is included. No mass derivative of a moving
transport is substituted in this fixed-parameter identity.

## 2. Exact Sylvester equation

Differentiate `A = polar(A) (A^dagger A)^(1/2)` by the original Haar
commutator. Multiply on the left by the polar adjoint, take the adjoint
identity, and subtract. The square-root derivative cancels, while the
polar unitarity identity supplies the opposite adjoint sign. The result
is

\[
\boxed{\begin{aligned}
&T^{1/2}\operatorname{polar}(A)^\dagger
 [D_i^j,\operatorname{polar}(A)]
+\operatorname{polar}(A)^\dagger
 [D_i^j,\operatorname{polar}(A)]T^{1/2}\\
&\qquad=
T^{1/2}M_g^{-1}[D_i^j,M_g]
-[D_i^j,M_g]M_g^{-1}T^{1/2}.
\end{aligned}}
\tag{2}
\]

This formal differentiation has the precise weighted meaning proved
in the next section. In the complete eigenbasis of T, the connection
entry is exactly

\[
\frac{
\sqrt{\lambda_r}\langle r|M_g^{-1}[D_i^j,M_g]|s\rangle
-\sqrt{\lambda_s}\langle r|[D_i^j,M_g]M_g^{-1}|s\rangle}
{\sqrt{\lambda_r}+\sqrt{\lambda_s}}.
\tag{3}
\]

Every eigenvalue is positive. Eigenvalues may approach zero and may
be repeated. All original states occur, with no retained representation
or occupation subset. Equation (3) alone is not an operator-norm bound
for an unweighted connection.

## 3. Difference quotients without an inverse gap

For the existence argument only, append `(s)` to each operator conjugated
by the complete original Haar flow `exp(sD_i^j)`. Thus `M_g(s)` is that
conjugate multiplier, `T(s)` its conjugate transfer, and
`polar(A(s))` its conjugate polar unitary. The multiplier is continuously
differentiable in operator norm. Its inverse exists locally with a finite
bound; no uniform bound for an inverse transfer is used.

Norm convergence of `A(s)` and its positive absolute value gives strong
convergence of the polar unitaries and their adjoints. For example, their
products with the fixed dense-range absolute value converge in norm by
the polar identity; density and unitarity extend this to strong
convergence on the full Hilbert space.

The following is an exact finite-difference identity, obtained directly
from the two polar factorizations:

\[
\begin{aligned}
&T(s)^{1/2}
 \left[\operatorname{polar}(A(s))^\dagger\operatorname{polar}(A)-I\right]
+\left[\operatorname{polar}(A(s))^\dagger\operatorname{polar}(A)-I\right]T^{1/2}\\
&=-T(s)^{1/2}M_g(s)^{-1}[M_g(s)-M_g]
+[M_g(s)-M_g]M_g^{-1}T^{1/2}.
\end{aligned}
\tag{4}
\]

Fix any positive power `q` for which `Tr(T^q)` is finite. The Wilson
character decay in [1] gives this for every `q>0` at fixed finite
parameters; alternatively the arguments below need only that displayed
trace hypothesis. The ideal bound for the singular values of
`K^(1/2)M_g` also gives

\[
\operatorname{Tr}(A^\dagger A)^q
\le\|M_g\|^{2q}\operatorname{Tr}K^q<\infty.
\]

Apply (4) to every column of the complete fixed eigenbasis of T and
multiply that column by `lambda_s^(q/2)`. Solving its left Sylvester
equation uses just the two bounded resolvent factors

\[
T(s)^{1/2}\left(T(s)^{1/2}+\sqrt{\lambda_s}\right)^{-1},
\qquad
\sqrt{\lambda_s}\left(T(s)^{1/2}+\sqrt{\lambda_s}\right)^{-1}.
\]

Both are contractions. For each strictly positive `lambda_s` they
converge in norm as the flow parameter tends to zero. The two
multiplier difference quotients on the right of (4) converge in
operator norm. Their products with `T^(q/2)` therefore converge in
Hilbert--Schmidt norm. The contraction bounds and the complete summable
column norm justify dominated convergence in the full series. No inverse
power of the least transfer eigenvalue occurs.

Consequently the difference quotient of
`polar(A(s)) T^(q/2)` converges in Hilbert--Schmidt norm for every
admitted q. Its limit is `[D_i^j,polar(A)]T^(q/2)`, and (2)--(3)
describe the limit exactly. These limits agree on their common dense
domains. Differentiating unitarity on this domain makes the polar
connection skew-symmetric and hence closable. This asserts neither
boundedness nor skew-adjointness of the unweighted connection.

## 4. Full weighted Hilbert--Schmidt estimate

For nonnegative `p,q` with `p+q>0`, whenever the displayed weights are
Hilbert--Schmidt, equation (3) and scalar convexity give

\[
\boxed{\begin{aligned}
&\left\|T^{p/2}\operatorname{polar}(A)^\dagger
 [D_i^j,\operatorname{polar}(A)]T^{q/2}\right\|_2^2\\
&\quad\le
\left\|T^{p/2}M_g^{-1}[D_i^j,M_g]T^{q/2}\right\|_2^2
+\left\|T^{p/2}[D_i^j,M_g]M_g^{-1}T^{q/2}\right\|_2^2.
\end{aligned}}
\tag{5}
\]

Indeed the two positive weights in each entry of (3) sum to one.
The squared modulus of their signed combination is no greater than
their weighted sum of squared moduli. Each positive weight is at most
one. Multiplying by `lambda_r^p lambda_s^q` and summing the entire
series proves (5). The case with only the left weight follows by taking
the adjoint of the already established right-weight statement.

The same proof permits all complete physical input columns and all
kinematic output columns. Charged derivative outputs are retained. In
particular, at the original unmarked thermal power,

\[
\boxed{\quad
\frac{
\|\operatorname{polar}(A)^\dagger
 [D_i^j,\operatorname{polar}(A)]T^{N/2}\|_{2(\mathrm{phys}\to\mathrm{kin})}^2}
{Z_N}
\le2(2\beta+22)^2.
\quad}
\tag{6}
\]

Here `Z_N=Tr_phys(T^N)` is the actual physical partition. This is a
source-free thermal statement. Its right side does not vanish after
division by `beta^2`.

## 5. Remaining original-current obligation

The positive density of a complete marked current generally does not
commute with T. Inserting that full column after the connection in
(5) introduces its off-diagonal spectral correlations. Equation (5)
therefore cannot be changed into the same inequality with an arbitrary
complete current column replacing its transfer-power weight. No such
replacement is made here.

The existing exact full-source placement in [2, section 3] offers a
different route for particular current terms: it transports complete
marks by ordinary factor composition with all outer transfer powers
retained. That method need not differentiate the polar unitary at all.
Neither method presently yields the required full current-relative
electric comparison, actual numerator signs or regular tuned masses.

## Exact auxiliary verification

`independent_polar_algebra_check.py` retains all four states and all
sixteen matrix entries of its positive auxiliary operator example. It
checks the polar factor, the infinitesimal and finite-difference
Sylvester identities, every entry of the convexity remainder, eight
complete weighted norms and the signed-cap arithmetic. Its 50 exact
assertions passed. They are supplementary review checks and add zero
primary scientific groups. They do not establish the all-mode domain
argument by a finite approximation.

## Sources at the stated input

1. `b08_complete_current_energy_20261128/current/sources/weighted_wilson_source_transport.md`,
   equations (15a)--(17), complete polar unitary and Wilson character bounds.
2. `b08_running_domain/response/polynomial_full_current_response.md`,
   section 3 and equations (16)--(17), exact full primitive placement,
   complete local logarithmic potential and Fock tangent bounds.
3. `b08_actual_admissibility_20261128/connection/concurrent_complete_fermion_connection_bound.md`,
   complete antisymmetric Fock connection bound.

All paths in this source list are relative to
`n1/research/cliff40_20261126/15/`. The matrix series here are complete
analytic representations of the original operators. No interacting
gauge integral, uniform finite-representation approximation, new score
subdivision or new completion credit is asserted.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
