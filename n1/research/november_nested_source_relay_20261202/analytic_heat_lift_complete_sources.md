# An analytic cell heat lift with a complete-source cost in coarse volume

## Original block and the new analytic supplier

Wilson–Majorana, continuation of PR #293. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/rg_research`; `/root` supplied
the heat-lift and coarse-volume compensator strategy. Separate internal
AI review is recorded beside the proof. Keep the original native
corner map, hard-product gauge histories, thermal spin seam, full
Majorana and source spaces, physical dilation and contact.

Use precisely `L_b` in (1) and the cell Neumann comparison `H` in (2)
of `cell_low_modes_and_exact_elimination.md`. In the following displays
`H` is the direct sum of those color matrices, repeated on all four
spin components. Write `V_b=(N/b)^4` for the actual coarse site count.
All original crossing bonds remain in `L_b`. Define the local matrix
used solely for this exact integration identity by

\[
B=\frac1{16b^2}e^{-16b^2H},\qquad
L_{b,+}=L_b+B,\qquad A_+=C L_{b,+}.
\tag{1}
\]

This adds a positive analytic term to a reference and subtracts the
same term in the exact compensator below. It is not a modified physical
action. In contrast to a sharp spectral projector, (1) is an analytic
matrix function on a fixed fine space; there is no rank-selection or
eigenvector-chart discontinuity.

Consider every original real compact field and the mass range

\[
|m|\le\frac1{32b^2},
\tag{2}
\]

For the inherited physical workstream, intersect (2) with its original
cap `|m|<=1/2592`; the broader operator estimate does not extend the
declared physical trajectory.

The reference inverse obeys `||L_(b,+)^(-1)||<=64 b^2`. For `2r`
ordered original fine rows `R`, let `p_R` be the charge-normalized
bordered coefficient of `C L_b`, and `p_+=Pf(A_+)/Pf(C)`. The precise
complete-source bound is

\[
\boxed{
|p_R|\le p_+\,(64b^2)^r\sqrt{\det(RR^\dagger)}
\exp\!\left[24(1-e^{-64})^{-4}V_b\right]
\le p_+\,(64b^2)^r\sqrt{\det(RR^\dagger)}e^{28V_b}.}
\tag{3}
\]

Every coefficient, including the scalar coefficient and saturation at
a zero of `Pf(C L_b)`, is included. The exponent counts actual coarse
cells, not fine sites. Equation (3) does not supply a lower bound for
the original signed partition, and no normalized physical convergence
or new milestone follows from it.

## 1. Positivity, orientation and the exact trace price

The inherited form comparison gives

\[
\operatorname{Re}L_{b,+}\succeq
mI+\frac12H+\frac1{16b^2}e^{-16b^2H}.
\tag{4}
\]

For `lambda>=0`, set `x=16 b^2 lambda` only for the next scalar
calculation. The expression `x+2e^{-x}` decreases until `x=log 2`
and increases afterwards, because its derivative is `1-2e^{-x}`.
Also `log 2=int_0^1 (1+t)^(-1)dt>=1/2`. Thus

\[
\begin{aligned}
\frac\lambda2+\frac1{16b^2}e^{-16b^2\lambda}
&=\frac{x+2e^{-x}}{32b^2}
\ge\frac{1+\log2}{32b^2}
\ge\frac3{64b^2},\\
\operatorname{Re}L_{b,+}&\succeq\frac1{64b^2}I,
\qquad \|L_{b,+}^{-1}\|\le64b^2.
\end{aligned}
\tag{5}
\]

The last line uses exactly (2). The same bound holds for the adjoint.
`B` is real, symmetric, spin independent, gauge covariant and supported
within the original cells. It commutes with the charge matrix and
`gamma_5`. Consequently the reference retains charge transposition
and `gamma_5` Hermiticity. Its straight homotopy to the identity stays
accretive. Its normalized Pfaffian is therefore real, nonzero and
positive by continuation from the original charge orientation:

\[
p_+>0.
\tag{6}
\]

The walk comparison already proved in the companion note, now at
time `16b^2`, gives the full spin-color trace bound

\[
\begin{aligned}
\operatorname{Tr}B
&\le\frac{12V_b}{16b^2}
 \left[\sum_{k=0}^{b-1}
 e^{-64b^2\sin^2(\pi k/(2b))}\right]^4\\
&\le\frac{3V_b}{4b^2}(1-e^{-64})^{-4}
<\frac{7V_b}{8b^2}.
\end{aligned}
\tag{7}
\]

The last inequality follows from `e^{64}>e^4>50` and the exact
companion inequality `3(50/49)^4<7/2`. Every one of the original
twelve fine spin-color components is counted in (7).

## 2. Exact compensator with every Majorana pair

The original fine Gaussian is identically

\[
e^{-\lambda^T C L_b\lambda/2}
=e^{-\lambda^T A_+\lambda/2}
 e^{\lambda^T C B\lambda/2}.
\tag{8}
\]

At real links diagonalize the real color matrix `B` by an orthogonal
change of site-color basis and apply that same change to all four
spins. Its full determinant is one. The original unitary skew spin
charge form has two unit skew pairs. Each color eigenvalue `lambda_j`
of `B` therefore yields **two** pair factors in the second exponential
of (8), with coefficient magnitude `lambda_j`. The factorized
Grassmann exponential has every original pair exactly once; its
expansion terminates. No eigenvalue is floored, discarded or replaced
in the physical Gaussian.

For clarity this diagonalization proves a bound; neither the definition
of `B` nor the identity (8) requires a continuous diagonalizing frame.
Complex continuation below uses the skew singular-value factorization
for the same reason and leaves (8) on the fixed original space.

The reference covariance `A_+^{-1}` has norm at most `64b^2`, since
the original charge matrix is unitary. For any `2s` unit rows and
`2r` orthonormal original rows, its complete Gaussian coefficient is
bounded by

\[
p_+\,(64b^2)^{r+s}.
\tag{9}
\]

One direct proof compresses the covariance to the exterior row span:
its skew Pfaffian is bounded by the product of its paired singular
values, each at most the covariance norm, times the exterior volume
of the row matrix. The latter is at most one for a collection of
unit rows. If the rows are dependent, the exterior volume and the
coefficient both vanish. This proof includes the case of more rows
than the fine dimension, where the coefficient is zero.

For an arbitrary full-rank original row matrix `R`, orthonormalize its
rows first. Restoring the original rows multiplies every term by the
same modulus `sqrt(det(RR^dagger))`. Dependent original rows give zero.
Expand every pair factor in (8) and apply (9) term by term. This proves

\[
\begin{aligned}
|p_R|
&\le p_+(64b^2)^r\sqrt{\det(RR^\dagger)}
 \prod_{j\,\text{color eigenvalues}}(1+64b^2\lambda_j)^2\\
&\le p_+(64b^2)^r\sqrt{\det(RR^\dagger)}
 \exp\!\left[\frac{64b^2}{2}\operatorname{Tr}B\right].
\end{aligned}
\tag{10}
\]

Here `log(1+x)<=x` for `x>=0`, and the full trace counts each color
eigenvalue four times. Inserting (7) proves (3). These are bounds on
undivided coefficients. The calculation never divides by `Pf(C L_b)`
and therefore retains its exact zeros and their saturated sources.
Odd total fine-row coefficients vanish; a finite source polynomial
is obtained by summing all its even ordered coefficients.

The complete original coarse field can be included as an external
source in (8). Keep the original bare coarse factor
`exp[-chi_b^T C chi_b/(2c_b)]` and scalar multiplier `c_b^{6V_b}`
outside the fine contractions. Expanding those contractions then
retains all coarse quadratic contacts, all mixed original rows and
every high Grassmann degree. No Gaussian form is reimposed after
gauge integration.

## 3. A common holomorphic chart with inverse-square radius

Continue each original link by the source convention
`U_e(z)=exp(z_e)U_e`, with Pauli norm `||z_e||<=rho`. Use inverse-word
transpose continuation for reverse transports and `Q_b^sharp`, not
complex conjugation. With

\[
\rho=\frac1{65536b^2},
\tag{11}
\]

the inherited monotone-path calculation gives

\[
\begin{aligned}
\|L_b(z)-L_b(0)\|
&\le8(e^{2\rho}-1)
 +\frac2{b-1}(e^{16(b-1)\rho}-1)
\le96\rho,\\
\|H(z)-H(0)\|&\le8(e^{2\rho}-1)\le32\rho.
\end{aligned}
\tag{12}
\]

For the second line retain only internal bonds; their row degree is
at most eight. The reverse words obey the same bounds. All
exponential arguments used to obtain the last inequalities are at
most one half, where `e^u-1<=2u`. The cell support does not increase.

Let `delta=||H(z)-H(0)||`. For the positive real matrix `H(0)` and
`t=16b^2`, finite-dimensional Duhamel's formula gives

\[
\begin{aligned}
e^{-tH(z)}-e^{-tH(0)}
&=-\int_0^t e^{-(t-s)H(z)}[H(z)-H(0)]e^{-sH(0)}\,ds,\\
\|B(z)-B(0)\|&\le\delta e^{16b^2\delta}
\le32\rho e^{1/128}<64\rho.
\end{aligned}
\tag{13}
\]

The semigroup norm in the first factor is at most
`exp[(t-s)delta]`, because its Hermitian part is bounded below by
`-delta I`. Since `e^{1/128}<=128/127<2`, all constants are explicit.
Combining (5), (12), (13) gives

\[
\|L_{b,+}(0)^{-1}[L_{b,+}(z)-L_{b,+}(0)]\|
\le64b^2\cdot160\rho=\frac5{32}<1,
\]

\[
\boxed{\quad \|L_{b,+}(z)^{-1}\|
\le\frac{2048}{27}b^2<128b^2 .\quad}
\tag{14}
\]

This holomorphic reference and its nonzero oriented Pfaffian live
on one fixed fine Grassmann space. The bound is uniform over all real
compact center fields, not just the event of coherent curvature.

## 4. Complete-source bounds on that same complex chart

The finite-dimensional Lie product formula and Schatten Hölder give
the following trace-norm comparison for any matrix perturbation `E`
of the positive real `H`:

\[
\begin{aligned}
\|(e^{-tH/n}e^{-tE/n})^n\|_1
&\le\|e^{-tH/n}\|_n^n\|e^{-tE/n}\|^n
\le e^{t\|E\|}\operatorname{Tr}e^{-tH},\\
\|e^{-t(H+E)}\|_1&\le e^{t\|E\|}\operatorname{Tr}e^{-tH}.
\end{aligned}
\tag{15}
\]

The product formula converges in all matrix norms in this finite
dimension. Hence, using the same `B` on the full spin-color space,

\[
\|B(z)\|_1\le e^{1/128}\operatorname{Tr}B(0).
\tag{16}
\]

`C B(z)` is still skew, because the analytic color matrix remains
symmetric and spin independent. Its paired skew singular values sum
to `||B(z)||_1/2`, since `C` is unitary. Expand the exact compensator
in its unitary skew singular-pair basis. The reference moment argument
of (9) now uses the complex inverse norm `128b^2`; no positivity of
the complex Pfaffian is used. The complete undivided coefficient is
therefore bounded by

\[
\begin{aligned}
|p_R(z)|
&\le |p_+(z)|(128b^2)^r\sqrt{\det(R(z)R(z)^\dagger)}
 \exp\!\left[\frac{128b^2}{2}\|B(z)\|_1\right]\\
&\le |p_+(z)|(128b^2)^r\sqrt{\det(R(z)R(z)^\dagger)}e^{64V_b}.
\end{aligned}
\tag{17}
\]

The numerical bound in the last line uses precisely

\[
48(1-e^{-64})^{-4}e^{1/128}
<48\cdot\frac76\cdot\frac{128}{127}
=\frac{7168}{127}<64.
\tag{18}
\]

The dagger in the Gram volume measures absolute size at that complex
point; it does not define the holomorphic reverse-link continuation.
The source coefficients and compensator themselves remain holomorphic.
This distinction preserves the source's original analytic convention.

## 5. What has and has not been supplied

This replaces a discontinuous sharp low-mode decomposition by a local
analytic reference with an exact complete compensator. Its inverse and
chart prices are explicit at scale `b^2`, and its absolute compensator
cost is at most `exp(28V_b)` on real fields and `exp(64V_b)` on the
specified chart. The factor is a function of coarse volume; no claim
of a volume-independent partition comparison is made.

For any chosen gauge integration, (8) and all its coefficients remain
the original integrand. Applying (3) before that integration compares
its absolute numerator to the positive reference weight `p_+` and
keeps the entire original denominator as a separate factor. There is
no cancellation theorem for that ratio here. The new estimates also
do not close a fixed-physical-source norm after all field rescalings,
a connected-interaction recursion, or the running critical mass.
Accordingly C14–C18 and the score remain unchanged.

The exact checker tests paired-source compensators and controls where
discarding the compensator changes complete coefficients, including
examples with singular physical blocks. Rational constants verify every
displayed numerical margin. These finite checks support the algebra;
the all-field heat, gap and chart estimates are the proof above.
No physical Haar integral or Lean build is claimed.

The immutable native and November source interfaces are those pinned
in `cell_low_modes_sources.json`. In particular the November
`YM.QCD.Grass.push` contract requires only the integrated-block inverse
and retains arbitrary insertions; (8)–(17) supply a separate
Majorana-oriented finite implementation with that full source scope.
