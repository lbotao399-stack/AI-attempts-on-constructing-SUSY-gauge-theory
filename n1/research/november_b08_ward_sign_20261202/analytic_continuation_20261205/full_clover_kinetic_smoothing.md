# One-link kinetic smoothing of the complete clover

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/majorana`.
Issue #150, task `cliff40-16`, Wilson–Majorana B08.3.3 supplier;
existing PR #292. Instruction main:
`35deed1870084fb8284d09dd254b9b13c4f57685`.
Physical-source input: `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.

The root suggested crossing the original convolution using its complete
representation spectrum. The author derived the all-representation
operator inequality and its original four-leaf consequence below.
The companion six-shift lower bound was independently authored by
`/root/analytic_bridge`; its use here is credited explicitly.

The conclusion controls the literal full clover through one complete
original link convolution. It retains every representation, occupation,
color, spinor and source coordinate. It does not replace the complete
two-arc magnetic source by a scalar multiplier or prove a Ward sign.

## 1. Exact all-representation convolution comparison

Use the original `K_e`, `lambda_j`, `lambda_0`, `beta>=1`, fundamental
link `U_e`, and generators `T_a=-i sigma_a/2`. The full spectral formula
and positive Neumann product in
[the companion proof](full_clover_uncertainty.md), equations (2)–(4), give

\[
\frac{I_{\nu+2}(\beta)}{I_{\nu+1}(\beta)}
<\frac{I_{\nu+1}(\beta)}{I_\nu(\beta)},
\qquad
\frac{I_\nu(\beta)}{I_{\nu+1}(\beta)}
=\frac{2(\nu+1)}\beta
 +\frac{I_{\nu+2}(\beta)}{I_{\nu+1}(\beta)}.
\tag{1}
\]

Solving the strict positive quadratic inequality in (1), and retaining
the companion lower logarithmic bound, proves for every integer `nu>=1`

\[
\operatorname{arsinh}(\nu/\beta)
< -\log\frac{I_{\nu+1}(\beta)}{I_\nu(\beta)}
<\operatorname{arsinh}((\nu+1)/\beta).
\tag{2}
\]

For every `j>=1/2`, the increment of the full kinetic eigenvalue is

\[
\begin{aligned}
-\log\frac{\lambda_{j+1/2}}{\lambda_0}
 +\log\frac{\lambda_j}{\lambda_0}
&<\operatorname{arsinh}((2j+2)/\beta)\\
&\le(2j+2)\operatorname{arsinh}(1/\beta)\\
&\le6j\operatorname{arsinh}(1/\beta)\\
&\le3\left[-\log\frac{\lambda_j}{\lambda_0}\right].
\end{aligned}
\tag{3}
\]

The second line uses concavity of `arsinh` and its zero value at zero.
The third uses `2j>=1`. The last sums all `2j` positive terms in (2).
At `j=0`, the upward eigenvalue is at most
`arsinh(2/beta)<=2/beta`; the original eigenvalue is zero.
The downward eigenvalue, when present, is no larger than the original
one. Thus every representation, including the trivial one, satisfies

\[
-\log\frac{\lambda_{j+1/2}}{\lambda_0}
\le4\left[-\log\frac{\lambda_j}{\lambda_0}\right]+\frac2\beta.
\tag{4}
\]

This eigenvalue estimate gives an actual multiplication-operator
inequality, with no removal of high representations. Right Haar
differentiation obeys the exact product rule

\[
U_e^\dagger R_e^a U_e=R_e^a+T_a.
\tag{5}
\]

Here `U_e` acts by its full fundamental matrix on the two ordinary matrix
columns; the original physical field space is unchanged. The complete
angular momentum decomposition of `R_e^a+T_a` is `j+1/2` and, when
`j>0`, `j-1/2`. The original right Casimir commutes with the total
Casimir, so applying (4) to all their joint eigenspaces proves

\[
\boxed{
U_e^\dagger\left[-\log(K_e/\lambda_0)\right]U_e
\preceq
4\left[-\log(K_e/\lambda_0)\right]+\frac2\beta I.
}
\tag{6}
\]

Both sides act on the entire gauge Hilbert space and both matrix
columns, tensored with all other coordinates. The inequality is a
closed quadratic-form inequality. The finite Peter–Weyl span is a
core; the closed-form extension retains the full representation sum.

For multiplication by `U_e^{-1}`, use left Haar differentiation:
`U_e L_e^a U_e^{-1}=L_e^a-T_a`. The operators `-L_e^a` have the same
Lie algebra normalization as `T_a`; their total Casimir again has
exactly `j+1/2` and `j-1/2`. Centrality identifies the left and right
convolutions. Therefore (6) also holds with the two multiplication
operators replaced by `U_e` and `U_e^{-1}`, respectively.

Multiplication by link matrices depending on the other links only
commutes with `K_e` and its logarithm. Consequently (6) holds for
the complete varied leaf `U_p`, including its actual order and inverse
link orientation. No positivity of a square-root convolution kernel
is assumed.

## 2. Logarithmic kinetic energy of the full four-leaf multiplier

Use exactly the original link `e=(x+j,i)` and original four-leaf
clover of the companion proof. It occurs in one leaf; the other three
are independent of this link. Let `psi` be any normalized full column
with finite one-link logarithmic moment, as in that proof. All angular
brackets below refer to its positive direct-sum quadratic form.

The Pauli trace identity, including all three curvature colors, gives

\[
\sum_{a=1}^3
\left\|\left[-\log(K_e/\lambda_0)\right]^{1/2}
 \operatorname{tr}(T_aU_p)\psi\right\|^2
\le4\left\langle-\log(K_e/\lambda_0)\right\rangle+\frac2\beta.
\tag{7}
\]

To check its normalization, complete the three Pauli traces with the
scalar trace. Their squared norms sum to one half of the full matrix
Hilbert–Schmidt norm. Apply (6) to each of its two columns and divide
that bound by two. The scalar-trace term is nonnegative and can be
retained or omitted in this inequality. This is an inequality for
the original complete three-color curvature output.

For each of the other three leaves, the coefficient commutes with
the one-link logarithm and its three trace squares sum to at most
one. Its contribution to the square root of the total squared norm
is consequently at most the square root of the original moment.
Keeping all four leaves and their original coefficient `-1/2`, the
full direct-sum triangle inequality proves

\[
\begin{aligned}
&\left\{\sum_{a=1}^3
\left\|\left[-\log(K_e/\lambda_0)\right]^{1/2}
F_{ij}^a\psi\right\|^2\right\}^{1/2}\\
&\quad\le\frac12\left\{
\left[4\left\langle-\log(K_e/\lambda_0)\right\rangle
 +\frac2\beta\right]^{1/2}
 +3\left\langle-\log(K_e/\lambda_0)\right\rangle^{1/2}
\right\}.
\end{aligned}
\tag{8}
\]

Squaring (8) and using

\[
\left[
4\left\langle-\log(K_e/\lambda_0)\right\rangle^2
+\frac2\beta\left\langle-\log(K_e/\lambda_0)\right\rangle
\right]^{1/2}
\le
2\left\langle-\log(K_e/\lambda_0)\right\rangle+\frac1{2\beta}
\]

gives the explicit volume-independent bound

\[
\boxed{
\sum_{a=1}^3
\left\|\left[-\log(K_e/\lambda_0)\right]^{1/2}
F_{ij}^a\psi\right\|^2
\le
\frac{25}{4}\left\langle-\log(K_e/\lambda_0)\right\rangle
+\frac5{4\beta}.
}
\tag{9}
\]

The three spectator leaves, arbitrary cancellations among leaves,
and every original source coordinate remain. This controls the changed
clover column itself. It does not claim that every differentiated
canonical density or every complete magnetic source has this same
one-link degree.

## 3. A strict lower bound after the complete one-link smoothing

Apply spectral Jensen to the full direct sum of the three vectors
`F_ij^a psi`, normalized by their summed squared norms. Equation (9)
gives

\[
\begin{aligned}
&\sum_a\left\|(K_e/\lambda_0)^{1/2}F_{ij}^a\psi\right\|^2\\
&\quad\ge
\left[\sum_a\|F_{ij}^a\psi\|^2\right]
\exp\left\{-
\frac{
25\left\langle-\log(K_e/\lambda_0)\right\rangle+5/\beta
}{4\sum_a\|F_{ij}^a\psi\|^2}
\right\}.
\end{aligned}
\tag{10}
\]

The companion inequality (1) supplies a strictly positive denominator
for every finite moment, including moment zero. For a fixed nonnegative
numerator in this exponential, the function of the positive summed
squared norm in (10) is increasing. Substitution therefore yields

\[
\boxed{
\begin{aligned}
&\sum_a\left\|(K_e/\lambda_0)^{1/2}F_{ij}^a\psi\right\|^2\\
&\ge
\frac{
\displaystyle\exp\left\{-\frac14
\left[25\left\langle-\log(K_e/\lambda_0)\right\rangle+\frac5\beta\right]
\left[14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left(\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right)+288\right]
\right\}
}{
\displaystyle14400\left\langle-\log(K_e/\lambda_0)\right\rangle
\left[\beta+72\left\langle-\log(K_e/\lambda_0)\right\rangle\right]+288
}.
\end{aligned}
}
\tag{11}
\]

This is the literal original convolution, normalized only by its
original trivial eigenvalue. To obtain `K_e` rather than `K_e/lambda_0`,
multiply the entire right side by `lambda_0`. No vacuum, Pfaffian or
physical-current normalization has changed.

For the complete actual source-plane columns, the companion equation
(15), including the native-reader correction, supplies the original
moment bound at the same kinetic cut. The right side of (11) decreases
with the nonnegative moment, so that published upper bound can be
substituted directly. It covers every original required period at
`m=-1/2`, `beta=4 log N`, `t=N/3`.

## 4. Precise remaining two-arc boundary

Equation (11) proves a new one-link smoothed lower bound, not a uniform
lower bound for the full separated magnetic mark. Products of all link
convolutions require their own moments after the other smoothing factors
are inserted. The original canonical magnetic row also contains the
complete `B_m^{-1/2}` frame, which is not a degree-one link polynomial.
The full magnetic source and both thermal arcs must be transported
together before (11) can be used there. No scalar multiplier is declared
equal to that transported source.

The nonperturbative sign `P_N(-1/2,4 log N)<0`, the original small-cap
critical witnesses, and an actual all-depth massless trajectory remain
open. The proof changes no milestone status, criterion or score.

## 5. Verification boundary

The adjacent `check_full_clover_kinetic_smoothing.py` checks the complete
angular momentum addition identities for several full representations,
the Casimir eigenvalues and their multiplicities, the exact Pauli trace
normalization, the concavity and rational inequality reductions, and
the monotonic substitution used in (10)–(11). The analytic argument
(1)–(11) covers the infinite representation spectrum and all complete
columns; the finite checks do not replace it. No interacting gauge
integral or negative-endpoint sign computation is claimed.
