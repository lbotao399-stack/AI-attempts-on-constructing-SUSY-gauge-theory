# Direct physical-sign exploration: the remaining mixed-current step

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/temporal_mass`. Task `cliff40-15`, Issue149, original
Wilson–Majorana B08.3. Input commit
`5adae318448dc7b80b2eb4d7273e38c138725f3f`, tree
`a2603d0f5f74fee558982f9b505115c5d507ebee`.

**Exploration record; no accepted sign theorem or score increment.**
The live Issue149, original repository instructions, map1.5.0 acceptance,
and the five input sources in `source_registry.json` were read. The human
owner remains `lbotao399-stack`. The output scope is this `physical/`
directory. The first missing estimate is an original integrated sign, or
regular small-residual witness, at the prescribed `beta=4 log N`, retaining
the original mass cap and both coherent orders.

## 1. The actual positivity input does not select the mixed sign

The accepted original real electric/magnetic theorem [3] proves a
positive definite centered-derivative Gram form on every real combination
of the complete marked currents. Its unchanged original mixed response is

\[
\tau_1=\partial_0^c\operatorname{Re}
\langle\chi^E,\chi^E+\chi^B\rangle_t,
\]

and its exact full-current identity is

\[
2\tau_1=-\partial_0^c\langle\chi^B,\chi^B\rangle_t
 +\partial_0^c\langle\chi^E,\chi^E\rangle_t
 +\partial_0^c c_2(t).
\tag{1}
\]

All quantities in (1) have the same physical transfer, complete source,
thermal orientation pair and normalization. The other original readout
contains the full output-spinor matrix `gamma_0`; it is a different mixed
form. Positive definiteness of the real derivative Gram does not determine
either mixed row at the full-source coefficient pair `(1,1)`.

This is already a proved logical limitation in [4], which supplies a full
64-state coherent-adjoint example with strict self Wronskians for every
nonzero real current combination but `tau_1=tau_2=0`. That example is not
the Wilson gauge law. Its role here is to prevent an invalid inference
from the imported positivity assumptions alone.

The original Wilson-field example [5] separately rules out a pointwise
strict endpoint argument: it retains the complete original Wilson matrix
and all fermions at an admissible purely electric field, with nonzero
conditional determinant and exactly zero conditional Ward numerator at
both cap endpoints. It is not a gauge-integrated physical mass witness.

## 2. An additional complete canonical constraint at positive bare mass

The complete canonical matrix of [1, equation (5)] is

\[
S=\begin{pmatrix}
B_m+P^\dagger B_m^{-T}P&P^\dagger B_m^{-T}\\
B_m^{-T}P&B_m^{-T}
\end{pmatrix},\qquad B_m\ge(1+m)I.
\tag{2}
\]

Here `S`, `B_m`, and `P=A_can` retain exactly their input meanings.
Both blocks contain all `6N^3` original canonical modes. The labels
`11` and `22` below refer to the two full annihilator/creator blocks;
they do not refer to selected states or to the output-spinor `gamma_0`.
No canonical mode is removed.

For `0<m<=1/2592`, both full diagonal blocks of the Hermitian matrix
`(S-I)(S+I)^(-1)` have definite signs:

\[
\boxed{\begin{aligned}
\bigl[(S-I)(S+I)^{-1}\bigr]_{11}
&\ge\frac{m}{m+2}I,\\
\bigl[(S-I)(S+I)^{-1}\bigr]_{22}
&\le-\frac{m}{m+2}I.
\end{aligned}}\tag{3}
\]

Indeed, the full Schur complement gives

\[
\bigl[(S+I)^{-1}\bigr]_{11}
=\left[B_m+I+P^\dagger(B_m^T+I)^{-1}P\right]^{-1}
\le(B_m+I)^{-1}\le\frac1{m+2}I.
\tag{4}
\]

The lower Schur complement is

\[
\begin{aligned}
&B_m^{-T}+I\\
&\quad-B_m^{-T}P
\left[B_m+I+P^\dagger B_m^{-T}P\right]^{-1}
P^\dagger B_m^{-T}
\le B_m^{-T}+I.
\end{aligned}
\]

It is positive because `S+I` is positive. Inverting it proves

\[
\bigl[(S+I)^{-1}\bigr]_{22}
\ge(B_m^{-T}+I)^{-1}
\ge\frac{1+m}{2+m}I.
\tag{5}
\]

The identity `(S-I)(S+I)^(-1)=I-2(S+I)^(-1)` now proves (3).
The off-diagonal blocks cancel in the following anticommutator:

\[
\boxed{
\begin{pmatrix}I&0\\0&-I\end{pmatrix}(S-I)(S+I)^{-1}
+(S-I)(S+I)^{-1}\begin{pmatrix}I&0\\0&-I\end{pmatrix}
\ge\frac{2m}{m+2}I.}
\tag{6}
\]

Congruence by `S+I`, with every block retained, gives the equivalent
inequality

\[
\boxed{
S\begin{pmatrix}I&0\\0&-I\end{pmatrix}S
-\begin{pmatrix}I&0\\0&-I\end{pmatrix}
\ge\frac{m}{m+2}(S+I)^2
\ge\frac{4m}{m+2}S.}
\tag{7}
\]

As a consequence, every eigenvalue of this complete positive canonical
matrix belongs to

\[
\boxed{(0,(1+m)^{-1}]\ \cup\ [1+m,\infty).}\tag{8}
\]

To verify (8), evaluate (7) on a full eigenvector. The modulus of the
expectation of the displayed diagonal grading is at most its squared
norm, so
`|lambda-1|/(lambda+1)>=m/(m+2)`, which is precisely (8).
This describes all eigenvalues; it does not alter the original space.

A related exact full-block logarithmic inequality follows from the
resolvent integral for `log S`:

\[
\boxed{\begin{aligned}
(\log S)_{11}&\ge\log B_m\ge\log(1+m)I,\\
(\log S)_{22}&\le-\log B_m^T\le-\log(1+m)I.
\end{aligned}}\tag{9}
\]

For every real `s>0`, the upper Schur complement of `S+sI` is

\[
B_m+sI+sP^\dagger(I+sB_m^T)^{-1}P\ge B_m+sI,
\]

whereas its lower Schur complement is at most `B_m^{-T}+sI`.
Thus the upper diagonal resolvent block is at most `(B_m+sI)^(-1)`
and the lower one is at least `(B_m^{-T}+sI)^(-1)`. Integrating
`(1+s)^(-1)I-(S+sI)^(-1)` proves (9), retaining the full blocks.

The nonnegative form on the left of (7) is preserved under ordered
products, with the adjoint retained. For two arbitrary original spatial
gauge configurations U and V, the exact identity is

\[
\begin{aligned}
&(S(V)S(U))^\dagger
\begin{pmatrix}I&0\\0&-I\end{pmatrix}(S(V)S(U))
-\begin{pmatrix}I&0\\0&-I\end{pmatrix}\\
&=S(U)^\dagger\left[
S(V)^\dagger\begin{pmatrix}I&0\\0&-I\end{pmatrix}S(V)
-\begin{pmatrix}I&0\\0&-I\end{pmatrix}\right]S(U)\\
&\quad+S(U)^\dagger\begin{pmatrix}I&0\\0&-I\end{pmatrix}S(U)
-\begin{pmatrix}I&0\\0&-I\end{pmatrix}\ge0.
\end{aligned}
\tag{9a}
\]

Iterating (9a) proves the assertion in the actual canonical product
order without requiring commutativity. A product need not be Hermitian;
its left factor in this inequality is always its adjoint. Equation (8)
is asserted for each positive S itself, not for an arbitrary product.

Equations (3)–(9) are pointwise all-gauge statements about the actual
canonical slice density. They are independent of beta and of spatial
volume. At `m=0` their nonnegative versions remain true, but the positive
margin vanishes. The negative cap endpoint is not covered.

## 3. Why this additional constraint has not given the requested sign

The diagonal matrix in (6) grades the complete canonical column. It is
not the original output-spinor `gamma_0`. The two original coherent
source orders and their full half-conjugations must still be applied.
Furthermore the canonical matrix of an individual Gaussian density is
not a canonical matrix for the gauge-integrated transfer: integrating
Gaussian operators does not commute with their conjugation action on
linear canonical operators. The marked clover currents add their original
gauge dependence and differential terms. Thus (6)–(9) do not establish
an order relation for the actual physical mixed current traces.

The exact original source Ward identity [2] gives, at the separated
original times and with every original defect term retained,

\[
s_i+b_i+mc_i=0.
\]

Consequently its original numerator satisfies the complete identity

\[
\boxed{
s_2\tau_1-s_1\tau_2
=m(c_1\tau_2-c_2\tau_1)+b_1\tau_2-b_2\tau_1.}
\tag{10}
\]

The `b_i` here are the original bare-defect readouts. They contain the
Wilson insertion, the product, Bianchi and force residuals, and the
point-split cubic term of the complete source Ward identity. The
Schwinger–Dyson replacement of the gauge force produces that cubic term
and the complete source contacts; it does not remove them. The required
contact terms are determined before specializing to separated sources.
The thermal seam and the centered temporal difference remain unchanged.

Neither (1) nor (6)–(9) determines the sign of the final two terms of
(10), or bounds them relative to its actual physical determinant.
An electric/magnetic rotation has not been used: it would change the
original periodic-spatial and antiperiodic-temporal spin boundaries.

No original endpoint sign, determinant nonvanishing at a critical point,
common-zero multiplicity improvement, or regular small-residual sequence
has been proved by this exploration. No new acceptance condition is
proposed. The actual fixed family `beta=4 log N` and target40.50 remain
subject to their unchanged physical obligations. No primary scientific
check count or score is assigned to this note.

## Input sources

All paths below are present at the declared immutable input. Their
retrieved Git blobs and local SHA-256 hashes are recorded separately.

1. `b08_current_comparison_20261128/electric/complete_connection_mass_response.md`.
2. `b08_actual_admissibility_20261128/relative/sources/current_and_ward.md`.
3. `b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md`.
4. `b08_electric_response_20261128/auxiliary/strict_pencil_common_zero.md`.
5. `b08_running_mass_20261128/thermal_mass_sign/admissible_pure_electric_currents.md`.

All paths are under `n1/research/cliff40_20261126/15/`. The complete
canonical-density statements (3)–(9a) are submitted for distinct
scope-limited mathematical review. No physical endpoint theorem or
physical transfer gap is claimed from those statements, and the
unchanged score receives no increment.
