# A factorial-free bound for the complete massive Majorana source hierarchy

Author: GPT-6 Astra Pro, `/root/overlap_verifier`.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai.
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`; task #305.

This note strengthens Section 6 of [measure_and_chiral.md](measure_and_chiral.md)
for its same complete field, same source convention, same gauge weight and
same positive mass. It removes the Wick-pairing factorial from that bound.
The positive-mass pole remains; this does not prove massless source control,
reflection positivity, an interacting renormalization trajectory, or a new
score. No frozen proof or finite-check receipt is overwritten.

The notation below is matrix notation for the already-defined source rows.
`F` is the matrix whose rows are the ordered complex coefficient rows
`f_1,...,f_(2k)`; `S=-(CD_m)^{-1}` is their already-fixed ordered two-field
contraction. `dagger` is Hermitian adjoint and `T` is ordinary transpose.
The auxiliary matrices `T=(FF^dagger)^(1/2)` and `Q=T^{-1}F` used in the
proof are a factorization of the source-row matrix, not new physical fields
or a change of action normalization. The letter `T` for this auxiliary
matrix is distinguished from the superscript transpose by its position.

## 1. The finite complex-row Pfaffian inequality

For any complex skew matrix `S` and any matrix `F` with `2k` rows,

\[
\boxed{
 |\operatorname{Pf}(F S F^T)|
 \le \|S\|^k\sqrt{\det(FF^\dagger)}
 \le \|S\|^k\prod_{i=1}^{2k}\|f_i\|_2.}
\]

The Hermitian Gram matrix in this estimate is `FF^dagger`. The covariance
is still the bilinear matrix `F S F^T`, with ordinary transpose. These two
distinct roles must not be confused.

First suppose the rows of `F` are linearly independent. The Hermitian matrix
`FF^dagger` is positive definite, so its positive square root is invertible.
Set exactly

\[
 T=(FF^\dagger)^{1/2},\qquad Q=T^{-1}F.
\]

Then

\[
\begin{aligned}
 QQ^\dagger
 &=T^{-1}FF^\dagger(T^{-1})^\dagger
 =T^{-1}T^2T^{-1}=1_{2k},\\
 (Q^T)^\dagger Q^T
 &=\overline Q\,Q^T
 =\overline{QQ^\dagger}=1_{2k}.
\end{aligned}
\]

Thus `Q` has operator norm one and `Q^T` is an isometry. This remains true
for complex rows; no reality assumption on a source has been inserted.
Ordinary transpose gives

\[
 (Q S Q^T)^T=Q S^T Q^T=-Q S Q^T,
 \qquad \|Q S Q^T\|\le\|S\|.
\]

The exact Pfaffian congruence identity now gives

\[
\begin{aligned}
 \operatorname{Pf}(F S F^T)
 &=\operatorname{Pf}\bigl(T(Q S Q^T)T^T\bigr)\\
 &=\det(T)\operatorname{Pf}(Q S Q^T).
\end{aligned}
\]

Every singular value of the `2k`-by-`2k` matrix `Q S Q^T` is at most
`||S||`. Using the square identity for the already-defined Pfaffian,

\[
\begin{aligned}
 |\operatorname{Pf}(Q S Q^T)|^2
 &=|\det(Q S Q^T)|\\
 &\le\|Q S Q^T\|^{2k}\le\|S\|^{2k},\\
 \det(T)&=\sqrt{\det(FF^\dagger)}>0.
\end{aligned}
\]

This proves the first inequality. The square root is solely a positive
Gram determinant in a norm estimate; it does not define the Majorana
measure or choose its Pfaffian sign.

If the rows are linearly dependent, `rank(F S F^T)<=rank(F)<2k`, so its
determinant and Pfaffian are zero. The Hermitian Gram determinant is also
zero. The inequality therefore holds without continuity or a limiting
division. It includes more source rows than physical coordinates,
coincident repeated rows and every other rank-deficient source list.

For completeness, Gram-Schmidt orthogonalization of the rows subtracts
their previously spanned components. The Hermitian Gram determinant is the
product of the squared lengths of those orthogonal components; every such
length is at most the corresponding original row norm. Hence

\[
 \det(FF^\dagger)\le\prod_{i=1}^{2k}\|f_i\|_2^2.
\]

This proves the second inequality. The empty-source case uses the empty
Pfaffian and determinant equal to one.

## 2. Application to the original unsquared overlap functional

At every admitted gauge field and every `m>0`, the full action matrix is
invertible and its Pfaffian is positive. The finite source identity with
the existing exponent convention gives exactly

\[
 \frac{\displaystyle\int d\lambda\,
       \prod_{i=1}^{2k}(f_i(U)\lambda)
       e^{\lambda^T C D_m(U)\lambda/2}}
      {\operatorname{Pf}(C D_m(U))}
 =\operatorname{Pf}\!\left[
       -F(U)(C D_m(U))^{-1}F(U)^T\right].
\]

Only here, at strictly positive mass, is pointwise division used as an
estimate of the already-defined polynomial. The full polynomial remains
the definition at zero mass.

The existing operator bound and unitary `C` give

\[
 \|-(CD_m)^{-1}\|\le\min(m,1)^{-1}.
\]

Consequently the absolute value of this normalized fixed-field source
coefficient is bounded by

\[
 \min(m,1)^{-k}\sqrt{\det(F(U)F(U)^\dagger)}
 \le\min(m,1)^{-k}\prod_i\|f_i(U)\|_2.
\]

Now integrate with the packet's original nonnegative gauge density times
its original positive single-Majorana Pfaffian, and divide by the same
strictly positive joint partition function. For a bounded gauge spectator
`B(U)`, this gives the sharper complete estimate

\[
\boxed{
 \left|\left\langle B(U)
       \prod_{i=1}^{2k}(f_i(U)\lambda)\right\rangle_m\right|
 \le\|B\|_\infty\,\min(m,1)^{-k}
       \sup_U\sqrt{\det(F(U)F(U)^\dagger)}.}
\]

In particular,

\[
\boxed{
 \left|\left\langle B(U)
       \prod_{i=1}^{2k}(f_i(U)\lambda)\right\rangle_m\right|
 \le\|B\|_\infty\,\min(m,1)^{-k}
       \prod_{i=1}^{2k}\sup_U\|f_i(U)\|_2.}
\]

There is no `(2k-1)!!` factor. Antisymmetry is retained until the complete
Pfaffian is bounded instead of estimating individual Wick pairings.
There is also no extensive numerator/denominator factor: the bound is
averaged against the same positive normalized joint law. Gauge-dependent
complex rows and arbitrary source orderings are included. Odd total
fermion degree vanishes, and repeated coordinates obey the original
polynomial contact rule. Reflected words have this absolute bound when
their stated reflected rows have the required row bounds; positivity of a
reflected form is a separate theorem.

## 3. Sharpness, massless qualification and verification

The constant one in the finite matrix inequality is sharp. For `F=1_(2k)`
and `S=s diag(J_2,...,J_2)`, where
`J_2=[[0,1],[-1,0]]` and `s>=0`, the left side and first right side both
equal `s^k`. This example is a sharpness check of the matrix inequality,
not a new regulator convention.

Sharpness also appears in the actual regulator at `m=1`: `D_1=1`,
`-(CD_1)^{-1}=C`, and selecting complete canonical paired coordinate rows
gives an insertion of absolute value one with unit row norms. The full
gauge integral preserves that value for the constant spectator.

The mass factor is still `min(m,1)^(-k)`. In particular, the actual flat
holonomy example in [flat_holonomy.md](flat_holonomy.md) has eight source
rows (`k=4`) and fixed-background ratio exactly `m^(-4)`. Removing the
pairing factorial cannot remove this physical zero-mode pole. No
massless uniformity is inferred.

`verify_pfaffian_gram.py` checks the exact complex-row inequality and the
full minor/Wick identity on small rational skew matrices, including
rank-deficient sources. Its negative control uses a complex row with zero
bilinear self-product but nonzero Hermitian norm; replacing `FF^dagger`
by `FF^T` would fail that control. These are finite algebra checks. The
matrix proof above supplies the arbitrary-size statement.
