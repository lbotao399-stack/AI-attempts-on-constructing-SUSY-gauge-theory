# Accumulate the complete remainder before its squared norm

Author: ChatGPT, GPT-6 Astra Pro, `/root`; human operator: Li Botao.
Input: PR #230, `24f76c47a2763848e40f95aaaa58f7ffc485c0eb`.

This is an exact accumulation identity for the source-weighted contraction.
It adds no physical current lower bound. It replaces neither the source
polynomial nor any integration. Its purpose is to keep the cancellation
of the three gauge weights inside the complete tensor calculation.

## 1. Exact two-channel accumulation on the original selected batch

Use precisely the weights and staple arguments in Section 5 of
`../b08_bv_current_margin_20261129/tail/contracted_gauge_remainder.md`.
Thus `w_rest` and `w_rest,J` are the products on unselected plaquettes;
`W_(e,J)` is the complete finite six-plaquette factor; and the full factor
is `exp(-6 beta_N) exp(v_e dot q_e)`. No two selected edges meet the same
plaquette. Fix any ordering of the entire selected batch. In the product
below the first edge acts first, so later factors multiply on the left.

\[
\boxed{
\left[\prod_{e\,\mathrm{selected}}^{\leftarrow}
\begin{pmatrix}
e^{-6\beta_N}e^{v_e\cdot q_e}&0\\
e^{-6\beta_N}e^{v_e\cdot q_e}-W_{e,J}&W_{e,J}
\end{pmatrix}\right]
\begin{pmatrix}w_{\mathrm{rest}}\\w_{\mathrm{rest}}-w_{\mathrm{rest},J}\end{pmatrix}
=\begin{pmatrix}w\\w-w_J\end{pmatrix}.}
\tag{1}
\]

To check each step, the first entry is the full prefix product. The
second entry is its difference from the finite prefix product.
Multiplication of the second row gives the full new factor times the
old full prefix, minus the finite new factor times the old finite
prefix. This proves (1) by induction, including zero factors. No
division by a gauge weight, staple norm or Pfaffian occurs.

Multiply the entire initial column by the original
`hat c_2(U,m)`, without splitting its dependence on different selected
links. Form its outer product before integrating. The bottom-right
entry after all selected and remaining integrations is exactly

\[
\int dU\,|\widehat c_2(U,m)|^2(w-w_J)^2
=\int dU\,|\widehat c_2(U,m)|^2
\bigl[w^2-2ww_J+w_J^2\bigr].
\tag{2}
\]

Every original coefficient stays inside the calculation. In particular
a full source polynomial may couple every selected link through its
complementary Pfaffian. The independence used in (1) concerns only the
six-plaquette weight factors at fixed unselected links. It does not
factor the source or its squared moment.

## 2. Local tensors and the signed cross channel

For the real readouts in the inherited reality theorem, the symmetric
outer matrix has three entries: full/full, full/remainder and
remainder/remainder. Their exact update uses the following weights.
Each table entry multiplies the complete corresponding polynomial
tensor before its original one-link Haar integral.

| Updated entry | Old full/full | Old full/remainder | Old remainder/remainder |
| --- | --- | --- | --- |
| full/full | \(e^{-12\beta_N}e^{2v_e\cdot q_e}\) | \(0\) | \(0\) |
| full/remainder | \(e^{-12\beta_N}e^{2v_e\cdot q_e}-e^{-6\beta_N}e^{v_e\cdot q_e}W_{e,J}\) | \(e^{-6\beta_N}e^{v_e\cdot q_e}W_{e,J}\) | \(0\) |
| remainder/remainder | \(e^{-12\beta_N}e^{2v_e\cdot q_e}-2e^{-6\beta_N}e^{v_e\cdot q_e}W_{e,J}+W_{e,J}^2\) | \(2[e^{-6\beta_N}e^{v_e\cdot q_e}W_{e,J}-W_{e,J}^2]\) | \(W_{e,J}^2\) |

The cross channel is generally signed. Dropping it would fail already
at two selected edges. For the local two-star factor, equivalently the
initial column `(1,0)`, expanding its exact squared difference gives

\[
\begin{aligned}
&e^{-24\beta_N}e^{2v_e\cdot q_e+2v_f\cdot q_f}\\
&\quad-2e^{-12\beta_N}e^{v_e\cdot q_e+v_f\cdot q_f}
 W_{e,J}W_{f,J}
+W_{e,J}^2W_{f,J}^2.
\end{aligned}
\tag{3}
\]

In particular (3) is not the product of the two single-edge squared
remainders. The joint two-star tensors in the `staple/` calculation
evaluate this complete expression. For the general initial column in
(1), the corresponding unselected full and finite factors also remain
in every term.

For free spinor or complex coefficient slots retain both off-diagonal
entries and use the Hermitian outer product; the two real cross entries
must not be identified until the complete original reality operation
has been applied. No spinor component is selected.

Each original source has degree at most thirteen on a selected link.
Every coefficient of its complete outer product therefore requires
degree at most twenty-six. The finite character weight has its full
additional degree; it is never cut back to twenty-six. The local
entire Haar tensor contracts the original source polynomial against
each full weight in the table. This is exactly the inherited formal
derivative prescription at doubled, single and zero staple argument.
All differentiation occurs before substituting those arguments.

The triangular accumulation is an exact identity, not a numerical
conditioning theorem. Outward rounding still has to resolve every
signed local difference. The executed staple certificate does so with
integer interval arithmetic. An unresolved interval cannot be replaced
by its midpoint or declared zero.

## 3. Both independent histories and the actual normalization

For products of separately integrated amplitudes, concatenate the two
independent selected batches and start (1) with

\[
\begin{pmatrix}
w_{\mathrm{rest}}(U_1)w_{\mathrm{rest}}(U_2)\\
w_{\mathrm{rest}}(U_1)w_{\mathrm{rest}}(U_2)
-w_{\mathrm{rest},J}(U_1)w_{\mathrm{rest},J}(U_2)
\end{pmatrix}.
\tag{4}
\]

Its output contains the exact difference
`w(U_1)w(U_2)-w_J(U_1)w_J(U_2)`. Multiply by the complete original
paired numerator and determinant kernels before the outer product.
Integrate every link in both histories. The resulting source-weighted
two-by-two Gram is divided by the actual `(Z_N c_2)^4`; the two errors
themselves are divided by `(Z_N c_2)^2`. Nothing identifies `U_1` with
`U_2`, or replaces the denominator by a finite center.

Expansion of this exact calculation recovers the three contributions
with weights `w^2`, `w w_J`, `w_J^2` in each history and coefficients
`1,-2,1`. Each of the twenty-one complete one-history source bilinears
can be reused within its corresponding tensor product. The previously
identified sixty-three weighted families remain; no unweighted Haar
off-diagonal identity is imported into them.

The nine-family test in `signed/electric_response_zero_exclusion.md`
is a separate sufficient determinant-exclusion route using the inherited
common-zero identity. It does not replace this full normalized Gram.

## 4. Contacts and remaining physical calculation

All mass dependence remains in the original complete source polynomials,
so mass differentiation of (2) retains both differentiated source
placements, and repeated differentiation retains every placement.
Original gauge derivatives act on the sources, remaining factors,
every dependent staple and every finite character factor. The finite
character force boundary is retained. The original cubic source and
normalization derivative contacts are unchanged. The polynomial form
remains valid on singular retained Pfaffian charts.

The general identities (1)--(4) apply to every original mass and gauge
configuration, including zero staples. The executed local operator
inequalities have the conditional staple domains explicitly stated
in their certificate. A complete original-source outer gauge integral
and a comparison with the same physical current are still required.
No numerator endpoint, determinant exclusion, admissible small-ratio
sequence or new completion credit follows from the accumulation identity.
