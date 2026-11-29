# Nine complete weighted families for determinant exclusion

Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Human operator: Li Botao. Input: PR 230,
`24f76c47a2763848e40f95aaaa58f7ffc485c0eb`, tree
`2f75db6d0d602b982712ed7fb82e1319ecd95dd0`.

**Conditional algebraic reduction.** This note supplies a determinant
exclusion test using the two complete electric responses. Its inputs are
actual finite signed centers and nine complete weighted contractions.
Those inputs have not been evaluated here. There is no physical endpoint,
determinant margin, tuned family, or completion credit.

The author must not supply the independent acceptance of this note.
The parent agent will review it separately. The author's later acceptance
review can cover independently authored contributions only.

## 1. Original quantities and the inherited common-zero theorem

Keep

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad \beta_N=4\log N,\quad
J=\lceil64\log N\rceil-2.
\tag{1}
\]

The six original readouts, complete clovers, spinors, Pfaffian polynomials,
thermal seam and both arcs remain. The original numerator and determinant
are products of separately integrated amplitudes:

\[
P=\widehat s_2\widehat\tau_1-
  \widehat s_1\widehat\tau_2,\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
  \widehat c_2\widehat\tau_1.
\tag{2}
\]

The accepted [common-zero theorem](inputs/original_ward_common_zero_geometry.md),
equations (8)--(11), supplies

\[
P=(\partial_0^c\widehat c_1)\widehat\tau_1
 -(\partial_0^c\widehat c_2)\widehat\tau_2,
\tag{3}
\]

\[
\begin{aligned}
(\widehat c_1\partial_0^c\widehat c_1-
 \widehat c_2\partial_0^c\widehat c_2)\widehat\tau_1
 &=\widehat c_1P+(\partial_0^c\widehat c_2)\widehat\delta,\\
(\widehat c_1\partial_0^c\widehat c_1-
 \widehat c_2\partial_0^c\widehat c_2)\widehat\tau_2
 &=\widehat c_2P+(\partial_0^c\widehat c_1)\widehat\delta,
\end{aligned}
\tag{4}
\]

\[
\widehat c_1\partial_0^c\widehat c_1-
 \widehat c_2\partial_0^c\widehat c_2>0,
\qquad
P=\widehat\delta=0
\ \Longleftrightarrow\
\widehat\tau_1=\widehat\tau_2=0.
\tag{5}
\]

The derivative in (3)--(5) shifts the complete sink separation. It is
neither a mass derivative nor a gauge derivative. Strictness in (5) is
an imported physical theorem, not a conclusion from an error Gram.

## 2. The complete one-history error and its nine weighted families

Write \(w\) for the original Wilson weight and \(w_J\) for its inherited
finite character product. As in the input packet,
\(\widehat\tau_i(U,m)\) is the complete original Berezin source polynomial
before the gauge integral, while \(\widehat\tau_i(m)\) is its integral
against \(w\). Its actual finite character center is

\[
\widehat\tau_i^{\mathrm{char},J}(m)
=\int dU\,w_J(U)\widehat\tau_i(U,m),\qquad i=1,2.
\tag{6}
\]

All Haar measures in this note are normalized. The original
[pointwise reality theorem](inputs/pointwise_reality_and_history_pairing.md)
makes both source polynomials real. Applying
Cauchy--Schwarz to every real linear combination of their two complete
errors proves

\[
\begin{pmatrix}
\widehat\tau_1-\widehat\tau_1^{\mathrm{char},J}\\
\widehat\tau_2-\widehat\tau_2^{\mathrm{char},J}
\end{pmatrix}
\begin{pmatrix}
\widehat\tau_1-\widehat\tau_1^{\mathrm{char},J}&
\widehat\tau_2-\widehat\tau_2^{\mathrm{char},J}
\end{pmatrix}
\preceq
\int dU\,(w-w_J)^2
\begin{pmatrix}
\widehat\tau_1(U,m)^2&\widehat\tau_1(U,m)\widehat\tau_2(U,m)\\
\widehat\tau_1(U,m)\widehat\tau_2(U,m)&\widehat\tau_2(U,m)^2
\end{pmatrix}.
\tag{7}
\]

The right side is positive semidefinite because it is the integral of
the displayed square with a nonnegative scalar multiplier. Its exact
three-term evaluation is

\[
\int dU\,[w^2-2ww_J+w_J^2]
\begin{pmatrix}
\widehat\tau_1^2&\widehat\tau_1\widehat\tau_2\\
\widehat\tau_1\widehat\tau_2&\widehat\tau_2^2
\end{pmatrix}.
\tag{8}
\]

The source arguments in (8) are the same \((U,m)\) as in (7).
Equation (8) requires exactly these nine full scalar families:

| Complete source polynomial | First weight | Mixed weight | Third weight |
| --- | --- | --- | --- |
| \(\widehat\tau_1^2\) | \(w^2\) | \(ww_J\) | \(w_J^2\) |
| \(\widehat\tau_1\widehat\tau_2\) | \(w^2\) | \(ww_J\) | \(w_J^2\) |
| \(\widehat\tau_2^2\) | \(w^2\) | \(ww_J\) | \(w_J^2\) |

The coefficients are \(1,-2,1\) on every row. The middle column is
contracted before a bound, including its signed off-diagonal entry.
Neither unweighted center-sign cancellation nor positivity of \(w_J\)
sets that entry to zero. Each source product contains two complete
fermion copies sharing one auxiliary gauge field. It does not replace
either independent physical history in (2).

Each family can use the exact disjoint temporal batch of
\(N^4/3\) selected links. The conditional formula is exactly equation
(22) of [the inherited remainder proof](inputs/contracted_gauge_remainder.md),
with its source multiplier replaced by the complete displayed product
of electric source polynomials. The three entire Haar tensors are
evaluated at the original doubled staple, original staple, and zero
staple, respectively. Every remaining link is still integrated. The
source degree is at most twenty-six in each link; finite character
factors retain their actual additional degree. No gauge chart, clover
corner or complementary Pfaffian term is removed.

This is a family count, not a contraction cost or a numerical evaluation.

## 3. Exact exclusion of simultaneous electric zeros

If both original electric responses vanished, the left side of (7)
would be the outer product of the two actual finite centers. Thus
simultaneous vanishing is incompatible with (7) precisely when the
following matrix fails to be positive semidefinite:

\[
\int dU\,(w-w_J)^2
\begin{pmatrix}
\widehat\tau_1^2&\widehat\tau_1\widehat\tau_2\\
\widehat\tau_1\widehat\tau_2&\widehat\tau_2^2
\end{pmatrix}
-
\begin{pmatrix}
(\widehat\tau_1^{\mathrm{char},J})^2&
\widehat\tau_1^{\mathrm{char},J}\widehat\tau_2^{\mathrm{char},J}\\
\widehat\tau_1^{\mathrm{char},J}\widehat\tau_2^{\mathrm{char},J}&
(\widehat\tau_2^{\mathrm{char},J})^2
\end{pmatrix}.
\tag{9}
\]

For a real symmetric two-by-two matrix, positive semidefiniteness is
equivalent to nonnegative diagonal entries and nonnegative determinant.
Consequently any of the following three strict tests excludes the
origin:

\[
(\widehat\tau_1^{\mathrm{char},J})^2
>\int dU\,(w-w_J)^2\widehat\tau_1^2,
\tag{10a}
\]

\[
(\widehat\tau_2^{\mathrm{char},J})^2
>\int dU\,(w-w_J)^2\widehat\tau_2^2,
\tag{10b}
\]

\[
\begin{aligned}
&\left[\int dU\,(w-w_J)^2\widehat\tau_1^2\right]
 \left[\int dU\,(w-w_J)^2\widehat\tau_2^2\right]
-\left[\int dU\,(w-w_J)^2\widehat\tau_1\widehat\tau_2\right]^2\\
&\quad<
(\widehat\tau_1^{\mathrm{char},J})^2
 \int dU\,(w-w_J)^2\widehat\tau_2^2\\
&\qquad-2\widehat\tau_1^{\mathrm{char},J}
 \widehat\tau_2^{\mathrm{char},J}
 \int dU\,(w-w_J)^2\widehat\tau_1\widehat\tau_2\\
&\qquad+(\widehat\tau_2^{\mathrm{char},J})^2
 \int dU\,(w-w_J)^2\widehat\tau_1^2.
\end{aligned}
\tag{10c}
\]

These tests include rank-one and zero error matrices. They use no matrix
inverse. Equality in all applicable conditions does not exclude zero.
For a rigorous computation, interval enclosures must prove one strict
inequality for the actual entries and centers, or supply a certified
positive-semidefinite upper matrix in (7). Choosing arbitrary entrywise
midpoints does not supply such an upper matrix.

By (5), (10) excludes \(\widehat\delta=0\) at every possible zero of
\(P\) where it is certified. The test only needs to hold on the possible
numerator-zero set furnished by an actual numerator enclosure. It need
not exclude an electric zero at every other mass.

This differs from [the earlier zero-section theorem](inputs/ward_zero_section_of_joint_error.md):
that theorem takes the full two-history error matrix of \(P,\widehat\delta\)
and retains its signed conditional section. Here the inherited exact
common-zero identities transfer a one-history error certificate for
\(\widehat\tau_1,\widehat\tau_2\) to determinant exclusion. Its nine
families can be sufficient for this purpose. It neither replaces the
requested complete two-history Gram nor asserts a uniformly sharper
bound. No endpoint sign follows from either construction without its
actual signed center.

## 4. A quantitative determinant margin at an actual numerator zero

Squaring and adding both equations (4) at \(P=0\) gives

\[
\widehat\delta^2=
\frac{(\widehat c_1\partial_0^c\widehat c_1-
 \widehat c_2\partial_0^c\widehat c_2)^2
 (\widehat\tau_1^2+\widehat\tau_2^2)}
 {(\partial_0^c\widehat c_1)^2+
  (\partial_0^c\widehat c_2)^2}.
\tag{11}
\]

The denominator is strictly positive by (5). Taking the trace of (7)
and applying the ordinary triangle inequality for the two real readouts
then gives the following sufficient lower margin at a numerator zero:

\[
\begin{aligned}
|\widehat\delta|\ge{}&
\frac{\widehat c_1\partial_0^c\widehat c_1-
 \widehat c_2\partial_0^c\widehat c_2}
 {\sqrt{(\partial_0^c\widehat c_1)^2+
  (\partial_0^c\widehat c_2)^2}}\\
&\times\left[
\sqrt{(\widehat\tau_1^{\mathrm{char},J})^2+
      (\widehat\tau_2^{\mathrm{char},J})^2}
-\sqrt{\int dU\,(w-w_J)^2
        (\widehat\tau_1(U,m)^2+\widehat\tau_2(U,m)^2)}
\right].
\end{aligned}
\tag{12}
\]

When the last bracket is positive, (12) supplies a positive margin after
its actual factors are enclosed. This sufficient trace estimate can be
weaker than (10c). No quantitative value for (12) is supplied here. Dividing
it by the original positive \((Z_Nc_2)^2\) gives the original normalized
determinant margin; an approximate current cannot replace that divisor.

## 5. Full mass, force, source and normalization contacts

The gauge weights are mass independent. The original insertion is
\(\Sigma=\tfrac12\sum_x\lambda_x^TC\lambda_x\), so

\[
\partial_m\widehat\tau_i(U,m)
=-\widehat{\tau_i\Sigma}(U,m),
\tag{13}
\]

\[
\begin{aligned}
\partial_m\int dU\,(w-w_J)^2\widehat\tau_i\widehat\tau_j
=-\int dU\,(w-w_J)^2
 [\widehat{\tau_i\Sigma}\widehat\tau_j
  +\widehat\tau_i\widehat{\tau_j\Sigma}].
\end{aligned}
\tag{14}
\]

Every differentiated complete Pfaffian and source row remains. Repeated
derivatives retain every placement of the mass insertion. The original
cubic breaking source and its four- and six-fermion coefficients remain
when the Ward identity is used.

In particular the finite character weight has its own Ward residual.
Using exactly the original odd derivation \(Q_\xi\), its zero divergence,
the complete fermion action \(S_f\), and the original ordered source
\(O\), integration of \(Q_\xi(w_J e^{-S_f}O)\) gives

\[
\begin{aligned}
&\frac1{g_N}\sum_x\xi_x^TC
\int dU\,d_C\lambda\,w_Je^{-S_f}
 \left[\sum_\mu\partial_\mu^cS_\mu+B\right](x)O\\
&=\int dU\,d_C\lambda\,e^{-S_f}
 [Q_\xi w_J+w_JQ_\xi(S_W/g_N^2)]O
 +\int dU\,d_C\lambda\,w_Je^{-S_f}Q_\xi O.
\end{aligned}
\tag{15}
\]

The first integral on the right contains the complete force boundary

\[
Q_\xi w_J+w_JQ_\xi(S_W/g_N^2)
=\sum_{e,a}v_e^a\left[
X_{e,a}w_J-\beta_N\sum_{p\ni e}(X_{e,a}x_p)w_J\right],
\tag{16}
\]

where \(v_e^a\) is exactly the original endpoint-averaged velocity in
[current_and_ward.md](inputs/current_and_ward.md), equation (15). The
single-plaquette factor of the bracket is the inherited exact boundary

\[
-e^{-\beta_N}\left[
 I_{J+1}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{(J+1)/2}(U_p)
+I_{J+2}(\beta_N)\frac{d}{dx_p}\operatorname{tr}_{J/2}(U_p)
\right],
\tag{17}
\]

multiplied by \(X_{e,a}x_p\) and every other finite plaquette factor,
then summed over all six incident plaquettes. At the original separated
probe the last integral in (15) vanishes for the local test supported on
slice \(t\), by its actual support. This does not delete it for other
source insertions, especially mass-inserted sources. The force term in
(15) remains even at the separated probe.

Thus the finite character readouts cannot be assigned the uncorrected
identity \(\widehat s_i^{\mathrm{char},J}+
\widehat b_i^{\mathrm{char},J}+m\widehat c_i^{\mathrm{char},J}=0\).
Using such an assignment to orient a numerator endpoint would omit an
actual signed contraction. All these statements hold after complete
Berezin extraction on singular retained charts; no Pfaffian is divided
out.

The original normalized targets still have the exact mass contacts

\[
\partial_m\frac P{\widehat c_2^2}
=\frac{\partial_mP}{\widehat c_2^2}
-\frac{2P\,\partial_m\widehat c_2}{\widehat c_2^3},\qquad
\partial_m\frac{\widehat\delta}{\widehat c_2^2}
=\frac{\partial_m\widehat\delta}{\widehat c_2^2}
-\frac{2\widehat\delta\,\partial_m\widehat c_2}{\widehat c_2^3}.
\tag{18}
\]

## 6. Exact scope and remaining data

The adjacent verifier checks two exact algebraic method groups: the
common-zero inverse and the complete scalar-square identity behind (11),
including the finite Ward residual signs; and the full two-by-two
origin criterion with singular cases and signed mixed terms. Its rational
fixtures are negative controls, not Wilson gauge configurations or
values of (6)--(8). Input hashes are checked separately and add no
scientific group. This is an author replay, not independent review.

The missing physical calculations are the actual signed finite centers
(6), the nine complete weighted integrals (8), and sufficient mass
enclosures on the possible numerator-zero set. Numerator endpoints still
need the same-mass six original readouts, or a separately certified
original numerator center and its error. A finite mass grid alone does
not control the intervening set. The normalized full Gram retains the
original current divisor and requires its own certified normalization.

The earlier correlated ratio criterion remains available without any
uniqueness or exact-root requirement. Its conclusion must still be an
actual sequence satisfying

\[
|m_N|\le1/2592,\qquad \widehat\delta_N(m_N)\ne0,\qquad
N\left|P_N(m_N)/\widehat\delta_N(m_N)\right|\longrightarrow0
\quad\text{at }\beta_N=4\log N.
\tag{19}
\]

No such sequence or successful physical test (10) is obtained here.
The reviewed score remains 40.44. Ward, the original criteria and the
ledger are unchanged.
