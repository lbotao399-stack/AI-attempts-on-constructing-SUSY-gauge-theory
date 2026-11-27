# Complete kinetic coefficient positivity and the original signed normalization

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/normalization_research`.
Input: `2ff35ee69e7c133c65a9efdfd465145e667ff2aa`, PR166,
`lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`.
Task `cliff40-15`, Issue149; original Wilson B08/C14 continuation.
The actual Issue remains assigned to `lbotao399-stack`.

The nonnegative coefficient theorem and its proof are by the named author.
The coordinating agent `/root` independently suggested the bivariate
extension and supplied the spin-independent twelve-coordinate fixture in
section5; its entire calculation was checked by the author. Separate
review is attributed separately. These are internal AI contributions,
not external human refereeing or formal verification.

The result gives an exact positive coefficient representation of the
comparison integral and an exact criterion for its signed normalization.
It does not prove the criterion on the actual tuned domain. No new
milestone completion or score is asserted.

## 1. The same complete physical matrix and auxiliary polynomial

Use the original `D_W(m)`, `K=Re D_W(0)`, `C`, `gamma_5`, complete
compatible source row `F`, and source polynomial `P_m(U)` from the
[full kinetic comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7861bf9c3efaf31afcb26b9bf53aa888809d4e59/n1/research/cliff40_20261126/15/b08_kinetic_source_control/signed_source/full_kinetic_comparison.md).
All `12N^4` original coordinates, all gauge links and thermal signs remain.
The absolute value is the same positive square root of the square of a
Hermitian matrix. The original relations are

\[
K\ge0,\qquad
D_W(m)^\dagger=\gamma_5D_W(m)\gamma_5,\qquad
(CD_W(m))^T=-CD_W(m),
\]

\[
(F^\dagger F)^TC=CF^\dagger F,\qquad
[F^\dagger F,\gamma_5]=0,\qquad F^\dagger F\ge0.
\]

The scalar `z` below only marks the full negative kinetic correction;
`t` is the existing nonnegative complete-source probe. Neither changes
the original physical law. At every fixed compact `U` and real `m`, form
the finite polynomial

\[
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)+tF^\dagger F\right]\right)}
{\operatorname{Pf}C}.
\tag{1}
\]

For a polynomial, `[z^j t^k]` denotes its coefficient of the indicated
monomial, with coefficient zero if that monomial is absent. Every mixed
coefficient of (1) is nonnegative:

\[
\boxed{
[z^jt^k]\,
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)+tF^\dagger F\right]\right)}
{\operatorname{Pf}C}\ \ge0,
\qquad j,k\ge0.}
\tag{2}
\]

The statement includes all kernels and noncommuting source Grams.
It concerns the whole polynomial, not selected external source degrees.
Its exact evaluations at `z=-1` and `z=1` are respectively the original
real source probe and the complete kinetic majorant. In particular the
original signed vacuum Pfaffian is the value at `(z,t)=(-1,0)`.

## 2. Root location proves every coefficient, without an inverse at a kernel

The Hermitian part of the matrix in (1) is, for complex `z,t`,

\[
\frac{|K+m|+(K+m)}2
+\operatorname{Re}z\,\frac{|K+m|-(K+m)}2
+\operatorname{Re}t\,F^\dagger F.
\tag{3}
\]

Both displayed matrix functions of `K+m` are nonnegative; neither
deletes a physical field. Add `epsilon I`, with `epsilon>0`, to the
matrix in (1), and additionally add `delta z I`, with `delta>0`.
These are proof regularizations and are removed below. On the closed
right half-planes `Re z>=0`, `Re t>=0`, its Hermitian part is at least
`epsilon I`. Its kernel is therefore zero, since the real part of
the quadratic form on any nonzero vector is strictly positive.
The regularized Pfaffian has no zero on those two half-planes.

For real nonnegative `z,t`, its oriented Pfaffian is positive.
The charge relation and chirality Hermiticity make its square a real
determinant. Accretivity keeps that determinant nonzero. Continuously
remove the anti-Hermitian part and deform the positive Hermitian part
to the identity, inside the same charge-compatible cone; the orientation
is then fixed by `Pf(C)/Pf(C)=1`. Thus the regularized polynomial has
real coefficients: it is real on the whole positive real quadrant.

We use the following elementary one-variable fact. A real polynomial
that is positive on the nonnegative real axis and has all its roots
in the strict left half-plane has nonnegative coefficients. Its leading
coefficient is positive. Each real-root factor is `z+a` with `a>0`;
each conjugate pair contributes

\[
z^2-2\operatorname{Re}\lambda\,z+|\lambda|^2,
\qquad \operatorname{Re}\lambda<0.
\tag{4}
\]

Every coefficient of each factor is nonnegative, so their entire
product has that property. A positive constant polynomial satisfies
the same statement.

For every fixed complex `t` with `Re t>=0`, the regularized polynomial
in `z` has the fixed degree `6N^4`. Indeed its `z` coefficient matrix
is the strictly positive charge-compatible matrix
`(|K+m|-(K+m))/2+delta I`, so the leading Pfaffian coefficient is a
nonzero constant independent of `t`. All its roots are in the strict
left half-plane by (3). Every repeated derivative in `z`, through the
full degree, also has no zero in `Re z>=0`. To verify this last claim
directly, a nonconstant polynomial with such roots obeys

\[
\operatorname{Re}\frac{\partial_z p(z)}{p(z)}
=\sum_\lambda\operatorname{Re}\frac1{z-\lambda}>0
\qquad(\operatorname{Re}z\ge0).
\tag{5}
\]

Here `p` is only the one-variable polynomial in this proof, and roots
are counted with multiplicity. Consequently its derivative cannot
vanish in that half-plane. Repeating this argument proves the claim;
the final nonzero constant derivative has no root.

Fix a positive real `alpha` and evaluate any of these `z` derivatives
at `z=alpha`. It is a polynomial in `t` with real coefficients and
no zero for `Re t>=0`. For real `t>=0` it is strictly positive:
apply (4) to the original `z` polynomial at that real `t`, and note
its positive leading coefficient and `alpha>0`. Applying (4) now
in the variable `t` proves that every coefficient in `t` of this
evaluated derivative is nonnegative.

First let `alpha` decrease to zero and divide the `j`th derivative
by `j!`. This extracts its entire coefficient of `z^j`, whose every
`t` coefficient remains nonnegative. Then let `delta` and `epsilon`
decrease to zero. Pfaffians and their coefficients are finite
polynomials in the matrix entries; every coefficient converges.
This proves (2) without ever dividing by the original physical
background matrix or omitting saturated source coefficients.

## 3. Exact integrated normalization and its missing parity bound

At theta zero the original gauge weight is nonnegative. Compactness
and continuity of the full matrix absolute value justify integrating
every coefficient of the finite polynomial (1). For real `m>-1`
the original thermal theorem gives `Z_N(m,beta,0)>0`.
Set `t=0` in the following formulas. The original partition is exactly

\[
\begin{aligned}
Z_N(m,\beta,0)
={}&\left(\sum_{j\ {\rm even}}-\sum_{j\ {\rm odd}}\right)
\int e^{-\beta S_W/4}[z^j]\,
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)\right]\right)}
{\operatorname{Pf}C}\,dU.
\end{aligned}
\tag{6}
\]

Each separate summand is nonnegative. The original signed thermal
partition is their difference; it is not replaced by their sum.
The exact normalized kinetic vacuum cost is

\[
\boxed{\begin{aligned}
&\frac1{Z_N(m,\beta,0)}
\int e^{-\beta S_W/4}
\frac{\operatorname{Pf}\!\left(
C[D_W(m)+|K+m|-(K+m)]\right)}{\operatorname{Pf}C}\,dU
\\
&=1+\frac2{Z_N(m,\beta,0)}
\sum_{j\ {\rm odd}}\int e^{-\beta S_W/4}[z^j]\,
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)\right]\right)}
{\operatorname{Pf}C}\,dU.
\end{aligned}}
\tag{7}
\]

Equivalently (7) is the ratio of the sum of the even and odd coefficient
integrals to their difference. A cost at most four is equivalent to

\[
\begin{aligned}
&\sum_{j\ {\rm odd}}\int e^{-\beta S_W/4}[z^j]\,
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)\right]\right)}{\operatorname{Pf}C}\,dU
\\
&\quad\le\frac35
\sum_{j\ {\rm even}}\int e^{-\beta S_W/4}[z^j]\,
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)\right]\right)}{\operatorname{Pf}C}\,dU.
\end{aligned}
\tag{8}
\]

Indeed, for the two nonnegative sums, `even>odd` by (6), and
`even+odd <= 4(even-odd)` is exactly `5 odd <= 3 even`.
More generally a cutoff-uniform bound is exactly a uniform gap below
one in the odd-sum/even-sum ratio. At nonnegative mass the correction
is zero, every positive `z` degree vanishes, and (7) equals one.

These are kinetic coefficient degrees. They are neither physical
fermion parity sectors nor a deletion or restriction of gauge sectors.
The matrix absolute value depends on the full gauge field, so this
polynomial is not claimed to be a local physical action or to have
the original transfer factorization.

## 4. The complete source norm keeps the original vacuum denominator

For the full original exterior norm
`||P_m(U)||_t^2=sum_I t^{|I|}|P_{m,I}(U)|^2`, the input theorem and
(2) give the entirely positive coefficient majorant

\[
\begin{aligned}
&\frac1{Z_N(m,\beta,0)}
\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU
\\
&\quad\le\frac1{Z_N(m,\beta,0)}
\sum_{j,k\ge0}t^k\int e^{-\beta S_W/4}[z^jt^k]\,
\frac{\operatorname{Pf}\!\left(
C\left[D_W(m)+\frac{1+z}{2}
\bigl(|K+m|-(K+m)\bigr)+tF^\dagger F\right]\right)}
{\operatorname{Pf}C}\,dU.
\end{aligned}
\tag{9}
\]

All sums are the full finite sums. Coefficient extraction on the right
uses the polynomial variable `t`; the resulting coefficient is then
multiplied by its displayed nonnegative probe value. The term `k=0`
is precisely (7). Every `k>0` contribution is nonnegative and still
divided by the same original `Z_N(m,beta,0)`. An auxiliary positive
source probe cannot replace this denominator. In particular controlling
the vacuum odd/even balance is necessary for this majorant's boundedness,
but is not sufficient for all its positive source coefficients.

This result includes every original compatible source row, all contact
and saturation terms, and arbitrary prescribed finite positive external
radii via the original complete-source coefficient inequality. It does
not assert a conditional coarse-field supremum. For a complex theta
weight the integrated coefficient positivity used in (6)--(9) is absent;
no general-theta normalization conclusion is inferred. The absolute-value
matrix can fail to be differentiable at a zero of `K+m`; no unproved
mass or link derivative is taken in this argument.

## 5. A complete twelve-coordinate near-kernel counterexample

The following is a full auxiliary spinor-color matrix, not an asserted
compact Wilson gauge background. It retains four spinors and three
colors, the spin-independent Hermitian kinetic form, the exact charge
relation, and chirality Hermiticity. It does not impose the additional
nearest-neighbor identities relating actual Wilson shifts to their
Hermitian and anti-Hermitian parts.

For any `-1<m<0`, take the Hermitian kinetic matrix and the full
anti-Hermitian term to be

\[
K=I_4\otimes\operatorname{diag}(1-m,0,1-m),
\]

\[
\sqrt{-m}(1-m)\,\gamma_1\otimes
\begin{pmatrix}0&1&0\\-1&0&0\\0&0&0\end{pmatrix},
\tag{10}
\]

Use their sum plus `m I_12` as the complete matrix argument of (1)
only in this auxiliary calculation; (10) is not substituted into the
physical Wilson integral. The explicit
complete Clifford and charge matrices used in the verifier satisfy
`gamma_1^2=I_4`, `{gamma_1,gamma_5}=0`,
`C gamma_1=-gamma_1^T C`, and `C^T=-C`.

The original and absolute-value Hermitian matrices are respectively
`I_4 tensor diag(1,m,1)` and `I_4 tensor diag(1,-m,1)`. The complete
kinetic correction has trace

\[
\operatorname{Tr}\bigl(|K+m|-(K+m)\bigr)=8|m|.
\tag{11}
\]

An invertible diagonalization of the full spinor Clifford matrix
computes the entire determinant, and its positive orientation at
positive real `z` fixes the Pfaffian. The full polynomial (1), with
`F=I_12`, is exactly

\[
(1+t)^2\left[(1+t)(t-mz)-m(1-m)^2\right]^2.
\tag{12}
\]

The verifier independently calculates this Pfaffian directly. At `t=0`
the three coefficients in `z` are

\[
m^2(1-m)^4,\qquad 2m^2(1-m)^2,\qquad m^2.
\tag{13}
\]

Consequently the original signed vacuum and new majorant are

\[
m^4(2-m)^2>0,
\qquad m^2\bigl((1-m)^2+1\bigr)^2,
\tag{14}
\]

and their ratio satisfies

\[
\frac{\bigl((1-m)^2+1\bigr)^2}
     {\bigl((1-m)^2-1\bigr)^2}
\ge\frac1{m^2},
\qquad -1<m<0.
\tag{15}
\]

To check (15), write `u=|m|` only within this scalar verification.
All denominators are positive, and
`u(2+2u+u^2)-(2u+u^2)=u^2+u^3>=0`; squaring gives (15).
Thus the actual kinetic-reflection trace tends to zero while its
normalized comparison cost diverges. Even its kinetic polynomial
degree is fixed at two. Its odd-sum/even-sum ratio and exact distance
from one are

\[
\frac{2(1-m)^2}{(1-m)^4+1},
\qquad
\frac{m^2(2-m)^2}{(1-m)^4+1}.
\tag{16}
\]

The original vacuum is positive throughout this example: the excess
cost in (15) is not an actual physical sign cancellation. Therefore
the positive coefficient condition (8) is a condition for this
particular kinetic majorant, and can be stronger than boundedness of
the original absolute-vacuum ratio. Small correction trace and small
correction rank alone cannot establish (8).

## 6. Verification, failed routes, and the remaining estimate

The finite verifier checks the whole twelve-coordinate matrix,
coefficient signs and exact parity identity, then enumerates all
`4096` source subsets at one rational negative-mass fixture. Its
comparison uses the complete exterior norm and includes the exact
vacuum and top-degree coefficient. It also checks a real polynomial
with positive nonnegative-axis values and a negative coefficient,
to make explicit that positivity of values alone is insufficient;
the right-half-plane zero exclusion is essential in section2.
The executed check count and exact values are recorded in its
certificate. Finite enumeration does not prove the arbitrary-volume
claims; those follow from sections1--4 and the imported theorem.

Two investigated routes remain unsuccessful. A bounded positive
transfer alone gives no dimension-only charged-sector comparison at
negative mass, as the input signed transfer boundary proves. A small
positive kinetic correction cannot be inserted into a relative
Pfaffian derivative through an uncontrolled kernel, as (10)--(16)
show even for this exact reflection. No charged temporal routing,
spectral gap, admissibility restriction, or modified physical
normalization is silently introduced.

The next needed estimate is a bound for (7) and every required positive
source contribution in (9), on a domain that contains the actual tuned
masses with the required interacting coupling data. Neither (2), the
finite degree bound, nor the existing kinetic trace budget gives the
necessary odd/even balance. Actual physical Ward tuning and the
compatible trajectory remain separate open obligations.

The original signed normalization boundary is at
[the input commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ff35ee69e7c133c65a9efdfd465145e667ff2aa/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md).
No Lean declaration or build is supplied by this analytic packet.
