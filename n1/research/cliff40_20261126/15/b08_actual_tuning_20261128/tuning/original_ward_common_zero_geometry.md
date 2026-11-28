# Common zeros of the complete original Ward numerator and determinant

27 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/current_conditioning_audit`.
Original Wilson–Majorana B08.3; Issue 149, task `cliff40-15`, PR 166.
Exact input: `df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5`.

**Bounded analytic result for separate review.** The complete original
current identities and the accepted strict physical Wronskian determine
the common-zero geometry exactly. They do not supply an actual tuned mass
or a new score increment. The input score remains `202/5 = 40.40`.

The author first proposed the pointwise common-zero consequence and its
full inverse identities. `/root/current_acceptance_audit` separately
confirmed those inverse identities and emphasized retaining approximate
small-mass witnesses near removable common zeros. This shared algebraic
check is disclosed; distinct whole-proof review is recorded separately.
`/root/current_strictness_audit` suggested the real-cap common-multiplicity
count in section 3 and its distinction from a global complex polynomial
greatest-common-divisor assertion; that contribution is also disclosed.

## 1. Original data and the strictly positive supplier

Retain the original compact gauge and Majorana integral, all four spinor
outputs and clover leaves, the spatially summed sink and original point
probe, the antiperiodic temporal sign, the cubic Ward defect, and the
original signed physical partition. Work at

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\beta=4/g^2\ge4,\qquad |m|\le1/2592.
\tag{1}
\]

The six readouts, their complete unnormalized versions, and the original
mass and mixing are those of [the original condition][original]:

\[
\widehat c_i=Z_Nc_i,\qquad
\widehat s_i=Z_Ns_i,\qquad
\widehat\tau_i=Z_N\tau_i,
\]

\[
P=\widehat s_2\widehat\tau_1-
  \widehat s_1\widehat\tau_2,\qquad
\widehat\delta=\widehat c_1\widehat\tau_2-
  \widehat c_2\widehat\tau_1=Z_N^2\delta,
\tag{2}
\]

\[
\mathfrak m=\frac{P}{\widehat\delta},\qquad
A=\frac{\widehat s_1\widehat c_2-
             \widehat s_2\widehat c_1}{\widehat\delta}
\quad(\widehat\delta\ne0).
\tag{3}
\]

Each product in (2)–(3) is a product of separately integrated original
amplitudes. No same-history product replaces the two independent gauge
and fermion histories. The centered difference acts on the original
separation, and the physical partition is independent of that separation.

The original Clifford/current identities, with all their fields retained,
are

\[
s_1=\partial_0^cc_2-2\tau_1,\qquad
s_2=\partial_0^cc_1-2\tau_2.
\tag{4}
\]

Their unnormalized versions follow by multiplying by the same `Z_N`.
The complete Ward identity also gives `s_i=-b_i-mc_i`, so using (4) does
not omit its original cubic defect. The accepted [strictness theorem][strict]
and physical transfer normalization give, throughout (1),

\[
Z_N>0,\qquad
c_1\partial_0^cc_1-c_2\partial_0^cc_2>0.
\tag{5}
\]

These are imported actual-model theorems. Their proofs are not repeated
or counted as new here. All original coefficients are real analytic in
the real mass on a neighborhood of the closed cap. This follows from
their finite Pfaffian polynomial numerators and the nonvanishing `Z_N`.

## 2. Exact forward and inverse identities

Substituting both equations (4) into (2), including the two canceled
electric products, gives

\[
\frac P{Z_N^2}
=(\partial_0^cc_1)\tau_1-(\partial_0^cc_2)\tau_2,
\qquad
\delta=-c_2\tau_1+c_1\tau_2.
\tag{6}
\]

Multiplying these complete scalar readouts yields the exact inverse:

\[
\boxed{
\begin{aligned}
(c_1\partial_0^cc_1-c_2\partial_0^cc_2)\tau_1
 &=c_1\frac P{Z_N^2}+(\partial_0^cc_2)\delta,\\
(c_1\partial_0^cc_1-c_2\partial_0^cc_2)\tau_2
 &=c_2\frac P{Z_N^2}+(\partial_0^cc_1)\delta.
\end{aligned}}
\tag{7}
\]

For example, the right side of the first equation is

\[
c_1(\partial_0^cc_1)\tau_1
-c_1(\partial_0^cc_2)\tau_2
-(\partial_0^cc_2)c_2\tau_1
+(\partial_0^cc_2)c_1\tau_2,
\]

whose second and fourth terms cancel exactly. The second equation is
verified in the same complete multiplication; no spinor identity or
source term is suppressed by this two-readout algebra.

The corresponding identities before division by the physical partition
are

\[
P=(\partial_0^c\widehat c_1)\widehat\tau_1
 -(\partial_0^c\widehat c_2)\widehat\tau_2,
\tag{8}
\]

\[
\boxed{
\begin{aligned}
(\widehat c_1\partial_0^c\widehat c_1-
 \widehat c_2\partial_0^c\widehat c_2)\widehat\tau_1
 &=\widehat c_1P+(\partial_0^c\widehat c_2)\widehat\delta,\\
(\widehat c_1\partial_0^c\widehat c_1-
 \widehat c_2\partial_0^c\widehat c_2)\widehat\tau_2
 &=\widehat c_2P+(\partial_0^c\widehat c_1)\widehat\delta.
\end{aligned}}
\tag{9}
\]

Their common factor is exactly

\[
\widehat c_1\partial_0^c\widehat c_1-
\widehat c_2\partial_0^c\widehat c_2
=Z_N^2(c_1\partial_0^cc_1-c_2\partial_0^cc_2)>0.
\tag{10}
\]

Every original normalization power is therefore accounted for. The
forward relation (6) is an analytic two-by-two transformation whose
determinant is precisely the positive quantity in (5); equations (7)
give its analytic inverse on the entire cap.

## 3. Common zeros and their complete multiplicities

By the analytic ideal generated by two functions we mean all sums of
those functions multiplied by real-analytic coefficient functions on
the mass neighborhood under discussion. Equations (6) and (7), with
the reciprocal of the positive factor (5), prove that the ideals
generated by `P/Z_N^2, delta` and by `tau_1, tau_2` are identical.
Equivalently, the ideals generated by `P, widehat delta` and by
`widehat tau_1, widehat tau_2` are identical: multiplication by the
nonzero analytic function `Z_N` does not change either ideal.

In particular, at every mass of (1),

\[
\boxed{
P=\widehat\delta=0
\quad\Longleftrightarrow\quad
\widehat\tau_1=\widehat\tau_2=0
\quad\Longleftrightarrow\quad
\tau_1=\tau_2=0.}
\tag{11}
\]

For the multiplicity statement, the vanishing order at a fixed mass
is the smallest order of a nonzero mass derivative there; the order
is zero when the function is nonzero. An identically zero function
has infinite order. At any fixed mass in the cap the exact equality is

\[
\boxed{
\min\{\text{vanishing order of }P,
       \text{vanishing order of }\widehat\delta\}
=\min\{\text{vanishing order of }\widehat\tau_1,
       \text{vanishing order of }\widehat\tau_2\}.}
\tag{12}
\]

The same equality holds for the normalized pairs. To prove (12),
factor the least common power of the mass displacement from the
two-current vector. Its first nonzero coefficient vector is multiplied
by the value of the invertible matrix in (6) at that mass. The resulting
vector cannot vanish. Alternatively, (6) and its analytic inverse each
give one of the two opposite inequalities between the minimum orders.
This reasoning also applies at a cap endpoint using its analytic
neighborhood. At fixed admitted coupling the [calibration theorem][calibration]
proves that `P` and `widehat delta` are nonzero polynomials, so they
have only finitely many zeros and their orders are finite.

The same calibration gives the exact degree `6N^4-N/3` of each original
`widehat tau_i`, with nonzero leading coefficients `E(t-1)` and
`-E(t-1)`. Summing (12) over the common real zeros in the signed cap
therefore proves

\[
\boxed{
\sum_{\substack{\text{common real zeros of }P,\widehat\delta\\
                 |m|\le1/2592}}
\min\{\text{vanishing order of }P,
       \text{vanishing order of }\widehat\delta\}
\le6N^4-N/3.}
\tag{12a}
\]

At `N=36` the right side is exactly `10077684`. This is an upper
bound, not an existence statement. The ideal identity is asserted
where the physical Wronskian is nonzero, in particular on a real
neighborhood of this cap. It does not identify global polynomial
greatest common divisors at arbitrary complex masses where that
Wronskian can vanish.

An immediate exact critical-point test follows. At a zero of `P`,

\[
\boxed{
\widehat\delta\ne0
\quad\Longleftrightarrow\quad
(\tau_1,\tau_2)\ne(0,0).}
\tag{13}
\]

Thus every numerator zero with a nonvanishing complete mixed electric
response is automatically an admissible original Ward mass zero.
The theorem does not assert that such a numerator zero occurs.

## 4. Every determinant zero is a genuine mixing pole

Using both original equations (4) gives the full numerator identity

\[
\widehat s_1\widehat c_2-
\widehat s_2\widehat c_1
=2\widehat\delta-
 (\widehat c_1\partial_0^c\widehat c_1-
  \widehat c_2\partial_0^c\widehat c_2).
\tag{14}
\]

Consequently the original mixing is exactly

\[
\boxed{
A=2-
\frac{\widehat c_1\partial_0^c\widehat c_1-
      \widehat c_2\partial_0^c\widehat c_2}
     {\widehat\delta}
=2-\frac{c_1\partial_0^cc_1-c_2\partial_0^cc_2}{\delta}.}
\tag{15}
\]

At every determinant zero in the cap the numerator subtracted in (15)
is strictly positive by (10). Hence `A` has a genuine pole of exactly
the determinant's vanishing order. That pole never cancels with its
numerator, including at common zeros of `P` and `widehat delta`.

The mass quotient has a different exact classification. At a common
zero, subtract the determinant's vanishing order from the numerator's:

| Difference of vanishing orders | Original mass quotient near the common zero |
|---|---|
| Positive | A removable zero of that order |
| Zero | A removable, nonzero value equal to the ratio of the first nonzero Taylor coefficients |
| Negative | A genuine pole whose order is the negative of that difference |

This is obtained by dividing the two complete Taylor series. In every
case the common-zero mass itself is excluded by the original definition
(3). In the first case, however, nearby masses with nonzero determinant
can make `N` times the absolute original mass arbitrarily small at that
fixed cutoff. The nonzero determinant polynomial has isolated zeros,
and its canceled mass quotient tends to zero there. The nearby original
mixing is finite at every such mass, although it diverges toward the
excluded point. No bounded-mixing condition is added to discard these
legitimate approximate search witnesses. This local alternative does
not prove the existence of a common zero or of such witnesses at every
required cutoff.

## 5. Quantitative inverse bounds from the accepted certificate

On the independent rectangle

\[
|m|\le1/2592,\qquad 4\le\beta\le4N,
\tag{16}
\]

the accepted [constructive theorem][conditioning] returns the rational
numbers `wronskian_lower > 0` and `current_bound >= 1`. The latter
bounds each original `c_i, s_i, tau_i`, while (4) gives

\[
|\partial_0^cc_1|,|\partial_0^cc_2|
\le3\mathtt{current\_bound}.
\tag{17}
\]

The exact forward expressions (6) and inverse expressions (7) yield

\[
\left|\frac P{Z_N^2}\right|
\le6\mathtt{current\_bound}\max_{i=1,2}|\tau_i|,
\qquad
|\delta|\le2\mathtt{current\_bound}\max_{i=1,2}|\tau_i|,
\tag{18}
\]

\[
\max_{i=1,2}|\tau_i|
\le\frac{\mathtt{current\_bound}}{\mathtt{wronskian\_lower}}
\left(\frac{|P|}{Z_N^2}+3|\delta|\right).
\tag{19}
\]

In particular,

\[
\boxed{
\frac{\mathtt{wronskian\_lower}}
     {4\mathtt{current\_bound}}\max_{i=1,2}|\tau_i|
\le
\max\left\{\frac{|P|}{Z_N^2},|\delta|\right\}
\le6\mathtt{current\_bound}\max_{i=1,2}|\tau_i|.}
\tag{20}
\]

These are original-normalized full-current bounds, including at all
common-zero points. The algorithmically supplied constants retain
their complete cutoff dependence. They do not give a lower bound on
the mixed electric response itself or force an actual tuned mass.

## 6. Finite verification and remaining physical problem

The adjacent `verify_original_ward_common_zero_geometry.py` checks the
exact current identities, forward/inverse matrices, all normalization
powers, mixing numerator and quantitative constants. Auxiliary exact
polynomial fixtures check the distinct admissible-zero, removable-zero,
removable-nonzero and genuine-pole cases, including their full
multiplicities. They are algebraic negative controls, not Wilson gauge
fields or replacements for the physical source family. Their value is
to prevent a numerator/common zero from being misclassified as a
physical root or automatically discarded as an approximate witness.

The analytic theorem applies to the complete original law because of
the separately proved original identities and strict Wronskian. The
finite verifier does not certify those imported arbitrary-cutoff
statements or evaluate a physical compact integral. Actual numerator
zeros or sufficiently small physical residuals at the prescribed
running coupling remain unproved. No additional B08.3 completion or
score credit follows from this zero-geometry theorem alone.

The immutable input paths, Git blobs and SHA-256 hashes are recorded
in `source_registry.json`; the local source copies match those blobs.

[original]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/original_condition.md
[strict]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md
[conditioning]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/conditioning/constructive_complete_physical_conditioning.md
[calibration]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/full_ward_numerator_calibration.md
