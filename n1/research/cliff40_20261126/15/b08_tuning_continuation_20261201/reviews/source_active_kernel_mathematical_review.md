# Distinct review of the original source-active negative-cap kernel

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_new`.
Scientific author: ChatGPT, GPT-6 Astra Pro, `/root`.
Issue149, task `cliff40-15`, original Wilson–Majorana route.
Research input: `921a1441fc3c99e454e96e083ce8881ceb7313ac`, tree
`2b749e06ab4440e226a0f13a24f02ef1b66cdcc1`.
This is distinct internal AI mathematical review, not external human
refereeing or proof-assistant verification.

**Accepted at the stated bounded scope.** The original negative-cap
configuration has four exhibited zero modes seen injectively by the
complete magnetic source. The final extension supplies this behavior
at every strictly negative mass in the original cap. At period 39
these are the whole kernel; the two-gluino cofactors vanish and four
original source insertions saturate it. At each fixed such mass the
source/inverse norm has infinite Haar essential supremum. It supplies
no sign or divergence of an integrated physical readout and no actual
critical or controlled-residual sequence.

\[
\frac{1012}{25}+0=\frac{1012}{25}=40.48.
\]

## 1. Original fields, seam and full source values

Reviewed the [complete proof](../source/complete_source_active_negative_kernel.md)
and [read-only checker](../source/verify_complete_source_active_kernel.py).
Every link lies in SU(2), using `15551+1=15552`. The original adjoint
color normalization is retained. The time character `(-1)^x_0` has the
original antiperiodic seam exactly when the admitted period is odd.
Together with `Ad(U_0)=diag(-1,-1,1)`, it gives the complete temporal
shift `diag(1,1,-1)` on the displayed field.

All four leaves of all six clovers are evaluated. In particular, eight
nonzero anti-Hermitian temporal leaf contributions cancel in the full
clover sums; those planes are not omitted. The remaining field is

\[
F_{12}=\frac{15551}{7776^2}T_3.
\]

The source's complete twelve-coordinate Wilson matrix acting on the
four displayed columns gives

\[
D_W(m)\lambda=\left(m+\frac1{2592}\right)\lambda.
\]

The third color equation uses the exact arithmetic

\[
m+2+\frac2{7776}-\frac{15551}{7776}
=m+\frac3{7776}=m+\frac1{2592}.
\]

The magnetic source on these columns is the invertible full four-spinor
matrix `15551*gamma_1*gamma_2/7776^2`. Its squared norm relative to the
displayed field is exactly

\[
\frac{2\,15551^2}{15553\,7776^4}>0.
\]

The original spatial source sum multiplies this by the sheet factor
`N^3`, with no spatial-character cancellation. The electric source and
`T_0` vanish after the complete clover evaluation; `S_0` has the positive
`gamma_0*gamma_1*gamma_2` ordering required by the original current
definition. All four entries of the test spinor remain arbitrary.

Thus the exact kernel cannot satisfy a finite bound of the complete
source norm by the norm of `D_W(-1/2592)` applied to every field. This
is a countercheck on an unconditional configurationwise estimate,
not a replacement of the physical field integral.

## 2. Every other period-39 character is controlled

The reference changes only the two spatial links to the identity and
keeps the actual mass `-1/2592`. Each reference color block has a real
scalar Wilson part plus `i` times the complete Clifford sine sum.
Its adjoint square is the scalar square plus the sum of all four
sine squares, times the four-spinor identity. Consequently the sine
lower bound is valid at the actual mass: no omitted mass perturbation
needs to be added to the link-perturbation cost.

The spatial phases are `2*j*pi/39`. The two charged temporal phases
are `(2*j+1)*pi/39+pi`, and the third is `(2*j+1)*pi/39`.
All original `39^4=2313441` characters are retained. Outside the one
character already used in the construction, at least one sine is
nonzero and has absolute value at least `sin(pi/39)>2/39`.
The exact zero-sine cases give only spatial phase zero and temporal
character pi, because the period is odd.

Each changed spatial hop costs at most
`sqrt(2/7776)=1/sqrt(3888)` in the full spinor/color operator norm.
Both changes therefore cost at most `1/sqrt(972)`. The strict comparison

\[
\left(\frac2{39}\right)^2=\frac4{1521}
>\frac1{972},
\qquad 4\cdot972=3888>1521,
\]

preserves invertibility at every other character. This argument does
not extrapolate a small matrix to the remaining modes; it controls
their entire explicit phase grid analytically.

The exceptional character determinant is

\[
\left(m+\frac1{7776}\right)^4
\left(m+\frac1{2592}\right)^4(m+2)^4.
\]

Its four independent displayed kernel columns and the root multiplicity
four give exact nullity four at the lower cap. Together with the
preceding comparison this gives exact nullity four for all
`12*39^4=27761292` original coordinates. A matrix of that size was
not materialized; the full-period statement is the analytic proof.

## 3. Complete Pfaffian coefficients and exterior saturation

The inherited Clifford convention gives `C=gamma_0*gamma_2`, with
Pfaffian `-1`, and the full twelve-coordinate charge Pfaffian is also
`-1`. The monic normalized Pfaffian is therefore

\[
\left(m+\frac1{7776}\right)^2
\left(m+\frac1{2592}\right)^2(m+2)^2.
\]

The direct complementary-Pfaffian calculation checks all 66 ordered
two-variable minors before mass specialization. Every such coefficient
vanishes at the lower cap, consistent with four unsaturated kernel
coordinates. The complete two-source magnetic coefficient vanishes to
first order, while the partition vanishes to second order. This
distinguishes the raw inverse pole from the actual polynomial source
cofactor.

For the complete exterior product of the four original magnetic spinor
outputs, the complementary eight-coordinate Pfaffian gives

\[
-\left(\frac{15551}{7776^2}\right)^4
 \left(m+\frac1{7776}\right)^4.
\]

The sign uses the original normalized Berezin orientation and the stated
order of all four outputs. At the original cap it equals

\[
-\frac{16\,15551^4}{7776^{12}}
=-\frac{58483490572627201}
 {3054604873793078593082672017110912741603803136}\ne0.
\]

This is an exact character coefficient, not a numerical evaluation of
the interacting gauge integral. Its extension to nonvanishing of the
four corresponding local insertions in the full period-39 Grassmann
integral is justified: their restrictions to the full four-dimensional
kernel are invertible, and the complete complementary character space
has a nonsingular action. Non-real conjugate characters are retained
together in that complementary Berezin factor. All four kernel
coordinates must come from the four sources, and every remaining
coordinate comes from the full action. No complementary source or
fermion variable is discarded.

The full background four-source coefficient is nonzero. Its Haar
integral, sign after gauge integration, and size relative to the
original physical current remain uncomputed. Neither the pointwise
kernel nor its inverse pole gives an integrated divergence claim.

## 4. Entire negative-cap extension and the essential-supremum conclusion

The final proof's section 5 keeps the same odd-period seam and supplies
the explicit constant links for every `-1/2592<=m<0`. Its full field
equations and clover sums are checked as exact polynomial identities
in the fundamental cosine and sine, with their unit-circle relation
retained. In the source's mass variable they give

\[
F_{12}=-\frac{m(m+6)}9T_3,\qquad
D_W(m)\lambda=0,\qquad
\|\lambda(x)\|^2=(2-m/3)\|u\|^2,
\]

\[
\frac{\|\chi(x)\|^2}{\|\lambda(x)\|^2}
=-\frac{2m^3(m+6)^2}{81(6-m)}>0.
\]

The remaining five clovers vanish after their complete four-leaf
calculation. The three distinct exceptional-character eigenvalues
are `0, 2m/3, m+2`, each with multiplicity four. The same full-period
gap comparison remains valid at period 39 because the two-link
perturbation is at most its lower-cap value `1/sqrt(972)`. The full
kernel is therefore exactly four-dimensional at every strictly
negative cap mass. The complete four-source coefficient at its
moving background is

\[
-\left(\frac{m(m+6)}9\right)^4\left(\frac{2m}{3}\right)^4
\ne0.
\]

The essential-supremum statement correctly holds the bare mass fixed
while varying the link-family parameter toward that value. The
displayed eigenvalue is exactly the difference between those two
parameters. The other exceptional eigenvalues tend to `2m/3` and
`m+2`, both nonzero, and the complementary character gap stays open.
Thus an actual sequence of invertible full-lattice backgrounds gives
an unbounded source/inverse norm. The source limit is nonzero on the
displayed four-spinor columns.

On each invertible chart the complete operator and source/inverse norm
depend continuously on every original link. Every finite lower
threshold therefore holds on a nonempty open set in the entire
original compact link space. Product Haar gives positive measure to
that set. The Wilson weight is strictly positive there, and the
absolute Pfaffian is continuous and nonzero there, so their inclusion
does not remove the essential-supremum conclusion.

No statement about an integrated inverse moment or signed source
cofactor follows from essential unboundedness. At mass zero the
source coefficient vanishes and the character eigenvalues coalesce;
that endpoint is explicitly excluded from this extension. Four kernel
vectors are exhibited at every odd admitted period; exact full nullity
and the essential-supremum conclusion are asserted at period 39 only.

## 5. Independent replay, provenance and acceptance boundary

The final reviewer command was

```sh
python -I -B n1/research/cliff40_20261126/15/b08_tuning_continuation_20261201/source/verify_complete_source_active_kernel.py --check-receipt n1/research/cliff40_20261126/15/b08_tuning_continuation_20261201/source/verification_receipt.json
```

It exited successfully with

```text
PASS: two exact groups; receipt matches; physical tuning remains unproved.
```

There are exactly two primary scientific groups. The first checks
the original link and Clifford algebra, all 24 clover leaves,
five complete source rows, four kernel columns, odd-period seam, and
the exact whole-negative-cap extension.
The second checks the full character determinant/Pfaffian, every
two-variable cofactor, the four-source coefficient, and exact phase-grid
and gap arithmetic. Local source hashing and this reviewer replay are
not additional primary scientific groups. No Lean verification ran.

All four registry sources independently match GitHub at the immutable
input commit. They retain their original scopes: the preceding source-
annihilated kernel, complete inside-clover identity, complete negative-
mass operator/sewing result, and original current/Ward definition.
The new example does not contradict the earlier example or its explicit
nonclassification statement. It changes no earlier accepted theorem.

The reviewer requested the explicit fixed-mass reference and the paired
complementary-character clarification; both are present in the frozen
proof. These are disclosed review contributions, not authorship of
the configuration or its scientific argument.

| Frozen artifact | Bytes | SHA-256 |
|---|---:|---|
| source/complete_source_active_negative_kernel.md | 15744 | 65a4e3f4157f97f944c6e4d3dc20dd6f8a9da7de3c54b038de126f848784f58f |
| source/verify_complete_source_active_kernel.py | 17331 | 3544515aa12062c4dd96c2b278554b252fb190d239b00780256330ed6987113a |
| source/verification_receipt.json | 3491 | 3816d2bd675ad6c0c534d575cad7342bead1caebe8f1e8a8a74c39012ea034ca |
| source/source_registry.json | 1425 | 5674e2a831053a4d61d682e174ec8728b3cf2a4e4a8677e9e24d22e81b1f0385 |

The companion receipt binds these four artifacts and this review.
B08.3.3 and B08.3.5 remain open. No criterion, weight, original
normalization, independent gauge history, cutoff or source family has
changed; this component earns zero completion credit.
