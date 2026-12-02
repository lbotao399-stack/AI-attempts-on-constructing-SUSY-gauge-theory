# Distinct internal review of the complete transverse heavy-source comparison

2 December 2026. Task `cliff40-16`, Issue 150, PR292, original Wilson–Majorana
B08.3.3. Human operator: 李博滔 / Li Botao. Distinct mathematical derivation,
native finite verifier and source/acceptance audit: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/null_reader_review`. The primary author is
`/root/null_reader_algebra`; the companion author is
`/root/transverse_physical_bound`. This is a separately attributed internal
AI review, not an external human review or a Lean certificate.

## 1. Disposition and frozen review targets

**Accepted within the stated scope.** The packet proves a stronger exact
comparison for the complete original numerator after subtracting its exact
null reader. It retains the original signed normalization, every original
source and spinor output, both thermal arcs and both independent histories.
The companion gives actual positive forms at the original outer cut and
sharpens the exact electric scalar coefficient. Neither document proves
the outstanding original internal-source comparison at every required
cutoff. No scoring change is justified.

The reviewed files and their exact SHA-256 values are recorded in
[the independent audit](transverse_null_review_audit.json). The principal
proofs are [the complete transverse calculation](transverse_heavy_residual.md)
and [the original-cut calculation](same_cut_transverse_curvature.md).
Their final proof hashes are respectively
`5ab2915bc595e475221d755be5502d6fc62f91b502e0e23a1b90be9fa0d8ee6d`
and `546e5d42c89642e289069f873f5bdeb49fb31ff78ce5d1df995e9d9b506bdc70`.

The exact null direction, the positive-weight subtraction and its
ordinary-metric alternative are inherited from PR268 at
`c851d09810471aafb3c927d4d61b08db0e80c834`,
`rg/WARD_READER_NULL_DIRECTION.md`, Git blob
`17dc17b479facf26e28e3b1bc06e6a527b029f55`. These claims are correctly
attributed and are not represented as new. The reviewed additions are
the compensated electric determinant, the stronger derivative lower
bound, the semidefinite extension, the one-sided coefficient comparison,
the exact response of the physical denominator, and the companion's
actual outer-cut variance and scalar bounds.

## 2. Algebra and positivity audit

All notation in this review is the original notation of the two proofs.
The reader weight is `G_+ I+(partial_0^c c_1) gamma_0`. Its exact null
pairing is a complex zero, not only a zero real part:

\[
\langle\partial_0^c\chi,
 [G_+I+(\partial_0^cc_1)\gamma_0]\gamma_0\chi\rangle_t
=G_+\partial_0^cc_1-(\partial_0^cc_1)G_+=0.
\]

The optimal scalar coefficient therefore uses the full complex inner
product. Replacing it by its real part fails on the nonreal exact fixtures.
The scalar coefficient depends on the integrated readings and is common
to every gauge history. A field-dependent multiple of the null source
is not discarded.

The full original four-reader floor implies
`G+H >= exp(-2640 N^4) beta^(-80 N^4) I_2` and the same bound for
`G-H`. Their nonnegative weighted combination gives

\[
G_+G+(\partial_0^cc_1)H
\succeq G_+e^{-2640N^4}\beta^{-80N^4}I_2.
\]

The lower constant is `G_+`, not merely `G_+-|partial_0^c c_1|`.
Consequently `W>0` and the electric transverse squared norm is strictly
positive, even when the reader weight is semidefinite, provided `G_+>0`.
The proof correctly excludes the zero-weight case.

The electric Gram determinant in equation (12) includes the full complex
off-diagonal pairing. Expansion of the complete heavy norm gives exactly
equation (14), with the positive coefficient `9/4` on that determinant
and `+3P/Z_N^2` on the numerator. Thus the compensated comparison is
strictly stronger than requiring the transverse heavy norm alone to be
smaller than the derivative norm.

The sharper derivative estimate in equation (19) follows from

\[
W^2-[G_+c_1+(\partial_0^cc_1)c_2]^2
=[G_+^2-(\partial_0^cc_1)^2](c_2^2-c_1^2).
\]

Subtracting the exact null component from the current before applying
Cauchy–Schwarz gives

\[
\left\|[G_+I+(\partial_0^cc_1)\gamma_0]^{1/2}
              \partial_0^c\chi\right\|_t^2
\ge\frac{[G_+^2-(\partial_0^cc_1)^2]W}{c_2^2-c_1^2}.
\]

The positive original four-reader floor makes `c_2^2-c_1^2>0`.
At the semidefinite boundary the right side is zero and positivity
applies directly; the proof does not divide by a vanishing slope gap.
The neighboring-time representation of the derivative norm retains both
centered shifts and their original normalization.

The one-sided comparison (28)–(31) is also correct. An exactly identified
real coefficient `k` on `gamma_0(chi^E-chi^B)` contributes the signed
coefficient `2k-3/2` after subtraction. The condition `k<3/4` and the
displayed transverse remainder estimate yield a strict negative margin.
There is no absolute-smallness requirement on negative `k`. The actual
decomposition and physical remainder estimate remain hypotheses.

For a real scalar `k`, the formal change
`chi^E -> chi^E+k chi`, `chi^B -> chi^B-k chi` leaves the numerator
unchanged but changes the original denominator by exactly `kW` after
division by `Z_N^2`. Equation (32) is correct. The physical electric
current, mass condition and denominator must therefore remain fixed;
the algebraic subtraction is an estimate of the original numerator.

## 3. Original-cut and source-placement audit

The companion's normalized positive state is the literal propagated
original current column, with the original weight and `N^3 Z_N W`.
Its positive square root is a constant-coefficient combination of the
four original readers. The inherited four-reader plaquette theorem
therefore applies without replacing the original denominator.

For a deficit in `[0,2]`, completing the constant square gives its full
variance, bounded by its mean times two minus that mean. The mean-upper-
bound substitution `epsilon(2-epsilon)` is valid only for
`0<=epsilon<=1`; for larger upper bounds the valid cap is one.
The final statement includes this essential distinction.

The complete fundamental auxiliary identity has squared norm `2W`.
Unitary multiplication by the original SU(2) plaquette preserves that
norm. Its overlap with the null column is the real normalized mean of
half the fundamental trace. Therefore the exact transverse square is
one minus that mean squared, with the auxiliary factor two retained.
The proof uses maps from the full physical domain into the full
kinematic auxiliary space and inserts no Gauss projection after the
unitary multiplier.

The original clover definition is verified directly in
`current_and_ward.md`, equation (4), at
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, Git blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5`. All four leaves have
coefficient `1/8`, and each SU(2) anti-Hermitian difference is traceless.
The complete auxiliary clover column is thus already transverse.
Cauchy–Schwarz gives the first factor `4/64`, and the exact leaf square
gives the remaining factor four, producing `1/4` times the sum of four
leaf bounds. The full spatial difference costs four times the clover
bound; the centered difference costs one; the complete sum over three
spatial Clifford planes costs at most nine, or thirty-six for the full
forward difference. No leaf or cross term is
deleted. These are outer-cut source estimates, and do not identify an
internally shifted gluino mark with the already propagated current.

Equations (8d)–(8e) correctly apply the same full-column estimate directly
to the electric transverse source, whose exact squared norm is
`det[G_+G+(partial_0^c c_1)H]/W`. The auxiliary factor two remains; no
ratio to the total-current square is inserted. Tracelessness also kills
the mixed auxiliary overlap with the original null column. This uses
the complete auxiliary trace. The actual heavy source instead contracts
adjoint curvature with its gluino before the coherent source map. The
final proof correctly requires a complete ordered factorization and a
Ward-norm contraction bound, or a direct complete-source inequality,
before using the auxiliary estimate for that physical contraction.

The scalar coefficient is checked against the original ordered source,
not inferred from the sign of its displayed leading minus. The exact
complete term is

\[
\left[1-\frac{I_2(\beta)}{I_1(\beta)}-\frac1\beta\right]T_{\chi^E},
\qquad
0<1-\frac{I_2(\beta)}{I_1(\beta)}-\frac1\beta<\frac1{2\beta}
\quad(\beta\ge2).
\]

Its proof correctly combines the strictly positive variance derivative,
the exact Riccati equation and the lower barrier's positive contact
derivative `3/(4 beta^2)`. The squared coefficient improves by a factor
four. The source is `chi^E`, not `gamma_0 chi^E`; the complete four-reader
Schur complement remains in the bound. No favorable negative mass shift
is inferred from this positive coefficient.

The complete Gaussian-slice diagnostic preserves each occupation pattern.
Each elementary row flips one occupation; both differentiated-source
terms flip three. Their mixed two-arc traces vanish for every arc length,
so null subtraction within the elementary plane changes nothing. The
numerical lower bound in equation (15) is explicitly restricted to the
donor's full unweighted sum. Arbitrary constant output weights preserve
the mixed zeros but do not automatically preserve that same numerical
constant. This clarification was requested in review and incorporated.

## 4. Independent finite calculation and remaining comparison

The independent verifier
[verify_transverse_null_independently.py](verify_transverse_null_independently.py)
was written separately and imports no author verifier. Its final
[receipt](transverse_null_independent_receipt.json) records **1,319 exact
assertions**, **24 complete four-state fixtures**, **12 nonreal phase
fixtures**, and **6,144 independent ordered history pairs**. All four
spinor outputs, the full ordinary partition, both coherent orientations
and both arcs are retained. Fifty-two cases give nonvacuous checks of
the one-sided criterion. The imaginary optimal null coefficient is
nonzero in all twelve nonreal cases. The affine physical-denominator
response is tested independently.

The real two-pair fixture gives a useful boundary check. Keep the donor's
full transfer and coherent spinor quartet; use electric forward amplitude
`2/N`, first magnetic amplitude `-2N/(N+beta)` times that amplitude, and
the complete second magnetic pair. For `beta!=N`, direct full traces give
the transverse heavy source as exactly
`2N/(N-beta)` times the centered current derivative. On the prescribed
ray `beta=4 log N`, positivity of its original reader weight follows from

\[
\left[\frac{2(N-4\log N)}{N(N+4\log N)}\right]^2
>\frac{100}{169N^2}>2^{-N/3}.
\]

Here `log36<4`, monotonicity of `log N/N`, the exact base inequality
`100*4096>169*1296`, and `2N^2>(N+3)^2` prove every admitted period.
The squared projected derivative-relative ratio is strictly larger than
four. Its ordinary two-source residual norm is `6/(N+beta)` and tends
to zero; its full four-reader residual norm is
`6*2^(N/6)/(N+beta)` and, under the same positivity condition, is larger
than `3N/(N-beta)>3`. This diagnostic does not assert smallness of the
complete four-reader residual. The original `W` is positive on this ray;
no such claim is made at the excluded crossing `beta=N`.

The primary author's pure-null and determinant-compensated fixtures show
strict success beyond the earlier tests. The diagnostic above shows why
the missing physical upper comparison still has to be proved. All these
fixtures are declared finite transfer models, not Wilson counterexamples
or evaluations of the original interacting gauge law.

The primary author replay was rerun independently and passed **5,634
assertions**, with **40 complete fixtures**, **10,240 independent history
pairs**, **22 nonreal null coefficients**, **4 semidefinite weights**,
**12 failures of the older whole-residual test recovered**, and **8
determinant-compensation gains**. Every mathematical receipt field matched.
A later source-scope wording change altered only its proof hash, which
was separately checked against the final document.

The final companion replay was also rerun independently: **335 exact
assertions passed**, and its receipt is byte-identical to the frozen
author receipt. It includes all eight imported source byte/hash/blob
checks, the four-leaf clover and complete auxiliary factors, eight
strict rational Bessel enclosures, and 36 complete sixteen-state mixed
two-arc traces. Together the three distinct final implementations give
`5634+335+1319=7288` exact assertions.

The counts refer to the three distinct final replays. Developmental runs
and repeated executions are not added to them. No full interacting gauge
integral, gauge-mode truncation or new Lean verification was performed.

## 5. Concurrent source-placement boundary

Before freezing this review, the live PR292 branch advanced to
`adc7d29c6d646b400995891e069f0dcb967f2a25`. Three concurrent documents
were independently fetched at that commit and matched to the local
bytes. Their metadata is recorded separately in the audit. This was
a bounded source-placement and acceptance audit, not a second validation
of every internal proof or replay in those larger packets.

The complete-density transfer identity gives an exact ordered one-step
relation and an actual two-arc bound of the full density-force column by
the complete electric column plus twice the complete spatial column at
`m=-1/2`. Its transfer-entry multipliers commute with the original reader
weight. Sections5–7 still retain the spatial Wilson/pairing expression,
the complete magnetic residual and the unproved physical slope condition.
Commutation with the reader weight does not imply preservation of the
one-dimensional exact null span. A multiplier applied to the removed
null component can acquire a nonzero transverse part. The full-electric
bound cannot therefore be replaced automatically by the electric
transverse norm in the new one-sided criterion.

The complete electric outer-cut coercivity theorem includes the variable
metric and the complete cubic connection sum in a genuine lower bound.
Its charge-contact comparison is at that same outer cut. Sections8–9
explicitly leave the relation to the marked two-arc electric source and
the required signed reader estimate unproved. This improves the physical
supplier without completing the missing placement identity.

The temporal source transport packet preserves an already established
complete residual bound under inward transport. Its derivative estimate
is at a shifted clock. For the actual reader weight, reflection reverses
the sign of the `gamma_0` coefficient, so the inward weighted statement
uses both reflected weights. The initial small bound, the original Ward
clock and the required reader orientation remain separate obligations.

These concurrent gains are compatible with the present packet. They do
not close B08.3.3 or supply the remaining full transverse upper estimate.

The separately authored [source-placement cross-review](cross_review_source_placement.md)
was also checked. Its exact leakage identity, triangle bound and weighted
variance are correct. Its literal null-line preservation criterion is
stated for a strictly positive definite reader weight; at the
semidefinite boundary it is correctly qualified modulo the weight's
kernel. Its determinant-relative outer-cut coercivity retains independent
sums over both the inserted electric-middle output and the original
source output. These two qualifications were requested in this review
and incorporated before freezing.

## 6. Immutable sources and unchanged acceptance

Every scientific source in both final manifests was independently fetched
at its exact immutable commit and matched byte-for-byte to the source
cache. The review recomputed the Git blob, SHA-256 and byte count. The
union contains **9 unique files**. The audit records
each verified role and value. The primary November declarations were read
at their exact source lines: `SourceRead.TaperHol.test`, lines 99–105,
and `Calibration.Transported`, lines 167–171. They impose actual marked
and unmarked density discipline; no QCD flavor or Majorana sign theorem
is imported.

The reviewed acceptance source is map **1.5.0** at
`62730ff0206b84aa915a358827b7b88c0dc86755`, ledger blob
`054ebaff99a26dfeb422657887209afeaa043915`, assessment blob
`e253fdda1645619f74d8a6841bd0f99ff0d7bf1a`. Both complete files were
independently fetched and their blob hashes recomputed. The reviewed
headline score is exactly

\[
\frac{1012}{25}=40.48.
\]

B08.3.3 remains open. Its `1/25` credit requires the actual complete
negative physical numerator on the one common declared family at every
required cutoff, or a complete equivalent original B08.3 construction.
An unproved relative-current premise, an auxiliary sign, or a fixed-cutoff
weak-coupling neighborhood does not qualify. The present slope condition
and full differentiated-density, cubic and internal transported-curvature
upper comparison remain unproved at the prescribed endpoint.

B08.3.6 already carries its `1/50` credit for the complete normalization
and local positive-form supplier. The new quotient and sharper constants
do not create a second award. The historical map1.0.0 score40 on main is
not used as a new baseline. No ledger, acceptance, route or status flag is
changed by this review.

The coordinator owns live head, instructions, issue ownership and remote
publication checks. This review freezes only the displayed scientific,
source-integrity and acceptance-scope conclusions.

[ledger]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/62730ff0206b84aa915a358827b7b88c0dc86755/n1/milestones/ledger.json
[assessment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/62730ff0206b84aa915a358827b7b88c0dc86755/n1/milestones/assessment.json
