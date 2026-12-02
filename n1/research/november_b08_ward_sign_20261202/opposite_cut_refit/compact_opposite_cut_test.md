# Exact complete-source tests of opposite-cut refitting

2 December 2026. Human operator: Li Botao.
Author: OpenAI ChatGPT, GPT-6 Astra Pro, `/root`.
Task `cliff40-16`, Issue 150, Wilson–Majorana B08.3.3, existing PR292.
Input: `b598450bd1cd74a22597e4b5b17528f2383b9962`.

**Result and scope.** Opposite-cut refitting strictly improves the complete
compact ordered-limit Cauchy bound at the two explicitly checked periods,
36 and 96. The Ward pairing and its weight remain at `t=N/3`.
These are exact interval calculations of the complete compact leading
coefficient. They do not evaluate the interacting integral at `beta=4 log N`,
prove optimality among all cuts, or establish an additional all-period bound.

The full opposite-cut identity and minimizing coefficient are proved in
[the companion calculation](full_opposite_cut_refit.md). The scalar
opposite-cut construction itself is inherited from the PR268 donor cited
there. This note tests the new complete, frozen-weight coefficient, including
its cross-slope term, on the full compact source of the published
[initial-clock calculation][compact].

## 1. The unchanged calculation and the quantity compared

The currents, centered difference, physical normalization and complete
compact leading coefficient retain precisely the conventions in [compact],
Sections 1–2. The existing weight is

\[
G_+(t)I+(\partial_0^c c_1(t))\gamma_0,\qquad t=N/3.
\tag{1}
\]

Both coefficients in (1) remain fixed when a norm cut changes. The two
strictly positive weight eigenvalues are checked using the complete
original-clock current and derivative readings. All four spinor outputs
are retained through the complete covariance formula; this is not a
restricted-spin physical theory.

The table below compares the product of the **squared derivative norm at
the reader cut** and the **minimum squared complete residual norm at the
opposite cut**, divided by the square of the **squared derivative norm at
the original clock**. Every norm uses (1). The full residual being fitted is

\[
\partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B).
\tag{2}
\]

One integrated complex scalar multiple of the entire original null reader
`gamma_0 chi` is subtracted. In this complete compact formula the integrated
entries are real; the general coefficient in the companion calculation
retains its complex part. The reader and residual cuts add to `2t`, so their
Hilbert–Schmidt pairing is exactly the original Ward pairing. The original
signed vacuum and current normalization are unchanged.

At equal cuts, the reported ratio is the refitted residual square divided
by the original derivative square. At unequal cuts it is the squared
Cauchy product just specified. Therefore comparing the two numbers is a
comparison of upper bounds for the *same* pairing.

## 2. Complete rational interval results

Every number in this table is a certified closed interval with denominator `10^12`.

| `N` | Original clock | Reader cut | Residual/null cut | Equal-cut ratio | Opposite-cut ratio |
|---|---:|---:|---:|---|---|
| 36 | 12 | 11 | 13 | `[397285775930,397285775931]/10^12` | `[380225993217,380225993218]/10^12` |
| 96 | 32 | 28 | 36 | `[105748528517,105748528518]/10^12` | `[95548128558,95548128563]/10^12` |

The intervals are disjoint in the improving direction and all lie below
one. Their exact separation is positive:

\[
\frac{397285775930-380225993218}{10^{12}}
=\frac{17059782712}{10^{12}}>0,
\qquad
\frac{105748528517-95548128563}{10^{12}}
=\frac{10200399954}{10^{12}}>0.
\tag{3}
\]

The complete original-clock heavy pairing, divided by the original
derivative square, lies respectively in

\[
\frac{[597351107547,597351107548]}{10^{12}},
\qquad
\frac{[291928526548,291928526549]}{10^{12}}.
\tag{4}
\]

Its square is strictly below the corresponding opposite-cut ratio.
The program checks this using outward intervals, independently of the
analytic Cauchy inequality. No pairing at another physical clock is
substituted for (4).

## 3. The cross-slope term changes the minimizing scalar

The minimizing scalar at the original and opposite cuts, and the
mandatory cross-slope contribution to the opposite coefficient, have
these certified intervals, again with denominator `10^12`:

| `N` | Original scalar | Opposite scalar | Cross-slope divided by opposite current square |
|---|---|---|---|
| 36 | `[12567402149,12567402150]/10^12` | `[11582134060,11582134061]/10^12` | `[-4830892366,-4830892365]/10^12` |
| 96 | `[4427957914,4427957915]/10^12` | `[3670411558,3670411559]/10^12` | `[-7897520963,-7897520962]/10^12` |

The last column is nonzero. It is the fraction

\[
\frac{G_+(t)\partial_0^cc_1(t-2k)
       -(\partial_0^cc_1(t))G_+(t-2k)}
     {G_+(t)c_2(t-2k)+(\partial_0^cc_1(t))c_1(t-2k)}
\tag{5}
\]

in the companion's minimizing coefficient, with its same shift `k`.
The shifts used here are `k=-1/2` and `k=-2`, respectively. The positive
transfer's half powers are allowed by the proved form domain; all norm
cuts in the table are integers and all remaining arc powers are positive.

Refitting, instead of transporting the originally fitted scalar unchanged,
decreases the opposite-cut residual square. After dividing this decrease
by the opposite-cut null-reader square, the result is exactly the squared
difference of the two scalar coefficients. Its certified enclosures are

\[
\frac{[970753,970754]}{10^{12}},
\qquad
\frac{[573876,573877]}{10^{12}}.
\tag{6}
\]

The verifier computes (6) both by subtracting the two complete residual
squares and by the squared coefficient difference. Their exact intervals
overlap and both lower bounds are positive. This refitting gain is distinct
from the additional gain from moving the two norm cuts oppositely.

## 4. Complete source and arithmetic coverage

At each of the three cuts for each period, the calculation includes all
`N^3` spatial modes, all four combinations of fermion and photon temporal
orientations, both original reader eigenvalues, and the complete compact
spatial-zero covariance. The original four-leaf clover electric, magnetic
and mixed entries are unchanged. Permutation/reflection multiplicities
sum exactly to `N^3`; they only organize an exact full sum.

The seven moments in the inherited [checker][checker] are evaluated at
each cut: full-current square, its derivative pairing, the electric
derivative pairing, derivative square, electric square, magnetic square
and mixed electric/magnetic entry. In particular the mixed derivative in
the complete residual is twice the electric derivative pairing minus
the full-current derivative pairing. No differentiated or interference
term is omitted. The original coefficients (1) are then applied to all
three complete moment arrays.

Arithmetic is the pinned [176-bit outward interval implementation][arithmetic]:
Machin's formula with rational alternating remainders encloses pi; the
signed Taylor remainder encloses each sine; integer square roots and
integer powers enclose every pole and thermal factor. All comparisons
above are integer comparisons on scaled rational interval endpoints.
The preceding floating exploration selected two test cuts only; none of
its numerical values enters the exact certificate, proof inequalities,
or receipt.

Run from this directory with the three immutable source files in the
cache described by `compact_opposite_sources.json`:

```sh
python3 -I -B verify_compact_opposite_cut.py \
  --source-cache source-cache --period 36 96 \
  --output compact_opposite_receipt.json
```

The manifest verifies each original file's byte count, SHA-256 and Git
blob. The receipt records both complete computations and the verifier
hash. Independent review and a fresh-source replay are recorded separately.

The required full interacting residual and original slope condition at
`beta=4 log N` remain unresolved. No score increment follows from these
two compact-reference tests.

[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/initial_transverse_clock/compact_initial_transverse_bound.md
[checker]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/initial_transverse_clock/verify_compact_initial_transverse.py
[arithmetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/verify_wide_negative_thermal.py
