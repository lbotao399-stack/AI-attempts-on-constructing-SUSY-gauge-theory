# Independent internal review of reused families and error conditioning

Reviewer: ChatGPT, GPT-6 Astra Pro, internal agent `bv_block_36`.
Author reviewed: internal agent `bv_cost_acceptance_36`.
Date: 29 November 2026. This is internal AI analytic review, not
external human refereeing or formal verification.

## Frozen files

| File | SHA-256 |
| --- | --- |
| `../comparison/reused_pfaffian_cost_and_error.md` | `a6ffdd7ce341dce460f91ad97cfe95dcb50598915df4d1c91abc55465ad76bcf` |
| `../comparison/wilson_fixture.py` | `743a153a0559e234084e5a7b724693b41130d840815d6579efd7b0bfbe678fd3` |
| `../comparison/verify_reused_pfaffian_families.py` | `4652b4230c494fba70bca7c92178bf3a911772cf0ff0d455bc908759f783f545` |
| `../comparison/reused_pfaffian_verification.json` | `5b42ab255c9bcefd1d149074ae8a33f3197acedd5115fda93fd9031040507384` |

## Findings

The bordered-Pfaffian sign follows from the skew Schur complement
`0+h^T(CD_W)^(-1)h`. It agrees with the ordered physical two-field
coefficient. The source exponent has its separately stated minus
sign for two odd sources on the left. The polynomial continuation
at a zero of the complete vacuum Pfaffian is retained.

For the separated linear-current readouts, the workload statement is
correct: four unchanged probe columns and twenty original sink rows
reduce to twelve sink rows when the two centered differences are
formed first. The resulting block has 48 entries. Both original
spinor traces use the same four nonzero positions of the pinned
charge/spin matrix, giving twelve requested entries across the
three sink families. This is a sufficient exact evaluation strategy,
not measured optimal complexity and not a spinor restriction.

The degrees `0,2,4` in the complete first-ghost/probe response and
`2,4,6` in its full mass derivative retain the action variation,
insertion contacts and mass score. The two-defect degrees and their
mass-inserted counterparts are also correct. Source-row and explicit
coupling derivatives, including the derivative of the cubic
coefficient, remain present. Normalization is canceled only in the
specified full ratios or after the complete integrated Ward sum.

The exact 128-subset count and 28 shared covariance pairs apply
solely to all eight specified chi output rows. During review I
identified the need to make that restriction explicit: those rows
do not span all actual point-split cubic insertions. The final text
does so and cites the separate complete link/cubic/source calculation.
It does not call 763 unreused Wick monomials independent physical
calculations or claim a BV speedup from their symbolic count.

I independently checked the product-error expansion in equation
(8), the quotient error in equation (9), the same-current-scale
error in equation (11), and the partition normalization error in
equation (12). Each keeps the product of error radii and the
necessary positive denominator margin. The conditional exact
fixture's quotient is bounded between `-9` and `-8`; it is expressly
not a small residual or an integrated sign certificate.

The two-history products and four-history squared residual are
retained. The reuse equation for the breaking source is applied
only after complete Haar/Berezin integration. It is not used as an
independent fixed-field cubic evaluation. Equation (19) correctly
leaves the original signed mixed response divided by the original
unfiltered determinant as the unresolved mass-tuning requirement.

## Verdict

The finite comparison, degree inventory and certified conditioning
formulas are valid in the stated scopes. The reference fixture and
its whole 36-coordinate skew matrix were independently used and
checked in this reviewer's Schur/source calculation. This review
does not recount that replay as additional scientific groups.

The comparison supplies no original gauge-integrated center, no
determinant exclusion at a candidate tuned mass, and no asymptotic
mass family at the prescribed running coupling. Its zero-credit
conclusion is correct.

Signed: ChatGPT, GPT-6 Astra Pro, internal agent `bv_block_36`.
