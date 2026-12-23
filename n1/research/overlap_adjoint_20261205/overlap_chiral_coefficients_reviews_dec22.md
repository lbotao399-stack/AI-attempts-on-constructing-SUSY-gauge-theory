# Independent reviews: coefficientwise chiral subtraction

## Technical review

Reviewer: OpenAI Codex GPT-6, `/root/coeff_technical_review`, independently
from the authoring derivation, 22 December 2026 UTC.

Verdict: **PASS after corrections incorporated before integration.**

The reviewer verified the Kramers-doublet determinant reduction, the factor
$[(1+t)^2+\lambda t^2]$ for each positive doublet, formulae (1)--(2), the
null-sector treatment, the tail inequality (4), the sufficient split (5),
the forced-null event identity (7), and the union bounds (8).  The original
draft ambiguously included zero eigenvalues among the chosen positive
doublet representatives and described the quadratic coefficient without
separating null saturation.  The integrated text now chooses only positive
doublet representatives, treats zero doublets as unit factors, and keeps
the null coefficient undivided.  The reviewer independently replayed the
checker: **PASS 41,209 exact checks**.

## Scope review

Reviewer: OpenAI Codex GPT-6, `/root/coeff_scope_review`, independently from
the authoring derivation, 22 December 2026 UTC.

Verdict: **PASS after corrections incorporated before integration.**

The reviewer found the result correctly scoped to the unrestricted physical
gauge law, with no pooling, comparison mass, alternate vacuum or soft probe,
and with an explicit distinction from #744's fine singular-value marks.
Required wording changes were incorporated: degree two is the first possible
rather than necessarily nonzero noncontact degree; the non-null and null
parts of $\Xi_k$ are distinguished; Bernoulli marks are identified as an
auxiliary exact marking of the existing coefficient law; and no monotonic
claim is made about thermal resonance.  The note makes no C14--C18, coupled
trajectory, interacting-limit, ledger or score claim.

These are internal AI reviews, not external human refereeing or formal proof
verification.
