# Wilson–Majorana exploration rubric v1.0

An optional, versioned review overlay for the existing [acceptance workflow](../workflow.md). The 75 milestones, their weights, the canonical ledger, and acceptance authority remain unchanged. Use this overlay to distinguish useful intermediate work from an accepted proof. These are evidence tiers, not probabilities of success.

## Two separate scores

- **A, accepted:** use only the canonical ledger, including its separate main-only and reviewed-open-PR scopes. A local checker, review comment, or recorded exploratory tier cannot grant A credit.
- **E, exploratory:** in one named route, apply the existing milestone weight to its current highest independently supported tier. Do not sum receipts, reruns, or alternative routes. The increment is the new tier contribution minus the prior contribution; a counterexample can lower a tier. E4 mirrors independently verified canonical acceptance, never creates it.

| Tier | Weight share | Required evidence |
|---|---:|---|
| E0 | 0 | Plan, status, unverifiable claim, duplicate, or previous result without independent new evidence. |
| E1 | 1/4 | Precise reduction, testable necessary condition, or scoped counterexample; name the affected original obligation and missing input. |
| E2 | 1/2 | Independently reproduced lemma or quantitative check for an important original subproblem; preserve measure, source order, normalization, and the exact region of validity. Synthetic tests may verify algebra but do not verify the physical law. |
| E3 | 3/4 | All substantive ingredients apply simultaneously on the actual required domain; only assembly, reproducibility, or packaging remains. An unproved sign, omitted complement, or unknown uniformity blocks this tier. |
| E4 | 1 | Canonical acceptance is recorded and independently checked for this same route and obligation. |

## Receipt and review

1. Pin the route, milestone and existing evidence tier; attach a commit or immutable artifact digest, exact hypotheses, reproducible command, observed positive and negative results, and the remaining falsifiable claim.
2. An author and a separately attributed reviewer record tiers. Label AI reviews as AI reviews. Prefer blind replay from the pinned packet. Do not average. Unresolved disagreement leaves the existing tier unchanged; review a larger disagreement or proposed closure under the canonical workflow.
3. A receipt is an event, not a score by itself. Do not reward duplicate artifacts or switch from the signed normalized measure to an easier positive one. A status-only note or a review of unchanged evidence leaves the tier unchanged.
4. Track caveats explicitly: fixed bare vs fixed output coupling; finite vs cutoff uniform; positive body vs signed physical law; a specific source order and contact terms; single-event vs all-depth rooted summability.
5. Version changes go into a new overlay. Leave earlier records and canonical assessment snapshots intact.

`check_receipt.py` is an advisory single-receipt validator. It is deliberately offline and read-only; it does not stamp a proof, authenticate a review, infer a physical claim, update any ledger, or confer official points.

~~~sh
cd n1/milestones/exploration_rubric
python3 -I -B -m unittest discover -s . -p 'test_check_receipt.py'
python3 -B check_receipt.py example.json
~~~

See [integration inventory](INTEGRATION.md) for the scope of the existing independent workstreams.

For this single-receipt schema, `resolved` indicates whether the two submitted
tier fields are declared reconciled; equal tiers are agreement even when the flag
is false. The checker does not authenticate reviewer identity, pin or fetch the
ledger itself, or independently verify the caller's milestone weight or acceptance
assertions. The canonical main-only score excludes open-PR evidence.
