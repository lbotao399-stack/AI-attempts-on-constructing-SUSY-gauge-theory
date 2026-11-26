# Independent internal AI review: marked local Ward estimate

26 November 2026 (Asia/Shanghai). Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, separately tasked `scope_audit` agent.
Author: separately tasked `joint_ward_flow` agent.
This is same-model-family internal AI review, not external human refereeing or
formal verification.

## Scope decision

**The one-mark rooted estimate, its exact occurrence tail, the ordered mixed
Ward/gauge estimate, and the body-normalization control pass at the explicitly
conditional activity-supplier scope.** They do not prove the actual interacting
Wilson conditional law supplies the hypotheses and do not complete C15.

The reviewer read the full new draft and verifier, together with the inherited
`complete_grassmann_cluster_bounds.md` equations (2)–(30), including the
positive tree-payment argument and its common-germ qualification.

## Mathematical checks

1. Every activity is even. Moving its single odd Ward variation to the left
   crosses only even factors, so the marked connected identity has its stated
   sign. Equal labels at distinct occurrences remain present.
2. Before dividing by a Hit constant, the positive tree majorant is homogeneous
   of degree n in the activity prices and has n−1 support payments. Repeating
   the proof with nonnegative polynomial prices therefore gives a coefficientwise
   inequality. This is not differentiation of a numerical inequality.
3. With the minimal geometric ratio 4(2B+1)^4 gamma/delta, the marked
   n-occurrence price is n gamma_xi q^(n−1). Any larger inherited q less than
   one also bounds it. Summing from n=m+1 gives exactly
   gamma_xi q^m [(m+1)−m q]/(1−q)^2.
4. The coefficient of the product of the two bookkeeping variables retains
   both the same-activity mixed mark and the n(n−1) ordered assignments to
   different occurrences. Its sum has constants (1−q)^(-2) and
   8(2B+1)^4/[delta(1−q)^3], as stated. The gauge derivative is even;
   it differentiates the coefficients of the odd variation, and the derivative
   order is preserved.
5. Enlarged supports must contain the entire marked dependence, including
   varied parallel transports and gluino endpoints. They must be the same
   supports in the unmarked and marked Hit prices. This is an assumption
   about the exact activity representation, not a consequence of unmarked
   smallness.
6. Body evaluation does not commute with the odd transformation. The complete
   twelve-generator example proves this without dropping saturation terms.
   The full density, scalar body, reference quadratic factor, and actual block
   commutator must be differentiated together before applying the gas bound.
7. The normalized score has its connected subtraction. Its use requires an
   invertible scalar body. At a zero body, only the undivided density identity
   is asserted. No positive physical Majorana conditional measure is assumed.

## Clarifications resolved before integration

- State the inherited convention 4(2B+1)^4 gamma/delta <= q < 1 explicitly;
  the coefficientwise proof uses the minimal ratio and then the monotone
  enlargement to q. The draft's equality is a valid specialization, but this
  distinction matters when integrating an already chosen October budget.
- Fix the index set, conflict relation and declared supports on a common smooth
  chart. Hard flags and eligibility indicators are not differentiated by the
  smooth-activity formula. Any response of such a boundary must be supplied
  separately in the exact marked family or the original forced-sector invoice.

The author incorporated both clarifications. The reviewer reread the changed
sections and reran the complete verifier. The updated note also retains the
physical thermal derivative and its separate infinite-time limiting condition,
and no longer depends on the unpublished transport draft as a proof premise.
These are scope clarifications, not changes to the proved constants.

## Executed validation

The reviewer independently ran:

```sh
python3 -I -B /workspace/scratch/c0513c546d32/ward_draft/verify_marked_local_ward.py
```

Exit status 0. The replay retained twelve generators, 63 nonzero logarithm
coefficients and maximum exterior degree twelve; compared the complete signed
connected graph sum with the independently assembled inverse-gas variation
through four occurrences (3, 7, 21, 67 connected label tuples); checked all
thirteen displayed tail identities; and returned mixed bound 61/216000.
Two deliberate errors were rejected: deleting repeated labels and deleting the
normalizer response each produced twelve nonzero error coefficients.

The finite check verifies only its executed algebra. The written tree argument
supplies the all-order combinatorial implication. Neither supplies the missing
uniform physical activity prices, the critical mass trajectory, or full
renormalization closure.

Reviewed SHA-256 hashes:

| File | SHA-256 |
|---|---|
| `marked_local_ward_closure.md` | `00578930666bec7394a1fc6ca1ea99d5279577380594993f3cefd9dd224a625b` |
| `verify_marked_local_ward.py` | `f44627c044b599e45a6833dceaa3301abe3e536edd3c16f9d985422278725434` |
| `marked_local_ward_certificate.json` | `f01a05b964b07d21a05715b714cfa4c4d861f134321d9c1d0e7d27c6e800b206` |
