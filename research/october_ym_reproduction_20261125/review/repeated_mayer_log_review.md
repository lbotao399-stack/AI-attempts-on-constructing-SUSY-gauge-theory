# Independent review: repeated Mayer coefficients and the real logarithm

Task [#112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112), `october-pure-reproduction`.
Human operator: Li Botao. Author of derivation: ChatGPT, GPT-6 Astra Pro,
agent `identify_october_source`. Reviewer: ChatGPT, GPT-6 Astra Pro,
root, 25 November 2026. This is a distinct AI review, not human approval.

## Reviewed snapshot and decision

Accepted for the bounded mathematical scope stated in the note.

| Artifact | SHA-256 |
|---|---|
| `understanding/repeated_mayer_log_derivation.md` | `60ec0452269a18391fcc4bb7c34720b1316f20d158de1fef18acd209ddb36cb4` |
| `understanding/mayer_source_registry.json` | `6d2b40f9e5d2a26b1301095ee5c14a75be3db15bf8e613b217de3d95c6d22549` |
| `review/mayer_registry_independent_result.json` | `bb012130dd2da364e3c2b1bd1a0933aa7458c5e6c05695bed994354e8ffe5c8b` |

The independent checker passed: 47 source files, 366 exact declaration
locations, 47 original-archive matches and 136 referential supplier edges.
The registry records 143 definitions/contracts, 215 directly inspected
proof bodies and eight explicitly imported contracts. These are the
author's recorded inspection categories. The checker does not elaborate
Lean or verify semantic dependencies.

Both source copies are pinned to the same original submission:
`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`,
with committee copy
`yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`.

## Direct review performed

The reviewer read the entire derivation. The following source files
were also read in full, including their proof bodies:

- `YM/Push/ABSOLUTE_SUMS/Parent.lean`, `Weigh.lean`, `Forest.lean`,
  `Breadth.lean`, `Graph.lean`, `Clusters.lean`, `Partition.lean`,
  `Coef.lean`, `Gas.lean`, `FiniteLog.lean`, and `Log.lean`.
- `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Colony.lean`,
  `Fire.lean`, `Threshold.lean`, `Captains.lean`, `Embroidery.lean`,
  and `Armada.lean`.
- `YM/AnalyticNext/CONNECTED_LOG_IDENTITY/Prices.lean`.

This is not a second complete source audit of all 47 registered files,
nor an independent reconstruction of every transitive supplier.

## Mathematical checks

1. **Repeated occurrences.** The logarithm uses
   `Option (Fin m) → ι`, including all repeated labels, with
   denominator `(m+1)!`. The parent-map sum is first calculated as
   `choose (2*m) m * m!`, then bounded by `4^m * m!`.
   Cyclic parent maps contribute zero forest weight; the combinatorial
   summation does not silently discard repeated addresses.

2. **Branching and overlap payment.** Each child factorial is paid by
   its parent's cover-exponent reserve. The complete product of
   extra exponentials cancels before the forest normalization is
   applied. The normalized kernel has row sum at most one; leaf
   elimination retains every assignment. The resulting degree price
   is exactly `4*(B+B+1)^4*γ/δ`.

3. **Connected-graph cancellation.** The breadth-first choice has
   unique depth and unique least predecessor for the fixed ordering.
   Its nonempty fibers are complete intervals of edge sets.
   Insertion/erasure cancels the alternating sum inside each interval
   before the triangle inequality. The bound concerns the absolute
   value of the actual connected coefficient.

4. **Root and support normalization.** An arbitrary occurrence is
   moved to `none` by a permutation preserving the full coefficient
   and product. The factor `1/(m+1)` converts the designated-root
   `m!` normalization to `(m+1)!`. Summing the marked-root budgets
   cancels that averaging factor exactly. Connected support payment
   uses the actual union, including winding supports. The final
   per-site tail is `γ*q^m/(1-q)`; the unrooted total separately retains
   the explicit period factor `n.val^4`.

5. **Real identity and positivity.** The graph-component bijection
   supplies the exact factorial recurrence. On the interval
   `(-(1+q⁻¹)/2, (1+q⁻¹)/2)`, summable derivative majorants justify
   termwise differentiation. The finite gas polynomial satisfies
   `P' = slope*P`; differentiating `P*exp(-log)` uses no division by
   the signed gas. Its value at zero is one, so its value at one
   establishes positivity and the real logarithm identity together.

6. **Complete address alphabet.** The finite-alphabet embeddings
   preserve all occurrence positions and factorials. Independently
   summable bounds dominate the gas and logarithm restrictions.
   Directed finite-set convergence therefore passes the exponential
   identity to the complete alphabet.

7. **Actual physical substitution.** `H.entries`, `H.seam`,
   `Renewed.shift`, `errorPaid`, `Price.permit`, `hardH`, and `testS`
   install the proved identity on the same unforced `Cash` amplitudes.
   `Armada.purchases` spends one positive reserve on the forest;
   `Armada.applies` spends the second on the polynomial mark. The
   full prefactor is
   `2*(4*(2*radiusB s+1))^(p*j)*i^(-(p*j))*(p*j)!*exp(i)*`
   `(1+2^j*B)*Q.overture L μ s k*(1/2)^n`.

## Correction completed during review

The final `Captain.entrance` quantifier paragraph now explicitly retains
`S.patch = D` and `Stamp T` before the representation, price and `Cash`
quantifiers. The original note's phrase “compatible Cash” was too
implicit about these additional source conditions. This clarification
does not change the arithmetic or registry.

## Remaining scope

The nonlinear producers of `Captain`, its derivative-domain conditions,
full forced restoration and scalar compensation, and the subsequent
conversion of every marked budget to actual restored derivatives remain
separate tasks. This review accepts a real-amplitude logarithm identity;
it asserts no complex logarithm branch. It neither completes the official
Lean replay nor supplies human approval of the October construction.
