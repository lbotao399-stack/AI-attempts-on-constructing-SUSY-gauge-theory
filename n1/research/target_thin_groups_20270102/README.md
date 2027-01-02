# Several groups of thin fields on a varying schedule

The nonlinear estimate in [Schedule generation, §6](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#L364-L397) can only be used when its own input is small enough. [TargetThinGroups.on_schedule](TargetThinGroups/Root.lean) and [allocate](TargetThinGroups/Attach.lean) derive that smallness at all intermediate levels, with a common starting scale. They give the bound

$$
    \|D\|_{\rm OS}\le M_{0,q}^{-(w+1)+8/100}
$$

on the actual words of the [thin measurement problem](../target_thin_quotient_20270102/README.md). The estimate uses the selected raw array and an expansion of its original cutoff integral. The cutoff subsequence is taken before the period subsequence. This is a conditional step towards (25).

## Using the result

1. Fix the schedule, the constants of (19) and (20), and the array and its limit laws. [The last theorem](TargetThinGroups/Root.lean) gives all sufficiently late starting levels $j$ with the two slow-growth bounds and the step-ratio bound. Fix $j$ before choosing the costs incurred below $j$.
2. At each root and for each finite selection of terms use [allocate](TargetThinGroups/Attach.lean). Supply [raw](TargetThinGroups/Supply.lean), the entry bound at $j$ and the estimate for the root sum. The price of (20) is required only when its numerical test passes. The terminal level and the finite lists of multiplicities can vary with the selection.
3. Supply the partial sums and coverings of [charged](TargetThinGroups/PerRoot.lean) and the reflected positions in [weighted](TargetThinGroups/Weighted.lean). The theorem uses a single vacuum divisor. There is no assumed bound on the total cost of the several-group scalars or on the number of groups.

The scale threshold for $q$ can depend on the fixed costs. It precedes the polynomial and the boards. [Proof and source map](PROOF.md) gives the estimates, including the loss in the exponential constant when ratios vary. [Reproduction](RECEIPT.md) covers the [joint import](CheckThinGroups.lean).

## What remains

The input must still come from the field theory. In particular one needs the one-group estimates after tuning, the actual several-group recurrence from the cover expansion, reflection covariance of the subtractions, root assignments, the unmarked comparison with the same vacuum, and convergence to the indicated raw integrals. The theorem does not construct the selected histories or the remaining fields of `OneInputs`. It makes no scoring claim.
