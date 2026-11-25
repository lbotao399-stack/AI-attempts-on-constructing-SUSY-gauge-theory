# Source/endpoint splitting does not pay the rooted W5 budget

This strengthens [the single endpoint witness](hit_raw_endpoint.md) only for a proposed identification of bare collar blocks with W5 activities. It is not a bound on the actual tagged gas.

## Exact lower subtotal for one core source

Keep the same identity-link, zero-mass rounded solve for source (4,4,4,4), spin 0. For each of the 5,832 distinct collar outlets use the largest absolute real or imaginary spin component of the projected rounded solution, subtract the common certified residual error, and take the positive part. All 5,832 lower bounds are positive; their exact sum is 42479133563/250000000000 = 0.169916534252. These are lower bounds on absolute components, not an estimate obtained by subtracting a floating tolerance. Reproduce using `OPENBLAS_NUM_THREADS=1 python3 hit_split_floor.py`. The script replays the exact residual verification in the earlier proof. The center is included in every declared patch-plus-one-outlet footprint.

Assume each outlet is exposed as an original split label, unscaled, and its corresponding W5 complete norm majorizes the witnessed component with unit coefficient weight on a Healthy domain containing identity. At the shared root, put C_min = min_i coverNumber(B,X_i) for just these labels and M=(2B+1)^4. Eq. (17), already at a=0, yields

```text
sum_i b_i < delta exp(-delta C_min)/(4M)
          <= 1/(4e M C_min)
          <= 1/(4e * 6562)
          < 1/69000.
```

Thus the witnessed subtotal exceeds the budget by more than 11,724 times, and a common multiplicative factor on the raw amplitudes (including coefficient/source weights) must be below 8.53e-5 as a necessary but not sufficient condition. Other activities only spend more of this budget. The assembly does not sum across distinct anchors or compare two unlike norms: each label is counted at the same root, and only one coefficient extraction is charged per outlet. If all outlets remain inside a single matrix-valued activity with operator norm, this outlet sum is not a lower bound for that single activity; the prior 35x one-component statement is the relevant conditional witness instead.

## What exact splitting could preserve

For an actual hard-core gas with fixed index i, suppose there is an exact, analytic coefficient identity `w_i(V,t)=sum_k w_ik(V,t)` on the whole shared marked neighbourhood. Clone i into mutually conflicting labels, each inheriting exactly the original conflicts of i with other labels. The full finite partition function is then exactly unchanged: each original compatible set corresponds to choosing one clone for every selected i, and summing over that choice yields `w_i`. The same holds at t=0, hence the normalized marked ratio is unchanged when its original denominator is finite and nonzero. This is solely an algebraic identity; if clone supports shrink, every inherited conflict and flag, transport, source and gauge read still needs to satisfy the actual support requirements independently, and the alternate labeling must be admitted explicitly. For clones keeping the same full support, the rooted absolute subtotal is at least the original norm by the triangle inequality for any truly decomposed coefficient. Cloning does not generate smallness.

A decomposition useful for the original W5 criterion must instead obtain small complete activities from the actual normalized, coupled marked chart, possibly while leaving the bare inverse inside the physical coefficients. For example, if `Z(t,u)=E[1+tS+uH+tu(SH+K)+...]` in the same normalized marked law, then `[tu]log Z=E[K]+E[SH]-E[S]E[H]`. Paying only a split of S, dropping the ordered contact K, or normalizing each outlet separately does not establish this coefficient or the source-stable gas identity. Exact pointwise raw blocks cannot lower-bound the resulting connected, normalized coefficient; its couplings, normalization, actual labels and complete reads remain to be established.
