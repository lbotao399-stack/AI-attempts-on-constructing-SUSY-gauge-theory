# Independent review of the arbitrary-depth source dictionary

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`. Human operator: Li Botao. This is a distinct internal AI mathematical and scope review, not external human refereeing or a Lean certification. The reviewer did not author the main derivation. The two clarification requests below were made during review and incorporated by the author.

## Verdict and reviewed bytes

**Accept the stated deterministic supplier and its exact source identity. No original milestone closure or score increase.** The constants are independent of depth on the explicitly shrinking fine-curvature and independent-history mismatch tube. The result does not assert that the actual signed measure stays in that tube.

Reviewed SHA-256 values before publication-path changes:

| File | SHA-256 |
|---|---|
| `macroblock_source_transport.md` | `ba15cbcbeac5b198129df5280bd4c2f23f901c390f6ae9eeb9f5d72d36d8f958` |
| `verify_macroblock_source_transport.py` | `8ac22b954e38f8d5d5e8cc79cdd4dea34baf30fa6bc434ded965cdd3c1d5b384` |
| `sources.json` | `6dc7e7e9c6e47115577463a9e791f42e06357ba0f746ba1bd8a60843d6b29c22` |

## Independent mathematical checks

1. **Complete composition and contact.** Repeated normalized Gaussian integration gives the displayed mean and contact recursion. The contraction of every raw average gives `I/3 <= c_H <= (1-L^-1)I/2`. In the last-pin interpolation, the added fine-field mean is independent of the intermediate field being integrated. Adding precisely the displayed covariance difference therefore gives the claimed interpolated mean and contact. The Pfaffian scalar is retained; without it the equality of the complete generating polynomials would fail. The source compensator is a finite Grassmann exponential identity and does not divide by the physical Pfaffian.

2. **Mean constant.** I independently checked the balanced-ternary recurrence for the mixed moment: its highest-digit contribution is `(2/3)[q^2+q(q-1)/3]`, and its zero-digit contribution is one third of the preceding mixed moment. This gives `(16L^3-13L^2-3)/(156L)`. The six diagonal, twenty-four one-index-overlap, and six disjoint ordered pair terms give the stated squared path-swap sum. The upper coefficient `800233/2336256` is strictly below `9/25`. Endpoint weights are squared before the disjoint-cell row bound, which is essential to the power `L^(3/2)`.

3. **Contact constant.** The variance identity includes its factor one half. The relative permutation second moments for zero through four active axes are `0,0,1/2,19/6,67/6`, giving `146/81` after the 81 endpoint weights. The complete recursion retains every positive contact defect with its actual suffix. For a coherent history its sum is `73/(81L) [(L^5-243)/242-(L^4-81)/80]`. The `b=1` value is zero and the `b=2` value is `146/9`. The bound by `L^4/256` follows from `73*256 < 81*242`; it is not a fitted numerical constant.

4. **Independent intermediate fields.** The mismatch recurrence and the four-boundary-edge plaquette price retain every independent intermediate link. Equation (21) implies the needed bounds on every earlier plaquette, rather than merely bounding the final coarse plaquette. The endpoint digit second moment gives the coefficient `sqrt(2)` in equation (15). I requested that `eta_j` explicitly mean the adjoint operator norm; the corrected statement now does so. A fundamental quaternion norm would require its representation-conversion factor.

5. **Complex jets.** A mere bound on a complex link and its inverse does not bound its distance from the original background. I requested an explicit ordered multiplicative analytic perturbation with the summed per-link generator length bounded by `s`; this is now stated. The elementary swap retains the full open-word length. In the covariance term at level `j`, both changed paths and both suffixes cost at most `8*3^j+4(L-3^(j+1)) = 4L-4*3^j`, which is bounded by `4(L-1)`. These estimates justify the stated complex powers. Ordered Cauchy derivatives retain the actual `L^(2k)` cost for unscaled directions. Only the explicitly rescaled directions have a depth-independent derivative price.

6. **Full source norm.** The retained cell has twelve Majorana coordinates. The linear compensator has twelve row costs; the skew contact has six pair costs. The exterior decomposition norm is submultiplicative, so the exponential estimate retains all source degrees and the top saturated coefficient. The fixed marked-cell count remains explicit. This is not an unrestricted microscopic-volume source estimate.

## Source audit and replay actually run

I independently retrieved and read the five immutable sources listed in `sources.json`, including the QCD `Transfer.conserves`, `Scheme.carried` and `Scheme.conservation` declarations, and the chiral `Rate.propagates` and `Rate.pivotalLedger` declarations. Their returned Git blob hashes agree with the manifest. A separate local check recomputed both Git blob SHA-1 and SHA-256 for all five cached source files and passed. No donor Lean build was run.

I ran:

```sh
python3 -I -B n1/research/november_macroblock_source_transport_20261202/verify_macroblock_source_transport.py
```

Result: exit `0`, **268 exact assertions in 26 named groups**, integer/Fraction arithmetic. This includes all 6,561 four-coordinate endpoints for the ratio-nine moment check, noncommuting rational full-color transports, positive last-pin interpolation, all four-generator source coefficients, and small-tube fixtures. The final added control uses constant noncommuting order-three adjoint rotations: all straight coarse links are the identity, while the fine plaquette is nontrivial. I reviewed and replayed this exact control; it confirms that final coarse flatness alone does not supply the stated admission tube. It is finite verification of the declared checks, not a gauge-integral simulation or an all-depth proof by enumeration. The arbitrary-depth conclusion rests on the displayed analytic recurrence and path bounds.

## Acceptance boundary

Compared with PR #290's two-stage compensator, the new result is an arbitrary-depth deterministic source dictionary with explicit uniform rescaled bounds, including the accumulated contact and independent-history mismatch. It is a new bounded supplier.

The unchanged C14, C15 and C17 criteria still require the actual signed gauge integration, the complement of the tube, complete generated interactions, and compatibility with a tuned mass/coupling family. None is discharged by the dictionary alone. Under the proposed v2 campaign rubric this supports a specifically named finite/conditional source-transport frontier; it does not establish “uniform on target” for the physical induction. The historical reviewed score remains **40.48** and all ledger entries remain unchanged.
