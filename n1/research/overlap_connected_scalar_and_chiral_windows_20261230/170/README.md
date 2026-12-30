# U03 · Ordered connected scalar tails at fixed fit and vacuum

On one finite fitted history, remove just the prescribed subtracted scalar of scales $t\le s<N$. If the normalized integral without it is $F$ and its exponent is $Y$, then
$$
  \log(e^Y F)-\log F=Y,\qquad
  \|Y\|_{\rm phys}\le C_B r^2\,\frac{(2/L)^t}{1-2/L}.
$$
The bound also controls the sum of the separate physical norms at each scale in degree two and degrees three and above. It is conditional on the original one-step estimates, test bounds and their realization on the same fitted arrays. This is the rate proposed in packet 126, now with a signed array proof, a finite-log identity, explicit constants and a spatial summation in Lean. The proof applies to bounded reference directions with the original inverse prescription.

[Proof and constants](PROOF.md) · [Source review and formal interfaces](AUDIT.md) · [Pinned inputs](SOURCES.tsv)

For one ordered coefficient divide the bill by the product of its positive physical label weights. For deletion on ordinary extended readings multiply their norm by at most $\exp(\text{bill})-1$. Applying that statement uniformly to measured stops uses APContinuation separately. Neither comparison changes the cutoff, the fit, the vacuum or the remaining numerator.

## Integration

Use namespace `XuGap.Sprint170` and the [source graph](../sources.json). The first five modules are the pinned originals in packets 22 and 103. All eight new modules below have formal imports. For a downstream file import both `XuGap.Sprint170Perturbation` and `XuGap.Sprint170TaylorPair` to include the entire packet.

| Module | Main result |
|---|---|
| [Quadratic](../XuGap/Sprint170Quadratic.lean) | The fixed-radius two-pass bound with backward ratio at most $1/2$, forward ratio $12/17$ and single scalar extraction. |
| [SignedPair](../XuGap/Sprint170SignedPair.lean) | Signed projection, lift and physical recursion give the returned diagonal and its scalar. Signed.chain supplies the quadratic cost hypotheses. |
| [Localization](../XuGap/Sprint170Localization.lean) | Vector assembly over periodic roots and covers, the polynomial reserve and both mesh balances. |
| [TaylorPair](../XuGap/Sprint170TaylorPair.lean) | The triangular total-order subtraction, five stopped terms and quadratic_localized from separate profile tests. |
| [SpatialSum](../XuGap/Sprint170SpatialSum.lean) | spatial_sum joins the new pair estimate to Sprint103.Chain.scalar and sums the two sectors. |
| [FiniteLog](../XuGap/Sprint170FiniteLog.lean) | log_change proves the literal finite logarithm comparison via Sprint103.same_vacuum and quotient_inverse. |
| [ConnectedScalar](../XuGap/Sprint170ConnectedScalar.lean) | connected_tail gives the exact change, triangle bound and geometric bill. coefficient gives the extraction loss. |
| [Perturbation](../XuGap/Sprint170Perturbation.lean) | remove_scalar controls an extended reading using its single-monomial action estimates. |

The formal result leaves the analytic RG operators, common-history identification, physical profile derivative and support estimates, and representation of the original integrated readings to the application. The new test-length argument is in the English proof. There is no claim of a regulator construction, unrestricted microscopic variation bound, comparison of distinct cutoffs, $L^{-t}$ endpoint or score change.
