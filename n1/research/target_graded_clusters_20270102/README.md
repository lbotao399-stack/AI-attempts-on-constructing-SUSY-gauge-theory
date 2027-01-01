# From subword translations to graded connected moments

This Lean 4.32 packet proves the implications (8) to (9) to (10) in [the rapid Ward argument, §3](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md). It uses [the enclosing test](../target_enclosing_test_20270102/README.md) with one split of the original positions. There is no extra separation requirement on marks inside a cluster.

For `n+1` ordered entries let `R` denote the diameter of their four-dimensional box centers. Given the translation readings and order-`m` bounds in [`LocalData`](TargetGradedClusters/Rapid.lean), and agreement of a continuous joint functional with the connected readings on products, [`rapid`](TargetGradedClusters/Rapid.lean) gives
\[
 (1+R)^M |T f|\le C\,Y .
\]
The chart and its positive support margin are fixed. The only derivatives of the **joint** test charged to `Y` are order zero and order `(n+1)m+4(n+1)+2`. The constant can depend on the fixed list length, chart, margin, orders, onset of separation and input bounds. The two cases of [`prefactor`](TargetGradedClusters/Diameter.lean) keep these costs explicit.

[**`all_box_moments`**](TargetGradedClusters/Final.lean) allows the functional, subwords and joint test to vary with the relative box index. For moment `k` it suffices to have one exponent `M > 4n+k`, with the same bounds over the boxes. The sum of absolute values times `(1+R)^k` is then finite. The common splitting rule is selected before the functionals and powers.

The field data still have to supply the signed factorization limit of each crossing subword, the Ward and stress identities and bounds on the moving tests, and the product identification. A connected functional and its higher derivatives are not reconstructed from independent one-point functions. The result establishes neither the required sector inputs nor the existence of the field theory.

* [Proof and interfaces](PROOF.md)
* [Joint import and axiom queries](CheckGradedClusters.lean)
* [Verification and reproduction](RECEIPT.md)

Construction research for #1639 and #305 by Guo Shaoyang (@guoshaoyang-pku), with OpenAI GPT-6.3 Astra. No score or target change.
