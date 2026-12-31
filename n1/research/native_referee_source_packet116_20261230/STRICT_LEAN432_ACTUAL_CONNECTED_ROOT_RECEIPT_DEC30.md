# Actual complete W_hat–one-mark rooted path price — strict Lean4.32

Source SHA256 a76a278c73a5977b04671d68bb8dcb30bf5f441fbdd87b79b7b95cb95a318ca9. Uses B1 exact physical complete PathMatrix and U01 Slot. Particle/hole tagged physical Letter. Actual W2/W4 root occurrence records retain explicit coefficient, weight, remaining ordered physical slots after struck slot; rootPrice is sum of their separate grouped path prices. Actual open row and actual cross contraction row/entry. Positive enumeration of literal connected record types (2 strike slots for W2; 4 for W4 and 3 possible internal pair choices among residual three, independently established exact signed record count 15fa7bcd) with complete root sums. Proves l[2w2 c e+4w4 c(e³+3 c e)] root price by Fubini, no unrooted volume factor, not an absolute value after cancellation or independent covariance. The actual local W_hat occurrence generation and numerical path budgets are supplied mathematically in exact20:03:26 theorem; native proof doesn't independently prove those analytic bounds or global integration.

Lean4.32 commit8c9756b28d64 pinned Mathlib81a5d257. Exact source piped to lean --stdin -t0 -j1 -DwarningAsError=true, LEAN_PATH b1-native432 plus b1-native432/integrated432 plus pinned packages. Observed replay EXIT0 stdout:
```
'OriginalActualConnectedRoot432.opRow_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualConnectedRoot432.vertexOpen_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualConnectedRoot432.contraction_entry_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualConnectedRoot432.vertexClosed_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualConnectedRoot432.attachRoot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualConnectedRoot432.actualConnectedRoot_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Six strict reports. No grade claim.
