# Actual ordered derivative pair labels in measured End aggregate — strict Lean4.32

SHA256 ab5a03dd746cd66015961044b1b36d91a28a8dbc45c59bfa3d9624934848145e. Embedded exact prior measured End jets with no repeats. Explicit occurrence Equiv reindexes (a,b,x,p,q) ↔ (x,(a,p),(b,q)), preserving literal derivative labels, physical intermediate slot, signed coefficient and separate path weight. Second derivative order is the actual swap(a,b) before aggregation with exact bijection, not duplicate unrelated matrix. Complete absPrice equality, final actual physical fine/coarse Slot and coarse Curvature mixed A,E two orders give twice the aggregate path product. Same equivalence applies A,B and E,B products and fixed third factor. This resolves aggregate-only caveat of measuredEnd.two. No assertion of analytic derivative generation separate from math20:03:26.

Lean4.32 commit8c9756b28d64 pinned Mathlib81a5d257. Exact source piped to lean --stdin -t0 -j1 -DwarningAsError=true, LEAN_PATH b1-native432 plus integrated432 and pinned packages. Observed replay EXIT0:
```
'OriginalActualMeasuredEndOrderedPairs432.actualAggregateProduct_coef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OriginalActualMeasuredEndOrderedPairs432.actualAggregateProduct_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OriginalActualMeasuredEndOrderedPairs432.actualAggregateProduct_absPrice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OriginalActualMeasuredEndOrderedPairs432.actualSwapDerivative_coef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OriginalActualMeasuredEndOrderedPairs432.actualSwapDerivative_absPrice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'OriginalActualMeasuredEndOrderedPairs432.actualMeasuredMixedAE_price' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
Six new strict reports.
