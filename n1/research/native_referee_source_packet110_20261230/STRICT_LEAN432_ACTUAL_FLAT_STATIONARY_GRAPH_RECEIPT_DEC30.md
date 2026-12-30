# Strict native flat stationary graph

Source: OriginalActualFlatStationaryGraph432.lean, SHA256 ccd33724e7de504d9ce7c0d006a7a22d35f4389c590cd6f1cbc4b332e24ff53e, 36,046 bytes. Exact Lean 4.32 compiler, commit 8c9756b28d64, mathlib pin 81a5d257, native original U01 source SHA545fee8f (compiled olean in b1-native432).

Executed with actual native import path: `printf %s <exact source> | lean --stdin -t0 -j1 -DwarningAsError=true`.

Observed session 89451 exit code 0, no warnings/errors. Captured output (each exact report):
```
'OriginalActualFlatGraph.graphX_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.graphF_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.graphFComp_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.graphColumn_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.graphProjector_herm' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.graphProjector_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.graphRead_column' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualOpenEnd_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.aliasGramFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualOpenEnd_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.bareRawProjectedGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualBareMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualGraphReality' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.graphProjector_leftColumn' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualOpenEnd_fineProjected' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualStationaryAliasMetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.stationaryAliasWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.stationaryAlias_principal_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.historyWidth_bare' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.historyFilter_bare' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.historyVector_bare' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualHistoryWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualHistoryMetric_bare' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualHistoryMetric_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.aliasMomentum_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualPrincipalWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualPrincipalWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualAPMomentum_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualAPMomentum_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.nativeMomentumMetric_sameSiteColor' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.centeredBoxRatio_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.literalPrincipal_center' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.omegaSquared_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.omegaSquared_ge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.denominator_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.denominator_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.historyWidth_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.aliasMomentum_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualHistoryAliasDenominator' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualAPHistoryAliasDenominator' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.historyT_soft_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.historyT_soft_nonprincipal' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualPrincipalFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualPrincipalWeight_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Scope: actual original graph X from native gamma, graph projectors and open Ends, bare projected opposite-chiral metric, signed quaternionic reality at opposite momenta, variable actual cumulative history vector/filter with all aliases and recursive metric, centered principal alias and AP physical range/denominator, principal-only soft filter and positive metric product. Analytical pre-L moment bounds and nonlinear stationary completion/Return are separate; no physical all-history cap inferred from finite algebra.
