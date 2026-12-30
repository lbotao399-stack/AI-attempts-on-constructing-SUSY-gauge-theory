# Actual real principal centered-box ratio lower bounds — strict Lean4.32

SHA256 c8d16562c3b406048ea68ddce2ce200ff9b407f9221eb9adec4e138291739fb9. Literal original centeredBoxRatio definitional copy and its exact evenness. For actual positive integer ratio M and 0≤q, Mq/2≤π/2, actual centeredBoxRatio≥2/π and ≥1−(Mq/2)^2/6. Exact sin denominator branch at q=0, positive denominator otherwise, Jordan and cubic sine inequalities. No assumed small-angle filter lower. Lean4.32 commit8c9756b28d64 pinned Mathlib81a5d257, source piped to lean --stdin -t0 -j1 -DwarningAsError=true. Observed session69971 chunke70600 EXIT0 stdout:
```
'OriginalActualPrincipalFilter.actualBox_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualPrincipalFilter.actualPrincipalBox_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualPrincipalFilter.actualPrincipalBox_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Three strict reports. Actual variable-history principal product and bare pole lower remain separate native sources (mathematically already supplied). No nonlinear history claim.
