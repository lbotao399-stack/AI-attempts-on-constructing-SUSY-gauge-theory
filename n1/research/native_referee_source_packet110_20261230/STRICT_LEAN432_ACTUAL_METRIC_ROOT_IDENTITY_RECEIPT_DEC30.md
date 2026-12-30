# Strict actual positive functional calculus metric root, integrated source

Exact source OriginalActualMetricRootIdentity432.lean SHA256 5f7fc488bb8ef59fb47120d0741d043c9c1f9e40deca09de050367942557a29f, 14259 bytes. Contains the exact previously strict MetricRootPath432 and NativeRootCoefficient432 declarations (without their repeated axiom reports) and six new declarations, so do not double count the old roots. Lean4.32 commit8c9756b28d64/mathlib81a5d257, actual U01 native import compiled b1-native432. Command `printf %s <exact source> | lean --stdin -t0 -j1 -DwarningAsError=true`. Session48834 exit0, all six new reports standard.

Captured output:
```
'OriginalActualMetricRootIdentity.actualSeries_Cauchy_term' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricRootIdentity.actualSeries_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricRootIdentity.actualSeries_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricRootIdentity.actualSeries_positive_inverseRoot' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricRootIdentity.actualSeries_commute' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricRootIdentity.actualSeries_normalizes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exact operator Cauchy product with actual U01 signCoeff convolution gives S²=Ring.inverse(1−Q), PSD by actual finite positive partial sums and entrywise hermitian/complex quadratic form closed limits (no assumed matrix order-closed instance), unique positive CFC.sqrt inverse, commutes with Q, and exact S(1−Q)S=1. Actual B completed metric is 1−Q times its positive scale, so positive root is the literal native coefficient series times scale inverse sqrt, not a posited root. Actual variable history gap, moment8 and nonlinear selected Return remain physical analytic suppliers. No new score.
