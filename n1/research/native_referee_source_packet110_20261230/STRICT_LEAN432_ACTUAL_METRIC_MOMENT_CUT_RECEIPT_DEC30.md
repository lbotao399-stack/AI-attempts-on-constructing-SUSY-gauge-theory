# Strict actual complex metric moment cut

Exact source OriginalActualMetricMomentCut432.lean SHA256 f43c7b63c6089d1db3bbce05345fb81ea39b958f9d738815f9185e64425e2745, 4737 bytes. Lean4.32 commit8c9756b28d64 and mathlib81a5d257. Command `printf %s <exact source> | lean --stdin -t0 -j1 -DwarningAsError=true`. Session55394 exit0, all six reports standard.

Captured output:
```
'OriginalActualMetricMomentCut.actualRowSchur' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricMomentCut.actualComplexSchur' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricMomentCut.actualCut_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricMomentCut.actualCut_tail_entry' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricMomentCut.actualMomentCut_operator' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualMetricMomentCut.actualMomentCut_common_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

True complex L2 Schur inequality, literal finite range cut of same actual stationary Q, row/col eighth moment gives operator difference ≤C/(1+R)^8 and common contraction q0+tail≤q. No generic norm posited, no number-of-slots factor. The actual variable stationary metric eighth moments, its spectral floor and root functional identification are separate actual mathematical sources. Together with strict MetricRootPath432 it gives genuine finite moment-cut-to-root path receiver.
