# Actual literal centered box probability expression — strict Lean4.32

SHA256 89f58ef1a9091f8aafb232136bced6f361dfec43ceb8d85e6e623864b51a13ae. Original centeredBoxRatio exact definitional copy from OriginalActualFlatAliasNumerator432; includes sin(q/2)=0 branch. True uncentered finite uniform probability sum normalized modulus equals original centered sine ratio modulus, not signed equality (centering phase handled separately). Exact bound ≤1. Lean4.32 commit8c9756b28d64 pinned Mathlib81a5d257, source piped to lean --stdin -t0 -j1 -DwarningAsError=true. Observed session18636 chunk84b1b7 EXIT0 stdout:
```
'OriginalActualBoxProbability.actualBoxNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualBoxProbability.actualBoxNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No all-history or nonlinear source claim, alias finite Fourier identity separate.
