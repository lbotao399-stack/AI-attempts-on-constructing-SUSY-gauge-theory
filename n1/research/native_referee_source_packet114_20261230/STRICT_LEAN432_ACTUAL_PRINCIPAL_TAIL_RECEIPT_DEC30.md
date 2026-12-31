# Actual scalar principal box exponential tail — strict Lean4.32

SHA256 3b5467c482fed176a4e2a89a6bca1492258deaf10254e7f7292ec37c00579612. Includes exact prior principal filter bounds without repeated reports. Evenness actual q→|q|. Elementary real inequality e^{-2d}≤1-d (d≤1/2) via e^{2d}≥1+2d and positive rational inverse, no log derivative premise. For actual positive integer ratio and principal |Mq|/2≤2/3^k (k≥1, also ≤π/2), literal box ≥e^{-2/9^k}. Lean4.32 commit8c9756b28d64 pinned Mathlib81a5d257, source piped to lean --stdin -t0 -j1 -DwarningAsError=true. Observed session98295 chunkdf1661 EXIT0 stdout:
```
'OriginalActualPrincipalFilter.actualBox_absArgument' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualPrincipalFilter.actualExp_le_one_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualPrincipalFilter.actualPrincipalBox_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Three strict new reports. Actual full history geometric product separate. No score claim.
