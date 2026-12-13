# R190 replay receipt

- Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), local Mathlib. Strict `lake env lean -t0 -DwarningAsError=true <absolute path>/PairedMask190.lean` exited 0; six finite assertions print standard propext, Classical.choice and Quot.sound only, no sorryAx. Actual vMF spectral min-max and conditional Bochner are analytic arguments, not formalized by these finite certificates.
- Exact `python3 -I -B verify_paired_mask190.py` exited 0: 132,192 actual periodic faces, 17 unique intended shared faces, 4,800 exact quaternion mixed-block/metric checks, 279 positive nonproduct fixed nesting checks and 120 adaptive held projection controls, three exact rarity/price exponents. Finite nesting guards are not numerical evidence of a Wilson gap.
- Separately attributed [assessments](independent_review190.md). Research index generator and its --check passed on the staged PR #303 inventory; no scientific coordination files changed.
