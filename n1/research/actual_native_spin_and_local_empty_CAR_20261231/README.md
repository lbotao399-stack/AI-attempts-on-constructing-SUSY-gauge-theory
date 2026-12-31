# Strict native measured spin and local-empty CAR leaves

Exact Lean 4.32.0, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, single-thread --trust=0 -DwarningAsError=false. The two new source files completed exit 0; linter-only warnings in attached logs. Five explicit axiom reports, only propext, Classical.choice, Quot.sound. Donor modules copied verbatim for standalone reproduction; they were previously compiled with the exact pinned toolchain. These are finite source leaves, not full Step08/05 or a score claim.

The spin row uses the actual 1/9 coefficient per one of 81 transported sites, spin identity and real unitary colour transport. The result is exact unconjugated spin pairing transport. The CAR leaf uses the old actual TwistedVacuum.act bit matrix; the local empty word is diagonal with indication of no occupation in the original mode list, hence repeated occurrences are retained.

| file | SHA256 |
|---|---|
| Step08UnsignedCellGram.lean | c9931f87cd5bcbe583e0f33f3b1ef3b6f75890880bf62fd9cf6e7e441bed579a |
| Step08UnsignedCoisometry.lean | 78c5da5a8f399770d6527bc7b3f8344d58282be59a5f94306ec2435373b9a267 |
| NativeCAR432.lean | c94eedace36ac79c602130960d7340ba36565f2212a4f9ff29b18017ce9f1cb3 |
| ActualMeasuredSpinCoisometry432.lean | ef41fefa7bec47c3281f995ac8fa93703617771744554f804b59b7e585bc656c |
| ActualAlignmentLocalEmptyCAR432.lean | 2c2edd7546a667e3da35fde2c37972775ffab3da52d2998f6aa3b7a948b8b040 |

Reproduction with exact Lean and mathlib dependency objects on LEAN_PATH, this directory first: compile NativeCAR432, Step08UnsignedCellGram, Step08UnsignedCoisometry, then the two Actual modules, each `lean --trust=0 -j1 -DwarningAsError=false -o NAME.olean NAME.lean`. Verify printed axioms against logs. New object hashes: spin 345c2c3839bf2c72c435fdde890b41ef1963610293b522bc74e5f8f3d8533ad3; empty CAR fd176dd76b91cbf12e3a69a976a57f352dee7343e0513b69ae5c35fb1fddd9a3; actual donor coisometry d0a6f0b8e7552784cf57e1606c32de09b731ca2f0562d35397b6a43d0e0b0395; donor NativeCAR f97fad36b046de2a759ad60d44784c4ad82e9e67b3228cf806fe9833dfa034ed.
