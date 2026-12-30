# Exact c32 isolated v4.32.0 delta normal replay, obsolete Step11 canceled

Source ref c32c7cf604695d1776e45e916c08ff5c53d679d8, compiler Lean v4.32.0 exact author pin from shared `referee-exact/run/elan`, exact old author baseline 8740 jobs and standard axioms receipt verified by D01. Earlier strict `--trust=0 -DwarningAsError=true` Duality and Charge are separate `STRICT-DUALITY-CHARGE-RECEIPT.md`.

Current isolated source root `t11-receipt/paper-c32c7`, no author worktree writes; all source bytes validated `git hash-object` against exact blobs. Baseline Paper objects symlinked into isolated root excluding six changed basenames; only isolated object output created. Command `lean -j1 --root="$HERE" -o Paper/$n.olean Paper/$n.lean`, standard author default trust and no warning-as-error flag. No warnings/errors printed by completed modules.

Observed sequential session30597:
- BEGIN Paper.Average 2026-12-30T12:41:12Z; PASS 12:42:25Z. Blob bfe60b0a2826781ab77bea05fcb5c233b9d197ed, olean SHA256 9fcfabda65a28f985baa64dc05582eaf2c59d99b13613657de42256857c42fda.
- BEGIN Paper.Invariance 12:42:25Z; PASS 12:44:33Z. Blob f13d4778f70732d42ba31c34c836bae26c3f08a0, olean SHA256 fe85833f08c63c37747e29faa7b9ebedcfa2a1b03e13a16a659e93d4fc03fc40.
- BEGIN Paper.Step06 12:44:33Z; PASS 13:00:08Z. Blob fe7a8e3baac1c1a1aef066e8cf705077dd0bdaec, olean SHA256 af8e37234b9d2b4c1f8518d8f017c29a43d6e071ff8ee457a9a5dc4503721d22.
- BEGIN Paper.Step11 13:00:08Z, blob832122745fb628097f2eedfeb81345972a00cedf. No diagnostic and no completed .olean before manually interrupted at ~13:24 UTC, because author moved to substantially revised 8a052445 and exact current closure owns compute priority. Session exit130 (SIGINT), NOT a theorem failure or PASS. No Step11 axiom audit ran in this session because it was after all steps. No claim old Step11 was kernel checked. Source mathematical review independently accepted, not formal receipt.

Current author8a includes different target correction/Bilinear/Step11 source and D01 exact serial replay; do not apply old c32 Step06 pass to changed current dependencies without actual recheck. This independent receipt archives previous actual passes only, no score or author edits.
