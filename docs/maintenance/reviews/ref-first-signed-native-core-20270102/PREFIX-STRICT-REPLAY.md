# Partial strict replay: actual signed physical stored geometry prefix

Lean 4.32.0 exact toolchain commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35. CPU8 isolated serial replay, strict trust=0, one Lean thread, against actual compiled Paper.Step02 from the shared #1639 assembly (source tree base 986dd35e0c0c930b90b0cd5886fb066ff7126be0 as returned by the project checkout). Command: `taskset -c 8 lean --trust=0 -j1 -o ActualFirstSignedPhysicalStoredPrefix432.olean ActualFirstSignedPhysicalStoredPrefix432.lean`, with the shared exact Mathlib build cache and local previously verified signed cardinality dependency. Replay monitor UTC: START 2027-01-02T11:53:26Z, EXIT 0 2027-01-02T13:30:37Z. The cloud execution timestamps are the monitor's own recorded time.

Exact SHA-256:
- Source e5b2a91f1c95776efcafb57988826698567c0118a4c83cfcb4c63f422b5210ef
- Produced .olean e041eead28a6237ba9e1749ee1f0a63f15991dadbb9499d23ba4854fc02a9cd5
- Replay log 2de3727cde69565e4c45b7543baff6cc7c2964e30c7caad3a53e37b7a9c09221
- ActualFirstSignedChannelCardinalityCandidate432.lean 4b77097e6b719e7b5104647cf1d1fc05502aa8683ea6116a35d5b1061e624336; .olean b10b5ffd32d29f4149da896889eb245c5b290b83ea4f2d6d6899472784ed53f6
- Actual compiled Paper/Step02.lean e8d9f79e1cc56907f532994e799a9fbfd895d6a6e7991ef353282ebbf9d8ae66; .olean 53f62fc89dbb671dcc32621707554e91379e663f9a5be1829de911d841e53f75

The exact module compiled with three unused-simp-argument linter warnings, no elaboration errors and no sorryAx in the two named audits:
- Step17Source.Occupied.HardTwo.actualFirstSignedCenteredStoredInvLeft432 : [propext, Quot.sound]
- Step17Source.Occupied.HardTwo.actualFirstSignedFineStoredEquivRead432 : [propext, Quot.sound]

The prefix defines the actual centered signed channel and 384 normalization, inverse sign at the true permuted axis, stored predecessor for negative positive-link pull, its inverse/equivalence, actual odd fine pivot definition copied from Paper.Functional source, MID/fine stored read and route/field pull. It establishes the two named strict audits above. Other declarations in this prefix compiled but are not individually axiom-audited here. The copied actual fine pivot is not yet a theorem identifying it with the imported Paper.Functional declaration or the missing larger original caller alias.

**Partial receipt only.** The independently compiled suffix ActualFirstSignedPhysicalStoredIdentity432.lean (actual identity channel on the full pulled fine field, previous attempts discarded) started after prefix success and is still running; no full split exit or identity audit claimed. No original selected caller/Step05 compiled proof or T score.
