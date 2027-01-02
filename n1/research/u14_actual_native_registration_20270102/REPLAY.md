# Narrow strict proof replay

Lean 4.32.0 (commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35),
Mathlib revision 81a5d257c8e410db227a6665ed08f64fea08e997.
Use the exact dependency lock in
[the U11 packet](../u1_same_raw_word_graph_20270102/lake-manifest.json)
(SHA256 357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826).
From the root with LEAN_PATH set to those library build roots:

```sh
sha256sum -c n1/research/u14_actual_native_registration_20270102/SOURCES.sha256
lean --trust=0 -j1 -DwarningAsError=true -o /tmp/U14RealJets.olean n1/research/u14_actual_native_registration_20270102/RealJets.lean
```

The recorded clean run exited zero with 10 declarations, all depending
only on propext, Classical.choice and Quot.sound. No sorry or custom
axiom. The object was not committed; its SHA256 is
48902e4dedbd20d1c1f472a3ac7648ea088fd9d11a7619274815d442f133d94b.
The SHA256 of CHECK.log is
a6e4d82e8adb19f36083a4311247871efab2cb3023c111778a588289e69c91ed.
This is a local strict kernel/elaboration check of the exact
rectangular compression and real-coordinate coefficient transfer,
not a replay of the historical full 4.19 native package or proof of
the actual all-depth history. The raw row pairing cost calculation
in README.md is analytical, not a Lean NativeRows constructor.
The shared index and assessments were not edited; index regeneration
is pending integration.
