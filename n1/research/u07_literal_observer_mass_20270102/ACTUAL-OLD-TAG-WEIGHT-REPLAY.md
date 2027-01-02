# Strict replay of original uniform tag and finite decoded box weight

ActualOldNativeRawTagWeightCore432.lean is copied byte-for-byte from original immutable main 45ce40323324dbb3897467e97e394b13cbe824d3, n1/research/dot_actual_scheduled_six_row_carry_correction_native_20270101/AuthorStrict/ActualOldNativeRawTagWeightCore432.lean. No replacement law, newly chosen box labels, or independent physical tag draw. It defines the original uniform finite reference weight and the original multiplicity pushforward of the actual decoder, with nonnegativity and unit total. In particular original failed-bond branch uses the decoder pushforward, not uniform over distinct image labels. The original decoder must still be bound to actual stage geometry; the theorem is exact for any such given finite decoder. No moving-field post-substitution normalization.

Pinned toolchain: Lean 4.32.0 Linux x86_64 release commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, binary SHA256 e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550. Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, manifest SHA256 357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.

- Source Git blob 600298cae91e767d8f89034e2e23801444ae9f9a, SHA256 2fb87d710c8b24a23bc5a5a46907af370952a795bed5d2604647eaf65dac1989.
- Strict output object SHA256 89db5ff7daf1ae44cc7b83e20d7e5b698479af87a060c8ed029becf2f0ba9fcd (60008 bytes).
- CHECK-ACTUAL-OLD-TAG-WEIGHT-LEAN.log Git blob c464afd520b4a5cf3af285f4247e22224214eda2, SHA256 ae112d8ae21ff2a96a871e5115c84c80096876ddfa4c7c5c7204e5a00cc6767e.
- Actual replay exit0 with --trust=0 -j1 -DwarningAsError=true. Original source's single final axiom report actualOldBoxPushWeightUnit432 depends exactly on [propext, Classical.choice, Quot.sound]; no sorryAx/errors/warnings. No source edits.

Replay with pinned Mathlib on Lean path:

    lean --root=. --trust=0 -j1 -DwarningAsError=true n1/research/u07_literal_observer_mass_20270102/ActualOldNativeRawTagWeightCore432.lean

The actual fixed-Config site and bond branch leaf, original shared finite raw geometry, full actual integrated local source and selected chronology remain separate. No score transition.
