# Strict literal arbitrary finite physical observer path chain

ActualObserverChain.lean extends the strict ActualObserverCompose module to arbitrary finite dependent lattice depth. GaugeChain n k stores the literal physical configuration at each intermediate lattice, the original L,J and wave, with exact end size n times the product of L. It does not supply a probability distribution or postulate independent gauge samples. The normalized path weights multiply through the literal intermediate sites, invalid endpoint paths have weight zero, and every original digit/order label remains distinct. The ordered product of actual signed AP spin-color transports stays in physical chronological matrix order and is unitary. The exact finite roster sum equals the recursively composed block, with normalized row sum one and column sum equal to inverse fourth power of the total physical ratio, including the empty chain. The physical normalization factor telescopes separately. These are genuine finite source identities for arbitrary given configurations, not existence or integrated estimates on the actual selected fitted history.

Pinned toolchain: Lean 4.32.0 Linux x86_64 release commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, binary SHA256 e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550. Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997, manifest SHA256 357c14078b3355546494d9a1b9a48fc3759fd2ccc15d0adb9ca59a1ac7a83826.

- Source Git blob 8c6aa5e11804d684d17593ee8b22d9ef35842a68; SHA256 df8bc50a2a42e5b56622a3827b842aa83e05ce8aa1a453c1e67fbc580433bfda.
- Exact direct strict ActualObserverCompose source blob 839f28f13a7cf813dc9bb07d3fb4c8f052e0b94d, object SHA256 7f220f42f575bafcfd83cb39e1518f80aebe04fc4fd1eadbe879a05827c0c124; see strict Compose receipt.
- Output object SHA256 56aeba2ee10d7dc5384581570c9e34dfe49f04866927a75c7fd674c78b6366c7 (847040 bytes).
- CHECK-ACTUAL-OBSERVER-CHAIN-LEAN.log blob fe6c74d8994a7df72ac5a1e825c6ab40e0d0a462; SHA256 de33fc75ef610357c9906e1ec2b0581657945d54a0e3ffb340c2f33e37f964bb.
- Final replay exit0 with --trust=0 -j1 -DwarningAsError=true; all 11 named reports are exactly standard axioms [propext, Classical.choice, Quot.sound]; no sorryAx, errors or warnings. Earlier two unsuccessful attempts are not credited. The successful source uses reducible dependent Roster and exact finite sum product reindex; no weakening of theorem statements.

Replay with exact pinned Mathlib/Compose and its native dependencies on Lean path:

    lean --root=. --trust=0 -j1 -DwarningAsError=true n1/research/u07_literal_observer_mass_20270102/ActualObserverChain.lean

The subsequent actual finite Law receiver remains separate. The original all-depth generated common fit, exact integrated tilted source and observer analytic inequalities remain required. No U1 score transition claimed.
