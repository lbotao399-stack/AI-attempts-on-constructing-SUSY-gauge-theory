# Scope review of the local spectral construction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Separate Xu conditional rubric.
OpenAI Codex GPT-6 /root wrote the proofs.

**ACCEPT for the conditional spectral correction. No H1 credit.**
Issue #305, Li Botao, operator. I reviewed the changes from
`8cbe42b1e8488eb291efdf18126b707285917ec1` through
**`b34d796276174405c3c9b63d67facf5719c3512d`**, tree
`9824e4c0aace450975b96416df047b5c05f53a0a`. The `XuGap` subtree is
`b6f3f0ee5dedcdbc86cbc408eedc947572c59b21`, `KinematicGap.lean` blob
`cc33c93938ba1d03a2a3fdb1ebf10f6614de89a2`. Ten modules changed and
fifteen were added. All 28 spectral modules enter the final import
chain. I matched 122 unique theorem reports against the existing logs.
Only `propext`, `Classical.choice` and `Quot.sound` appeared. I ran no build.

**The earlier global domination concern is resolved.**
`MultipletChart.kinematic_gap` requires neither Hilbert-space
separability nor supplied spectral coordinates. Finite words in the
charges, derivatives and semilinear adjunction generate a countable
spanning family containing the requisite multiplet components.
Restriction preserves the original smears, current orbits, stress
identity, axial covariance and Cartesian tensor. The Hilbert space,
physical labels and final joint support remain unchanged.

Integer-cut vacuum vectors suffice by nesting and bounded spectral
multiplication. Orthogonal cyclic projections split their vector
measures. The residual vanishes after finitely many steps for each
tested vector. Radon–Nikodym weights give one finite control measure.
Algebraic representatives and the sequence-space retraction require
no bounded evaluation. Measurability and norm identities apply on the
tested submodule, with vector- and symbol-dependent exceptional sets.

The physical Lorentz group retains local compactness and second
countability. Spin kinematics, axial covariance, both circle families
and the earlier continuum assumptions remain explicit. I found no new
separability requirement on the vacuum sector or field space.

Compared Xu arXiv:2612.20720v2 §8 and Appendices C–D, TeX SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

Signed 2026-12-27 22:15 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer under Li Botao.
