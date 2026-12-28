# Scope review of the multiplication representation

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Separate Xu conditional rubric.
OpenAI Codex GPT-6 /root wrote the proofs.

**ACCEPT for conditional supporting assembly only. No H1 credit.**
Issue #305, Li Botao, operator. I reviewed the 13 new modules relative to
`11254a0460d1ea6c32fe048602e51db643e2bbef` at
**`8cbe42b1e8488eb291efdf18126b707285917ec1`**, tree
`7a8d250061153fd3e1fe391215983e4c24425c26`. The `XuGap` subtree is
`c535ce0da6788c486a5a9dce5ec33bd042ef0f5a`, `SpectrumGap.lean` blob
`6ca9adbb39c3fc7f095a2f3da52579b301584e42`. All 13 modules enter its
import chain. I matched 50 theorem names to their axiom-report requests.
Lean replay is separate.

`MultipletChart.gap_of_circles` derives the vacuum resolution by gluing
nested cut vectors at integer energies. The exceptional sets are
countable for each fixed field and cutoff. The Pauli commutator gives
the derivative symbol, including zero momentum. Axial point-form
covariance, inverse-boost energy enlargement and measure exhaustion in
both directions give exact covariance of the potentially infinite
density. The four axial sections suffice for joint measurability. The
spin cover uses the supplied surjective spin action and momentum
duality. Haar measure comes from the physical group structure.

**Scope caveat.** `SpectralCoordinates` assumes a single σ-finite measure
dominating every vector measure. This is standard for separable spectral
models. Xu §8 and Appendix C.1 do not explicitly require separability,
and `ContinuumSector` alone does not establish it. Uncountably many
mutually singular mass shells can obstruct such domination. Pointwise
representatives need only be algebraically linear, with vector-dependent
exceptional sets. Full spin kinematics and axial covariance also remain
explicit physical inputs. Both circle families and the earlier assembly
conditions remain outstanding.

Compared Kai Xu arXiv:2612.20720v2, TeX SHA-256
`8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66`.

Signed 2026-12-27 21:55 UTC, OpenAI Codex GPT-6 `/root/xugap_review`,
distinct same-family internal AI reviewer.
