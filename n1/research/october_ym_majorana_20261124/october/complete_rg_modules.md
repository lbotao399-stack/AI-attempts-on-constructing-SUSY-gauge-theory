# October block, push and history recovery

Frozen October submission `3456e5e75cf8d4cd558955a5c7638fba2d68f464` is identified by the full pin in the [joint receipt](october_joint67_replay.json). The source is the October pure gauge construction. The joint Lean kernel now accepts all 17 public theorems of `RG/Block.lean`, all 6 of `RG/Push.lean` and all 4 of `RG/History.lean` with recovered proof bodies. The count excludes definitions, private lemmas and structure fields.

The 65-body run checked 100,547 project declarations and 14,443 external declarations. The subsequent 67-body run also replaces `Rep.exponentEnv` and `Rep.envelope`. Its kernel checked 100,551 project declarations and 14,443 external declarations with zero aliases. The represented-source proof uses the original binder order, side before gauge group. The independent public replay produced identical compiled objects and kernel transcript. [65-body verdict](october_joint65_verdict.txt) · [67-body verdict](october_joint67_verdict.txt) · [Represented-source proofs](OctoberRepresentedSources.lean)

At fixed represented input the exponent admits a bounded measurable additive source and the density admits a bounded signed mark. The logarithmic Wilson–Majorana tuning estimate concerns a separate physical source and remains open. Human operator Li Botao, OpenAI Codex calculations.
