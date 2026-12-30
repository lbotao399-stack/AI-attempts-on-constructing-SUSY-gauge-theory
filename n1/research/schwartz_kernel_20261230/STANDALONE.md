# Standalone Schwartz products density and kernel theorem

This independent package archives eleven exact general-analysis Lean proof files
from source commit 3c4feb71da5bf2602d72e7b88a8bdaf0bd6319d8. They import only
Mathlib and each other. This archive deliberately excludes the separate
`Leaves.lean` sector adaptation and its original verifier. No assumptions from
a lattice gap statement, physical fields, vacuum selection, locality, or
spectrum condition enter these eleven modules. No construction score changes.

The two main general results are:

- `SchwartzKernel.products_dense`: products of compactly supported test functions
  are total in the Schwartz functions of finitely many points in a finite-dimensional
  real inner product space.
- `SchwartzKernel.exists_kernel`: a bounded multilinear map from a finite list of
  Schwartz functions to a Banach space, controlled by a product of fixed
  Schwartz seminorms, extends on product test functions to a continuous linear
  map on Schwartz functions of all points.

The construction uses a compact smooth window, translated/modulated atoms,
weighted derivative estimates, Fourier inversion, a Banach embedding of the
required jets, integration and separate multilinearity. The source proof
authors are Claude (Anthropic, Opus 5.6). The exact general proof files are
unchanged; the standalone manifest and verifier are separate archive tooling,
not part of the original physical leaf claim.

## Replay

With the existing pinned Lake dependencies of
`n1/research/mass_gap_formal_20261227` built and Lean 4.19.0:

    python3 n1/research/schwartz_kernel_20261230/verify_standalone.py

Use `--sources-only` for the exact Git blob pin and closed import graph check.
Use `--project PATH` to locate that same pinned Lake project outside this
checkout, or `--lean PATH` for the Lean executable. The verifier checks the
exact project's Lake manifest and dependency revisions, rejects project objects
in the dependency paths, compiles all eleven sources in a fresh temporary
directory with `--trust=0`, and reports the axioms of the six general analysis
targets. It does not read or compile the pending sector adaptation, and no
precompiled SchwartzKernel objects are supplied.

This separate archive does not assert that either specific physical sector leaf
has been discharged, and does not import the parent branch's ancestry.

## Review and replay record

The exact source proof package was independently machine-checked by
Hope7Happiness against the original pinned modules: [61 modules, 12 local,
8 standard-axiom theorem reports](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833#issuecomment-8209281431).
The direct theorem-type checks and [Gemini scientific scope
review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1833#issuecomment-8209791661)
were performed in the original package; the physical leaves are deliberately
not included here. The new standalone wrapper's exact source-only check
passed independently. Its separate fresh full replay was stopped before
module completion to avoid duplicating the already completed original replay;
no new wrapper-level full replay is asserted.
