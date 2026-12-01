# Independent bounded Lean replay

Task: Issue #110, October RG inheritance audit. Human operator: Li Botao.
Execution and scope assessment: GPT-6 Astra Pro `lean_replay` agent (AI).
Run date: 2026-11-25. No scientific score change is requested.

## Actual result

The fresh targeted build passed. It compiled **39 unchanged October project
modules**, with **2,874 cached dependency modules** prepared at the pinned
Mathlib revision. Lake reported 2,928 jobs; that job count includes dependency
and artifact jobs and is not a count of independently reproved theorems.
The project build directory did not exist at the start of the recorded build.
The build took 89.476 seconds in this environment.

Seven upstream declarations and the two declarations in PR #53's unchanged
`SignedKernel.lean` compiled and produced axiom reports containing only
`propext`, `Classical.choice`, and `Quot.sound`. These selected declarations have
no `sorryAx` dependency. This statement concerns their dependency closure;
it is not a claim that every declaration in the entire October repository was
audited. The exact statements are printed in
[upstream_declarations.log](targeted_run/upstream_declarations.log).

The full source manifest was checked before and after the run: **9,507 listed
files**, plus the manifest itself, account for the **9,508 original submission
files**. All nine dependency Git revisions matched the original
`lake-manifest.json`. No tracked original source file, module header, toolchain
pin, or dependency pin changed.

The compilation used Lean 4.32.0, compiler commit
`8c9756b28d64dab099da31a4c09229a9e6a2ef35`, on Linux. Mathlib artifacts came from
its ordinary cache; this run does not recompile all of Mathlib or use an
independent kernel implementation.

| Input | Exact checked declarations | What this establishes |
|---|---|---|
| October `YM.RG.StepData` | `isKernel`, `push_integral`, `push_integrable` | The branch hypotheses give the normalized gauge kernel; an integrable Banach-valued signed density can be pushed without changing its integral. |
| October `YM.RG.StepData` / `Calendar` | `channel`, `covary`, `blocks_go` | The stated branch hypotheses give the exact signed-permutation and gauge covariance of the actual kernel. |
| October `YM.RG.History` | `partition_eq` | A history satisfying `Selected` has the pure Wilson partition integral; `Selected.starts` still fixes the pure bare density. |
| PR #53 `YM.OctoberReview` | `push_signed_distance`, `history_signed_distance` | The same positive gauge kernel contracts the integrated norm of signed source-density differences in a fixed source space. This does not prove that the Majorana input has a small norm or a controlled physical vacuum denominator. |

The machine-readable receipt is
[targeted_run/result.json](targeted_run/result.json), with the complete build
and compiler logs in the same directory.

## Separate scalar-root replay with one import adaptation

The six elementary scalar-response lemmas in October
`YM/UVNext/COUPLING_RESET/Root.lean` also compiled, with the same three allowed
axioms. **This is an explicitly adapted import environment:** only the leading
`import Mathlib` was replaced by `import YM.RG.Push`, and a provenance notice
plus six `#print axioms` commands were appended. Every original definition
and proof body is unchanged.
The generated source is committed as
[ScalarRootReplay.lean](scalar_root_run/ScalarRootReplay.lean), and
[scalar_root_run/result.json](scalar_root_run/result.json) records the exact
original and generated SHA-256 digests.

The checked declarations are `Response.inverse`, `Response.posterior`,
`Response.continuous`, `solve`, `Response.balance`, and
`Response.balance_solve`, all in `YM.UVNext.CouplingReset`. They establish the
continuous scalar root and posterior bound from the explicit positive-response
and bracketing hypotheses in `Response` and `TestsBracket`. They do not prove
the Majorana `Income.pos` hypothesis, the full `Remainder.shape` identity, or
the nonlinear RG estimates.

## Immutable inputs

- October archive:
  [`3456e5e75cf8d4cd558955a5c7638fba2d68f464`](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464).
- The source manifest SHA-256 is
  `7b4aefb2b7554495342c87ae9123e3e4137d02f0c03a08ed3eefe5988f4d9329`.
- PR #53 input:
  [`SignedKernel.lean` at `124467b82fc5ba98dd409255d531951a3e848a69`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/124467b82fc5ba98dd409255d531951a3e848a69/n1/research/october_ym_majorana_20261124/october/SignedKernel.lean).
  Its Git blob is `df2ed3fe3b483d9dc15ab50485ec85880cf6faf1`, length 2,861 bytes,
  and SHA-256 is
  `9d197fd7c55fda81eff419b95ea05071a1ee727a1d929c6722e17c80fefae1e8`.
- The original scalar-root source SHA-256 is
  `53bd70a7217f1bc9cd62bcf037a481a58c2acbd15695f36a6cd09f44d914ff11`.

The upstream October source is licensed under Apache-2.0. The scalar adapter
retains its definitions and proof text. Complete, unchanged copies of the
upstream [LICENSE](upstream_license/LICENSE) and
[NOTICE](upstream_license/NOTICE) accompany this adapter.

## Reproduction

Use a separate checkout at the October pin and the pinned Lean toolchain.
Extract `SignedKernel.lean` byte-for-byte from its stated PR #53 revision.
From this directory, with paths chosen for the local machine, run:

```sh
python3 -I -B run_targeted.py \
  --source /path/to/pinned/october-checkout \
  --lake /path/to/lean-4.32.0/bin/lake \
  --majorana-source /path/to/pinned/SignedKernel.lean \
  --output /path/to/new-targeted-run \
  --download-cache

python3 -I -B run_scalar_root.py \
  --source /path/to/pinned/october-checkout \
  --lake /path/to/lean-4.32.0/bin/lake \
  --output /path/to/new-scalar-root-run
```

The first runner rejects a changed upstream pin, original file digest,
dependency revision, Majorana file digest, failed compiler command, missing
axiom report, or an unapproved axiom. It records whether a project build was
already present. The second records the precise import adaptation.

Preparation encountered two non-mathematical failures: the initial cache
request used file paths relative to the wrong package root; the next request
used module names but encountered HTTP 429 responses. Retrying the missing
cache files with curl parallelism reduced to two completed successfully.
No source or dependency pin was changed to resolve those failures. A local
materialization had appended one newline to `SignedKernel.lean`; the compiled
copy was restored to the exact 2,861-byte Git blob before checking its digest.

## Remaining verification scope

This run does not reproduce the complete October construction, the 43-module
acceptance review, the three Comparator endpoints, or the Comparator negative
controls. The large III.9 `Advance`/`Isotropy` modules and III.10 nonlinear
endpoint were read for the inheritance audit, but were not compiled here.
Their source-level contract analysis must not be described as a completed
kernel replay. The files from prior PR #53 runs remain historical evidence.
The inspected PR #53 `review_progress.json` reports 35 of 43 review modules,
whereas its PR description reports 22; neither number is this run's result.
