# Pinned historical replay and scope

The original proof and its verifier are preserved byte-for-byte from PR #1529, exact head `3eff9b49f71c7342e4506a3a77fe5f5326bd45fb`. It proves the abstract conditional `GapOfTheory` implication from the structural hypotheses in `GoT/Defs.lean`; it does not establish that the actual lattice construction discharges those hypotheses, nor its nonzero condensate or all-field stress-charge premise. It awards no U1 or unconditional Xu-gap score.

The original verifier pins the historical upstream `sources.json` and recursively checks the dependencies, including `D4Bridge.NativeProjection`. On later main the latter gained an `import XuGap`, changing the source and lock; the original verifier must therefore be run on the historical checkout rather than silently pointed at changed inputs.

To check the original sources from any local clone that contains the preserved original parent commit:

```bash
repo=$(git rev-parse --show-toplevel)
replay_dir=$(mktemp -d)
git -C "$repo" archive 3eff9b49f71c7342e4506a3a77fe5f5326bd45fb n1/research lean | tar -x -C "$replay_dir"
python3 "$replay_dir/n1/research/gap_of_theory_20261227/verify.py" --sources-only
```

For a full proof, use the same archived source tree, the exact Lean 4.19.0 and pinned Lake dependency libraries as specified in `BUILD.md`, and run the original verifier with `--jobs` and optionally `--library`. The upstream source-lock must remain historical. Root independently confirmed **206 local and 1,901 pinned upstream modules** in the original source-only verification; the author-reported kernel replay is distinct from this independent source check. No claim of a new unconditional mass-gap proof follows from this archive.

Root then independently compiled the exact historical `GoT/Defs.lean` and `GoT/Stmt/Root.lean` in a minimal separate trust-zero Lean scope and replayed the statement client (exit zero; `ROOT_STATEMENT_REPLAY.txt`): `MassGap (T : Theory) : Prop`, `GapOfTheory : Prop`, `Stmt.Root := GapOfTheory`, standard `propext`, `Classical.choice`, `Quot.sound` only. This confirms the exact statement and its standard logical axioms, **not** root replay of the complete 2,107-module implication proof. The separate author-side full strict/kernel replay and source reviews remain distinctly attributed. Independent source review is `ROOT_INDEPENDENT_CONDITIONAL_SCOPE.md` (OpenAI reviewer, distinct from Anthropic author; same family as root).
