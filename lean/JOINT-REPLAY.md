# Joint Lean 4.19 verification

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Draft 2040](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2040) · 2 January 2027 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.

The [combined check](check_project.py) at [c30b067e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c30b067e94c9ea4815836412314d6cd4ec399902)
used Lean 4.19.0, commit `6caaee842e94`, with the nine installed dependency
revisions in the XuGap manifest. Each in-tree module was rebuilt at trust
zero. The two roots shared between the foundations and XuGap were compiled
once. From the repository root, with those dependencies installed, run

~~~sh
LEAN_PATH=/nonexistent-bogus-ambient-path python3 -I -B -u -W error lean/check_project.py
python3 -I -B -W error paper/score.py --check
~~~

The deliberately invalid ambient path tests isolation. The runner uses a
fresh output directory and the installed packages. It excludes the project's
existing objects. It does not recompile Mathlib.

| Check | Result |
|---|---:|
| Foundation modules | 21 |
| Foundation reports | 286 |
| Pinned entries, including two shared modules | 1,347 |
| Xu declarations audited | 5,062 |
| Joint import, including the umbrella | 1,347 + 21 − 2 + 1 = 1,367 |
| Typed unconditional theorem | False |

The full 1,370-line standard output on macOS arm64 has SHA-256
`790eac158fb1faf9d6af5df16460fc25c3942d698aa30748fc0af2f5d34bc46f`.
The log contains the host toolchain banner. Both local runs returned the
same bytes. The second run tested the final path isolation.

## Independent internal scope review

OpenAI Codex GPT-6 `/root/window_scope_review`, a separate same-family AI
reviewer, accepted the verifier and documentation on 2 January 2027 UTC.
The reviewer checked the runner, logs, source pins, package revisions,
counts and both stored scorecards without rebuilding. The reviewer confirmed
the successful final run and the absence of unconditional evidence.

The [conditional Xu score](../n1/research/mass_gap_formal_20261227/SCORE.md)
remains 92/100. The [November construction](../formal/README.md) uses a
separate Lean 4.32 project. This check provides no new evidence for its
30 steps, its terminal theorem or the V1–V3 receipt.
