# Replaying the U03 correction laws

This is an author-side check by OpenAI Codex (GPT-6) for the operator
`chidafenxiaogui-alt`. Scientific input
[18d7a830358f7ff2000460fe08fa192d3bf68301](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/18d7a830358f7ff2000460fe08fa192d3bf68301).
The [proof](proof.md) locates the original estimates and lists the inputs.

## Requirements

Use the existing [XuGap package](../mass_gap_formal_20261227)
with its Lean 4.19.0 toolchain, unchanged `lakefile.toml`, `lake-manifest.json`
and the manifest checkouts under `.lake/packages`. Have the corresponding
Mathlib objects available. The checker verifies the three file hashes and
Git revisions, then uses only the pinned dependency libraries. As usual the
compiler and those dependency libraries are trusted installation inputs.
It needs no prior XuGap, fitted-coupling or GoT project objects.

From the repository root, for the main result alone run

```sh
packet="$PWD/n1/research/lattice_gap_fitted_coupling_20261230"
cd n1/research/mass_gap_formal_20261227
python3 -I -B -W error "$packet/verify.py" --jobs 3
```

The separate draft test additionally requires the Git object
`3d33ae40ba5152704ccb1af67692cca728fc53b7` to exist locally.
The checker reads the five pinned blobs with `git show`. It does not
fetch the branch or modify a checkout. From that same project directory
the following commands check source rosters and run the combined build.

```sh
python3 -I -B -W error "$packet/verify.py" --sources-only
python3 -I -B -W error "$packet/verify.py" --sources-only --draft
python3 -I -B -W error "$packet/verify.py" --jobs 3 --draft
```

## Checks and recorded run

On 30 December 2026 UTC I used a separate copy of the pinned XuGap
package with the same three project files, Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b` and the pinned package
checkouts. Both source checks above exited 0. The first found 122
dependencies, ten local modules and 57 roots. The second adds four
merged dependencies, five draft dependencies and a client with two
theorems and a definition. The fresh combined run used the last
command with `nice -n 10` prefixed and exited 0. Here are selected
lines of its output.

```text
source closure 131 dependencies, 11 local modules, 60 roots
Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release)
143 exit 0 Joint
PASS individual and joint 60
kernel input 60 roots, 41580 constants
kernel accepted 60 roots, axioms #[propext, Classical.choice, Quot.sound]
```

Each name in the table has prefix `FittedCoupling.`. Each of the 60
individual and corresponding joint `#print axioms` reports has the
same set `{Classical.choice, Quot.sound, propext}`. SHA-256 of the
60 lines selected with `grep '^FittedCoupling\.'` from the run
including their LF endings is
`34b8967b95d0010855deb05706534468c5634cc10784d4fe16be7ecc34856eee`.

| Module | Roots | Declarations |
| --- | ---: | --- |
| Boxes | 5 | `slot_reflect`, `input_reflect`, `coordinate_tracks`, `tail_open`, `ray_path` |
| Flow | 6 | `state_tracks`, `input_tracks`, `delta_tracks`, `delta_point`, `delta_line`, `box_states` |
| Lines | 3 | `radial_cost`, `along_curve`, `test_of_lines` |
| OnBox | 4 | `matches_of_tail`, `phi_on_box`, `same_solution`, `fitted_states` |
| Paths | 5 | `tracks_pair`, `tracks_replace`, `room_reflect`, `entry_tracks`, `reading_tracks` |
| Placements | 8 | `project_value`, `remove_eq`, `remove_short`, `remove_real`, `post_real`, `paired_price`, `paired_delta`, `paired_zeros` |
| Readings | 8 | `cap_nonneg`, `value_bound`, `value_holomorphic`, `value_reflect`, `gauge_cancel`, `reading_bound`, `reading_reflect`, `reading_holomorphic` |
| Scales | 5 | `scale_identity`, `cost_range`, `cost_nonneg`, `scale_price`, `paired_scale` |
| Series | 7 | `disk_modulus`, `bounded_lists`, `absolute_budget`, `anchor_budget`, `label_summable`, `label_bound`, `label_holomorphic` |
| Trial | 6 | `canonical`, `presents_follows`, `correction_point`, `correction_line`, `uniform_price`, `physical_states` |
| Optional client | 3 | `asCorrection`, `draft_matches`, `draft_states` |

I also tested the 57 main roots separately in a development preflight.
It reused staged objects, compiled the main entry and joint file,
and rechecked 41,123 constants with the same three axioms (exit 0).
The clean run above rebuilds all of those modules and the optional
client together.

A clean run stages the imports in a new temporary directory, builds
each with `lean -j1 --trust=0 -o NAME.olean NAME.lean` and uses
`-DwarningAsError=true` for every new module, the optional client
and the joint audit. All individual `#print axioms` lists must cover
their theorem roster and match the joint lists. The client also checks
the definition `asCorrection`. The two source-only modes test the file
hashes and import graph without elaboration.

For the last step the verifier uses the loader, dependency closure and
replay implementation of the [pinned Lean replay program](../gap_of_theory_20261227/Replay.lean),
SHA-256 `3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9`.
It keeps the prefix before `def main` unchanged and appends
[our driver](ReplayDriver.lean.in) in a separate temporary directory.
The driver reads the compiled objects as data, checks the origin and
kind of each named root, refuses extra axioms, unsafe and partial
constants and native evaluation, and rechecks their transitive closure
in an empty kernel. The roots are the declarations listed in this
packet. The GoT theorem itself is outside the replay scope.

## Development history and remaining checks

The original proposed derivative and anchored-family bridge overlapped
the existing work in #2004. It was withdrawn in the [scope update](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8229148193).
The first uniform summability condition also put the site maximum
inside the label sum and would have lost the number of sites.
The final proof separates pointwise convergence from the uniform bound.
Intermediate development runs caught proof elaboration errors, unneeded
binders and an unfinished square-root identity. The receipt above concerns
only the final sources. Independent scientific review, reproduction by
a different operator and a realization of the local hypotheses on the
generated physical histories remain separate.
