# Whole-repository replay on Lean 4.32.0

[The physical-field replay](../../n1/research/mass_gap_formal_20261227/PhysicalFields/REPLAY.md) extends the verified ball and lift build to two larger import graphs.

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Shaoyang Guo operated this AI-assisted port and verification with GPT-6.3
Astra on 28 December 2026 (UTC+8). The original proofs retain their authors,
toolchains and verification commands. See the
[conditional mass-gap statements](../../n1/research/mass_gap_formal_20261227/LocalBounds/README.md)
for the hypotheses that still require a physical realization.

The [small-region supplement](REGIONS.md) extends the fifth snapshot
to the ball and lift imports at `145d1c75`. It derives the observation
on the field net and checks both releases in a separate build.
The counts below refer to the five original snapshots.

One compiler checks the tracked Lean sources in five separate groups.
The repository version of each source stays in place. [The edit list](edits.jsonl)
gives 401 exact substitutions across 111 files in the largest snapshot.
They include changes to imports, tactics and Mathlib interfaces. For example,
the transfer kernel uses wrappers for the Schwartz derivative and Fourier
transform with explicit application lemmas. [The runner](replay.py) checks
the original file set, each old fragment, the audit directives and the
resulting source hashes before compiling any project proof in that group.
It rejects extra visible Lean files under `lean`, `research` or `n1`.

## Reproduction

Use an unmodified checkout of this revision, Linux x86-64, Python 3.10+
with assertions enabled and the following external dependencies.

- Lean 4.32.0 release `8c9756b28d64dab099da31a4c09229a9e6a2ef35`.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/81a5d257c8e410db227a6665ed08f64fea08e997)
  with its dependencies built. The SHA-256 of `lake-manifest.json` is
  `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`.
- [October Yang–Mills](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464).
  Use the source root containing `YM/` for `ym`.
- [November QCD](https://github.com/yang-mills-group/OpenAI-QCD-20261104/tree/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7).
  Use the checkout containing `proof/YM/` for `qcd`.

Set `lean` to the absolute path of the release binary and `math`, `ym`,
`qcd` to the corresponding absolute directory paths. Run from the repository
root. Choose the worker counts to fit the available CPU and RAM. Each job
can start several threads.

```sh
scratch=$(mktemp -d)
r=lean/replay_432
python3 -I -B -W error -u "$r/replay.py" all "$scratch/build" \
  --lean "$lean" --mathlib "$math" --ym "$ym" --qcd "$qcd" \
  --jobs 4 --threads 2
python3 -I -B -W error "$r/coverage.py" "$scratch/build"
```

The recorded runs used the same command for each group separately,
replacing `all` by its name, using a separate fresh output path and
the worker counts below. For that layout pass all five output paths to
[coverage.py](coverage.py). It rejects mixed snapshots, missing groups,
changed receipt files, inconsistent shared declarations and unexpected
axioms. It checks saved evidence. A new kernel check requires `replay.py`.

For a different tested parent, first assemble a clean snapshot. The
example requires both Git objects locally. Run the commands above from
the resulting directory.

```sh
base=0859053e07c8f1e111c2eaa049679992c654756a
z=n1/research/overlap_adjoint_20261205
d=n1/research/mass_gap_formal_20261227
tree=$(mktemp -d)
git archive "$base" -- '*.lean' research/october_ym_reproduction_20261125/one_loop/replay.py \
  "$z/check_overlap_ward_numbers_dec26.py" "$z/joint_ward_20261227/ce/*.py" |
  tar -x -C "$tree"
git archive HEAD -- lean/replay_432 "$d/LocalBounds" | tar -x -C "$tree"
cd "$tree"
```

The base determines which Xu modules exist. The current branch carries
the first parent. The last row uses the newest of these five pinned
parents together with the same 98 additional modules. Counts in the
first column of numbers are deduplicated across repository paths.

| Parent | Repository files | Xu group | Public Xu reports | Jobs × threads | Warnings |
| --- | ---: | ---: | ---: | ---: | ---: |
| `0dbd0f4f` | 344 | 241 | 2,307 | 26 × 7 | 580 |
| `bf98aac1` | 361 | 258 | 2,367 | 25 × 7 | 592 |
| `17dbdaf1` | 379 | 276 | 2,450 | 24 × 7 | 603 |
| `8050f274` | 402 | 299 | 2,545 | 24 × 8 | 620 |
| `0859053e` | 419 | 316 | 2,603 | 28 × 8 | 627 |

| Other group | Files from repository | Total modules | Reports | Workers on first / last parent | Warnings |
| --- | ---: | ---: | ---: | --- | ---: |
| standalone | 75 | 75 | 725 | 16 × 6 / 19 × 6 | 215 |
| october | 28 | 592 | 151 | 25 × 6 / 27 × 6 | 195 |
| november | 4 | 448 | 21 | 32 × 5 / 30 × 5 | 85 |
| ward | 8 | 6,091 | 21,158 | 144 × 1 / 138 × 1 | 0 |

Two base modules also occur in `standalone`. `Extensions` and
`OctoberInterface` are common to the two donor groups. The respective
external source closures have 563 and 444 modules. They share 347 module
names and differ at 89 of those names, so the two groups have separate
import paths and object directories. The October group also builds the
generated `OctoberSU2Lie` source. Eight of the 6,091 Ward sources are
tracked templates, leaving 6,083 distinct extra inputs. The Ward verifier
checks axiom reports using its own exact output rules.

For the first parent, coverage returned 344 files, 17,310 constants and 10,729 theorem declarations. For the last it returned
419 files, 18,424 constants and 11,478 theorem declarations. Constant and theorem counts include compiler-generated declarations
and the small compatibility layer. They cannot measure mathematical
credit or count independent scientific results.

## Scope of the checks

All project groups build from source with `--trust=0`. Only the compiler
and Mathlib environment supply prebuilt external dependencies. The Xu
port uses `-Dbackward.isDefEq.respectTransparency=false` during elaboration.
October imports use `-DmaxHeartbeats=0 -DmaxRecDepth=4096` and November
imports use `-DautoImplicit=false`. The first four groups also run
[Audit.in](Audit.in) after compiling. It imports the fresh objects, walks
every declared constant, rejects new axioms and restricts transitive
axioms to `propext`, `Classical.choice` and `Quot.sound`. The reported
warnings include deprecated APIs and local instance diagnostics.
The 72 guarded definition checks in `LocalBounds.Small` stay separate
from the public theorem and lemma count.

For a direct interface check, [contracts.py](contracts.py) emits one Lean
client from the original declarations. On both 4.19.0 and 4.32.0 it applies
each of the ten endpoints with explicit arguments, compares the elaborated
type with the imported declaration after aligning universe parameters, and
checks the allowed axioms. The same file passed on all five parents on
both toolchains, without elaboration flags on the client. Its SHA-256
is `2d269fd73e2db66f2afd9c2368c3bace49971b1f58556ffee9d1e96e1d55bd9c`. A test that added a redundant argument of type `True`
to one client declaration failed the type comparison on both compilers.
This tests the stated interfaces. Other ported declarations can have
different elaborated terms on the two versions.

```sh
python3 -I -B -W error "$r/contracts.py" > "$scratch/Contracts.lean"
objects="$scratch/build/xu/objects"
libs="$objects:$math/.lake/build/lib/lean"
for path in "$math"/.lake/packages/*/.lake/build/lib/lean
do
  if test -d "$path"; then libs="$libs:$path"; fi
done
LEAN_PATH="$libs" "$lean" --trust=0 -j6 "$scratch/Contracts.lean"
```

For 4.19.0 substitute the fresh `verify_bounds.py` output directory
for `objects` and the native Mathlib and Lean paths. The native verification
also covered all 75 standalone sources, 62 on 4.19.0 and 13 on 4.36.0.
Both donor groups already used 4.32.0. Their scoped replays reproduce
the stated Lean calculations. The physical input and limits in the
original research notes remain assumptions wherever required.

The [Ward certificate](../../n1/research/overlap_adjoint_20261205/joint_ward_20261227/ce/README.md)
uses the existing generator. Only the compiler version check in its
scratch copy is retargeted. The input graph SHA-256 on both versions is
`a7a552bd97cd3dea41f7037a0985257fbb100ac9aaad400e9d082f6ae5524762`.
The two builds checked the same 21,158 reports. Of the 6,091 module logs,
6,089 were byte-identical. In `CharZero` and `SparseInverse` the newer
compiler reported `propext` as an additional dependency in five statements.

## Reproducible audit hashes

The first four groups hash `audit.jsonl`. The Ward hash covers sorted lines
of the form `module sourceSHA256 logSHA256 reports`, including the final
newline. The 4.19.0 Ward digest was
`b8a99a188e92a62cdc6f9feec80540b6d9abe2d79a4a4da88697431708c2e6fb`.
The two endpoint snapshots agreed for each non-Xu group.

| 4.32.0 group | SHA-256 |
| --- | --- |
| Xu `0dbd0f4f` | `2bedf4cda1314da54ce53d749635038e4ba513b001476abde40ec1c66ce645b7` |
| Xu `bf98aac1` | `31fa1c6112a11d99ab8c4d9061a928b593d20fced18f6105547c5d3c7b7d45dc` |
| Xu `17dbdaf1` | `261bad9e93ad84eb04a3db7fd648f74a2329872f320fde8fcefd9078bbc35823` |
| Xu `8050f274` | `fe394f9b5129a0ebb8d2718f11df922de6f2f07c70c862633f0da625d0957030` |
| Xu `0859053e` | `6ece587f00339b7a2a18bed59217aa32dbfff03775bc2133630a76bd43505d61` |
| standalone | `21b39d0d4ad9b02d6ce7ae203856ab19ec2ed0614a673f0d2efa3bb301bd5caf` |
| october | `275fadc0ad5dfceb6ecd67379f45dcb8b7ba35a5ebf9a3b6aeb5d4b3611386e1` |
| november | `e9690b5152053bae3bf2fc25d01093e3784f78ac078acd3ca4a9b8e662ead8ac` |
| ward | `01652cc028c855fd5e3583a6fb8170726c9c3090b71d970e5bf728f78c47b681` |

Each output also has a `verified.json` with input, script, edit and record
hashes. Execution times and scheduling order can vary. This replay changes
no scoring inputs. The ordinary and strict displacement hypotheses of
the conditional gap theorem still require separate physical estimates.
