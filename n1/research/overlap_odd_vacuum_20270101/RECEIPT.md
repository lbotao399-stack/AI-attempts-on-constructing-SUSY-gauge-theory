# OddVacuum verification

## Input identity

Linux x86-64, Lean 4.19.0 (commit `6caaee842e94`). The [build base](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f901250bff746cd629f90c0b21d69abad4bc5ce5) is `f901250bff746cd629f90c0b21d69abad4bc5ce5`. The [OrderedIndex tree](../overlap_ordered_index_20270101/) is `f07ec9a89fcea99f0068fa0584278530c61d41b1` at #2789 head `696af84a684cfafbea1b82d06963d2cf6ccfb7e2`, merge `56738406626f1bd6f147b9754f2adb2cfc944011` and the updated main `76f3098bd3c1f2c55b1912eb5e52c64ce997a589` used for publication. I reran [the base source audit](../overlap_fixed_words_20261231/inputs.py) on that revision, matching all 3,065 files, and matched the source hashes in both the 465-file finite lock and the 456-file sea lock.

| Project inputs | Modules | Lock |
| --- | ---: | --- |
| Previous inputs through LatticeCharacter and the finite extension | 4,335 | [OrderedIndex receipt](../overlap_ordered_index_20270101/RECEIPT.md) |
| OrderedIndex | 52 | [MODULES.sha256](../overlap_ordered_index_20270101/MODULES.sha256) `d95930f1d0b0efbf3c4dd67471c9b8673c8658a1a8ee871c5c9c1fdfa0f5f2a5` |
| Additional sea and word inputs | 456 | [SEA.tsv](SEA.tsv) `89a53f8e001861443fff935159dc744b4e9d7fc88c3ef369f2bf202535751379` |

The shared 4,387 modules were reused after checking sources and objects. The 456 additional files comprise 45 PairedWords, 139 ThermalWords, 160 BoundaryWords and 112 SeaDisk modules. I built those from source, then checked reuse of all 456 against the lock with [sea.py](sea.py). The source paths and digests agree with the initial pin `52c89c2f058c18ed902f93ca8258720d2248006a`. Each row gives the module, source digest, object digest and repository path. The verifier checks 4,843 external project modules in all.

## Packet verification

[verify.py](verify.py) built 41 new modules with `-j1 --trust=0 -DwarningAsError=true`, matched all 105 individual axiom reports to one joint import and ran the signature comparison. [repeat.py](repeat.py) rebuilt the packet serially in a fresh directory with a separate traversal, using only the checked external objects. The 41 triples of source, object and individual report agree byte for byte. The list of allowed axioms is `propext`, `Classical.choice`, `Quot.sound`.

The first run reached the joint, scope and axiom checks, then stopped while elaborating the generated checker at `Check.lean:294`. A stale line from the previous dependency check was still in its template. I removed that line, verified the retained objects and reports, reran the interface and dependency checks and executed the corrected kernel replay. The new modules did not change. [VERIFIED.txt](VERIFIED.txt) joins the successful build portion, the recorded interruption, the corrected run and the serial comparison. The [reproduction commands](README.md#reproduction) use the corrected driver throughout.

[Audit.lean.in](Audit.lean.in) checks the consumer types. [roster.py](roster.py) compares the inherited exact and residual interfaces. The one signed-test substitution belongs to #2789. This packet proves sufficient conditions for that test, with no further change in the counts. They remain 24 and 25 estimates, 68 and 64 averaged data fields or 69 and 65 direct data fields, in exact and residual order.

## Proof dependencies

[replay.py](replay.py) uses the repository empty-kernel checker with the selector from @chidafenxiaogui-alt in #2302. The groups check separate claims against their exclusions before replay of the entire proof closure. The columns overlap.

| Group | Constants in proof closure |
| --- | ---: |
| `support` | 48,661 |
| `words` | 50,196 |
| `power` | 50,019 |
| `uniform` | 50,184 |
| `silence` | 51,402 |
| `signed` | 51,820 |
| All 105 roots with literal support | 51,963 |

The empty-kernel check accepted all 105 roots. The last line of the [log](VERIFIED.txt) records the result of the separate serial run.

## Evidence digests

The joint import and signature logs are generated in the first verification directory.

```text
26405b5148f80a5e152bb3ebe1c5ccb26d04106bd5f3f834befcc5a2ef988862  MODULES.sha256
a8012b0bd18da497430eddc9023eb42152633bc67ecbbf802696646ee2bacd5c  axioms.json
27efd4f41472aea51de02f8d3b9a23e806172e4b8faad7ef3b90696cb3e84d80  VERIFIED.txt
bb4e69d3ef228fc3aa59a3c775bb70789161e7ecb435ee0bcd4367948751b81c  Joint.log
c6b726491c117c544bf91cb0fbfa3b2b01c0a1dc939dcd9a178f6f93557e212d  Scope.log
```
