# Replaying the finite singlet criteria

The input on the research side is main `6ff227f9c858da07a697adfef460b7fd477a1fb9` with the 45 thin row, 61 thin gluino, 65 thin annihilator, 43 thin polynomial, 26 thin pressure and 24 thin order modules at `29237b7f435994b4b63d55fa3526fba5c2d64dad`. Their tree hashes are `835ecb2d76757d1a3c91b9cd0820fbd1fff29f04`, `05717986e4444ddbccbfbdddaacb1459e858148b`, `a8d956d63442622ac49d295187e904fe4bd349ea`, `1d3107b154f580e45ba1151c2c3334a5d03c0e8b`, `c2b5163265310c8be630b9766728d0074bc653cc` and `c10c5db4d64aacf14a1610edb7b52b571ea277e8`. The complete [source list](upstream.tsv) has SHA256 `12e9dba9d1ba3caa5c3a63088327ddd237cc25b801ce72a41df2f5a0d2cca14e`. It records 2,044 in-repository files and 99 sources from the external assembly described below. A file included in the inventory can be an upstream dependency of another module on the list.

The initial build manifest `e356d0e13c5eae83aeecfef618f97d22e6f583b6cae47aaea62b3cb69e408edd` assigned 24 `TargetThinOrders` repository paths to the preceding pressure directory. The build and kernel use module names and source digests. Those two columns match the corrected list byte for byte. We checked the corrected paths against the repository and repeated the source, object and report checks against the assembly.

## Runs

We used Lean 4.32.0 on x86-64 Linux, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. All 32 new modules and the [joint import](CheckThinSinglets.lean) were built with `-j1 --trust=0 -DwarningAsError=true` twice in separate empty output directories. The second run excluded the first from the search path. Both used the same 2,143 upstream objects, after comparing the source and object hashes and verifying the project imports from the object headers. The two output manifests and the joint axiom reports agreed byte for byte.

We separately ran `leanchecker -v --fresh CheckThinSinglets`. The kernel replay finished in 22:23.94 with exit status zero. These are author-side checks. Scientific review also has to decide whether the mathematical interpretation and the stated scope agree with the source.

* [Source order and hashes](MODULES.sha256) has SHA256 `df351fa257ed6e86a88a5d1e97c6a091e0fb5609ab5b28bd4cf3b2d6184adf5c`.
* [Axiom report](axioms.json) has SHA256 `eccd5150df5bd4e4032b77040bffb13bf5e117f4ebf237936fc513b0db838332`. All 104 queried declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The [public list](declarations.tsv) covers 73 theorems, 29 definitions and two abbreviations. It excludes compiler-generated names.
* [Run record](VERIFIED.txt) has SHA256 `5fead16c823463211e6a92e2392f585766de0c865e6e91df0031d7f9155a4547`. The [new object hashes](outputs.sha256) and [upstream object hashes](upstream-objects.sha256) describe this particular build environment.

## How to check

From the indicated repository with this packet installed, run `python3 -IB n1/research/target_thin_singlets_20270102/verify.py` for the repository side, or pass `--project DIR` pointing to the assembly below as well. We ran the full source comparison using `--stock DIR` with a single tree of sources arranged by module names and `--audit LOG` pointing to the output of the joint import. No other import with the same module name is needed.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_thin_singlets_20270102"
scratch="$(mktemp -d)"
git archive 42f7a7c53f36b457914ee117de7a1a465633b998 formal | tar -xf - -C "$scratch"
cd "$scratch"
git clone -q https://github.com/yang-mills-group/OpenAI-chiral-20261115 upstream
git -C upstream checkout -q 986dd35e0c0c930b90b0cd5886fb066ff7126be0
python3 -IB -W error formal/port.py assemble upstream project
python3 -IB "$pkg/verify.py" --repo "$repo" --project "$scratch/project" \
  --math "$MATH" --lean "$LEAN" --rebuild "$scratch/result"
```

The complete rebuild command is supplied for reviewers. The reported cold run rebuilt this packet, reusing the audited upstream cache. No CI result, scientific score or physical hypothesis follows from the replay.
