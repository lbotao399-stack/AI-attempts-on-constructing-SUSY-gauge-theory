# Replaying the single-pair tests for the centered orders

The input on the research side is main `2d0bc3413a71ada1820893f7fc55c0708c844158` with the 45 thin row, 61 thin gluino, 65 thin annihilator, 43 thin polynomial, 26 thin pressure, 24 thin order and 32 thin singlet modules at `b61a45f5ab7205660ecd4ae6dfff5d4a3853c455`. Their tree hashes are `835ecb2d76757d1a3c91b9cd0820fbd1fff29f04`, `05717986e4444ddbccbfbdddaacb1459e858148b`, `a8d956d63442622ac49d295187e904fe4bd349ea`, `1d3107b154f580e45ba1151c2c3334a5d03c0e8b`, `c2b5163265310c8be630b9766728d0074bc653cc`, `c10c5db4d64aacf14a1610edb7b52b571ea277e8` and `f358157d184079993d1da0e5d8086fefbce1eef2`. The complete [source list](upstream.tsv) has SHA256 `4c30536026c92a609c9bb50d5fb4bb86e93cebf7594cf377fb06c01fe42972ab`. It records 2,076 in-repository files and 99 sources from the external assembly described below. A file included in the inventory can be an upstream dependency of another module on the list.

## Runs

We used Lean 4.32.0 on x86-64 Linux, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. All 26 new modules and the [joint import](CheckThinCollisions.lean) were built with `-j1 --trust=0 -DwarningAsError=true` twice in separate empty output directories. The second run excluded the first from the search path. Both used the same 2,175 upstream objects, after comparing the source and object hashes and verifying the project imports from the object headers. The two output manifests and the joint axiom reports agreed byte for byte.

We separately ran `leanchecker -v --fresh CheckThinCollisions`. The kernel replay finished in 22:15.93 with exit status zero. These are author-side checks. Scientific review also has to decide whether the mathematical interpretation and the stated scope agree with the source.

* [Source order and hashes](MODULES.sha256) has SHA256 `0b62143a969f16442858c6b81b69691199068a8a3dcf7b1a04d40eed509e7de3`.
* [Axiom report](axioms.json) has SHA256 `eaa99e6b99cca914e393335ca7f656af48ba79758558e82bdb34d85e1b2684f1`. All 80 queried declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The [public list](declarations.tsv) covers 61 theorems, 17 definitions and two abbreviations. It excludes compiler-generated names.
* [Run record](VERIFIED.txt) has SHA256 `aefcdd92edc2db64ecd8cba8f74cf216f3b5a434ad83c3400bb29ce744165f36`. The [new object hashes](outputs.sha256) and [upstream object hashes](upstream-objects.sha256) describe this particular build environment.

## How to check

From the indicated repository with this packet installed, run `python3 -IB n1/research/target_thin_collisions_20270102/verify.py` for the repository side, or pass `--project DIR` pointing to the assembly below as well. We ran the full source comparison using `--stock DIR` with a single tree of sources arranged by module names and `--audit LOG` pointing to the output of the joint import. No other import with the same module name is needed.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_thin_collisions_20270102"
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
