# Replaying the separated word estimates

The input on the research side is main `ecc9f38161370afff3ba14a400d876117d5806f4` with the 45 thin row, 61 thin gluino and 65 thin annihilator modules at `68fce003e304b082a1e0566e82afbf15a0371c9e`. Their tree hashes are `835ecb2d76757d1a3c91b9cd0820fbd1fff29f04`, `05717986e4444ddbccbfbdddaacb1459e858148b` and `a8d956d63442622ac49d295187e904fe4bd349ea`. The complete [source list](upstream.tsv) has SHA256 `b2bd61329899ef5f489996c854bb5e89a2b331d5ccc052ae5563bc6412fb0a1d`. It records 1,699 in-repository files and 95 sources from the external assembly described below. A file included in the inventory can be an upstream dependency of another module on the list.

## Runs

We used Lean 4.32.0 on x86-64 Linux, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. All 43 new modules and the [joint import](CheckThinPolynomials.lean) were built with `-j1 --trust=0 -DwarningAsError=true` twice in separate empty output directories. The second run excluded the first from the search path. Both used the same 1,794 upstream objects, after comparing the source and object hashes and verifying the project imports from the object headers. The two output manifests and the joint axiom reports agreed byte for byte.

We separately ran `leanchecker -v --fresh CheckThinPolynomials`. The kernel replay finished in 22:37.46 with exit status zero. These are author-side checks. Scientific review also has to decide whether the mathematical interpretation and the stated scope agree with the source.

* [Source order and hashes](MODULES.sha256) has SHA256 `bdf09acb5a19cd41bb9375b05a8f4eb7cbb50c16c7609d00678c0eee9c13dda8`.
* [Axiom report](axioms.json) has SHA256 `343079505baf880a697d1a9f7dafafc31e30a20da3ead597a42fbe498c3abec9`. All 156 queried declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The [public list](declarations.tsv) covers 119 theorems, 35 definitions and 2 abbreviations. It excludes compiler-generated names.
* [Run record](VERIFIED.txt) has SHA256 `9ce89a3925ddf8bd47e6c925ca5e82e6c480c3dd7650aed1ed371f61289b1085`. The [new object hashes](outputs.sha256) and [upstream object hashes](upstream-objects.sha256) describe this particular build environment.

## How to check

From the indicated repository with this packet installed, run `python3 -IB n1/research/target_thin_polynomials_20270102/verify.py` for the repository side, or pass `--project DIR` pointing to the assembly below as well. We ran the full source comparison using `--stock DIR` with a single tree of sources arranged by module names and `--audit LOG` pointing to the output of the joint import. No other import with the same module name is needed.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639, with unmodified `Paper.TargetTests`. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_thin_polynomials_20270102"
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
