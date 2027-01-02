# Checking the integrated local noise estimate

The [scope notice](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8312837858) points to main `4bd93468eae99102e586a843886755b63f8e3079`. Local §2 and Occupied Components §1 are unchanged at `3ec21efc186cf3f9f6df5bb3fa97eb96a8fd36bc`. The [input list](upstream.tsv) has SHA256 `be97e042caff1feab60e7e88ec1f381918a1500362f09535a7a5e40c34e63692`. It contains 89 formal project sources and 26 sources from [Local Ward](../target_local_ward_20270103/README.md) at `7fde8d83de162efebd3b489ebc61ec9c017eb969`. The packet imports the Ward estimate and orders, along with calculus and real Gaussian modules from Mathlib.

## Runs

We used Lean 4.32.0 on x86-64 Linux, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. All 53 new modules and the [joint import](CheckLocalNoise.lean) were built with `-j1 --trust=0 -DwarningAsError=true` twice in separate empty output directories. The second run excluded the first from the search path. Both runs reused 115 upstream objects, checked against source and object hashes and the project imports in the object headers. The output manifests and joint axiom reports agreed byte for byte.

The additional `leanchecker -v --fresh CheckLocalNoise` run finished in 21:16.62 with exit status zero. These are author-side checks. The physical interpretation and scope still require independent review.

* [Source order and hashes](MODULES.sha256) has SHA256 `5841a7c8bdc0aa9557098efde3fc382e7014b4d0e1ff2001c7618389538f1bd1`.
* [Axiom report](axioms.json) has SHA256 `50eb59b959c4dc13e497f3b95f8616a6002ac1a7960ffb9d910cf1abd457f3f3`. The 176 queries use at most `propext`, `Classical.choice` and `Quot.sound`. The [declaration list](declarations.tsv) contains 132 theorems, 36 definitions and eight structures. Compiler-generated names are excluded.
* [Run record](VERIFIED.txt) has SHA256 `3c235a7bd4df7de4378bc57b32e2178372c8e279e5cea5f5a3e70e204d8386a4`. The [object hashes](outputs.sha256) and [upstream object hashes](upstream-objects.sha256) describe this particular build.

The initial two builds and the fresh kernel run used manifest `ca441b630f28b3030b5eba260fa02c4436fb2893473db9a20656b76854c8edb6`. Before publication we removed one trailing space on the variable line in `Peak` and on the opening namespace lines in `Delay`, `Schedule`, `Suppress` and `Uniform`. We rebuilt all five affected files twice with the same settings. In both runs the resulting objects and query logs matched the replayed bytes exactly.

## How to check

From the indicated repository with this packet installed, run `python3 -IB n1/research/target_local_noise_20270103/verify.py` for the repository side, or pass `--project DIR` pointing to the assembly below as well. We ran the full source comparison using `--stock DIR` with a single tree of sources arranged by module names and `--audit LOG` pointing to the output of the joint import. No other import with the same module name is needed.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_local_noise_20270103"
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
