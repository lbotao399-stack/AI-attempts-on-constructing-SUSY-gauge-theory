# Checking the local Ward estimate

The initial mathematical reference was main `77d88be9f854ab946b835019a9771ed0af3098c0`. We used the same Local and Spin Gaussian texts on main `3298e1c2a750fc568b9b22d03b33623a548ce262`. The packet imports only the formal project through `Paper.Gauge` and `Paper.Vary` and their prerequisites. Its [source list](upstream.tsv) contains 89 project sources and has SHA256 `69dd71e792497af3f7fb76e50daae067a9b0aa87d46f39aca9af164bc5bcd3f2`. The thin-series research packets are not dependencies of this proof.

## Runs

We used Lean 4.32.0 on x86-64 Linux, commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. All 45 new modules and the [joint import](CheckLocalWard.lean) were built with `-j1 --trust=0 -DwarningAsError=true` twice in separate empty output directories. The second run excluded the first from the search path. Both runs reused 89 upstream objects, checked against source and object hashes and the project imports in the object headers. The output manifests and joint axiom reports agreed byte for byte.

The additional `leanchecker -v --fresh CheckLocalWard` run finished in 20:17.85 with exit status zero. These are author-side checks. The physical interpretation and scope still require independent review.

* [Source order and hashes](MODULES.sha256) has SHA256 `5848345c2af98095d59a479db648acc2432917b20edb49a15e8f76bc6addaf41`.
* [Axiom report](axioms.json) has SHA256 `ae76af1b1721d1b0dd02e8b611f4b351809fc470ef4ddde16e67183b46770946`. The 191 queries use at most `propext`, `Classical.choice` and `Quot.sound`. The [declaration list](declarations.tsv) contains 141 theorems, 44 definitions, four abbreviations, one inductive type and one structure. Compiler-generated names are excluded.
* [Run record](VERIFIED.txt) has SHA256 `a45d56bc853bd23ebb8703d115befa4452eb2d586a64775c106ad5cafe03b7d3`. The [object hashes](outputs.sha256) and [upstream object hashes](upstream-objects.sha256) describe this particular build.

## How to check

From the indicated repository with this packet installed, run `python3 -IB n1/research/target_local_ward_20270103/verify.py` for the repository side, or pass `--project DIR` pointing to the assembly below as well. We ran the full source comparison using `--stock DIR` with a single tree of sources arranged by module names and `--audit LOG` pointing to the output of the joint import. No other import with the same module name is needed.

The following alternative rebuilds all project sources in a new directory. Use the assembled [formal project](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/42f7a7c53f36b457914ee117de7a1a465633b998/formal) of #1639. Fetch the indicated Git objects beforehand. Set `LEAN` to the actual Lean binary with `leanchecker` alongside it and `MATH` to a built Mathlib at `81a5d257c8e410db227a6665ed08f64fea08e997` (manifest SHA256 `015c7e00ead0f05f2a72b32d9bdef782d4689d05a6297f0ceb0ab5d196c164bd`).

```sh
set -euo pipefail
repo="$PWD"
pkg="$repo/n1/research/target_local_ward_20270103"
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
