# Verification of the local sampling theorems

[Result and scope](README.md) · [Source digests](SHA256SUMS) · [Verification driver](verify.py)

The input revision is [153494e14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/153494e14427f21ab7653e78b3577474f62b329a). All 3,908 pinned upstream source paths, the parent driver, the source list and the dependency manifest were unchanged at [8e76a09aa](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8e76a09aafa779c5f47828d5d1c6a19b46b5b558). The new entry is `H1Sampling.Gap`.

## Recorded check

* On Linux x86-64 CPU we compiled each of the 11 new modules in dependency order using Lean 4.19.0 (commit `6caaee842e94`), `-j1 --trust=0`, and the retained native project objects from the [earlier replay](../mass_gap_h1_native_point_transfer_20261228/REPLAY.md). The successful individual invocations took 182.85 seconds in total. This excludes development attempts and the subsequent combined check.
* The `--recorded` pass matched the new source files, existing per-module outputs and declaration lists. It traced the 2,003 upstream modules actually imported, verified their original and staged source bytes, checked the presence of the objects and rechecked their saved axiom reports. This includes the parent's historical import handling. This run reused those upstream builds. As with any incremental check, it assumes the integrity of the retained objects and external libraries.
* A fresh file importing only `H1Sampling.Gap` queried all 57 distinct audited declarations (39 theorems, 16 definitions and two abbreviations) with `-j1 --trust=0`. Both the module and combined reports passed. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. None of the imported project's declarations contribute to those 57.

| SHA-256 item | Digest |
|---|---|
| Source list in this directory | `3b7e9f4fc6d6c9712cc12be1d1f1c78a73dfd34bdd2da10b8757aaaf85dda993` |
| Native source lock | `a1edf77fb7256aa8f386311cdea13a441f36e000a90a7fd4b78970ffbc9b365e` |
| Generated combined query | `6fdfcd18ee9fd6386c770a15346a1a15ae32bf71158c4fa9f50d10f7dcfb5c01` |
| Combined report | `7b6adcf2ca090c596fe7d2b254f98ff8a333aea890ad92d460fb4f7f79f5daaa` |

## Reproduction

From the repository root, the first command below checks the new source list, names and imports, and the three parent pins. To compile, set `lean` to an absolute Lean 4.19.0 executable path and `math` to the built, matching Mathlib checkout. Use trusted dependency directories as in the parent instructions. Bash and Python 3.10 suffice.

```bash
set -euo pipefail
d=n1/research/lean_h1_local_stress_sampling_20261230
p=n1/research/mass_gap_h1_native_point_transfer_20261228
python3 -I -B -W error "$d/verify.py"
scratch=$(mktemp -d)
args=(--lean "$lean" --library "$math/.lake/build/lib/lean")
for f in "$math"/.lake/packages/*/.lake/build/lib/lean
do
  if test -d "$f"
  then
    args+=(--library "$f")
  fi
done
python3 -I -B -W error "$p/verify.py" "${args[@]}" --jobs 1 --out "$scratch/native"
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$scratch/native" --out "$scratch/sampling"
```

For the incremental run, use an existing successful parent output as `--cache` and omit the parent build. During development each module was compiled in the root containing `H1Sampling/` with this root, the parent output and package directories in `LEAN_PATH`. We then used the following command with a new audit directory. The recorded mode expects each module's output log as `NAME.log` immediately under the existing build root.

```bash
python3 -I -B -W error "$d/verify.py" "${args[@]}" --cache "$native" \
  --recorded "$existing" --out "$audit"
```

The checker validates conditional mathematics. Determining the actual values of the readings and checking the physical hypotheses require separate evidence.
